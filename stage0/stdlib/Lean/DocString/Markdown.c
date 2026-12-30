// Lean compiler output
// Module: Lean.DocString.Markdown
// Imports: public import Lean.DocString.Types public import Lean.DocString.Extension public import Lean.CoreM public import Init.Data.String.TakeDrop public import Init.Data.String.Search public import Init.Data.String.Length import Init.Data.ToString.Macro import Init.While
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
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_meta_restrict;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lean_Doc_Inline_empty___redArg();
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_io_get_num_heartbeats();
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_findInternalDocString_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0 = (const lean_object*)&l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default = (const lean_object*)&l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_MarkdownM_instInhabitedInlineCtx = (const lean_object*)&l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[^"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]:"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_Doc_MarkdownM_run_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Doc_MarkdownM_run_x27___closed__0 = (const lean_object*)&l_Lean_Doc_MarkdownM_run_x27___closed__0_value;
static const lean_string_object l_Lean_Doc_MarkdownM_run_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Doc_MarkdownM_run_x27___closed__1 = (const lean_object*)&l_Lean_Doc_MarkdownM_run_x27___closed__1_value;
static const lean_string_object l_Lean_Doc_MarkdownM_run_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n\n"};
static const lean_object* l_Lean_Doc_MarkdownM_run_x27___closed__2 = (const lean_object*)&l_Lean_Doc_MarkdownM_run_x27___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_MarkdownM_run_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_MarkdownM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_prefixLines(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_prefixListLines(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Doc_joinBlocks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Doc_joinBlocks___closed__0 = (const lean_object*)&l_Lean_Doc_joinBlocks___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "​"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineEmpty___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownInlineEmpty___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_instMarkdownInlineEmpty = (const lean_object*)&l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg();
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(lean_object*, uint32_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "*_`<[]{}()#"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(11) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2;
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0;
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "> -+. \t"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(7) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0_value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__4 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__4_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__4_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "**"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__7 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__7_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__7_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "$$"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__12 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__12_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__12_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__13 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__13_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]("};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15_value;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "!["};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "* "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "  "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ". "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "> "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1;
static lean_once_cell_t l_Lean_Doc_partMarkdown___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_partMarkdown___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkInlineMdRenderer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkInlineMdRenderer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkBlockMdRenderer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkBlockMdRenderer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Doc_instInhabitedMdRendererState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instInhabitedMdRendererState_default___closed__0 = (const lean_object*)&l_Lean_Doc_instInhabitedMdRendererState_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_instInhabitedMdRendererState_default = (const lean_object*)&l_Lean_Doc_instInhabitedMdRendererState_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_instInhabitedMdRendererState = (const lean_object*)&l_Lean_Doc_instInhabitedMdRendererState_default___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Doc"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__6_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "docInlineMdExt"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__6_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__6_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(78, 12, 7, 185, 212, 110, 129, 118)}};
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__6_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(120, 166, 70, 241, 45, 192, 139, 120)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__8_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__8_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__8_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__9_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Doc_instInhabitedMdRendererState_default___closed__0_value)} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__9_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__9_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__10_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 8, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__7_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__9_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__8_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__10_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__10_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__11_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__10_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__11_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__11_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_docInlineMdExt;
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "docBlockMdExt"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(78, 12, 7, 185, 212, 110, 129, 118)}};
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(110, 223, 229, 192, 185, 199, 58, 226)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 8, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__9_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__8_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__2_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_docBlockMdExt;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_addBuiltinInlineMdRenderer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_addBuiltinBlockMdRenderer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinBlockMdRenderer___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mdRendererHeartbeats;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withMdRendererBudget___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withMdRendererBudget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withRendererFallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineElabInline___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineElabInline___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownInlineElabInline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownInlineElabInline___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownInlineElabInline___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownVersoDocString___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownVersoDocString___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Doc_instToMarkdownVersoDocString___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instToMarkdownVersoDocString___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownSnippet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownSnippet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Doc_instToMarkdownSnippet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instToMarkdownSnippet___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet;
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Doc_runMarkdown___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "<docstring>"};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__1;
static const lean_string_object l_Lean_Doc_runMarkdown___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__2 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Doc_runMarkdown___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__3 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Doc_runMarkdown___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__4 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Doc_runMarkdown___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__5 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__6;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__7;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__8;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__9;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__10;
static const lean_array_object l_Lean_Doc_runMarkdown___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__11 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__12;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__13;
static lean_once_cell_t l_Lean_Doc_runMarkdown___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_runMarkdown___redArg___closed__14;
static const lean_string_object l_Lean_Doc_runMarkdown___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__15 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__15_value;
static const lean_string_object l_Lean_Doc_runMarkdown___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__16 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__16_value;
static const lean_string_object l_Lean_Doc_runMarkdown___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l_Lean_Doc_runMarkdown___redArg___closed__17 = (const lean_object*)&l_Lean_Doc_runMarkdown___redArg___closed__17_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_runMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_runMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value)} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findSimpleDocString_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findSimpleDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(lean_object* v_name_1_, lean_object* v_body_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v_tag_10_; 
v___x_5_ = lean_st_ref_take(v_a_3_);
v___x_6_ = lean_box(0);
v___x_7_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7_, 0, v_name_1_);
lean_ctor_set(v___x_7_, 1, v_body_2_);
v___x_8_ = lean_array_push(v___x_5_, v___x_7_);
v___x_9_ = lean_st_ref_put(v_a_3_, v___x_8_);
v_tag_10_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_10_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg___boxed(lean_object* v_name_11_, lean_object* v_body_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_11_, v_body_12_, v_a_13_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec(v_a_13_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(lean_object* v_name_16_, lean_object* v_body_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_16_, v_body_17_, v_a_18_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___boxed(lean_object* v_name_24_, lean_object* v_body_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(v_name_24_, v_body_25_, v_a_26_, v_a_27_, v_a_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
lean_dec(v_a_26_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0(lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
if (!lean_is_scalar(v_a_37_))
{
lean_object* v_head_40_; lean_object* v_tail_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_56_; 
v_head_40_ = lean_ctor_get(v_a_37_, 0);
v_tail_41_ = lean_ctor_get(v_a_37_, 1);
v_isSharedCheck_56_ = !lean_is_exclusive(v_a_37_);
if (v_isSharedCheck_56_ == 0)
{
v___x_43_ = v_a_37_;
v_isShared_44_ = v_isSharedCheck_56_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_tail_41_);
lean_inc(v_head_40_);
lean_dec(v_a_37_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_56_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v_fst_45_; lean_object* v_snd_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
v_fst_45_ = lean_ctor_get(v_head_40_, 0);
lean_inc(v_fst_45_);
v_snd_46_ = lean_ctor_get(v_head_40_, 1);
lean_inc(v_snd_46_);
lean_dec(v_head_40_);
v___x_47_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_48_ = lean_string_append(v___x_47_, v_fst_45_);
lean_dec(v_fst_45_);
v___x_49_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__1));
v___x_50_ = lean_string_append(v___x_48_, v___x_49_);
v___x_51_ = lean_string_append(v___x_50_, v_snd_46_);
lean_dec(v_snd_46_);
if (v_isShared_44_ == 0)
{
lean_ctor_set(v___x_43_, 1, v_a_38_);
lean_ctor_set(v___x_43_, 0, v___x_51_);
v___x_53_ = v___x_43_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v___x_51_);
lean_ctor_set(v_reuseFailAlloc_55_, 1, v_a_38_);
v___x_53_ = v_reuseFailAlloc_55_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
v_a_37_ = v_tail_41_;
v_a_38_ = v___x_53_;
goto _start;
}
}
}
else
{
lean_object* v___x_39_; 
v___x_39_ = l_List_reverse___redArg(v_a_38_);
return v___x_39_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_MarkdownM_run_x27(lean_object* v_act_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__0));
v___x_67_ = lean_st_mk_ref(v___x_66_);
lean_inc(v_a_63_);
lean_inc_ref(v_a_62_);
lean_inc(v___x_67_);
v___x_68_ = lean_apply_4(v_act_61_, v___x_67_, v_a_62_, v_a_63_, lean_box(0));
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_a_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_75_; 
v_a_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v___x_68_, 1);
v___x_70_ = lean_st_ref_get(v___x_67_);
lean_dec(v___x_67_);
v___x_71_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_72_ = lean_array_to_list(v_a_69_);
v___x_73_ = l_String_intercalate(v___x_71_, v___x_72_);
v___x_74_ = lean_array_get_size(v___x_70_);
v___x_75_ = lean_nat_dec_eq(v___x_74_, v___x_65_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v_tag_83_; 
v___x_76_ = lean_array_to_list(v___x_70_);
v___x_77_ = lean_box(0);
v___x_78_ = l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0(v___x_76_, v___x_77_);
v___x_79_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__2));
v___x_80_ = lean_string_append(v___x_73_, v___x_79_);
v___x_81_ = l_String_intercalate(v___x_79_, v___x_78_);
v___x_82_ = lean_string_append(v___x_80_, v___x_81_);
lean_dec_ref(v___x_81_);
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
else
{
uint8_t v_tag_84_; 
lean_dec(v___x_70_);
v_tag_84_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_84_};
return _res;
}
}
else
{
lean_object* v_a_85_; uint8_t v_tag_86_; 
lean_dec(v___x_67_);
v_a_85_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_85_);
lean_dec_ref_known(v___x_68_, 1);
v_tag_86_ = 1;
struct lean_results_1 _res = {v_a_85_, v_tag_86_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_MarkdownM_run_x27___boxed(lean_object* v_act_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l_Lean_Doc_MarkdownM_run_x27(v_act_87_, v_a_88_, v_a_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(lean_object* v_s_92_, lean_object* v_pos_93_){
_start:
{
lean_object* v_str_94_; lean_object* v_startInclusive_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v_decide_99_; 
v_str_94_ = lean_ctor_get(v_s_92_, 0);
v_startInclusive_95_ = lean_ctor_get(v_s_92_, 1);
v___x_96_ = lean_nat_add(v_startInclusive_95_, v_pos_93_);
v___x_97_ = lean_nat_sub(v___x_96_, v_startInclusive_95_);
v___x_98_ = lean_unsigned_to_nat(0u);
v_decide_99_ = lean_nat_dec_eq(v___x_97_, v___x_98_);
if (v_decide_99_ == 0)
{
uint32_t v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; uint32_t v___x_106_; uint8_t v___x_107_; 
v___x_100_ = 32;
lean_inc(v_startInclusive_95_);
lean_inc_ref(v_str_94_);
v___x_101_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_101_, 0, v_str_94_);
lean_ctor_set(v___x_101_, 1, v_startInclusive_95_);
lean_ctor_set(v___x_101_, 2, v___x_96_);
v___x_102_ = lean_unsigned_to_nat(1u);
v___x_103_ = lean_nat_sub(v___x_97_, v___x_102_);
lean_dec(v___x_97_);
v___x_104_ = l_String_Slice_posLE(v___x_101_, v___x_103_);
lean_dec_ref_known(v___x_101_, 3);
v___x_105_ = lean_nat_add(v_startInclusive_95_, v___x_104_);
v___x_106_ = lean_string_utf8_get_fast(v_str_94_, v___x_105_);
lean_dec(v___x_105_);
v___x_107_ = lean_uint32_dec_eq(v___x_106_, v___x_100_);
if (v___x_107_ == 0)
{
lean_dec(v___x_104_);
return v_pos_93_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = lean_nat_dec_lt(v___x_104_, v_pos_93_);
if (v___x_108_ == 0)
{
lean_dec(v___x_104_);
return v_pos_93_;
}
else
{
lean_dec(v_pos_93_);
v_pos_93_ = v___x_104_;
goto _start;
}
}
}
else
{
lean_dec(v___x_97_);
lean_dec(v___x_96_);
return v_pos_93_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0___boxed(lean_object* v_s_110_, lean_object* v_pos_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(v_s_110_, v_pos_111_);
lean_dec_ref(v_s_110_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(lean_object* v_s_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = lean_string_utf8_byte_size(v_s_113_);
lean_inc_ref(v_s_113_);
v___x_116_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_116_, 0, v_s_113_);
lean_ctor_set(v___x_116_, 1, v___x_114_);
lean_ctor_set(v___x_116_, 2, v___x_115_);
v___x_117_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(v___x_116_, v___x_115_);
lean_dec_ref_known(v___x_116_, 3);
v___x_118_ = lean_string_utf8_extract_fast(v_s_113_, v___x_114_, v___x_117_);
lean_dec(v___x_117_);
lean_dec_ref(v_s_113_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(lean_object* v_p_119_, lean_object* v_pTrim_120_, size_t v_sz_121_, size_t v_i_122_, lean_object* v_bs_123_){
_start:
{
uint8_t v___x_124_; 
v___x_124_ = lean_usize_dec_lt(v_i_122_, v_sz_121_);
if (v___x_124_ == 0)
{
lean_dec_ref(v_pTrim_120_);
lean_dec_ref(v_p_119_);
return v_bs_123_;
}
else
{
lean_object* v_v_125_; lean_object* v___x_126_; lean_object* v_bs_x27_127_; lean_object* v___y_129_; lean_object* v___x_134_; uint8_t v___x_135_; 
v_v_125_ = lean_array_uget(v_bs_123_, v_i_122_);
v___x_126_ = lean_unsigned_to_nat(0u);
v_bs_x27_127_ = lean_array_uset(v_bs_123_, v_i_122_, v___x_126_);
v___x_134_ = lean_string_utf8_byte_size(v_v_125_);
v___x_135_ = lean_nat_dec_eq(v___x_134_, v___x_126_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; 
lean_inc_ref(v_p_119_);
v___x_136_ = lean_string_append(v_p_119_, v_v_125_);
lean_dec(v_v_125_);
v___y_129_ = v___x_136_;
goto v___jp_128_;
}
else
{
lean_dec(v_v_125_);
lean_inc_ref(v_pTrim_120_);
v___y_129_ = v_pTrim_120_;
goto v___jp_128_;
}
v___jp_128_:
{
size_t v___x_130_; size_t v___x_131_; lean_object* v___x_132_; 
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_add(v_i_122_, v___x_130_);
v___x_132_ = lean_array_uset(v_bs_x27_127_, v_i_122_, v___y_129_);
v_i_122_ = v___x_131_;
v_bs_123_ = v___x_132_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0___boxed(lean_object* v_p_137_, lean_object* v_pTrim_138_, lean_object* v_sz_139_, lean_object* v_i_140_, lean_object* v_bs_141_){
_start:
{
size_t v_sz_boxed_142_; size_t v_i_boxed_143_; lean_object* v_res_144_; 
v_sz_boxed_142_ = lean_unbox_usize(v_sz_139_);
lean_dec(v_sz_139_);
v_i_boxed_143_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_res_144_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(v_p_137_, v_pTrim_138_, v_sz_boxed_142_, v_i_boxed_143_, v_bs_141_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_prefixLines(lean_object* v_p_145_, lean_object* v_lines_146_){
_start:
{
lean_object* v_pTrim_147_; size_t v_sz_148_; size_t v___x_149_; lean_object* v___x_150_; 
lean_inc_ref(v_p_145_);
v_pTrim_147_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_p_145_);
v_sz_148_ = lean_array_size(v_lines_146_);
v___x_149_ = ((size_t)0ULL);
v___x_150_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(v_p_145_, v_pTrim_147_, v_sz_148_, v___x_149_, v_lines_146_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(lean_object* v_rest_151_, lean_object* v_restTrim_152_, lean_object* v_head_153_, lean_object* v_headTrim_154_, size_t v_sz_155_, size_t v_i_156_, lean_object* v_bs_157_){
_start:
{
uint8_t v___x_158_; 
v___x_158_ = lean_usize_dec_lt(v_i_156_, v_sz_155_);
if (v___x_158_ == 0)
{
lean_dec_ref(v_headTrim_154_);
lean_dec_ref(v_head_153_);
lean_dec_ref(v_restTrim_152_);
lean_dec_ref(v_rest_151_);
return v_bs_157_;
}
else
{
lean_object* v_v_159_; lean_object* v___x_160_; lean_object* v_bs_x27_161_; lean_object* v___y_163_; lean_object* v_fst_169_; lean_object* v_snd_170_; lean_object* v___x_174_; uint8_t v___x_175_; 
v_v_159_ = lean_array_uget(v_bs_157_, v_i_156_);
v___x_160_ = lean_unsigned_to_nat(0u);
v_bs_x27_161_ = lean_array_uset(v_bs_157_, v_i_156_, v___x_160_);
v___x_174_ = lean_usize_to_nat(v_i_156_);
v___x_175_ = lean_nat_dec_eq(v___x_174_, v___x_160_);
lean_dec(v___x_174_);
if (v___x_175_ == 0)
{
lean_inc_ref(v_restTrim_152_);
lean_inc_ref(v_rest_151_);
v_fst_169_ = v_rest_151_;
v_snd_170_ = v_restTrim_152_;
goto v___jp_168_;
}
else
{
lean_inc_ref(v_headTrim_154_);
lean_inc_ref(v_head_153_);
v_fst_169_ = v_head_153_;
v_snd_170_ = v_headTrim_154_;
goto v___jp_168_;
}
v___jp_162_:
{
size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; 
v___x_164_ = ((size_t)1ULL);
v___x_165_ = lean_usize_add(v_i_156_, v___x_164_);
v___x_166_ = lean_array_uset(v_bs_x27_161_, v_i_156_, v___y_163_);
v_i_156_ = v___x_165_;
v_bs_157_ = v___x_166_;
goto _start;
}
v___jp_168_:
{
lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_171_ = lean_string_utf8_byte_size(v_v_159_);
v___x_172_ = lean_nat_dec_eq(v___x_171_, v___x_160_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; 
lean_dec_ref(v_snd_170_);
v___x_173_ = lean_string_append(v_fst_169_, v_v_159_);
lean_dec(v_v_159_);
v___y_163_ = v___x_173_;
goto v___jp_162_;
}
else
{
lean_dec_ref(v_fst_169_);
lean_dec(v_v_159_);
v___y_163_ = v_snd_170_;
goto v___jp_162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg___boxed(lean_object* v_rest_176_, lean_object* v_restTrim_177_, lean_object* v_head_178_, lean_object* v_headTrim_179_, lean_object* v_sz_180_, lean_object* v_i_181_, lean_object* v_bs_182_){
_start:
{
size_t v_sz_boxed_183_; size_t v_i_boxed_184_; lean_object* v_res_185_; 
v_sz_boxed_183_ = lean_unbox_usize(v_sz_180_);
lean_dec(v_sz_180_);
v_i_boxed_184_ = lean_unbox_usize(v_i_181_);
lean_dec(v_i_181_);
v_res_185_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_176_, v_restTrim_177_, v_head_178_, v_headTrim_179_, v_sz_boxed_183_, v_i_boxed_184_, v_bs_182_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_prefixListLines(lean_object* v_head_186_, lean_object* v_rest_187_, lean_object* v_lines_188_){
_start:
{
lean_object* v_headTrim_189_; lean_object* v_restTrim_190_; size_t v_sz_191_; size_t v___x_192_; lean_object* v___x_193_; 
lean_inc_ref(v_head_186_);
v_headTrim_189_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_head_186_);
lean_inc_ref(v_rest_187_);
v_restTrim_190_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_rest_187_);
v_sz_191_ = lean_array_size(v_lines_188_);
v___x_192_ = ((size_t)0ULL);
v___x_193_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_187_, v_restTrim_190_, v_head_186_, v_headTrim_189_, v_sz_191_, v___x_192_, v_lines_188_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0(lean_object* v_rest_194_, lean_object* v_restTrim_195_, lean_object* v_head_196_, lean_object* v_headTrim_197_, lean_object* v_as_198_, size_t v_sz_199_, size_t v_i_200_, lean_object* v_bs_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_194_, v_restTrim_195_, v_head_196_, v_headTrim_197_, v_sz_199_, v_i_200_, v_bs_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___boxed(lean_object* v_rest_203_, lean_object* v_restTrim_204_, lean_object* v_head_205_, lean_object* v_headTrim_206_, lean_object* v_as_207_, lean_object* v_sz_208_, lean_object* v_i_209_, lean_object* v_bs_210_){
_start:
{
size_t v_sz_boxed_211_; size_t v_i_boxed_212_; lean_object* v_res_213_; 
v_sz_boxed_211_ = lean_unbox_usize(v_sz_208_);
lean_dec(v_sz_208_);
v_i_boxed_212_ = lean_unbox_usize(v_i_209_);
lean_dec(v_i_209_);
v_res_213_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0(v_rest_203_, v_restTrim_204_, v_head_205_, v_headTrim_206_, v_as_207_, v_sz_boxed_211_, v_i_boxed_212_, v_bs_210_);
lean_dec_ref(v_as_207_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(lean_object* v_as_215_, size_t v_i_216_, size_t v_stop_217_, lean_object* v_b_218_){
_start:
{
lean_object* v___y_220_; uint8_t v___x_224_; 
v___x_224_ = lean_usize_dec_eq(v_i_216_, v_stop_217_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_225_ = lean_array_uget_borrowed(v_as_215_, v_i_216_);
v___x_226_ = lean_array_get_size(v___x_225_);
v___x_227_ = lean_unsigned_to_nat(0u);
v___x_228_ = lean_nat_dec_eq(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_229_ = lean_array_get_size(v_b_218_);
v___x_230_ = lean_nat_dec_eq(v___x_229_, v___x_227_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_232_ = lean_array_push(v_b_218_, v___x_231_);
v___x_233_ = l_Array_append___redArg(v___x_232_, v___x_225_);
v___y_220_ = v___x_233_;
goto v___jp_219_;
}
else
{
lean_dec_ref(v_b_218_);
lean_inc(v___x_225_);
v___y_220_ = v___x_225_;
goto v___jp_219_;
}
}
else
{
v___y_220_ = v_b_218_;
goto v___jp_219_;
}
}
else
{
return v_b_218_;
}
v___jp_219_:
{
size_t v___x_221_; size_t v___x_222_; 
v___x_221_ = ((size_t)1ULL);
v___x_222_ = lean_usize_add(v_i_216_, v___x_221_);
v_i_216_ = v___x_222_;
v_b_218_ = v___y_220_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___boxed(lean_object* v_as_234_, lean_object* v_i_235_, lean_object* v_stop_236_, lean_object* v_b_237_){
_start:
{
size_t v_i_boxed_238_; size_t v_stop_boxed_239_; lean_object* v_res_240_; 
v_i_boxed_238_ = lean_unbox_usize(v_i_235_);
lean_dec(v_i_235_);
v_stop_boxed_239_ = lean_unbox_usize(v_stop_236_);
lean_dec(v_stop_236_);
v_res_240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(v_as_234_, v_i_boxed_238_, v_stop_boxed_239_, v_b_237_);
lean_dec_ref(v_as_234_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks(lean_object* v_blocks_243_){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_244_ = lean_unsigned_to_nat(0u);
v___x_245_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_246_ = lean_array_get_size(v_blocks_243_);
v___x_247_ = lean_nat_dec_lt(v___x_244_, v___x_246_);
if (v___x_247_ == 0)
{
return v___x_245_;
}
else
{
size_t v___x_248_; size_t v___x_249_; lean_object* v___x_250_; 
v___x_248_ = ((size_t)0ULL);
v___x_249_ = lean_usize_of_nat(v___x_246_);
v___x_250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(v_blocks_243_, v___x_248_, v___x_249_, v___x_245_);
return v___x_250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks___boxed(lean_object* v_blocks_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_Doc_joinBlocks(v_blocks_251_);
lean_dec_ref(v_blocks_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(lean_object* v_l_255_, lean_object* v_r_256_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_257_ = lean_string_utf8_byte_size(v_l_255_);
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_nat_dec_le(v___x_258_, v___x_257_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
v___x_260_ = lean_string_append(v_l_255_, v_r_256_);
return v___x_260_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_261_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = lean_nat_sub(v___x_257_, v___x_258_);
v___x_264_ = lean_string_memcmp(v_l_255_, v___x_261_, v___x_263_, v___x_262_, v___x_258_);
lean_dec(v___x_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
v___x_265_ = lean_string_append(v_l_255_, v_r_256_);
return v___x_265_;
}
else
{
lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_266_ = lean_string_utf8_byte_size(v_r_256_);
v___x_267_ = lean_nat_dec_le(v___x_258_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; 
v___x_268_ = lean_string_append(v_l_255_, v_r_256_);
return v___x_268_;
}
else
{
uint8_t v___x_269_; 
v___x_269_ = lean_string_memcmp(v_r_256_, v___x_261_, v___x_262_, v___x_262_, v___x_258_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = lean_string_append(v_l_255_, v_r_256_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__1));
v___x_272_ = lean_string_append(v_l_255_, v___x_271_);
v___x_273_ = lean_string_append(v___x_272_, v_r_256_);
return v___x_273_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___boxed(lean_object* v_l_274_, lean_object* v_r_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(v_l_274_, v_r_275_);
lean_dec_ref(v_r_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(lean_object* v_as_277_, size_t v_i_278_, size_t v_stop_279_, lean_object* v_b_280_){
_start:
{
lean_object* v___y_282_; uint8_t v___x_286_; 
v___x_286_ = lean_usize_dec_eq(v_i_278_, v_stop_279_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_287_ = lean_array_uget_borrowed(v_as_277_, v_i_278_);
v___x_288_ = lean_array_get_size(v___x_287_);
v___x_289_ = lean_unsigned_to_nat(0u);
v___x_290_ = lean_nat_dec_eq(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_array_get_size(v_b_280_);
v___x_292_ = lean_nat_dec_eq(v___x_291_, v___x_289_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v_lastIdx_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v_glued_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_293_ = lean_unsigned_to_nat(1u);
v_lastIdx_294_ = lean_nat_sub(v___x_291_, v___x_293_);
v___x_295_ = lean_array_fget_borrowed(v_b_280_, v_lastIdx_294_);
v___x_296_ = lean_array_fget_borrowed(v___x_287_, v___x_289_);
lean_inc(v___x_295_);
v_glued_297_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(v___x_295_, v___x_296_);
v___x_298_ = lean_array_fset(v_b_280_, v_lastIdx_294_, v_glued_297_);
lean_dec(v_lastIdx_294_);
v___x_299_ = l_Array_extract___redArg(v___x_287_, v___x_293_, v___x_288_);
v___x_300_ = l_Array_append___redArg(v___x_298_, v___x_299_);
lean_dec_ref(v___x_299_);
v___y_282_ = v___x_300_;
goto v___jp_281_;
}
else
{
lean_dec_ref(v_b_280_);
lean_inc(v___x_287_);
v___y_282_ = v___x_287_;
goto v___jp_281_;
}
}
else
{
v___y_282_ = v_b_280_;
goto v___jp_281_;
}
}
else
{
return v_b_280_;
}
v___jp_281_:
{
size_t v___x_283_; size_t v___x_284_; 
v___x_283_ = ((size_t)1ULL);
v___x_284_ = lean_usize_add(v_i_278_, v___x_283_);
v_i_278_ = v___x_284_;
v_b_280_ = v___y_282_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0___boxed(lean_object* v_as_301_, lean_object* v_i_302_, lean_object* v_stop_303_, lean_object* v_b_304_){
_start:
{
size_t v_i_boxed_305_; size_t v_stop_boxed_306_; lean_object* v_res_307_; 
v_i_boxed_305_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_stop_boxed_306_ = lean_unbox_usize(v_stop_303_);
lean_dec(v_stop_303_);
v_res_307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(v_as_301_, v_i_boxed_305_, v_stop_boxed_306_, v_b_304_);
lean_dec_ref(v_as_301_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines(lean_object* v_parts_308_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_311_ = lean_array_get_size(v_parts_308_);
v___x_312_ = lean_nat_dec_lt(v___x_309_, v___x_311_);
if (v___x_312_ == 0)
{
return v___x_310_;
}
else
{
size_t v___x_313_; size_t v___x_314_; lean_object* v___x_315_; 
v___x_313_ = ((size_t)0ULL);
v___x_314_ = lean_usize_of_nat(v___x_311_);
v___x_315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(v_parts_308_, v___x_313_, v___x_314_, v___x_310_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines___boxed(lean_object* v_parts_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Lean_Doc_joinInlines(v_parts_316_);
lean_dec_ref(v_parts_316_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineEmpty___lam__0(lean_object* v_a_318_, uint8_t v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed(lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
uint8_t v_a_19__boxed_332_; lean_object* v_res_333_; 
v_a_19__boxed_332_ = lean_unbox(v_a_326_);
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownInlineEmpty___lam__0(v_a_325_, v_a_19__boxed_332_, v_a_327_, v_a_328_, v_a_329_, v_a_330_);
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec_ref(v_a_325_);
return v_res_333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(lean_object* v_a_336_, lean_object* v_a_337_, uint8_t v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0___boxed(lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
uint8_t v_a_41__boxed_352_; lean_object* v_res_353_; 
v_a_41__boxed_352_ = lean_unbox(v_a_346_);
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(v_a_344_, v_a_345_, v_a_41__boxed_352_, v_a_347_, v_a_348_, v_a_349_, v_a_350_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_a_345_);
lean_dec_ref(v_a_344_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg(){
_start:
{
lean_object* v___f_356_; 
v___f_356_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0));
return v___f_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___boxed(lean_object* v___dummy_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Doc_instMarkdownBlockEmpty___redArg();
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty(lean_object* v_i_359_){
_start:
{
lean_object* v___f_360_; 
v___f_360_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0));
return v___f_360_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(lean_object* v_x_361_, lean_object* v_x_362_){
_start:
{
if (!lean_is_scalar(v_x_361_))
{
if (!lean_is_scalar(v_x_362_))
{
lean_object* v_val_366_; lean_object* v_val_367_; uint32_t v___x_368_; uint32_t v___x_369_; uint8_t v___x_370_; 
v_val_366_ = lean_ctor_get(v_x_361_, 0);
v_val_367_ = lean_ctor_get(v_x_362_, 0);
v___x_368_ = lean_unbox_uint32(v_val_366_);
v___x_369_ = lean_unbox_uint32(v_val_367_);
v___x_370_ = lean_uint32_dec_eq(v___x_368_, v___x_369_);
return v___x_370_;
}
else
{
uint8_t v___x_365_; 
v___x_365_ = 0;
return v___x_365_;
}
}
else
{
if (!lean_is_scalar(v_x_362_))
{
uint8_t v___x_364_; 
v___x_364_ = 0;
return v___x_364_;
}
else
{
uint8_t v___x_363_; 
v___x_363_ = 1;
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1___boxed(lean_object* v_x_371_, lean_object* v_x_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_x_371_, v_x_372_);
lean_dec(v_x_372_);
lean_dec(v_x_371_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(lean_object* v_s_375_, uint32_t v_c_376_, lean_object* v_a_377_, uint8_t v_b_378_){
_start:
{
lean_object* v_str_379_; lean_object* v_startInclusive_380_; lean_object* v_endExclusive_381_; lean_object* v___x_382_; uint8_t v_decide_383_; 
v_str_379_ = lean_ctor_get(v_s_375_, 0);
v_startInclusive_380_ = lean_ctor_get(v_s_375_, 1);
v_endExclusive_381_ = lean_ctor_get(v_s_375_, 2);
v___x_382_ = lean_nat_sub(v_endExclusive_381_, v_startInclusive_380_);
v_decide_383_ = lean_nat_dec_eq(v_a_377_, v___x_382_);
lean_dec(v___x_382_);
if (v_decide_383_ == 0)
{
lean_object* v___x_384_; uint32_t v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_nat_add(v_startInclusive_380_, v_a_377_);
lean_dec(v_a_377_);
v___x_385_ = lean_string_utf8_get_fast(v_str_379_, v___x_384_);
v___x_386_ = lean_uint32_dec_eq(v___x_385_, v_c_376_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_string_utf8_next_fast(v_str_379_, v___x_384_);
lean_dec(v___x_384_);
v___x_388_ = lean_nat_sub(v___x_387_, v_startInclusive_380_);
v_a_377_ = v___x_388_;
v_b_378_ = v___x_386_;
goto _start;
}
else
{
lean_dec(v___x_384_);
return v___x_386_;
}
}
else
{
lean_dec(v_a_377_);
return v_b_378_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg___boxed(lean_object* v_s_390_, lean_object* v_c_391_, lean_object* v_a_392_, lean_object* v_b_393_){
_start:
{
uint32_t v_c_boxed_394_; uint8_t v_b_boxed_395_; uint8_t v_res_396_; lean_object* v_r_397_; 
v_c_boxed_394_ = lean_unbox_uint32(v_c_391_);
lean_dec(v_c_391_);
v_b_boxed_395_ = lean_unbox(v_b_393_);
v_res_396_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_390_, v_c_boxed_394_, v_a_392_, v_b_boxed_395_);
lean_dec_ref(v_s_390_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(uint32_t v_c_398_, lean_object* v_s_399_){
_start:
{
lean_object* v_searcher_400_; uint8_t v___x_401_; uint8_t v___x_402_; 
v_searcher_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = 0;
v___x_402_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_399_, v_c_398_, v_searcher_400_, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0___boxed(lean_object* v_c_403_, lean_object* v_s_404_){
_start:
{
uint32_t v_c_boxed_405_; uint8_t v_res_406_; lean_object* v_r_407_; 
v_c_boxed_405_ = lean_unbox_uint32(v_c_403_);
lean_dec(v_c_403_);
v_res_406_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v_c_boxed_405_, v_s_404_);
lean_dec_ref(v_s_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_413_; lean_object* v___x_414_; 
v___x_413_ = 91;
v___x_414_ = lean_box_uint32(v___x_413_);
return v___x_414_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1;
v___x_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
return v___x_416_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(uint32_t v_c_417_, lean_object* v_next_x3f_418_){
_start:
{
uint32_t v___x_419_; uint8_t v___x_420_; 
v___x_419_ = 33;
v___x_420_ = lean_uint32_dec_eq(v_c_417_, v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_421_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__1));
v___x_422_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v_c_417_, v___x_421_);
return v___x_422_;
}
else
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2, &l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2);
v___x_424_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_next_x3f_418_, v___x_423_);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___boxed(lean_object* v_c_425_, lean_object* v_next_x3f_426_){
_start:
{
uint32_t v_c_boxed_427_; uint8_t v_res_428_; lean_object* v_r_429_; 
v_c_boxed_427_ = lean_unbox_uint32(v_c_425_);
lean_dec(v_c_425_);
v_res_428_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v_c_boxed_427_, v_next_x3f_426_);
lean_dec(v_next_x3f_426_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0(lean_object* v_s_430_, uint32_t v_c_431_, lean_object* v_inst_432_, lean_object* v_R_433_, lean_object* v_a_434_, uint8_t v_b_435_, lean_object* v_c_436_){
_start:
{
uint8_t v___x_437_; 
v___x_437_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_430_, v_c_431_, v_a_434_, v_b_435_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___boxed(lean_object* v_s_438_, lean_object* v_c_439_, lean_object* v_inst_440_, lean_object* v_R_441_, lean_object* v_a_442_, lean_object* v_b_443_, lean_object* v_c_444_){
_start:
{
uint32_t v_c_boxed_445_; uint8_t v_b_boxed_446_; uint8_t v_res_447_; lean_object* v_r_448_; 
v_c_boxed_445_ = lean_unbox_uint32(v_c_439_);
lean_dec(v_c_439_);
v_b_boxed_446_ = lean_unbox(v_b_443_);
v_res_447_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0(v_s_438_, v_c_boxed_445_, v_inst_440_, v_R_441_, v_a_442_, v_b_boxed_446_, v_c_444_);
lean_dec_ref(v_s_438_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_449_; lean_object* v___x_450_; 
v___x_449_ = 32;
v___x_450_ = lean_box_uint32(v___x_449_);
return v___x_450_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1;
v___x_452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
return v___x_452_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(lean_object* v_prev_x3f_453_, uint32_t v_c_454_, lean_object* v_next_x3f_455_){
_start:
{
uint8_t v___y_457_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0);
v___x_475_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_next_x3f_455_, v___x_474_);
if (v___x_475_ == 0)
{
if (!lean_is_scalar(v_next_x3f_455_))
{
v___y_457_ = v___x_475_;
goto v___jp_456_;
}
else
{
uint8_t v___x_476_; 
v___x_476_ = 1;
v___y_457_ = v___x_476_;
goto v___jp_456_;
}
}
else
{
v___y_457_ = v___x_475_;
goto v___jp_456_;
}
v___jp_456_:
{
uint32_t v___x_458_; uint8_t v___x_459_; 
v___x_458_ = 62;
v___x_459_ = lean_uint32_dec_eq(v_c_454_, v___x_458_);
if (v___x_459_ == 0)
{
uint32_t v___x_460_; uint8_t v___x_461_; 
v___x_460_ = 45;
v___x_461_ = lean_uint32_dec_eq(v_c_454_, v___x_460_);
if (v___x_461_ == 0)
{
uint32_t v___x_462_; uint8_t v___x_463_; 
v___x_462_ = 43;
v___x_463_ = lean_uint32_dec_eq(v_c_454_, v___x_462_);
if (v___x_463_ == 0)
{
uint32_t v___x_464_; uint8_t v___x_465_; 
v___x_464_ = 46;
v___x_465_ = lean_uint32_dec_eq(v_c_454_, v___x_464_);
if (v___x_465_ == 0)
{
uint8_t v___x_466_; 
v___x_466_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v_c_454_, v_next_x3f_455_);
return v___x_466_;
}
else
{
if (!lean_is_scalar(v_prev_x3f_453_))
{
lean_object* v_val_467_; uint32_t v___x_468_; uint32_t v___x_469_; uint8_t v___x_470_; 
v_val_467_ = lean_ctor_get(v_prev_x3f_453_, 0);
v___x_468_ = 48;
v___x_469_ = lean_unbox_uint32(v_val_467_);
v___x_470_ = lean_uint32_dec_le(v___x_468_, v___x_469_);
if (v___x_470_ == 0)
{
return v___x_470_;
}
else
{
uint32_t v___x_471_; uint32_t v___x_472_; uint8_t v___x_473_; 
v___x_471_ = 57;
v___x_472_ = lean_unbox_uint32(v_val_467_);
v___x_473_ = lean_uint32_dec_le(v___x_472_, v___x_471_);
if (v___x_473_ == 0)
{
return v___x_473_;
}
else
{
return v___y_457_;
}
}
}
else
{
return v___x_463_;
}
}
}
else
{
return v___y_457_;
}
}
else
{
return v___y_457_;
}
}
else
{
return v___x_459_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___boxed(lean_object* v_prev_x3f_477_, lean_object* v_c_478_, lean_object* v_next_x3f_479_){
_start:
{
uint32_t v_c_boxed_480_; uint8_t v_res_481_; lean_object* v_r_482_; 
v_c_boxed_480_ = lean_unbox_uint32(v_c_478_);
lean_dec(v_c_478_);
v_res_481_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(v_prev_x3f_477_, v_c_boxed_480_, v_next_x3f_479_);
lean_dec(v_next_x3f_479_);
lean_dec(v_prev_x3f_477_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0(uint32_t v___x_488_, lean_object* v___x_489_, lean_object* v_____r_490_, lean_object* v_s_x27_491_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint32_t v___x_505_; uint8_t v___x_506_; 
v___x_492_ = lean_string_push(v_s_x27_491_, v___x_488_);
v___x_493_ = lean_box_uint32(v___x_488_);
v___x_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
v___x_505_ = 48;
v___x_506_ = lean_uint32_dec_le(v___x_505_, v___x_488_);
if (v___x_506_ == 0)
{
goto v___jp_499_;
}
else
{
uint32_t v___x_507_; uint8_t v___x_508_; 
v___x_507_ = 57;
v___x_508_ = lean_uint32_dec_le(v___x_488_, v___x_507_);
if (v___x_508_ == 0)
{
goto v___jp_499_;
}
else
{
goto v___jp_495_;
}
}
v___jp_495_:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_496_, 0, v___x_489_);
lean_ctor_set(v___x_496_, 1, v___x_494_);
v___x_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_492_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
v___x_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
v___jp_499_:
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__1));
v___x_501_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v___x_488_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_489_);
lean_ctor_set(v___x_502_, 1, v___x_494_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_492_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
return v___x_504_;
}
else
{
goto v___jp_495_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___boxed(lean_object* v___x_509_, lean_object* v___x_510_, lean_object* v_____r_511_, lean_object* v_s_x27_512_){
_start:
{
uint32_t v___x_1533__boxed_513_; lean_object* v_res_514_; 
v___x_1533__boxed_513_ = lean_unbox_uint32(v___x_509_);
lean_dec(v___x_509_);
v_res_514_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0(v___x_1533__boxed_513_, v___x_510_, v_____r_511_, v_s_x27_512_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(lean_object* v_s_515_, lean_object* v_a_516_){
_start:
{
lean_object* v___y_518_; lean_object* v_snd_522_; lean_object* v_fst_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_560_; 
v_snd_522_ = lean_ctor_get(v_a_516_, 1);
v_fst_523_ = lean_ctor_get(v_a_516_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v_a_516_);
if (v_isSharedCheck_560_ == 0)
{
v___x_525_ = v_a_516_;
v_isShared_526_ = v_isSharedCheck_560_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_snd_522_);
lean_inc(v_fst_523_);
lean_dec(v_a_516_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_560_;
goto v_resetjp_524_;
}
v___jp_517_:
{
if (lean_ptr_tag(v___y_518_) == 0)
{
lean_object* v_a_519_; 
v_a_519_ = lean_ctor_get(v___y_518_, 0);
lean_inc(v_a_519_);
lean_dec_ref_known(v___y_518_, 1);
return v_a_519_;
}
else
{
lean_object* v_a_520_; 
v_a_520_ = lean_ctor_get(v___y_518_, 0);
lean_inc(v_a_520_);
lean_dec_ref_known(v___y_518_, 1);
v_a_516_ = v_a_520_;
goto _start;
}
}
v_resetjp_524_:
{
lean_object* v_fst_527_; lean_object* v_snd_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_559_; 
v_fst_527_ = lean_ctor_get(v_snd_522_, 0);
v_snd_528_ = lean_ctor_get(v_snd_522_, 1);
v_isSharedCheck_559_ = !lean_is_exclusive(v_snd_522_);
if (v_isSharedCheck_559_ == 0)
{
v___x_530_ = v_snd_522_;
v_isShared_531_ = v_isSharedCheck_559_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_snd_528_);
lean_inc(v_fst_527_);
lean_dec(v_snd_522_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_559_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; uint8_t v_decide_533_; 
v___x_532_ = lean_string_utf8_byte_size(v_s_515_);
v_decide_533_ = lean_nat_dec_eq(v_fst_527_, v___x_532_);
if (v_decide_533_ == 0)
{
uint32_t v___x_534_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___f_547_; uint8_t v_decide_548_; 
lean_del_object(v___x_530_);
lean_del_object(v___x_525_);
v___x_534_ = lean_string_utf8_get_fast(v_s_515_, v_fst_527_);
v___x_545_ = lean_string_utf8_next_fast(v_s_515_, v_fst_527_);
lean_dec(v_fst_527_);
v___x_546_ = lean_box_uint32(v___x_534_);
v___f_547_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_547_, 0, v___x_546_);
lean_closure_set(v___f_547_, 1, v___x_545_);
v_decide_548_ = lean_nat_dec_eq(v___x_545_, v___x_532_);
if (v_decide_548_ == 0)
{
uint32_t v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_string_utf8_get_fast(v_s_515_, v___x_545_);
v___x_550_ = lean_box_uint32(v___x_549_);
v___x_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
v___y_536_ = v___f_547_;
v___y_537_ = v___x_551_;
goto v___jp_535_;
}
else
{
lean_object* v_prev_x3f_552_; 
v_prev_x3f_552_ = lean_box(0);
v___y_536_ = v___f_547_;
v___y_537_ = v_prev_x3f_552_;
goto v___jp_535_;
}
v___jp_535_:
{
uint8_t v___x_538_; 
v___x_538_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(v_snd_528_, v___x_534_, v___y_537_);
lean_dec(v___y_537_);
lean_dec(v_snd_528_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_539_ = lean_box(0);
v___x_540_ = lean_apply_2(v___y_536_, v___x_539_, v_fst_523_);
v___y_518_ = v___x_540_;
goto v___jp_517_;
}
else
{
uint32_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_541_ = 92;
v___x_542_ = lean_string_push(v_fst_523_, v___x_541_);
v___x_543_ = lean_box(0);
v___x_544_ = lean_apply_2(v___y_536_, v___x_543_, v___x_542_);
v___y_518_ = v___x_544_;
goto v___jp_517_;
}
}
}
else
{
lean_object* v___x_554_; 
if (v_isShared_531_ == 0)
{
v___x_554_ = v___x_530_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_fst_527_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_snd_528_);
v___x_554_ = v_reuseFailAlloc_558_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
lean_object* v___x_556_; 
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 1, v___x_554_);
v___x_556_ = v___x_525_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_fst_523_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___boxed(lean_object* v_s_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_561_, v_a_562_);
lean_dec_ref(v_s_561_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(uint32_t v___x_564_, lean_object* v___x_565_, lean_object* v_____r_566_, lean_object* v_s_x27_567_){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_568_ = lean_string_push(v_s_x27_567_, v___x_564_);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
lean_ctor_set(v___x_569_, 1, v___x_565_);
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0___boxed(lean_object* v___x_571_, lean_object* v___x_572_, lean_object* v_____r_573_, lean_object* v_s_x27_574_){
_start:
{
uint32_t v___x_1659__boxed_575_; lean_object* v_res_576_; 
v___x_1659__boxed_575_ = lean_unbox_uint32(v___x_571_);
lean_dec(v___x_571_);
v_res_576_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_1659__boxed_575_, v___x_572_, v_____r_573_, v_s_x27_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(lean_object* v_s_577_, lean_object* v_a_578_){
_start:
{
lean_object* v___y_580_; lean_object* v_fst_584_; lean_object* v_snd_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_610_; 
v_fst_584_ = lean_ctor_get(v_a_578_, 0);
v_snd_585_ = lean_ctor_get(v_a_578_, 1);
v_isSharedCheck_610_ = !lean_is_exclusive(v_a_578_);
if (v_isSharedCheck_610_ == 0)
{
v___x_587_ = v_a_578_;
v_isShared_588_ = v_isSharedCheck_610_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_snd_585_);
lean_inc(v_fst_584_);
lean_dec(v_a_578_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_610_;
goto v_resetjp_586_;
}
v___jp_579_:
{
if (lean_ptr_tag(v___y_580_) == 0)
{
lean_object* v_a_581_; 
v_a_581_ = lean_ctor_get(v___y_580_, 0);
lean_inc(v_a_581_);
lean_dec_ref_known(v___y_580_, 1);
return v_a_581_;
}
else
{
lean_object* v_a_582_; 
v_a_582_ = lean_ctor_get(v___y_580_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v___y_580_, 1);
v_a_578_ = v_a_582_;
goto _start;
}
}
v_resetjp_586_:
{
lean_object* v___x_589_; uint8_t v_decide_590_; 
v___x_589_ = lean_string_utf8_byte_size(v_s_577_);
v_decide_590_ = lean_nat_dec_eq(v_snd_585_, v___x_589_);
if (v_decide_590_ == 0)
{
uint32_t v___x_591_; lean_object* v___x_592_; lean_object* v___y_594_; uint8_t v_decide_602_; 
lean_del_object(v___x_587_);
v___x_591_ = lean_string_utf8_get_fast(v_s_577_, v_snd_585_);
v___x_592_ = lean_string_utf8_next_fast(v_s_577_, v_snd_585_);
lean_dec(v_snd_585_);
v_decide_602_ = lean_nat_dec_eq(v___x_592_, v___x_589_);
if (v_decide_602_ == 0)
{
uint32_t v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_603_ = lean_string_utf8_get_fast(v_s_577_, v___x_592_);
v___x_604_ = lean_box_uint32(v___x_603_);
v___x_605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
v___y_594_ = v___x_605_;
goto v___jp_593_;
}
else
{
lean_object* v_prev_x3f_606_; 
v_prev_x3f_606_ = lean_box(0);
v___y_594_ = v_prev_x3f_606_;
goto v___jp_593_;
}
v___jp_593_:
{
uint8_t v___x_595_; 
v___x_595_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v___x_591_, v___y_594_);
lean_dec(v___y_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = lean_box(0);
v___x_597_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_591_, v___x_592_, v___x_596_, v_fst_584_);
v___y_580_ = v___x_597_;
goto v___jp_579_;
}
else
{
uint32_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_598_ = 92;
v___x_599_ = lean_string_push(v_fst_584_, v___x_598_);
v___x_600_ = lean_box(0);
v___x_601_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_591_, v___x_592_, v___x_600_, v___x_599_);
v___y_580_ = v___x_601_;
goto v___jp_579_;
}
}
}
else
{
lean_object* v___x_608_; 
if (v_isShared_588_ == 0)
{
v___x_608_ = v___x_587_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_fst_584_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_snd_585_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___boxed(lean_object* v_s_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_611_, v_a_612_);
lean_dec_ref(v_s_611_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(lean_object* v_s_620_){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v_snd_623_; lean_object* v_fst_624_; lean_object* v_fst_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_634_; 
v___x_621_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__1));
v___x_622_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_620_, v___x_621_);
v_snd_623_ = lean_ctor_get(v___x_622_, 1);
lean_inc(v_snd_623_);
v_fst_624_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_fst_624_);
lean_dec_ref(v___x_622_);
v_fst_625_ = lean_ctor_get(v_snd_623_, 0);
v_isSharedCheck_634_ = !lean_is_exclusive(v_snd_623_);
if (v_isSharedCheck_634_ == 0)
{
lean_object* v_unused_635_; 
v_unused_635_ = lean_ctor_get(v_snd_623_, 1);
lean_dec(v_unused_635_);
v___x_627_ = v_snd_623_;
v_isShared_628_ = v_isSharedCheck_634_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_fst_625_);
lean_dec(v_snd_623_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_634_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_630_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 1, v_fst_625_);
lean_ctor_set(v___x_627_, 0, v_fst_624_);
v___x_630_ = v___x_627_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_fst_624_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_fst_625_);
v___x_630_ = v_reuseFailAlloc_633_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_631_; lean_object* v_fst_632_; 
v___x_631_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_620_, v___x_630_);
v_fst_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_fst_632_);
lean_dec_ref(v___x_631_);
return v_fst_632_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___boxed(lean_object* v_s_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_s_636_);
lean_dec_ref(v_s_636_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0(lean_object* v_s_638_, lean_object* v_inst_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_638_, v_a_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___boxed(lean_object* v_s_642_, lean_object* v_inst_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0(v_s_642_, v_inst_643_, v_a_644_);
lean_dec_ref(v_s_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1(lean_object* v_s_646_, lean_object* v_inst_647_, lean_object* v_a_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_646_, v_a_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___boxed(lean_object* v_s_650_, lean_object* v_inst_651_, lean_object* v_a_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1(v_s_650_, v_inst_651_, v_a_652_);
lean_dec_ref(v_s_650_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(lean_object* v_str_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_snd_656_; lean_object* v_fst_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_699_; 
v_snd_656_ = lean_ctor_get(v_a_655_, 1);
v_fst_657_ = lean_ctor_get(v_a_655_, 0);
v_isSharedCheck_699_ = !lean_is_exclusive(v_a_655_);
if (v_isSharedCheck_699_ == 0)
{
v___x_659_ = v_a_655_;
v_isShared_660_ = v_isSharedCheck_699_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_snd_656_);
lean_inc(v_fst_657_);
lean_dec(v_a_655_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_699_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v_fst_661_; lean_object* v_snd_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_698_; 
v_fst_661_ = lean_ctor_get(v_snd_656_, 0);
v_snd_662_ = lean_ctor_get(v_snd_656_, 1);
v_isSharedCheck_698_ = !lean_is_exclusive(v_snd_656_);
if (v_isSharedCheck_698_ == 0)
{
v___x_664_ = v_snd_656_;
v_isShared_665_ = v_isSharedCheck_698_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_snd_662_);
lean_inc(v_fst_661_);
lean_dec(v_snd_656_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_698_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; uint8_t v_decide_667_; 
v___x_666_ = lean_string_utf8_byte_size(v_str_654_);
v_decide_667_ = lean_nat_dec_eq(v_snd_662_, v___x_666_);
if (v_decide_667_ == 0)
{
uint32_t v___x_668_; lean_object* v___x_669_; uint32_t v___x_670_; uint8_t v___x_671_; 
v___x_668_ = lean_string_utf8_get_fast(v_str_654_, v_snd_662_);
v___x_669_ = lean_string_utf8_next_fast(v_str_654_, v_snd_662_);
lean_dec(v_snd_662_);
v___x_670_ = 96;
v___x_671_ = lean_uint32_dec_eq(v___x_668_, v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v_longest_672_; lean_object* v___y_674_; uint8_t v___x_682_; 
v_longest_672_ = lean_unsigned_to_nat(0u);
v___x_682_ = lean_nat_dec_le(v_fst_657_, v_fst_661_);
if (v___x_682_ == 0)
{
lean_dec(v_fst_661_);
v___y_674_ = v_fst_657_;
goto v___jp_673_;
}
else
{
lean_dec(v_fst_657_);
v___y_674_ = v_fst_661_;
goto v___jp_673_;
}
v___jp_673_:
{
lean_object* v___x_676_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v___x_669_);
lean_ctor_set(v___x_664_, 0, v_longest_672_);
v___x_676_ = v___x_664_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_longest_672_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v___x_669_);
v___x_676_ = v_reuseFailAlloc_681_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
lean_object* v___x_678_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v___x_676_);
lean_ctor_set(v___x_659_, 0, v___y_674_);
v___x_678_ = v___x_659_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___y_674_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_676_);
v___x_678_ = v_reuseFailAlloc_680_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
v_a_655_ = v___x_678_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_683_ = lean_unsigned_to_nat(1u);
v___x_684_ = lean_nat_add(v_fst_661_, v___x_683_);
lean_dec(v_fst_661_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v___x_669_);
lean_ctor_set(v___x_664_, 0, v___x_684_);
v___x_686_ = v___x_664_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_684_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_669_);
v___x_686_ = v_reuseFailAlloc_691_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_688_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v___x_686_);
v___x_688_ = v___x_659_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_fst_657_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v___x_686_);
v___x_688_ = v_reuseFailAlloc_690_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
v_a_655_ = v___x_688_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_693_; 
if (v_isShared_665_ == 0)
{
v___x_693_ = v___x_664_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_fst_661_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_snd_662_);
v___x_693_ = v_reuseFailAlloc_697_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v___x_693_);
v___x_695_ = v___x_659_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_fst_657_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v___x_693_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg___boxed(lean_object* v_str_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_700_, v_a_701_);
lean_dec_ref(v_str_700_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(lean_object* v_str_708_){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v_snd_711_; lean_object* v_fst_712_; lean_object* v_fst_713_; uint8_t v___x_714_; 
v___x_709_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__1));
v___x_710_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_708_, v___x_709_);
v_snd_711_ = lean_ctor_get(v___x_710_, 1);
lean_inc(v_snd_711_);
v_fst_712_ = lean_ctor_get(v___x_710_, 0);
lean_inc(v_fst_712_);
lean_dec_ref(v___x_710_);
v_fst_713_ = lean_ctor_get(v_snd_711_, 0);
lean_inc(v_fst_713_);
lean_dec(v_snd_711_);
v___x_714_ = lean_nat_dec_le(v_fst_712_, v_fst_713_);
if (v___x_714_ == 0)
{
lean_dec(v_fst_713_);
return v_fst_712_;
}
else
{
lean_dec(v_fst_712_);
return v_fst_713_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___boxed(lean_object* v_str_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(v_str_715_);
lean_dec_ref(v_str_715_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0(lean_object* v_str_717_, lean_object* v_inst_718_, lean_object* v_a_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_717_, v_a_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___boxed(lean_object* v_str_721_, lean_object* v_inst_722_, lean_object* v_a_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0(v_str_721_, v_inst_722_, v_a_723_);
lean_dec_ref(v_str_721_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor_spec__0(lean_object* v_x_725_, lean_object* v_x_726_){
_start:
{
lean_object* v_zero_727_; uint8_t v_isZero_728_; 
v_zero_727_ = lean_unsigned_to_nat(0u);
v_isZero_728_ = lean_nat_dec_eq(v_x_725_, v_zero_727_);
if (v_isZero_728_ == 1)
{
lean_dec(v_x_725_);
return v_x_726_;
}
else
{
uint32_t v___x_729_; lean_object* v_one_730_; lean_object* v_n_731_; lean_object* v___x_732_; 
v___x_729_ = 96;
v_one_730_ = lean_unsigned_to_nat(1u);
v_n_731_ = lean_nat_sub(v_x_725_, v_one_730_);
lean_dec(v_x_725_);
v___x_732_ = lean_string_push(v_x_726_, v___x_729_);
v_x_725_ = v_n_731_;
v_x_726_ = v___x_732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(lean_object* v_atLeast_734_, lean_object* v_str_735_){
_start:
{
lean_object* v___x_736_; lean_object* v___y_738_; lean_object* v___x_742_; uint8_t v___x_743_; 
v___x_736_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_742_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(v_str_735_);
v___x_743_ = lean_nat_dec_le(v_atLeast_734_, v___x_742_);
if (v___x_743_ == 0)
{
lean_dec(v___x_742_);
v___y_738_ = v_atLeast_734_;
goto v___jp_737_;
}
else
{
lean_dec(v_atLeast_734_);
v___y_738_ = v___x_742_;
goto v___jp_737_;
}
v___jp_737_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_739_ = lean_unsigned_to_nat(1u);
v___x_740_ = lean_nat_add(v___y_738_, v___x_739_);
lean_dec(v___y_738_);
v___x_741_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor_spec__0(v___x_740_, v___x_736_);
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor___boxed(lean_object* v_atLeast_744_, lean_object* v_str_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v_atLeast_744_, v_str_745_);
lean_dec_ref(v_str_745_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(lean_object* v_str_748_){
_start:
{
lean_object* v___x_749_; lean_object* v_backticks_750_; lean_object* v___y_752_; lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_749_ = lean_unsigned_to_nat(0u);
v_backticks_750_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v___x_749_, v_str_748_);
v___x_766_ = lean_string_utf8_byte_size(v_str_748_);
v___x_767_ = lean_unsigned_to_nat(1u);
v___x_768_ = lean_nat_dec_le(v___x_767_, v___x_766_);
if (v___x_768_ == 0)
{
goto v___jp_759_;
}
else
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_770_ = lean_string_memcmp(v_str_748_, v___x_769_, v___x_749_, v___x_749_, v___x_767_);
if (v___x_770_ == 0)
{
goto v___jp_759_;
}
else
{
goto v___jp_755_;
}
}
v___jp_751_:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
lean_inc_ref(v_backticks_750_);
v___x_753_ = lean_string_append(v_backticks_750_, v___y_752_);
lean_dec_ref(v___y_752_);
v___x_754_ = lean_string_append(v___x_753_, v_backticks_750_);
lean_dec_ref(v_backticks_750_);
return v___x_754_;
}
v___jp_755_:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_756_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_757_ = lean_string_append(v___x_756_, v_str_748_);
lean_dec_ref(v_str_748_);
v___x_758_ = lean_string_append(v___x_757_, v___x_756_);
v___y_752_ = v___x_758_;
goto v___jp_751_;
}
v___jp_759_:
{
lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_760_ = lean_string_utf8_byte_size(v_str_748_);
v___x_761_ = lean_unsigned_to_nat(1u);
v___x_762_ = lean_nat_dec_le(v___x_761_, v___x_760_);
if (v___x_762_ == 0)
{
v___y_752_ = v_str_748_;
goto v___jp_751_;
}
else
{
lean_object* v___x_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_763_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_764_ = lean_nat_sub(v___x_760_, v___x_761_);
v___x_765_ = lean_string_memcmp(v_str_748_, v___x_763_, v___x_764_, v___x_749_, v___x_761_);
lean_dec(v___x_764_);
if (v___x_765_ == 0)
{
v___y_752_ = v_str_748_;
goto v___jp_751_;
}
else
{
goto v___jp_755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___closed__0));
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___boxed(lean_object* v___dummy_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg();
return v_res_776_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg();
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0(lean_object* v_s_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___boxed(lean_object* v_s_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0(v_s_780_);
lean_dec_ref(v_s_780_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(lean_object* v_str_782_, lean_object* v___x_783_, lean_object* v___x_784_, lean_object* v_a_785_, lean_object* v_b_786_){
_start:
{
lean_object* v_it_788_; lean_object* v_startInclusive_789_; lean_object* v_endExclusive_790_; 
if (!lean_is_scalar(v_a_785_))
{
lean_object* v_currPos_794_; lean_object* v_searcher_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_818_; 
v_currPos_794_ = lean_ctor_get(v_a_785_, 0);
v_searcher_795_ = lean_ctor_get(v_a_785_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v_a_785_);
if (v_isSharedCheck_818_ == 0)
{
v___x_797_ = v_a_785_;
v_isShared_798_ = v_isSharedCheck_818_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_searcher_795_);
lean_inc(v_currPos_794_);
lean_dec(v_a_785_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_818_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
uint8_t v_decide_799_; 
v_decide_799_ = lean_nat_dec_eq(v_searcher_795_, v___x_784_);
if (v_decide_799_ == 0)
{
uint32_t v___x_800_; uint32_t v___x_801_; uint8_t v___x_802_; 
v___x_800_ = 10;
v___x_801_ = lean_string_utf8_get_fast(v_str_782_, v_searcher_795_);
v___x_802_ = lean_uint32_dec_eq(v___x_801_, v___x_800_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_803_ = lean_string_utf8_next_fast(v_str_782_, v_searcher_795_);
lean_dec(v_searcher_795_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 1, v___x_803_);
v___x_805_ = v___x_797_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_currPos_794_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v___x_803_);
v___x_805_ = v_reuseFailAlloc_807_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
v_a_785_ = v___x_805_;
goto _start;
}
}
else
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_slice_811_; lean_object* v_nextIt_813_; 
v___x_808_ = lean_string_utf8_next_fast(v_str_782_, v_searcher_795_);
v___x_809_ = lean_nat_sub(v___x_808_, v_searcher_795_);
v___x_810_ = lean_nat_add(v_searcher_795_, v___x_809_);
lean_dec(v___x_809_);
v_slice_811_ = l_String_Slice_subslice_x21(v___x_783_, v_currPos_794_, v_searcher_795_);
lean_inc(v___x_810_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 1, v___x_810_);
lean_ctor_set(v___x_797_, 0, v___x_810_);
v_nextIt_813_ = v___x_797_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v___x_810_);
v_nextIt_813_ = v_reuseFailAlloc_816_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
lean_object* v_startInclusive_814_; lean_object* v_endExclusive_815_; 
v_startInclusive_814_ = lean_ctor_get(v_slice_811_, 0);
lean_inc(v_startInclusive_814_);
v_endExclusive_815_ = lean_ctor_get(v_slice_811_, 1);
lean_inc(v_endExclusive_815_);
lean_dec_ref(v_slice_811_);
v_it_788_ = v_nextIt_813_;
v_startInclusive_789_ = v_startInclusive_814_;
v_endExclusive_790_ = v_endExclusive_815_;
goto v___jp_787_;
}
}
}
else
{
lean_object* v___x_817_; 
lean_del_object(v___x_797_);
lean_dec(v_searcher_795_);
v___x_817_ = lean_box(1);
lean_inc(v___x_784_);
v_it_788_ = v___x_817_;
v_startInclusive_789_ = v_currPos_794_;
v_endExclusive_790_ = v___x_784_;
goto v___jp_787_;
}
}
}
else
{
lean_dec(v___x_784_);
return v_b_786_;
}
v___jp_787_:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = lean_string_utf8_extract_fast(v_str_782_, v_startInclusive_789_, v_endExclusive_790_);
lean_dec(v_endExclusive_790_);
lean_dec(v_startInclusive_789_);
v___x_792_ = lean_array_push(v_b_786_, v___x_791_);
v_a_785_ = v_it_788_;
v_b_786_ = v___x_792_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg___boxed(lean_object* v_str_819_, lean_object* v___x_820_, lean_object* v___x_821_, lean_object* v_a_822_, lean_object* v_b_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_819_, v___x_820_, v___x_821_, v_a_822_, v_b_823_);
lean_dec_ref(v___x_820_);
lean_dec_ref(v_str_819_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines(lean_object* v_str_825_){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_826_ = lean_unsigned_to_nat(0u);
v___x_827_ = lean_string_utf8_byte_size(v_str_825_);
lean_inc_ref(v_str_825_);
v___x_828_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_828_, 0, v_str_825_);
lean_ctor_set(v___x_828_, 1, v___x_826_);
lean_ctor_set(v___x_828_, 2, v___x_827_);
v___x_829_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0);
v___x_830_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_831_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_825_, v___x_828_, v___x_827_, v___x_829_, v___x_830_);
lean_dec_ref_known(v___x_828_, 3);
lean_dec_ref(v_str_825_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1(lean_object* v_str_832_, lean_object* v___x_833_, lean_object* v___x_834_, lean_object* v_inst_835_, lean_object* v_R_836_, lean_object* v_a_837_, lean_object* v_b_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_832_, v___x_833_, v___x_834_, v_a_837_, v_b_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___boxed(lean_object* v_str_840_, lean_object* v___x_841_, lean_object* v___x_842_, lean_object* v_inst_843_, lean_object* v_R_844_, lean_object* v_a_845_, lean_object* v_b_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1(v_str_840_, v___x_841_, v___x_842_, v_inst_843_, v_R_844_, v_a_845_, v_b_846_);
lean_dec_ref(v___x_841_);
lean_dec_ref(v_str_840_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines(lean_object* v_str_848_, lean_object* v_info_849_){
_start:
{
lean_object* v___x_850_; lean_object* v_fence_851_; lean_object* v___y_853_; lean_object* v_body_861_; lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_850_ = lean_unsigned_to_nat(2u);
v_fence_851_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v___x_850_, v_str_848_);
v_body_861_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines(v_str_848_);
v___x_862_ = lean_unsigned_to_nat(0u);
v___x_863_ = lean_array_get_size(v_body_861_);
v___x_864_ = lean_nat_dec_lt(v___x_862_, v___x_863_);
if (v___x_864_ == 0)
{
v___y_853_ = v_body_861_;
goto v___jp_852_;
}
else
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; uint8_t v___x_870_; 
v___x_865_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_866_ = lean_unsigned_to_nat(1u);
v___x_867_ = lean_nat_sub(v___x_863_, v___x_866_);
v___x_868_ = lean_array_get_borrowed(v___x_865_, v_body_861_, v___x_867_);
lean_dec(v___x_867_);
v___x_869_ = lean_string_utf8_byte_size(v___x_868_);
v___x_870_ = lean_nat_dec_eq(v___x_869_, v___x_862_);
if (v___x_870_ == 0)
{
v___y_853_ = v_body_861_;
goto v___jp_852_;
}
else
{
lean_object* v___x_871_; 
v___x_871_ = lean_array_pop(v_body_861_);
v___y_853_ = v___x_871_;
goto v___jp_852_;
}
}
v___jp_852_:
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
lean_inc_ref(v_fence_851_);
v___x_854_ = lean_string_append(v_fence_851_, v_info_849_);
v___x_855_ = lean_unsigned_to_nat(1u);
v___x_856_ = lean_mk_empty_array_with_capacity(v___x_855_);
lean_inc_ref(v___x_856_);
v___x_857_ = lean_array_push(v___x_856_, v___x_854_);
v___x_858_ = l_Array_append___redArg(v___x_857_, v___y_853_);
lean_dec_ref(v___y_853_);
v___x_859_ = lean_array_push(v___x_856_, v_fence_851_);
v___x_860_ = l_Array_append___redArg(v___x_858_, v___x_859_);
lean_dec_ref(v___x_859_);
return v___x_860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines___boxed(lean_object* v_str_872_, lean_object* v_info_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Lean_Doc_codeBlockLines(v_str_872_, v_info_873_);
lean_dec_ref(v_info_873_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(lean_object* v_s_875_, lean_object* v_pos_876_){
_start:
{
lean_object* v_str_877_; lean_object* v_startInclusive_878_; lean_object* v_endExclusive_879_; lean_object* v___x_880_; lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v_decide_889_; 
v_str_877_ = lean_ctor_get(v_s_875_, 0);
v_startInclusive_878_ = lean_ctor_get(v_s_875_, 1);
v_endExclusive_879_ = lean_ctor_get(v_s_875_, 2);
v___x_880_ = lean_nat_add(v_startInclusive_878_, v_pos_876_);
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = lean_nat_sub(v_endExclusive_879_, v___x_880_);
v_decide_889_ = lean_nat_dec_eq(v___x_887_, v___x_888_);
lean_dec(v___x_888_);
if (v_decide_889_ == 0)
{
uint32_t v___x_890_; uint32_t v___x_891_; uint8_t v___x_892_; 
v___x_890_ = lean_string_utf8_get_fast(v_str_877_, v___x_880_);
v___x_891_ = 32;
v___x_892_ = lean_uint32_dec_eq(v___x_890_, v___x_891_);
if (v___x_892_ == 0)
{
uint32_t v___x_893_; uint8_t v___x_894_; 
v___x_893_ = 9;
v___x_894_ = lean_uint32_dec_eq(v___x_890_, v___x_893_);
if (v___x_894_ == 0)
{
uint32_t v___x_895_; uint8_t v___x_896_; 
v___x_895_ = 13;
v___x_896_ = lean_uint32_dec_eq(v___x_890_, v___x_895_);
if (v___x_896_ == 0)
{
uint32_t v___x_897_; uint8_t v___x_898_; 
v___x_897_ = 10;
v___x_898_ = lean_uint32_dec_eq(v___x_890_, v___x_897_);
if (v___x_898_ == 0)
{
lean_dec(v___x_880_);
return v_pos_876_;
}
else
{
goto v___jp_881_;
}
}
else
{
goto v___jp_881_;
}
}
else
{
goto v___jp_881_;
}
}
else
{
goto v___jp_881_;
}
}
else
{
lean_dec(v___x_880_);
return v_pos_876_;
}
v___jp_881_:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v___x_885_; 
v___x_882_ = lean_string_utf8_next_fast(v_str_877_, v___x_880_);
v___x_883_ = lean_nat_sub(v___x_882_, v___x_880_);
lean_dec(v___x_880_);
v___x_884_ = lean_nat_add(v_pos_876_, v___x_883_);
lean_dec(v___x_883_);
v___x_885_ = lean_nat_dec_lt(v_pos_876_, v___x_884_);
if (v___x_885_ == 0)
{
lean_dec(v___x_884_);
return v_pos_876_;
}
else
{
lean_dec(v_pos_876_);
v_pos_876_ = v___x_884_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0___boxed(lean_object* v_s_899_, lean_object* v_pos_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v_s_899_, v_pos_900_);
lean_dec_ref(v_s_899_);
return v_res_901_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0(void){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Lean_Doc_Inline_empty___redArg();
return v___x_902_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_903_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0);
v___x_904_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v___x_903_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(lean_object* v_a_906_){
_start:
{
if (!lean_is_scalar(v_a_906_))
{
lean_object* v_head_908_; 
v_head_908_ = lean_ctor_get(v_a_906_, 0);
lean_inc(v_head_908_);
switch(lean_obj_tag(v_head_908_))
{
case 0:
{
lean_object* v_tail_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_953_; 
v_tail_909_ = lean_ctor_get(v_a_906_, 1);
v_isSharedCheck_953_ = !lean_is_exclusive(v_a_906_);
if (v_isSharedCheck_953_ == 0)
{
lean_object* v_unused_954_; 
v_unused_954_ = lean_ctor_get(v_a_906_, 0);
lean_dec(v_unused_954_);
v___x_911_ = v_a_906_;
v_isShared_912_ = v_isSharedCheck_953_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_tail_909_);
lean_dec(v_a_906_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_953_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v_string_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_952_; 
v_string_913_ = lean_ctor_get(v_head_908_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v_head_908_);
if (v_isSharedCheck_952_ == 0)
{
v___x_915_ = v_head_908_;
v_isShared_916_ = v_isSharedCheck_952_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_string_913_);
lean_dec(v_head_908_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_952_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; uint8_t v_decide_921_; 
v___x_917_ = lean_unsigned_to_nat(0u);
v___x_918_ = lean_string_utf8_byte_size(v_string_913_);
lean_inc_ref(v_string_913_);
v___x_919_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_919_, 0, v_string_913_);
lean_ctor_set(v___x_919_, 1, v___x_917_);
lean_ctor_set(v___x_919_, 2, v___x_918_);
v___x_920_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v___x_919_, v___x_917_);
lean_dec_ref_known(v___x_919_, 3);
v_decide_921_ = lean_nat_dec_eq(v___x_920_, v___x_918_);
if (v_decide_921_ == 0)
{
lean_object* v_s1_922_; lean_object* v_s2_923_; lean_object* v___x_925_; 
v_s1_922_ = lean_string_utf8_extract_fast(v_string_913_, v___x_917_, v___x_920_);
v_s2_923_ = lean_string_utf8_extract_fast(v_string_913_, v___x_920_, v___x_918_);
lean_dec(v___x_920_);
lean_dec_ref(v_string_913_);
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 0, v_s2_923_);
v___x_925_ = v___x_915_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_s2_923_);
v___x_925_ = v_reuseFailAlloc_940_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v___x_928_; 
v___x_926_ = lean_array_mk(v_tail_909_);
v___x_927_ = lean_array_get_size(v___x_926_);
v___x_928_ = lean_nat_dec_eq(v___x_927_, v___x_917_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_929_ = lean_unsigned_to_nat(1u);
v___x_930_ = lean_mk_empty_array_with_capacity(v___x_929_);
v___x_931_ = lean_array_push(v___x_930_, v___x_925_);
v___x_932_ = l_Array_append___redArg(v___x_931_, v___x_926_);
lean_dec_ref(v___x_926_);
v___x_933_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
if (v_isShared_912_ == 0)
{
lean_ctor_set_tag(v___x_911_, 0);
lean_ctor_set(v___x_911_, 1, v___x_933_);
lean_ctor_set(v___x_911_, 0, v_s1_922_);
v___x_935_ = v___x_911_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_s1_922_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v___x_933_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
else
{
lean_object* v___x_938_; 
lean_dec_ref(v___x_926_);
if (v_isShared_912_ == 0)
{
lean_ctor_set_tag(v___x_911_, 0);
lean_ctor_set(v___x_911_, 1, v___x_925_);
lean_ctor_set(v___x_911_, 0, v_s1_922_);
v___x_938_ = v___x_911_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_s1_922_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v___x_925_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
}
else
{
lean_object* v___x_941_; lean_object* v_fst_942_; lean_object* v_snd_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_951_; 
lean_dec(v___x_920_);
lean_del_object(v___x_915_);
lean_del_object(v___x_911_);
v___x_941_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v_tail_909_);
v_fst_942_ = lean_ctor_get(v___x_941_, 0);
v_snd_943_ = lean_ctor_get(v___x_941_, 1);
v_isSharedCheck_951_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_951_ == 0)
{
v___x_945_ = v___x_941_;
v_isShared_946_ = v_isSharedCheck_951_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_snd_943_);
lean_inc(v_fst_942_);
lean_dec(v___x_941_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_951_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_947_ = lean_string_append(v_string_913_, v_fst_942_);
lean_dec(v_fst_942_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 0, v___x_947_);
v___x_949_ = v___x_945_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_947_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v_snd_943_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
}
}
}
case 9:
{
lean_object* v_tail_955_; lean_object* v_content_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v_tail_955_ = lean_ctor_get(v_a_906_, 1);
lean_inc(v_tail_955_);
lean_dec_ref_known(v_a_906_, 2);
v_content_956_ = lean_ctor_get(v_head_908_, 0);
lean_inc_ref(v_content_956_);
lean_dec_ref_known(v_head_908_, 1);
v___x_957_ = lean_array_to_list(v_content_956_);
v___x_958_ = l_List_appendTR___redArg(v___x_957_, v_tail_955_);
v_a_906_ = v___x_958_;
goto _start;
}
default: 
{
lean_object* v_tail_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_998_; 
v_tail_960_ = lean_ctor_get(v_a_906_, 1);
v_isSharedCheck_998_ = !lean_is_exclusive(v_a_906_);
if (v_isSharedCheck_998_ == 0)
{
lean_object* v_unused_999_; 
v_unused_999_ = lean_ctor_get(v_a_906_, 0);
lean_dec(v_unused_999_);
v___x_962_ = v_a_906_;
v_isShared_963_ = v_isSharedCheck_998_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_tail_960_);
lean_dec(v_a_906_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_998_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_965_ = lean_array_mk(v_tail_960_);
if (lean_obj_tag(v_head_908_) == 9)
{
lean_object* v_content_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v_content_966_ = lean_ctor_get(v_head_908_, 0);
v___x_967_ = lean_array_get_size(v_content_966_);
v___x_968_ = lean_unsigned_to_nat(0u);
v___x_969_ = lean_nat_dec_eq(v___x_967_, v___x_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_970_ = lean_array_get_size(v___x_965_);
v___x_971_ = lean_nat_dec_eq(v___x_970_, v___x_968_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_975_; 
lean_inc_ref(v_content_966_);
lean_dec_ref_known(v_head_908_, 1);
v___x_972_ = l_Array_append___redArg(v_content_966_, v___x_965_);
lean_dec_ref(v___x_965_);
v___x_973_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
lean_ctor_set(v___x_962_, 1, v___x_973_);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_975_ = v___x_962_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
else
{
lean_object* v___x_978_; 
lean_dec_ref(v___x_965_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
lean_ctor_set(v___x_962_, 1, v_head_908_);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_978_ = v___x_962_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_head_908_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
}
else
{
lean_object* v___x_980_; lean_object* v___x_982_; 
lean_dec_ref_known(v_head_908_, 1);
v___x_980_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_980_, 0, v___x_965_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
lean_ctor_set(v___x_962_, 1, v___x_980_);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_982_ = v___x_962_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v___x_980_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v___x_986_; 
v___x_984_ = lean_array_get_size(v___x_965_);
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = lean_nat_dec_eq(v___x_984_, v___x_985_);
if (v___x_986_ == 0)
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_993_; 
v___x_987_ = lean_unsigned_to_nat(1u);
v___x_988_ = lean_mk_empty_array_with_capacity(v___x_987_);
v___x_989_ = lean_array_push(v___x_988_, v_head_908_);
v___x_990_ = l_Array_append___redArg(v___x_989_, v___x_965_);
lean_dec_ref(v___x_965_);
v___x_991_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
lean_ctor_set(v___x_962_, 1, v___x_991_);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_993_ = v___x_962_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_994_, 1, v___x_991_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
return v___x_993_;
}
}
else
{
lean_object* v___x_996_; 
lean_dec_ref(v___x_965_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
lean_ctor_set(v___x_962_, 1, v_head_908_);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_996_ = v___x_962_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_head_908_);
v___x_996_ = v_reuseFailAlloc_997_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
return v___x_996_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_907_; 
v___x_907_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1);
return v___x_907_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go(lean_object* v_i_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v_a_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(lean_object* v_inline_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_1004_ = lean_box(0);
v___x_1005_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1005_, 0, v_inline_1003_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
v___x_1006_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v___x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft(lean_object* v_i_1007_, lean_object* v_inline_1008_){
_start:
{
lean_object* v___x_1009_; 
v___x_1009_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(v_inline_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(lean_object* v_s_1010_, lean_object* v_pos_1011_){
_start:
{
lean_object* v_str_1012_; lean_object* v_startInclusive_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; uint8_t v_decide_1017_; 
v_str_1012_ = lean_ctor_get(v_s_1010_, 0);
v_startInclusive_1013_ = lean_ctor_get(v_s_1010_, 1);
v___x_1014_ = lean_nat_add(v_startInclusive_1013_, v_pos_1011_);
v___x_1015_ = lean_nat_sub(v___x_1014_, v_startInclusive_1013_);
v___x_1016_ = lean_unsigned_to_nat(0u);
v_decide_1017_ = lean_nat_dec_eq(v___x_1015_, v___x_1016_);
if (v_decide_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1025_; uint32_t v___x_1026_; uint32_t v___x_1027_; uint8_t v___x_1028_; 
lean_inc(v_startInclusive_1013_);
lean_inc_ref(v_str_1012_);
v___x_1018_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1018_, 0, v_str_1012_);
lean_ctor_set(v___x_1018_, 1, v_startInclusive_1013_);
lean_ctor_set(v___x_1018_, 2, v___x_1014_);
v___x_1019_ = lean_unsigned_to_nat(1u);
v___x_1020_ = lean_nat_sub(v___x_1015_, v___x_1019_);
lean_dec(v___x_1015_);
v___x_1021_ = l_String_Slice_posLE(v___x_1018_, v___x_1020_);
lean_dec_ref_known(v___x_1018_, 3);
v___x_1025_ = lean_nat_add(v_startInclusive_1013_, v___x_1021_);
v___x_1026_ = lean_string_utf8_get_fast(v_str_1012_, v___x_1025_);
lean_dec(v___x_1025_);
v___x_1027_ = 32;
v___x_1028_ = lean_uint32_dec_eq(v___x_1026_, v___x_1027_);
if (v___x_1028_ == 0)
{
uint32_t v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = 9;
v___x_1030_ = lean_uint32_dec_eq(v___x_1026_, v___x_1029_);
if (v___x_1030_ == 0)
{
uint32_t v___x_1031_; uint8_t v___x_1032_; 
v___x_1031_ = 13;
v___x_1032_ = lean_uint32_dec_eq(v___x_1026_, v___x_1031_);
if (v___x_1032_ == 0)
{
uint32_t v___x_1033_; uint8_t v___x_1034_; 
v___x_1033_ = 10;
v___x_1034_ = lean_uint32_dec_eq(v___x_1026_, v___x_1033_);
if (v___x_1034_ == 0)
{
lean_dec(v___x_1021_);
return v_pos_1011_;
}
else
{
goto v___jp_1022_;
}
}
else
{
goto v___jp_1022_;
}
}
else
{
goto v___jp_1022_;
}
}
else
{
goto v___jp_1022_;
}
v___jp_1022_:
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_nat_dec_lt(v___x_1021_, v_pos_1011_);
if (v___x_1023_ == 0)
{
lean_dec(v___x_1021_);
return v_pos_1011_;
}
else
{
lean_dec(v_pos_1011_);
v_pos_1011_ = v___x_1021_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1015_);
lean_dec(v___x_1014_);
return v_pos_1011_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0___boxed(lean_object* v_s_1035_, lean_object* v_pos_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(v_s_1035_, v_pos_1036_);
lean_dec_ref(v_s_1035_);
return v_res_1037_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1038_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1039_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0);
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set(v___x_1040_, 1, v___x_1038_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(lean_object* v_xs_1041_){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v___x_1042_ = lean_array_get_size(v_xs_1041_);
v___x_1043_ = lean_unsigned_to_nat(0u);
v___x_1044_ = lean_nat_dec_eq(v___x_1042_, v___x_1043_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1045_ = lean_unsigned_to_nat(1u);
v___x_1046_ = lean_nat_sub(v___x_1042_, v___x_1045_);
v___x_1047_ = lean_array_fget(v_xs_1041_, v___x_1046_);
lean_dec(v___x_1046_);
switch(lean_obj_tag(v___x_1047_))
{
case 0:
{
lean_object* v_string_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1078_; 
v_string_1048_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1050_ = v___x_1047_;
v_isShared_1051_ = v_isSharedCheck_1078_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_string_1048_);
lean_dec(v___x_1047_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1078_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v_decide_1055_; 
v___x_1052_ = lean_string_utf8_byte_size(v_string_1048_);
lean_inc_ref(v_string_1048_);
v___x_1053_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1053_, 0, v_string_1048_);
lean_ctor_set(v___x_1053_, 1, v___x_1043_);
lean_ctor_set(v___x_1053_, 2, v___x_1052_);
v___x_1054_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v___x_1053_, v___x_1043_);
v_decide_1055_ = lean_nat_dec_eq(v___x_1054_, v___x_1052_);
lean_dec(v___x_1054_);
if (v_decide_1055_ == 0)
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1060_; 
v___x_1056_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(v___x_1053_, v___x_1052_);
lean_dec_ref_known(v___x_1053_, 3);
v___x_1057_ = lean_array_pop(v_xs_1041_);
v___x_1058_ = lean_string_utf8_extract_fast(v_string_1048_, v___x_1043_, v___x_1056_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 0, v___x_1058_);
v___x_1060_ = v___x_1050_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1058_);
v___x_1060_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1061_ = lean_array_push(v___x_1057_, v___x_1060_);
v___x_1062_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
v___x_1063_ = lean_string_utf8_extract_fast(v_string_1048_, v___x_1056_, v___x_1052_);
lean_dec(v___x_1056_);
lean_dec_ref(v_string_1048_);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
return v___x_1064_;
}
}
else
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v_fst_1068_; lean_object* v_snd_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1077_; 
lean_dec_ref_known(v___x_1053_, 3);
lean_del_object(v___x_1050_);
v___x_1066_ = lean_array_pop(v_xs_1041_);
v___x_1067_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v___x_1066_);
v_fst_1068_ = lean_ctor_get(v___x_1067_, 0);
v_snd_1069_ = lean_ctor_get(v___x_1067_, 1);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1071_ = v___x_1067_;
v_isShared_1072_ = v_isSharedCheck_1077_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_snd_1069_);
lean_inc(v_fst_1068_);
lean_dec(v___x_1067_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1077_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v___x_1075_; 
v___x_1073_ = lean_string_append(v_snd_1069_, v_string_1048_);
lean_dec_ref(v_string_1048_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v___x_1073_);
v___x_1075_ = v___x_1071_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_fst_1068_);
lean_ctor_set(v_reuseFailAlloc_1076_, 1, v___x_1073_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
return v___x_1075_;
}
}
}
}
}
case 9:
{
lean_object* v_content_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v_content_1079_ = lean_ctor_get(v___x_1047_, 0);
lean_inc_ref(v_content_1079_);
lean_dec_ref_known(v___x_1047_, 1);
v___x_1080_ = lean_array_pop(v_xs_1041_);
v___x_1081_ = l_Array_append___redArg(v___x_1080_, v_content_1079_);
lean_dec_ref(v_content_1079_);
v_xs_1041_ = v___x_1081_;
goto _start;
}
default: 
{
lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
lean_dec(v___x_1047_);
v___x_1083_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1083_, 0, v_xs_1041_);
v___x_1084_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1083_);
lean_ctor_set(v___x_1085_, 1, v___x_1084_);
return v___x_1085_;
}
}
}
else
{
lean_object* v___x_1086_; 
lean_dec_ref(v_xs_1041_);
v___x_1086_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0);
return v___x_1086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go(lean_object* v_i_1087_, lean_object* v_xs_1088_){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v_xs_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(lean_object* v_inline_1090_){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1091_ = lean_unsigned_to_nat(1u);
v___x_1092_ = lean_mk_empty_array_with_capacity(v___x_1091_);
v___x_1093_ = lean_array_push(v___x_1092_, v_inline_1090_);
v___x_1094_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v___x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight(lean_object* v_i_1095_, lean_object* v_inline_1096_){
_start:
{
lean_object* v___x_1097_; 
v___x_1097_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(v_inline_1096_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(lean_object* v_inline_1098_){
_start:
{
lean_object* v___x_1099_; lean_object* v_fst_1100_; lean_object* v_snd_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1109_; 
v___x_1099_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(v_inline_1098_);
v_fst_1100_ = lean_ctor_get(v___x_1099_, 0);
v_snd_1101_ = lean_ctor_get(v___x_1099_, 1);
v_isSharedCheck_1109_ = !lean_is_exclusive(v___x_1099_);
if (v_isSharedCheck_1109_ == 0)
{
v___x_1103_ = v___x_1099_;
v_isShared_1104_ = v_isSharedCheck_1109_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_snd_1101_);
lean_inc(v_fst_1100_);
lean_dec(v___x_1099_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1109_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v___x_1107_; 
v___x_1105_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(v_snd_1101_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v___x_1105_);
v___x_1107_ = v___x_1103_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v_fst_1100_);
lean_ctor_set(v_reuseFailAlloc_1108_, 1, v___x_1105_);
v___x_1107_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
return v___x_1107_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_object* v_i_1110_, lean_object* v_inline_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v_inline_1111_);
return v___x_1112_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0(void){
_start:
{
lean_object* v___x_1113_; 
v___x_1113_ = l_instMonadEIO___redArg();
return v___x_1113_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1114_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0);
v___x_1115_ = l_StateRefT_x27_instMonad___redArg(v___x_1114_);
return v___x_1115_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16(void){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
v___x_1144_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__13));
v___x_1145_ = lean_unsigned_to_nat(3u);
v___x_1146_ = lean_mk_empty_array_with_capacity(v___x_1145_);
v___x_1147_ = lean_array_push(v___x_1146_, v___x_1144_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed(lean_object* v_inst_1150_, lean_object* v_x_1151_, lean_object* v_x_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1150_, v_x_1151_, v_x_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec(v_a_1153_);
return v_res_1157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(lean_object* v_inst_1158_, lean_object* v_x_1159_, lean_object* v_x_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v_pieces_1166_; lean_object* v_pieces_1170_; lean_object* v___x_1173_; lean_object* v_toApplicative_1174_; lean_object* v_toFunctor_1175_; lean_object* v_toSeq_1176_; lean_object* v_toSeqLeft_1177_; lean_object* v_toSeqRight_1178_; lean_object* v___f_1179_; lean_object* v___f_1180_; lean_object* v___f_1181_; lean_object* v___f_1182_; lean_object* v___x_1183_; lean_object* v___f_1184_; lean_object* v___f_1185_; lean_object* v___f_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1173_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1174_ = lean_ctor_get(v___x_1173_, 0);
v_toFunctor_1175_ = lean_ctor_get(v_toApplicative_1174_, 0);
v_toSeq_1176_ = lean_ctor_get(v_toApplicative_1174_, 2);
v_toSeqLeft_1177_ = lean_ctor_get(v_toApplicative_1174_, 3);
v_toSeqRight_1178_ = lean_ctor_get(v_toApplicative_1174_, 4);
v___f_1179_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1180_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1175_, 2);
v___f_1181_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1181_, 0, v_toFunctor_1175_);
v___f_1182_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1182_, 0, v_toFunctor_1175_);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___f_1181_);
lean_ctor_set(v___x_1183_, 1, v___f_1182_);
lean_inc(v_toSeqRight_1178_);
v___f_1184_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1184_, 0, v_toSeqRight_1178_);
lean_inc(v_toSeqLeft_1177_);
v___f_1185_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1185_, 0, v_toSeqLeft_1177_);
lean_inc(v_toSeq_1176_);
v___f_1186_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1186_, 0, v_toSeq_1176_);
v___x_1187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1183_);
lean_ctor_set(v___x_1187_, 1, v___f_1179_);
lean_ctor_set(v___x_1187_, 2, v___f_1186_);
lean_ctor_set(v___x_1187_, 3, v___f_1185_);
lean_ctor_set(v___x_1187_, 4, v___f_1184_);
v___x_1188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
lean_ctor_set(v___x_1188_, 1, v___f_1180_);
v___x_1189_ = l_StateRefT_x27_instMonad___redArg(v___x_1188_);
switch(lean_ptr_tag(v_x_1160_))
{
case 0:
{
lean_object* v_string_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v_tag_1195_; 
lean_dec_ref(v___x_1189_);
lean_dec_ref(v_x_1159_);
lean_dec_ref(v_inst_1158_);
v_string_1190_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_string_1190_);
lean_dec_ref_known(v_x_1160_, 1);
v___x_1191_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_string_1190_);
lean_dec_ref(v_string_1190_);
v___x_1192_ = lean_unsigned_to_nat(1u);
v___x_1193_ = lean_mk_empty_array_with_capacity(v___x_1192_);
v___x_1194_ = lean_array_push(v___x_1193_, v___x_1191_);
v_tag_1195_ = 0;
struct lean_results_1 _res = {v___x_1194_, v_tag_1195_};
return _res;
}
case 1:
{
lean_object* v_content_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1247_; 
lean_dec_ref(v___x_1189_);
v_content_1196_ = lean_ctor_get(v_x_1160_, 0);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_x_1160_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1198_ = v_x_1160_;
v_isShared_1199_ = v_isSharedCheck_1247_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_content_1196_);
lean_dec(v_x_1160_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1247_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1201_; 
if (v_isShared_1199_ == 0)
{
lean_ctor_set_tag(v___x_1198_, 9);
v___x_1201_ = v___x_1198_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_content_1196_);
v___x_1201_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1202_; lean_object* v_snd_1203_; lean_object* v_fst_1204_; lean_object* v_fst_1205_; lean_object* v_snd_1206_; lean_object* v_pieces_1208_; uint8_t v_inEmph_1216_; uint8_t v_inBold_1217_; uint8_t v_inLink_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1245_; 
v___x_1202_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_1201_);
v_snd_1203_ = lean_ctor_get(v___x_1202_, 1);
lean_inc(v_snd_1203_);
v_fst_1204_ = lean_ctor_get(v___x_1202_, 0);
lean_inc(v_fst_1204_);
lean_dec_ref(v___x_1202_);
v_fst_1205_ = lean_ctor_get(v_snd_1203_, 0);
lean_inc(v_fst_1205_);
v_snd_1206_ = lean_ctor_get(v_snd_1203_, 1);
lean_inc(v_snd_1206_);
lean_dec(v_snd_1203_);
v_inEmph_1216_ = lean_ctor_get_uint8(v_x_1159_, 0);
v_inBold_1217_ = lean_ctor_get_uint8(v_x_1159_, 1);
v_inLink_1218_ = lean_ctor_get_uint8(v_x_1159_, 2);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_x_1159_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1220_ = v_x_1159_;
v_isShared_1221_ = v_isSharedCheck_1245_;
goto v_resetjp_1219_;
}
else
{
lean_dec(v_x_1159_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1245_;
goto v_resetjp_1219_;
}
v___jp_1207_:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; uint8_t v___x_1211_; 
v___x_1209_ = lean_string_utf8_byte_size(v_snd_1206_);
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = lean_nat_dec_eq(v___x_1209_, v___x_1210_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1212_ = lean_unsigned_to_nat(1u);
v___x_1213_ = lean_mk_empty_array_with_capacity(v___x_1212_);
v___x_1214_ = lean_array_push(v___x_1213_, v_snd_1206_);
v___x_1215_ = lean_array_push(v_pieces_1208_, v___x_1214_);
v_pieces_1170_ = v___x_1215_;
goto v___jp_1169_;
}
else
{
lean_dec(v_snd_1206_);
v_pieces_1170_ = v_pieces_1208_;
goto v___jp_1169_;
}
}
v_resetjp_1219_:
{
uint8_t v___x_1222_; lean_object* v___x_1224_; 
v___x_1222_ = 1;
if (v_isShared_1221_ == 0)
{
v___x_1224_ = v___x_1220_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1244_, 1, v_inBold_1217_);
lean_ctor_set_uint8(v_reuseFailAlloc_1244_, 2, v_inLink_1218_);
v___x_1224_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___y_1225_; uint8_t v___y_1226_; 
lean_ctor_set_uint8(v___x_1224_, 0, v___x_1222_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1158_, v___x_1224_, v_fst_1205_, v_a_1161_, v_a_1162_, v_a_1163_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
if (v___y_1226_ == 0)
{
lean_object* v_pieces_1228_; lean_object* v_pieces_1233_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v___x_1236_ = lean_unsigned_to_nat(0u);
v___x_1237_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1238_ = lean_string_utf8_byte_size(v_fst_1204_);
v___x_1239_ = lean_nat_dec_eq(v___x_1238_, v___x_1236_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1240_ = lean_unsigned_to_nat(1u);
v___x_1241_ = lean_mk_empty_array_with_capacity(v___x_1240_);
v___x_1242_ = lean_array_push(v___x_1241_, v_fst_1204_);
v___x_1243_ = lean_array_push(v___x_1237_, v___x_1242_);
v_pieces_1233_ = v___x_1243_;
goto v___jp_1232_;
}
else
{
lean_dec(v_fst_1204_);
v_pieces_1233_ = v___x_1237_;
goto v___jp_1232_;
}
v___jp_1227_:
{
lean_object* v___x_1229_; 
v___x_1229_ = lean_array_push(v_pieces_1228_, v___y_1225_);
if (v_inEmph_1216_ == 0)
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1230_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_1231_ = lean_array_push(v___x_1229_, v___x_1230_);
v_pieces_1208_ = v___x_1231_;
goto v___jp_1207_;
}
else
{
v_pieces_1208_ = v___x_1229_;
goto v___jp_1207_;
}
}
v___jp_1232_:
{
if (v_inEmph_1216_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_1235_ = lean_array_push(v_pieces_1233_, v___x_1234_);
v_pieces_1228_ = v___x_1235_;
goto v___jp_1227_;
}
else
{
v_pieces_1228_ = v_pieces_1233_;
goto v___jp_1227_;
}
}
}
else
{
lean_dec(v_snd_1206_);
lean_dec(v_fst_1204_);
struct lean_results_1 _res = {v___y_1225_, v___y_1226_};
return _res;
}
}
}
}
}
}
case 2:
{
lean_object* v_content_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1299_; 
lean_dec_ref(v___x_1189_);
v_content_1248_ = lean_ctor_get(v_x_1160_, 0);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_x_1160_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1250_ = v_x_1160_;
v_isShared_1251_ = v_isSharedCheck_1299_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_content_1248_);
lean_dec(v_x_1160_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1299_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1253_; 
if (v_isShared_1251_ == 0)
{
lean_ctor_set_tag(v___x_1250_, 9);
v___x_1253_ = v___x_1250_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_content_1248_);
v___x_1253_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
lean_object* v___x_1254_; lean_object* v_snd_1255_; lean_object* v_fst_1256_; lean_object* v_fst_1257_; lean_object* v_snd_1258_; lean_object* v_pieces_1260_; uint8_t v_inEmph_1268_; uint8_t v_inBold_1269_; uint8_t v_inLink_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1297_; 
v___x_1254_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_1253_);
v_snd_1255_ = lean_ctor_get(v___x_1254_, 1);
lean_inc(v_snd_1255_);
v_fst_1256_ = lean_ctor_get(v___x_1254_, 0);
lean_inc(v_fst_1256_);
lean_dec_ref(v___x_1254_);
v_fst_1257_ = lean_ctor_get(v_snd_1255_, 0);
lean_inc(v_fst_1257_);
v_snd_1258_ = lean_ctor_get(v_snd_1255_, 1);
lean_inc(v_snd_1258_);
lean_dec(v_snd_1255_);
v_inEmph_1268_ = lean_ctor_get_uint8(v_x_1159_, 0);
v_inBold_1269_ = lean_ctor_get_uint8(v_x_1159_, 1);
v_inLink_1270_ = lean_ctor_get_uint8(v_x_1159_, 2);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_x_1159_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1272_ = v_x_1159_;
v_isShared_1273_ = v_isSharedCheck_1297_;
goto v_resetjp_1271_;
}
else
{
lean_dec(v_x_1159_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1297_;
goto v_resetjp_1271_;
}
v___jp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v___x_1261_ = lean_string_utf8_byte_size(v_snd_1258_);
v___x_1262_ = lean_unsigned_to_nat(0u);
v___x_1263_ = lean_nat_dec_eq(v___x_1261_, v___x_1262_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_mk_empty_array_with_capacity(v___x_1264_);
v___x_1266_ = lean_array_push(v___x_1265_, v_snd_1258_);
v___x_1267_ = lean_array_push(v_pieces_1260_, v___x_1266_);
v_pieces_1166_ = v___x_1267_;
goto v___jp_1165_;
}
else
{
lean_dec(v_snd_1258_);
v_pieces_1166_ = v_pieces_1260_;
goto v___jp_1165_;
}
}
v_resetjp_1271_:
{
uint8_t v___x_1274_; lean_object* v___x_1276_; 
v___x_1274_ = 1;
if (v_isShared_1273_ == 0)
{
v___x_1276_ = v___x_1272_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1296_, 0, v_inEmph_1268_);
lean_ctor_set_uint8(v_reuseFailAlloc_1296_, 2, v_inLink_1270_);
v___x_1276_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___y_1277_; uint8_t v___y_1278_; 
lean_ctor_set_uint8(v___x_1276_, 1, v___x_1274_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1158_, v___x_1276_, v_fst_1257_, v_a_1161_, v_a_1162_, v_a_1163_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
lean_object* v_pieces_1280_; lean_object* v_pieces_1285_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1288_ = lean_unsigned_to_nat(0u);
v___x_1289_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1290_ = lean_string_utf8_byte_size(v_fst_1256_);
v___x_1291_ = lean_nat_dec_eq(v___x_1290_, v___x_1288_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1292_ = lean_unsigned_to_nat(1u);
v___x_1293_ = lean_mk_empty_array_with_capacity(v___x_1292_);
v___x_1294_ = lean_array_push(v___x_1293_, v_fst_1256_);
v___x_1295_ = lean_array_push(v___x_1289_, v___x_1294_);
v_pieces_1285_ = v___x_1295_;
goto v___jp_1284_;
}
else
{
lean_dec(v_fst_1256_);
v_pieces_1285_ = v___x_1289_;
goto v___jp_1284_;
}
v___jp_1279_:
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_array_push(v_pieces_1280_, v___y_1277_);
if (v_inBold_1269_ == 0)
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_1283_ = lean_array_push(v___x_1281_, v___x_1282_);
v_pieces_1260_ = v___x_1283_;
goto v___jp_1259_;
}
else
{
v_pieces_1260_ = v___x_1281_;
goto v___jp_1259_;
}
}
v___jp_1284_:
{
if (v_inBold_1269_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_1287_ = lean_array_push(v_pieces_1285_, v___x_1286_);
v_pieces_1280_ = v___x_1287_;
goto v___jp_1279_;
}
else
{
v_pieces_1280_ = v_pieces_1285_;
goto v___jp_1279_;
}
}
}
else
{
lean_dec(v_snd_1258_);
lean_dec(v_fst_1256_);
struct lean_results_1 _res = {v___y_1277_, v___y_1278_};
return _res;
}
}
}
}
}
}
case 3:
{
lean_object* v_string_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v_tag_1305_; 
lean_dec_ref(v___x_1189_);
lean_dec_ref(v_x_1159_);
lean_dec_ref(v_inst_1158_);
v_string_1300_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_string_1300_);
lean_dec_ref_known(v_x_1160_, 1);
v___x_1301_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(v_string_1300_);
v___x_1302_ = lean_unsigned_to_nat(1u);
v___x_1303_ = lean_mk_empty_array_with_capacity(v___x_1302_);
v___x_1304_ = lean_array_push(v___x_1303_, v___x_1301_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v___x_1304_, v_tag_1305_};
return _res;
}
case 4:
{
uint8_t v_mode_1306_; 
lean_dec_ref(v___x_1189_);
lean_dec_ref(v_x_1159_);
lean_dec_ref(v_inst_1158_);
v_mode_1306_ = lean_ctor_get_uint8(v_x_1160_, sizeof(void*)*1);
if (v_mode_1306_ == 0)
{
lean_object* v_string_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; uint8_t v_tag_1314_; 
v_string_1307_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_string_1307_);
lean_dec_ref_known(v_x_1160_, 1);
v___x_1308_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9));
v___x_1309_ = lean_string_append(v___x_1308_, v_string_1307_);
lean_dec_ref(v_string_1307_);
v___x_1310_ = lean_string_append(v___x_1309_, v___x_1308_);
v___x_1311_ = lean_unsigned_to_nat(1u);
v___x_1312_ = lean_mk_empty_array_with_capacity(v___x_1311_);
v___x_1313_ = lean_array_push(v___x_1312_, v___x_1310_);
v_tag_1314_ = 0;
struct lean_results_1 _res = {v___x_1313_, v_tag_1314_};
return _res;
}
else
{
lean_object* v_string_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v_tag_1322_; 
v_string_1315_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_string_1315_);
lean_dec_ref_known(v_x_1160_, 1);
v___x_1316_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10));
v___x_1317_ = lean_string_append(v___x_1316_, v_string_1315_);
lean_dec_ref(v_string_1315_);
v___x_1318_ = lean_string_append(v___x_1317_, v___x_1316_);
v___x_1319_ = lean_unsigned_to_nat(1u);
v___x_1320_ = lean_mk_empty_array_with_capacity(v___x_1319_);
v___x_1321_ = lean_array_push(v___x_1320_, v___x_1318_);
v_tag_1322_ = 0;
struct lean_results_1 _res = {v___x_1321_, v_tag_1322_};
return _res;
}
}
case 5:
{
lean_object* v___x_1323_; uint8_t v_tag_1324_; 
lean_dec_ref_known(v_x_1160_, 1);
lean_dec_ref(v___x_1189_);
lean_dec_ref(v_x_1159_);
lean_dec_ref(v_inst_1158_);
v___x_1323_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11));
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
case 6:
{
uint8_t v_inLink_1325_; 
v_inLink_1325_ = lean_ctor_get_uint8(v_x_1159_, 2);
if (v_inLink_1325_ == 0)
{
lean_object* v_content_1326_; lean_object* v_url_1327_; uint8_t v_inEmph_1328_; uint8_t v_inBold_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1352_; 
lean_dec_ref(v___x_1189_);
v_content_1326_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_content_1326_);
v_url_1327_ = lean_ctor_get(v_x_1160_, 1);
lean_inc_ref(v_url_1327_);
lean_dec_ref_known(v_x_1160_, 2);
v_inEmph_1328_ = lean_ctor_get_uint8(v_x_1159_, 0);
v_inBold_1329_ = lean_ctor_get_uint8(v_x_1159_, 1);
v_isSharedCheck_1352_ = !lean_is_exclusive(v_x_1159_);
if (v_isSharedCheck_1352_ == 0)
{
v___x_1331_ = v_x_1159_;
v_isShared_1332_ = v_isSharedCheck_1352_;
goto v_resetjp_1330_;
}
else
{
lean_dec(v_x_1159_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1352_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
uint8_t v___x_1333_; lean_object* v___x_1335_; 
v___x_1333_ = 1;
if (v_isShared_1332_ == 0)
{
v___x_1335_ = v___x_1331_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1351_, 0, v_inEmph_1328_);
lean_ctor_set_uint8(v_reuseFailAlloc_1351_, 1, v_inBold_1329_);
v___x_1335_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1336_; lean_object* v___y_1337_; uint8_t v___y_1338_; 
lean_ctor_set_uint8(v___x_1335_, 2, v___x_1333_);
v___x_1336_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1336_, 0, v_content_1326_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1158_, v___x_1335_, v___x_1336_, v_a_1161_, v_a_1162_, v_a_1163_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; uint8_t v_tag_1350_; 
v___x_1339_ = lean_unsigned_to_nat(1u);
v___x_1340_ = lean_mk_empty_array_with_capacity(v___x_1339_);
v___x_1341_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_1342_ = lean_string_append(v___x_1341_, v_url_1327_);
lean_dec_ref(v_url_1327_);
v___x_1343_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_1344_ = lean_string_append(v___x_1342_, v___x_1343_);
v___x_1345_ = lean_array_push(v___x_1340_, v___x_1344_);
v___x_1346_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16);
v___x_1347_ = lean_array_push(v___x_1346_, v___y_1337_);
v___x_1348_ = lean_array_push(v___x_1347_, v___x_1345_);
v___x_1349_ = l_Lean_Doc_joinInlines(v___x_1348_);
lean_dec_ref(v___x_1348_);
v_tag_1350_ = 0;
struct lean_results_1 _res = {v___x_1349_, v_tag_1350_};
return _res;
}
else
{
lean_dec_ref(v_url_1327_);
struct lean_results_1 _res = {v___y_1337_, v___y_1338_};
return _res;
}
}
}
}
else
{
lean_object* v_content_1353_; lean_object* v___x_1354_; size_t v_sz_1355_; size_t v___x_1356_; lean_object* v___x_3432__overap_1357_; lean_object* v___x_1358_; 
v_content_1353_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_content_1353_);
lean_dec_ref_known(v_x_1160_, 2);
v___x_1354_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1354_, 0, v_inst_1158_);
lean_closure_set(v___x_1354_, 1, v_x_1159_);
v_sz_1355_ = lean_array_size(v_content_1353_);
v___x_1356_ = ((size_t)0ULL);
v___x_3432__overap_1357_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1189_, v___x_1354_, v_sz_1355_, v___x_1356_, v_content_1353_);
lean_inc(v_a_1163_);
lean_inc_ref(v_a_1162_);
lean_inc(v_a_1161_);
v___x_1358_ = lean_apply_4(v___x_3432__overap_1357_, v_a_1161_, v_a_1162_, v_a_1163_, lean_box(0));
if (lean_ptr_tag(v___x_1358_) == 0)
{
lean_object* v_a_1359_; lean_object* v___x_1360_; uint8_t v_tag_1361_; 
v_a_1359_ = lean_ctor_get(v___x_1358_, 0);
lean_inc(v_a_1359_);
lean_dec_ref_known(v___x_1358_, 1);
v___x_1360_ = l_Lean_Doc_joinInlines(v_a_1359_);
lean_dec(v_a_1359_);
v_tag_1361_ = 0;
struct lean_results_1 _res = {v___x_1360_, v_tag_1361_};
return _res;
}
else
{
lean_object* v_a_1362_; uint8_t v_tag_1363_; 
v_a_1362_ = lean_ctor_get(v___x_1358_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v___x_1358_, 1);
v_tag_1363_ = 1;
struct lean_results_1 _res = {v_a_1362_, v_tag_1363_};
return _res;
}
}
}
case 7:
{
lean_object* v_name_1364_; lean_object* v_content_1365_; lean_object* v___x_1366_; size_t v_sz_1367_; size_t v___x_1368_; lean_object* v___x_3435__overap_1369_; lean_object* v___x_1370_; 
v_name_1364_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_name_1364_);
v_content_1365_ = lean_ctor_get(v_x_1160_, 1);
lean_inc_ref(v_content_1365_);
lean_dec_ref_known(v_x_1160_, 2);
v___x_1366_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1366_, 0, v_inst_1158_);
lean_closure_set(v___x_1366_, 1, v_x_1159_);
v_sz_1367_ = lean_array_size(v_content_1365_);
v___x_1368_ = ((size_t)0ULL);
v___x_3435__overap_1369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1189_, v___x_1366_, v_sz_1367_, v___x_1368_, v_content_1365_);
lean_inc(v_a_1163_);
lean_inc_ref(v_a_1162_);
lean_inc(v_a_1161_);
v___x_1370_ = lean_apply_4(v___x_3435__overap_1369_, v_a_1161_, v_a_1162_, v_a_1163_, lean_box(0));
if (lean_ptr_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___y_1376_; uint8_t v___y_1377_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
lean_dec_ref_known(v___x_1370_, 1);
v___x_1372_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_1373_ = l_Lean_Doc_joinInlines(v_a_1371_);
lean_dec(v_a_1371_);
v___x_1374_ = lean_array_to_list(v___x_1373_);
v___x_1375_ = l_String_intercalate(v___x_1372_, v___x_1374_);
lean_inc_ref(v_name_1364_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_1364_, v___x_1375_, v_a_1161_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
if (v___y_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; uint8_t v_tag_1385_; 
lean_dec(v___y_1376_);
v___x_1378_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_1379_ = lean_string_append(v___x_1378_, v_name_1364_);
lean_dec_ref(v_name_1364_);
v___x_1380_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17));
v___x_1381_ = lean_string_append(v___x_1379_, v___x_1380_);
v___x_1382_ = lean_unsigned_to_nat(1u);
v___x_1383_ = lean_mk_empty_array_with_capacity(v___x_1382_);
v___x_1384_ = lean_array_push(v___x_1383_, v___x_1381_);
v_tag_1385_ = 0;
struct lean_results_1 _res = {v___x_1384_, v_tag_1385_};
return _res;
}
else
{
uint8_t v_tag_1386_; 
lean_dec_ref(v_name_1364_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1376_, v_tag_1386_};
return _res;
}
}
else
{
lean_object* v_a_1387_; uint8_t v_tag_1388_; 
lean_dec_ref(v_name_1364_);
v_a_1387_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___x_1370_, 1);
v_tag_1388_ = 1;
struct lean_results_1 _res = {v_a_1387_, v_tag_1388_};
return _res;
}
}
case 8:
{
lean_object* v_alt_1389_; lean_object* v_url_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; uint8_t v_tag_1402_; 
lean_dec_ref(v___x_1189_);
lean_dec_ref(v_x_1159_);
lean_dec_ref(v_inst_1158_);
v_alt_1389_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_alt_1389_);
v_url_1390_ = lean_ctor_get(v_x_1160_, 1);
lean_inc_ref(v_url_1390_);
lean_dec_ref_known(v_x_1160_, 2);
v___x_1391_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18));
v___x_1392_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_alt_1389_);
lean_dec_ref(v_alt_1389_);
v___x_1393_ = lean_string_append(v___x_1391_, v___x_1392_);
lean_dec_ref(v___x_1392_);
v___x_1394_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_1395_ = lean_string_append(v___x_1393_, v___x_1394_);
v___x_1396_ = lean_string_append(v___x_1395_, v_url_1390_);
lean_dec_ref(v_url_1390_);
v___x_1397_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_1398_ = lean_string_append(v___x_1396_, v___x_1397_);
v___x_1399_ = lean_unsigned_to_nat(1u);
v___x_1400_ = lean_mk_empty_array_with_capacity(v___x_1399_);
v___x_1401_ = lean_array_push(v___x_1400_, v___x_1398_);
v_tag_1402_ = 0;
struct lean_results_1 _res = {v___x_1401_, v_tag_1402_};
return _res;
}
case 9:
{
lean_object* v_content_1403_; lean_object* v___x_1404_; size_t v_sz_1405_; size_t v___x_1406_; lean_object* v___x_3438__overap_1407_; lean_object* v___x_1408_; 
v_content_1403_ = lean_ctor_get(v_x_1160_, 0);
lean_inc_ref(v_content_1403_);
lean_dec_ref_known(v_x_1160_, 1);
v___x_1404_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1404_, 0, v_inst_1158_);
lean_closure_set(v___x_1404_, 1, v_x_1159_);
v_sz_1405_ = lean_array_size(v_content_1403_);
v___x_1406_ = ((size_t)0ULL);
v___x_3438__overap_1407_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1189_, v___x_1404_, v_sz_1405_, v___x_1406_, v_content_1403_);
lean_inc(v_a_1163_);
lean_inc_ref(v_a_1162_);
lean_inc(v_a_1161_);
v___x_1408_ = lean_apply_4(v___x_3438__overap_1407_, v_a_1161_, v_a_1162_, v_a_1163_, lean_box(0));
if (lean_ptr_tag(v___x_1408_) == 0)
{
lean_object* v_a_1409_; lean_object* v___x_1410_; uint8_t v_tag_1411_; 
v_a_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_a_1409_);
lean_dec_ref_known(v___x_1408_, 1);
v___x_1410_ = l_Lean_Doc_joinInlines(v_a_1409_);
lean_dec(v_a_1409_);
v_tag_1411_ = 0;
struct lean_results_1 _res = {v___x_1410_, v_tag_1411_};
return _res;
}
else
{
lean_object* v_a_1412_; uint8_t v_tag_1413_; 
v_a_1412_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_a_1412_);
lean_dec_ref_known(v___x_1408_, 1);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v_a_1412_, v_tag_1413_};
return _res;
}
}
case 10:
{
lean_object* v_container_1414_; lean_object* v_content_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; 
lean_dec_ref(v___x_1189_);
v_container_1414_ = lean_ctor_get(v_x_1160_, 0);
lean_inc(v_container_1414_);
v_content_1415_ = lean_ctor_get(v_x_1160_, 1);
lean_inc_ref(v_content_1415_);
lean_dec_ref_known(v_x_1160_, 2);
lean_inc_ref(v_inst_1158_);
v___x_1416_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1416_, 0, v_inst_1158_);
lean_closure_set(v___x_1416_, 1, v_x_1159_);
lean_inc(v_a_1163_);
lean_inc_ref(v_a_1162_);
lean_inc(v_a_1161_);
v___x_1417_ = lean_apply_7(v_inst_1158_, v___x_1416_, v_container_1414_, v_content_1415_, v_a_1161_, v_a_1162_, v_a_1163_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1417_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1417_);
lean_dec_ref(v___x_1417_);
return _res;
}
default: LEAN_UNREACHABLE();
}
v___jp_1165_:
{
lean_object* v___x_1167_; uint8_t v_tag_1168_; 
v___x_1167_ = l_Lean_Doc_joinInlines(v_pieces_1166_);
lean_dec_ref(v_pieces_1166_);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v___x_1167_, v_tag_1168_};
return _res;
}
v___jp_1169_:
{
lean_object* v___x_1171_; uint8_t v_tag_1172_; 
v___x_1171_ = l_Lean_Doc_joinInlines(v_pieces_1170_);
lean_dec_ref(v_pieces_1170_);
v_tag_1172_ = 0;
struct lean_results_1 _res = {v___x_1171_, v_tag_1172_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(lean_object* v_i_1418_, lean_object* v_inst_1419_, lean_object* v_x_1420_, lean_object* v_x_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1419_, v_x_1420_, v_x_1421_, v_a_1422_, v_a_1423_, v_a_1424_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed(lean_object* v_i_1428_, lean_object* v_inst_1429_, lean_object* v_x_1430_, lean_object* v_x_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_){
_start:
{
lean_object* v_res_1436_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(v_i_1428_, v_inst_1429_, v_x_1430_, v_x_1431_, v_a_1432_, v_a_1433_, v_a_1434_);
v_res_1436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1436_, 0, _res.v0);
}
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
return v_res_1436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(lean_object* v_inst_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1437_, v___x_1443_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg___boxed(lean_object* v_inst_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_){
_start:
{
lean_object* v_res_1452_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(v_inst_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v_res_1452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1452_, 0, _res.v0);
}
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
lean_dec(v_a_1448_);
return v_res_1452_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(lean_object* v_i_1453_, lean_object* v_inst_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1454_, v___x_1460_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed(lean_object* v_i_1463_, lean_object* v_inst_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_){
_start:
{
lean_object* v_res_1470_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(v_i_1463_, v_inst_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_);
v_res_1470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1470_, 0, _res.v0);
}
lean_dec(v_a_1468_);
lean_dec_ref(v_a_1467_);
lean_dec(v_a_1466_);
return v_res_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___redArg(lean_object* v_inst_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_1472_, 0, lean_box(0));
lean_closure_set(v___x_1472_, 1, v_inst_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline(lean_object* v_i_1473_, lean_object* v_inst_1474_){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_1475_, 0, lean_box(0));
lean_closure_set(v___x_1475_, 1, v_inst_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1(uint32_t v___x_1476_, lean_object* v_s_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = lean_string_push(v_s_1477_, v___x_1476_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed(lean_object* v___x_1479_, lean_object* v_s_1480_){
_start:
{
uint32_t v___x_2011__boxed_1481_; lean_object* v_res_1482_; 
v___x_2011__boxed_1481_ = lean_unbox_uint32(v___x_1479_);
lean_dec(v___x_1479_);
v_res_1482_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1(v___x_2011__boxed_1481_, v_s_1480_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___boxed(lean_object* v_inst_1485_, lean_object* v_inst_1486_, lean_object* v___x_1487_, lean_object* v_item_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(v_inst_1485_, v_inst_1486_, v___x_1487_, v_item_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v___y_1489_);
return v_res_1493_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1495_; lean_object* v___f_1496_; 
v___x_1495_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1;
v___f_1496_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1496_, 0, v___x_1495_);
return v___f_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v___x_1499_, lean_object* v___x_1500_, lean_object* v_a_1501_, lean_object* v_x_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v_fst_1508_; lean_object* v_snd_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1543_; 
v_fst_1508_ = lean_ctor_get(v___y_1503_, 0);
v_snd_1509_ = lean_ctor_get(v___y_1503_, 1);
v_isSharedCheck_1543_ = !lean_is_exclusive(v___y_1503_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1511_ = v___y_1503_;
v_isShared_1512_ = v_isSharedCheck_1543_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_snd_1509_);
lean_inc(v_fst_1508_);
lean_dec(v___y_1503_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1543_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___f_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; size_t v_sz_1521_; size_t v___x_1522_; lean_object* v___x_1952__overap_1523_; lean_object* v___x_1524_; 
v___x_1513_ = l_Nat_reprFast(v_snd_1509_);
v___x_1514_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0));
v___x_1515_ = lean_string_append(v___x_1513_, v___x_1514_);
v___x_1516_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___f_1517_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1);
v___x_1518_ = lean_string_utf8_byte_size(v___x_1515_);
v___x_1519_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_1517_, v___x_1518_, v___x_1516_);
v___x_1520_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1520_, 0, v_inst_1497_);
lean_closure_set(v___x_1520_, 1, v_inst_1498_);
v_sz_1521_ = lean_array_size(v_a_1501_);
v___x_1522_ = ((size_t)0ULL);
v___x_1952__overap_1523_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1499_, v___x_1520_, v_sz_1521_, v___x_1522_, v_a_1501_);
lean_inc(v___y_1506_);
lean_inc_ref(v___y_1505_);
lean_inc(v___y_1504_);
v___x_1524_ = lean_apply_4(v___x_1952__overap_1523_, v___y_1504_, v___y_1505_, v___y_1506_, lean_box(0));
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1540_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
v_isSharedCheck_1540_ = !lean_is_exclusive(v___x_1524_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1527_ = v___x_1524_;
v_isShared_1528_ = v_isSharedCheck_1540_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_a_1525_);
lean_dec(v___x_1524_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1540_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1529_ = l_Lean_Doc_joinBlocks(v_a_1525_);
lean_dec(v_a_1525_);
v___x_1530_ = l_Lean_Doc_prefixListLines(v___x_1515_, v___x_1519_, v___x_1529_);
v___x_1531_ = lean_array_push(v_fst_1508_, v___x_1530_);
v___x_1532_ = lean_nat_add(v_snd_1509_, v___x_1500_);
lean_dec(v_snd_1509_);
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 1, v___x_1532_);
lean_ctor_set(v___x_1511_, 0, v___x_1531_);
v___x_1534_ = v___x_1511_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v___x_1531_);
lean_ctor_set(v_reuseFailAlloc_1539_, 1, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1536_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set_tag(v___x_1527_, 1);
lean_ctor_set(v___x_1527_, 0, v___x_1534_);
v___x_1536_ = v___x_1527_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1534_);
v___x_1536_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
uint8_t v_tag_1537_; 
v_tag_1537_ = 0;
struct lean_results_1 _res = {v___x_1536_, v_tag_1537_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1541_; uint8_t v_tag_1542_; 
lean_dec(v___x_1519_);
lean_dec_ref(v___x_1515_);
lean_del_object(v___x_1511_);
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
v_a_1541_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_a_1541_);
lean_dec_ref_known(v___x_1524_, 1);
v_tag_1542_ = 1;
struct lean_results_1 _res = {v_a_1541_, v_tag_1542_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed(lean_object* v_inst_1544_, lean_object* v_inst_1545_, lean_object* v___x_1546_, lean_object* v___x_1547_, lean_object* v_a_1548_, lean_object* v_x_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v_res_1555_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(v_inst_1544_, v_inst_1545_, v___x_1546_, v___x_1547_, v_a_1548_, v_x_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec(v___x_1547_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v___x_1563_, lean_object* v_item_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
lean_object* v___x_1569_; lean_object* v_term_1570_; lean_object* v_desc_1571_; lean_object* v___x_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; 
v___x_1569_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v_term_1570_ = lean_ctor_get(v_item_1564_, 0);
lean_inc_ref(v_term_1570_);
v_desc_1571_ = lean_ctor_get(v_item_1564_, 1);
lean_inc_ref(v_desc_1571_);
lean_dec_ref(v_item_1564_);
v___x_1572_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1572_, 0, v_term_1570_);
lean_inc_ref(v_inst_1561_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1561_, v___x_1569_, v___x_1572_, v___y_1565_, v___y_1566_, v___y_1567_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
if (v___y_1574_ == 0)
{
lean_object* v___x_1575_; size_t v_sz_1576_; size_t v___x_1577_; lean_object* v___x_1980__overap_1578_; lean_object* v___x_1579_; 
v___x_1575_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1575_, 0, v_inst_1561_);
lean_closure_set(v___x_1575_, 1, v_inst_1562_);
v_sz_1576_ = lean_array_size(v_desc_1571_);
v___x_1577_ = ((size_t)0ULL);
lean_inc_ref(v_desc_1571_);
v___x_1980__overap_1578_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1563_, v___x_1575_, v_sz_1576_, v___x_1577_, v_desc_1571_);
lean_inc(v___y_1567_);
lean_inc_ref(v___y_1566_);
lean_inc(v___y_1565_);
v___x_1579_ = lean_apply_4(v___x_1980__overap_1578_, v___y_1565_, v___y_1566_, v___y_1567_, lean_box(0));
if (lean_ptr_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; lean_object* v___y_1582_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_a_1580_);
lean_dec_ref_known(v___x_1579_, 1);
v___x_1587_ = lean_unsigned_to_nat(1u);
v___x_1588_ = lean_mk_empty_array_with_capacity(v___x_1587_);
v___x_1589_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1));
v___x_1590_ = lean_unsigned_to_nat(2u);
v___x_1591_ = lean_mk_empty_array_with_capacity(v___x_1590_);
v___x_1592_ = lean_array_push(v___x_1591_, v___y_1573_);
v___x_1593_ = lean_array_push(v___x_1592_, v___x_1589_);
v___x_1594_ = l_Lean_Doc_joinInlines(v___x_1593_);
lean_dec_ref(v___x_1593_);
v___x_1595_ = lean_array_get_size(v_desc_1571_);
lean_dec_ref(v_desc_1571_);
v___x_1596_ = lean_nat_dec_le(v___x_1595_, v___x_1587_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1597_ = lean_array_push(v___x_1588_, v___x_1594_);
v___x_1598_ = l_Array_append___redArg(v___x_1597_, v_a_1580_);
lean_dec(v_a_1580_);
v___x_1599_ = l_Lean_Doc_joinBlocks(v___x_1598_);
lean_dec_ref(v___x_1598_);
v___y_1582_ = v___x_1599_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
lean_dec_ref(v___x_1588_);
v___x_1600_ = l_Lean_Doc_joinBlocks(v_a_1580_);
lean_dec(v_a_1580_);
v___x_1601_ = l_Array_append___redArg(v___x_1594_, v___x_1600_);
lean_dec_ref(v___x_1600_);
v___y_1582_ = v___x_1601_;
goto v___jp_1581_;
}
v___jp_1581_:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; uint8_t v_tag_1586_; 
v___x_1583_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_1584_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_1585_ = l_Lean_Doc_prefixListLines(v___x_1583_, v___x_1584_, v___y_1582_);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1585_, v_tag_1586_};
return _res;
}
}
else
{
lean_object* v_a_1602_; uint8_t v_tag_1603_; 
lean_dec(v___y_1573_);
lean_dec_ref(v_desc_1571_);
v_a_1602_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1579_, 1);
v_tag_1603_ = 1;
struct lean_results_1 _res = {v_a_1602_, v_tag_1603_};
return _res;
}
}
else
{
lean_dec_ref(v_desc_1571_);
lean_dec_ref(v___x_1563_);
lean_dec_ref(v_inst_1562_);
lean_dec_ref(v_inst_1561_);
struct lean_results_1 _res = {v___y_1573_, v___y_1574_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed(lean_object* v_inst_1604_, lean_object* v_inst_1605_, lean_object* v___x_1606_, lean_object* v_item_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
lean_object* v_res_1612_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(v_inst_1604_, v_inst_1605_, v___x_1606_, v_item_1607_, v___y_1608_, v___y_1609_, v___y_1610_);
v_res_1612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1612_, 0, _res.v0);
}
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v___y_1608_);
return v_res_1612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(lean_object* v_inst_1614_, lean_object* v_inst_1615_, lean_object* v_x_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v___x_1621_; lean_object* v_toApplicative_1622_; lean_object* v_toFunctor_1623_; lean_object* v_toSeq_1624_; lean_object* v_toSeqLeft_1625_; lean_object* v_toSeqRight_1626_; lean_object* v___f_1627_; lean_object* v___f_1628_; lean_object* v___f_1629_; lean_object* v___f_1630_; lean_object* v___x_1631_; lean_object* v___f_1632_; lean_object* v___f_1633_; lean_object* v___f_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1621_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1622_ = lean_ctor_get(v___x_1621_, 0);
v_toFunctor_1623_ = lean_ctor_get(v_toApplicative_1622_, 0);
v_toSeq_1624_ = lean_ctor_get(v_toApplicative_1622_, 2);
v_toSeqLeft_1625_ = lean_ctor_get(v_toApplicative_1622_, 3);
v_toSeqRight_1626_ = lean_ctor_get(v_toApplicative_1622_, 4);
v___f_1627_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1628_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1623_, 2);
v___f_1629_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1629_, 0, v_toFunctor_1623_);
v___f_1630_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1630_, 0, v_toFunctor_1623_);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___f_1629_);
lean_ctor_set(v___x_1631_, 1, v___f_1630_);
lean_inc(v_toSeqRight_1626_);
v___f_1632_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1632_, 0, v_toSeqRight_1626_);
lean_inc(v_toSeqLeft_1625_);
v___f_1633_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1633_, 0, v_toSeqLeft_1625_);
lean_inc(v_toSeq_1624_);
v___f_1634_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1634_, 0, v_toSeq_1624_);
v___x_1635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1631_);
lean_ctor_set(v___x_1635_, 1, v___f_1627_);
lean_ctor_set(v___x_1635_, 2, v___f_1634_);
lean_ctor_set(v___x_1635_, 3, v___f_1633_);
lean_ctor_set(v___x_1635_, 4, v___f_1632_);
v___x_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1635_);
lean_ctor_set(v___x_1636_, 1, v___f_1628_);
v___x_1637_ = l_StateRefT_x27_instMonad___redArg(v___x_1636_);
switch(lean_ptr_tag(v_x_1616_))
{
case 0:
{
lean_object* v_contents_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1648_; 
lean_dec_ref(v___x_1637_);
lean_dec_ref(v_inst_1615_);
v_contents_1638_ = lean_ctor_get(v_x_1616_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_x_1616_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1640_ = v_x_1616_;
v_isShared_1641_ = v_isSharedCheck_1648_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_contents_1638_);
lean_dec(v_x_1616_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1648_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1642_; lean_object* v___x_1644_; 
v___x_1642_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
if (v_isShared_1641_ == 0)
{
lean_ctor_set_tag(v___x_1640_, 9);
v___x_1644_ = v___x_1640_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_contents_1638_);
v___x_1644_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1614_, v___x_1642_, v___x_1644_, v_a_1617_, v_a_1618_, v_a_1619_);
}
}
}
case 1:
{
lean_object* v_content_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; uint8_t v_tag_1652_; 
lean_dec_ref(v___x_1637_);
lean_dec_ref(v_inst_1615_);
lean_dec_ref(v_inst_1614_);
v_content_1649_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_content_1649_);
lean_dec_ref_known(v_x_1616_, 1);
v___x_1650_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1651_ = l_Lean_Doc_codeBlockLines(v_content_1649_, v___x_1650_);
v_tag_1652_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1652_};
return _res;
}
case 2:
{
lean_object* v_items_1653_; lean_object* v___f_1654_; size_t v_sz_1655_; size_t v___x_1656_; lean_object* v___x_1875__overap_1657_; lean_object* v___x_1658_; 
v_items_1653_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_items_1653_);
lean_dec_ref_known(v_x_1616_, 1);
lean_inc_ref(v___x_1637_);
v___f_1654_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1654_, 0, v_inst_1614_);
lean_closure_set(v___f_1654_, 1, v_inst_1615_);
lean_closure_set(v___f_1654_, 2, v___x_1637_);
v_sz_1655_ = lean_array_size(v_items_1653_);
v___x_1656_ = ((size_t)0ULL);
v___x_1875__overap_1657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v___f_1654_, v_sz_1655_, v___x_1656_, v_items_1653_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1658_ = lean_apply_4(v___x_1875__overap_1657_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
if (lean_ptr_tag(v___x_1658_) == 0)
{
lean_object* v_a_1659_; lean_object* v___x_1660_; uint8_t v_tag_1661_; 
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_a_1659_);
lean_dec_ref_known(v___x_1658_, 1);
v___x_1660_ = l_Lean_Doc_joinBlocks(v_a_1659_);
lean_dec(v_a_1659_);
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
else
{
lean_object* v_a_1662_; uint8_t v_tag_1663_; 
v_a_1662_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_a_1662_);
lean_dec_ref_known(v___x_1658_, 1);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v_a_1662_, v_tag_1663_};
return _res;
}
}
case 3:
{
lean_object* v_start_1664_; lean_object* v_items_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1689_; 
v_start_1664_ = lean_ctor_get(v_x_1616_, 0);
v_items_1665_ = lean_ctor_get(v_x_1616_, 1);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_x_1616_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1667_ = v_x_1616_;
v_isShared_1668_ = v_isSharedCheck_1689_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_items_1665_);
lean_inc(v_start_1664_);
lean_dec(v_x_1616_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1689_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v_out_1669_; lean_object* v___x_1670_; lean_object* v___f_1671_; lean_object* v___y_1673_; lean_object* v___x_1687_; uint8_t v___x_1688_; 
v_out_1669_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1670_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v___x_1637_);
v___f_1671_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1671_, 0, v_inst_1614_);
lean_closure_set(v___f_1671_, 1, v_inst_1615_);
lean_closure_set(v___f_1671_, 2, v___x_1637_);
lean_closure_set(v___f_1671_, 3, v___x_1670_);
v___x_1687_ = l_Int_toNat(v_start_1664_);
lean_dec(v_start_1664_);
v___x_1688_ = lean_nat_dec_le(v___x_1670_, v___x_1687_);
if (v___x_1688_ == 0)
{
lean_dec(v___x_1687_);
v___y_1673_ = v___x_1670_;
goto v___jp_1672_;
}
else
{
v___y_1673_ = v___x_1687_;
goto v___jp_1672_;
}
v___jp_1672_:
{
lean_object* v___x_1675_; 
if (v_isShared_1668_ == 0)
{
lean_ctor_set_tag(v___x_1667_, 0);
lean_ctor_set(v___x_1667_, 1, v___y_1673_);
lean_ctor_set(v___x_1667_, 0, v_out_1669_);
v___x_1675_ = v___x_1667_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_out_1669_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v___y_1673_);
v___x_1675_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
size_t v_sz_1676_; size_t v___x_1677_; lean_object* v___x_1691__overap_1678_; lean_object* v___x_1679_; 
v_sz_1676_ = lean_array_size(v_items_1665_);
v___x_1677_ = ((size_t)0ULL);
v___x_1691__overap_1678_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v_items_1665_, v___f_1671_, v_sz_1676_, v___x_1677_, v___x_1675_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1679_ = lean_apply_4(v___x_1691__overap_1678_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
if (lean_ptr_tag(v___x_1679_) == 0)
{
lean_object* v_a_1680_; lean_object* v_fst_1681_; lean_object* v___x_1682_; uint8_t v_tag_1683_; 
v_a_1680_ = lean_ctor_get(v___x_1679_, 0);
lean_inc(v_a_1680_);
lean_dec_ref_known(v___x_1679_, 1);
v_fst_1681_ = lean_ctor_get(v_a_1680_, 0);
lean_inc(v_fst_1681_);
lean_dec(v_a_1680_);
v___x_1682_ = l_Lean_Doc_joinBlocks(v_fst_1681_);
lean_dec(v_fst_1681_);
v_tag_1683_ = 0;
struct lean_results_1 _res = {v___x_1682_, v_tag_1683_};
return _res;
}
else
{
lean_object* v_a_1684_; uint8_t v_tag_1685_; 
v_a_1684_ = lean_ctor_get(v___x_1679_, 0);
lean_inc(v_a_1684_);
lean_dec_ref_known(v___x_1679_, 1);
v_tag_1685_ = 1;
struct lean_results_1 _res = {v_a_1684_, v_tag_1685_};
return _res;
}
}
}
}
}
case 4:
{
lean_object* v_items_1690_; lean_object* v___f_1691_; size_t v_sz_1692_; size_t v___x_1693_; lean_object* v___x_1881__overap_1694_; lean_object* v___x_1695_; 
v_items_1690_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_items_1690_);
lean_dec_ref_known(v_x_1616_, 1);
lean_inc_ref(v___x_1637_);
v___f_1691_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed), 8, 3);
lean_closure_set(v___f_1691_, 0, v_inst_1614_);
lean_closure_set(v___f_1691_, 1, v_inst_1615_);
lean_closure_set(v___f_1691_, 2, v___x_1637_);
v_sz_1692_ = lean_array_size(v_items_1690_);
v___x_1693_ = ((size_t)0ULL);
v___x_1881__overap_1694_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v___f_1691_, v_sz_1692_, v___x_1693_, v_items_1690_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1695_ = lean_apply_4(v___x_1881__overap_1694_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
if (lean_ptr_tag(v___x_1695_) == 0)
{
lean_object* v_a_1696_; lean_object* v___x_1697_; uint8_t v_tag_1698_; 
v_a_1696_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_a_1696_);
lean_dec_ref_known(v___x_1695_, 1);
v___x_1697_ = l_Lean_Doc_joinBlocks(v_a_1696_);
lean_dec(v_a_1696_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
else
{
lean_object* v_a_1699_; uint8_t v_tag_1700_; 
v_a_1699_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_a_1699_);
lean_dec_ref_known(v___x_1695_, 1);
v_tag_1700_ = 1;
struct lean_results_1 _res = {v_a_1699_, v_tag_1700_};
return _res;
}
}
case 5:
{
lean_object* v_items_1701_; lean_object* v___x_1702_; size_t v_sz_1703_; size_t v___x_1704_; lean_object* v___x_1884__overap_1705_; lean_object* v___x_1706_; 
v_items_1701_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_items_1701_);
lean_dec_ref_known(v_x_1616_, 1);
v___x_1702_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1702_, 0, v_inst_1614_);
lean_closure_set(v___x_1702_, 1, v_inst_1615_);
v_sz_1703_ = lean_array_size(v_items_1701_);
v___x_1704_ = ((size_t)0ULL);
v___x_1884__overap_1705_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v___x_1702_, v_sz_1703_, v___x_1704_, v_items_1701_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1706_ = lean_apply_4(v___x_1884__overap_1705_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
if (lean_ptr_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v_tag_1711_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
lean_inc(v_a_1707_);
lean_dec_ref_known(v___x_1706_, 1);
v___x_1708_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0));
v___x_1709_ = l_Lean_Doc_joinBlocks(v_a_1707_);
lean_dec(v_a_1707_);
v___x_1710_ = l_Lean_Doc_prefixLines(v___x_1708_, v___x_1709_);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v___x_1710_, v_tag_1711_};
return _res;
}
else
{
lean_object* v_a_1712_; uint8_t v_tag_1713_; 
v_a_1712_ = lean_ctor_get(v___x_1706_, 0);
lean_inc(v_a_1712_);
lean_dec_ref_known(v___x_1706_, 1);
v_tag_1713_ = 1;
struct lean_results_1 _res = {v_a_1712_, v_tag_1713_};
return _res;
}
}
case 6:
{
lean_object* v_content_1714_; lean_object* v___x_1715_; size_t v_sz_1716_; size_t v___x_1717_; lean_object* v___x_1887__overap_1718_; lean_object* v___x_1719_; 
v_content_1714_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_content_1714_);
lean_dec_ref_known(v_x_1616_, 1);
v___x_1715_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1715_, 0, v_inst_1614_);
lean_closure_set(v___x_1715_, 1, v_inst_1615_);
v_sz_1716_ = lean_array_size(v_content_1714_);
v___x_1717_ = ((size_t)0ULL);
v___x_1887__overap_1718_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v___x_1715_, v_sz_1716_, v___x_1717_, v_content_1714_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1719_ = lean_apply_4(v___x_1887__overap_1718_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
if (lean_ptr_tag(v___x_1719_) == 0)
{
lean_object* v_a_1720_; lean_object* v___x_1721_; uint8_t v_tag_1722_; 
v_a_1720_ = lean_ctor_get(v___x_1719_, 0);
lean_inc(v_a_1720_);
lean_dec_ref_known(v___x_1719_, 1);
v___x_1721_ = l_Lean_Doc_joinBlocks(v_a_1720_);
lean_dec(v_a_1720_);
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
else
{
lean_object* v_a_1723_; uint8_t v_tag_1724_; 
v_a_1723_ = lean_ctor_get(v___x_1719_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1719_, 1);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v_a_1723_, v_tag_1724_};
return _res;
}
}
case 7:
{
lean_object* v_container_1725_; lean_object* v_content_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
lean_dec_ref(v___x_1637_);
v_container_1725_ = lean_ctor_get(v_x_1616_, 0);
lean_inc(v_container_1725_);
v_content_1726_ = lean_ctor_get(v_x_1616_, 1);
lean_inc_ref(v_content_1726_);
lean_dec_ref_known(v_x_1616_, 2);
v___x_1727_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
lean_inc_ref(v_inst_1614_);
v___x_1728_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed), 8, 3);
lean_closure_set(v___x_1728_, 0, lean_box(0));
lean_closure_set(v___x_1728_, 1, v_inst_1614_);
lean_closure_set(v___x_1728_, 2, v___x_1727_);
lean_inc_ref(v_inst_1615_);
v___x_1729_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1729_, 0, v_inst_1614_);
lean_closure_set(v___x_1729_, 1, v_inst_1615_);
lean_inc(v_a_1619_);
lean_inc_ref(v_a_1618_);
lean_inc(v_a_1617_);
v___x_1730_ = lean_apply_8(v_inst_1615_, v___x_1728_, v___x_1729_, v_container_1725_, v_content_1726_, v_a_1617_, v_a_1618_, v_a_1619_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1730_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1730_);
lean_dec_ref(v___x_1730_);
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed(lean_object* v_inst_1731_, lean_object* v_inst_1732_, lean_object* v_x_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1731_, v_inst_1732_, v_x_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v_a_1736_);
lean_dec_ref(v_a_1735_);
lean_dec(v_a_1734_);
return v_res_1738_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(lean_object* v_inst_1739_, lean_object* v_inst_1740_, lean_object* v___x_1741_, lean_object* v_item_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v___x_1747_; size_t v_sz_1748_; size_t v___x_1749_; lean_object* v___x_1919__overap_1750_; lean_object* v___x_1751_; 
v___x_1747_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1747_, 0, v_inst_1739_);
lean_closure_set(v___x_1747_, 1, v_inst_1740_);
v_sz_1748_ = lean_array_size(v_item_1742_);
v___x_1749_ = ((size_t)0ULL);
v___x_1919__overap_1750_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1741_, v___x_1747_, v_sz_1748_, v___x_1749_, v_item_1742_);
lean_inc(v___y_1745_);
lean_inc_ref(v___y_1744_);
lean_inc(v___y_1743_);
v___x_1751_ = lean_apply_4(v___x_1919__overap_1750_, v___y_1743_, v___y_1744_, v___y_1745_, lean_box(0));
if (lean_ptr_tag(v___x_1751_) == 0)
{
lean_object* v_a_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; uint8_t v_tag_1757_; 
v_a_1752_ = lean_ctor_get(v___x_1751_, 0);
lean_inc(v_a_1752_);
lean_dec_ref_known(v___x_1751_, 1);
v___x_1753_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_1754_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_1755_ = l_Lean_Doc_joinBlocks(v_a_1752_);
lean_dec(v_a_1752_);
v___x_1756_ = l_Lean_Doc_prefixListLines(v___x_1753_, v___x_1754_, v___x_1755_);
v_tag_1757_ = 0;
struct lean_results_1 _res = {v___x_1756_, v_tag_1757_};
return _res;
}
else
{
lean_object* v_a_1758_; uint8_t v_tag_1759_; 
v_a_1758_ = lean_ctor_get(v___x_1751_, 0);
lean_inc(v_a_1758_);
lean_dec_ref_known(v___x_1751_, 1);
v_tag_1759_ = 1;
struct lean_results_1 _res = {v_a_1758_, v_tag_1759_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(lean_object* v_i_1760_, lean_object* v_b_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_x_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1762_, v_inst_1763_, v_x_1764_, v_a_1765_, v_a_1766_, v_a_1767_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___boxed(lean_object* v_i_1771_, lean_object* v_b_1772_, lean_object* v_inst_1773_, lean_object* v_inst_1774_, lean_object* v_x_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_res_1780_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(v_i_1771_, v_b_1772_, v_inst_1773_, v_inst_1774_, v_x_1775_, v_a_1776_, v_a_1777_, v_a_1778_);
v_res_1780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1780_, 0, _res.v0);
}
lean_dec(v_a_1778_);
lean_dec_ref(v_a_1777_);
lean_dec(v_a_1776_);
return v_res_1780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(lean_object* v_inst_1781_, lean_object* v_inst_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1781_, v_inst_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg___boxed(lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_){
_start:
{
lean_object* v_res_1797_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(v_inst_1790_, v_inst_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_);
v_res_1797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1797_, 0, _res.v0);
}
lean_dec(v_a_1795_);
lean_dec_ref(v_a_1794_);
lean_dec(v_a_1793_);
return v_res_1797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(lean_object* v_i_1798_, lean_object* v_b_1799_, lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1800_, v_inst_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed(lean_object* v_i_1809_, lean_object* v_b_1810_, lean_object* v_inst_1811_, lean_object* v_inst_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v_res_1818_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(v_i_1809_, v_b_1810_, v_inst_1811_, v_inst_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_);
v_res_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1818_, 0, _res.v0);
}
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
lean_dec(v_a_1814_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___redArg(lean_object* v_inst_1819_, lean_object* v_inst_1820_){
_start:
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_1821_, 0, lean_box(0));
lean_closure_set(v___x_1821_, 1, lean_box(0));
lean_closure_set(v___x_1821_, 2, v_inst_1819_);
lean_closure_set(v___x_1821_, 3, v_inst_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock(lean_object* v_i_1822_, lean_object* v_b_1823_, lean_object* v_inst_1824_, lean_object* v_inst_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_1826_, 0, lean_box(0));
lean_closure_set(v___x_1826_, 1, lean_box(0));
lean_closure_set(v___x_1826_, 2, v_inst_1824_);
lean_closure_set(v___x_1826_, 3, v_inst_1825_);
return v___x_1826_;
}
}
static lean_object* _init_l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = 35;
v___x_1828_ = lean_box_uint32(v___x_1827_);
return v___x_1828_;
}
}
static lean_object* _init_l_Lean_Doc_partMarkdown___redArg___closed__0(void){
_start:
{
lean_object* v___x_1829_; lean_object* v___f_1830_; 
v___x_1829_ = l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1;
v___f_1830_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1830_, 0, v___x_1829_);
return v___f_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___boxed(lean_object* v_inst_1831_, lean_object* v_inst_1832_, lean_object* v_level_1833_, lean_object* v_part_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v_res_1839_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___redArg(v_inst_1831_, v_inst_1832_, v_level_1833_, v_part_1834_, v_a_1835_, v_a_1836_, v_a_1837_);
v_res_1839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1839_, 0, _res.v0);
}
lean_dec(v_a_1837_);
lean_dec_ref(v_a_1836_);
lean_dec(v_a_1835_);
lean_dec(v_level_1833_);
return v_res_1839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___redArg(lean_object* v_inst_1840_, lean_object* v_inst_1841_, lean_object* v_level_1842_, lean_object* v_part_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v___x_1848_; lean_object* v_toApplicative_1849_; lean_object* v_toFunctor_1850_; lean_object* v_toSeq_1851_; lean_object* v_toSeqLeft_1852_; lean_object* v_toSeqRight_1853_; lean_object* v___f_1854_; lean_object* v___f_1855_; lean_object* v___f_1856_; lean_object* v___f_1857_; lean_object* v___x_1858_; lean_object* v___f_1859_; lean_object* v___f_1860_; lean_object* v___f_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v_title_1865_; lean_object* v_content_1866_; lean_object* v_subParts_1867_; lean_object* v___x_1868_; size_t v_sz_1869_; size_t v___x_1870_; lean_object* v___x_590__overap_1871_; lean_object* v___x_1872_; 
v___x_1848_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1849_ = lean_ctor_get(v___x_1848_, 0);
v_toFunctor_1850_ = lean_ctor_get(v_toApplicative_1849_, 0);
v_toSeq_1851_ = lean_ctor_get(v_toApplicative_1849_, 2);
v_toSeqLeft_1852_ = lean_ctor_get(v_toApplicative_1849_, 3);
v_toSeqRight_1853_ = lean_ctor_get(v_toApplicative_1849_, 4);
v___f_1854_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1855_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1850_, 2);
v___f_1856_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1856_, 0, v_toFunctor_1850_);
v___f_1857_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1857_, 0, v_toFunctor_1850_);
v___x_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___f_1856_);
lean_ctor_set(v___x_1858_, 1, v___f_1857_);
lean_inc(v_toSeqRight_1853_);
v___f_1859_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1859_, 0, v_toSeqRight_1853_);
lean_inc(v_toSeqLeft_1852_);
v___f_1860_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1860_, 0, v_toSeqLeft_1852_);
lean_inc(v_toSeq_1851_);
v___f_1861_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1861_, 0, v_toSeq_1851_);
v___x_1862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1858_);
lean_ctor_set(v___x_1862_, 1, v___f_1854_);
lean_ctor_set(v___x_1862_, 2, v___f_1861_);
lean_ctor_set(v___x_1862_, 3, v___f_1860_);
lean_ctor_set(v___x_1862_, 4, v___f_1859_);
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v___f_1855_);
v___x_1864_ = l_StateRefT_x27_instMonad___redArg(v___x_1863_);
v_title_1865_ = lean_ctor_get(v_part_1843_, 0);
lean_inc_ref(v_title_1865_);
v_content_1866_ = lean_ctor_get(v_part_1843_, 3);
lean_inc_ref(v_content_1866_);
v_subParts_1867_ = lean_ctor_get(v_part_1843_, 4);
lean_inc_ref(v_subParts_1867_);
lean_dec_ref(v_part_1843_);
lean_inc_ref(v_inst_1840_);
v___x_1868_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_1868_, 0, lean_box(0));
lean_closure_set(v___x_1868_, 1, v_inst_1840_);
v_sz_1869_ = lean_array_size(v_title_1865_);
v___x_1870_ = ((size_t)0ULL);
lean_inc_ref(v___x_1864_);
v___x_590__overap_1871_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1864_, v___x_1868_, v_sz_1869_, v___x_1870_, v_title_1865_);
lean_inc(v_a_1846_);
lean_inc_ref(v_a_1845_);
lean_inc(v_a_1844_);
v___x_1872_ = lean_apply_4(v___x_590__overap_1871_, v_a_1844_, v_a_1845_, v_a_1846_, lean_box(0));
if (lean_ptr_tag(v___x_1872_) == 0)
{
lean_object* v_a_1873_; lean_object* v___x_1874_; lean_object* v___f_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; size_t v_sz_1887_; lean_object* v___x_593__overap_1888_; lean_object* v___x_1889_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___x_1872_, 1);
v___x_1874_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___f_1875_ = lean_obj_once(&l_Lean_Doc_partMarkdown___redArg___closed__0, &l_Lean_Doc_partMarkdown___redArg___closed__0_once, _init_l_Lean_Doc_partMarkdown___redArg___closed__0);
v___x_1876_ = lean_unsigned_to_nat(1u);
v___x_1877_ = lean_nat_add(v_level_1842_, v___x_1876_);
lean_inc(v___x_1877_);
v___x_1878_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_1875_, v___x_1877_, v___x_1874_);
v___x_1879_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_1880_ = lean_string_append(v___x_1878_, v___x_1879_);
v___x_1881_ = lean_mk_empty_array_with_capacity(v___x_1876_);
lean_inc_ref_n(v___x_1881_, 2);
v___x_1882_ = lean_array_push(v___x_1881_, v___x_1880_);
v___x_1883_ = lean_array_push(v___x_1881_, v___x_1882_);
v___x_1884_ = l_Array_append___redArg(v___x_1883_, v_a_1873_);
lean_dec(v_a_1873_);
v___x_1885_ = l_Lean_Doc_joinInlines(v___x_1884_);
lean_dec_ref(v___x_1884_);
lean_inc_ref(v_inst_1841_);
lean_inc_ref(v_inst_1840_);
v___x_1886_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_1886_, 0, lean_box(0));
lean_closure_set(v___x_1886_, 1, lean_box(0));
lean_closure_set(v___x_1886_, 2, v_inst_1840_);
lean_closure_set(v___x_1886_, 3, v_inst_1841_);
v_sz_1887_ = lean_array_size(v_content_1866_);
lean_inc_ref(v___x_1864_);
v___x_593__overap_1888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1864_, v___x_1886_, v_sz_1887_, v___x_1870_, v_content_1866_);
lean_inc(v_a_1846_);
lean_inc_ref(v_a_1845_);
lean_inc(v_a_1844_);
v___x_1889_ = lean_apply_4(v___x_593__overap_1888_, v_a_1844_, v_a_1845_, v_a_1846_, lean_box(0));
if (lean_ptr_tag(v___x_1889_) == 0)
{
lean_object* v_a_1890_; lean_object* v___x_1891_; size_t v_sz_1892_; lean_object* v___x_596__overap_1893_; lean_object* v___x_1894_; 
v_a_1890_ = lean_ctor_get(v___x_1889_, 0);
lean_inc(v_a_1890_);
lean_dec_ref_known(v___x_1889_, 1);
v___x_1891_ = lean_alloc_closure((void*)(l_Lean_Doc_partMarkdown___redArg___boxed), 8, 3);
lean_closure_set(v___x_1891_, 0, v_inst_1840_);
lean_closure_set(v___x_1891_, 1, v_inst_1841_);
lean_closure_set(v___x_1891_, 2, v___x_1877_);
v_sz_1892_ = lean_array_size(v_subParts_1867_);
v___x_596__overap_1893_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1864_, v___x_1891_, v_sz_1892_, v___x_1870_, v_subParts_1867_);
lean_inc(v_a_1846_);
lean_inc_ref(v_a_1845_);
lean_inc(v_a_1844_);
v___x_1894_ = lean_apply_4(v___x_596__overap_1893_, v_a_1844_, v_a_1845_, v_a_1846_, lean_box(0));
if (lean_ptr_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; uint8_t v_tag_1900_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1895_);
lean_dec_ref_known(v___x_1894_, 1);
v___x_1896_ = lean_array_push(v___x_1881_, v___x_1885_);
v___x_1897_ = l_Array_append___redArg(v___x_1896_, v_a_1890_);
lean_dec(v_a_1890_);
v___x_1898_ = l_Array_append___redArg(v___x_1897_, v_a_1895_);
lean_dec(v_a_1895_);
v___x_1899_ = l_Lean_Doc_joinBlocks(v___x_1898_);
lean_dec_ref(v___x_1898_);
v_tag_1900_ = 0;
struct lean_results_1 _res = {v___x_1899_, v_tag_1900_};
return _res;
}
else
{
lean_object* v_a_1901_; uint8_t v_tag_1902_; 
lean_dec(v_a_1890_);
lean_dec_ref(v___x_1885_);
lean_dec_ref(v___x_1881_);
v_a_1901_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1901_);
lean_dec_ref_known(v___x_1894_, 1);
v_tag_1902_ = 1;
struct lean_results_1 _res = {v_a_1901_, v_tag_1902_};
return _res;
}
}
else
{
lean_object* v_a_1903_; uint8_t v_tag_1904_; 
lean_dec_ref(v___x_1885_);
lean_dec_ref(v___x_1881_);
lean_dec(v___x_1877_);
lean_dec_ref(v_subParts_1867_);
lean_dec_ref(v___x_1864_);
lean_dec_ref(v_inst_1841_);
lean_dec_ref(v_inst_1840_);
v_a_1903_ = lean_ctor_get(v___x_1889_, 0);
lean_inc(v_a_1903_);
lean_dec_ref_known(v___x_1889_, 1);
v_tag_1904_ = 1;
struct lean_results_1 _res = {v_a_1903_, v_tag_1904_};
return _res;
}
}
else
{
lean_object* v_a_1905_; uint8_t v_tag_1906_; 
lean_dec_ref(v_subParts_1867_);
lean_dec_ref(v_content_1866_);
lean_dec_ref(v___x_1864_);
lean_dec_ref(v_inst_1841_);
lean_dec_ref(v_inst_1840_);
v_a_1905_ = lean_ctor_get(v___x_1872_, 0);
lean_inc(v_a_1905_);
lean_dec_ref_known(v___x_1872_, 1);
v_tag_1906_ = 1;
struct lean_results_1 _res = {v_a_1905_, v_tag_1906_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown(lean_object* v_i_1907_, lean_object* v_b_1908_, lean_object* v_p_1909_, lean_object* v_inst_1910_, lean_object* v_inst_1911_, lean_object* v_level_1912_, lean_object* v_part_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
return l_Lean_Doc_partMarkdown___redArg(v_inst_1910_, v_inst_1911_, v_level_1912_, v_part_1913_, v_a_1914_, v_a_1915_, v_a_1916_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___boxed(lean_object* v_i_1920_, lean_object* v_b_1921_, lean_object* v_p_1922_, lean_object* v_inst_1923_, lean_object* v_inst_1924_, lean_object* v_level_1925_, lean_object* v_part_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
lean_object* v_res_1931_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown(v_i_1920_, v_b_1921_, v_p_1922_, v_inst_1923_, v_inst_1924_, v_level_1925_, v_part_1926_, v_a_1927_, v_a_1928_, v_a_1929_);
v_res_1931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1931_, 0, _res.v0);
}
lean_dec(v_a_1929_);
lean_dec_ref(v_a_1928_);
lean_dec(v_a_1927_);
lean_dec(v_level_1925_);
return v_res_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(lean_object* v_inst_1932_, lean_object* v_inst_1933_, lean_object* v_part_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_){
_start:
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_unsigned_to_nat(0u);
return l_Lean_Doc_partMarkdown___redArg(v_inst_1932_, v_inst_1933_, v___x_1939_, v_part_1934_, v___y_1935_, v___y_1936_, v___y_1937_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed(lean_object* v_inst_1942_, lean_object* v_inst_1943_, lean_object* v_part_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
lean_object* v_res_1949_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(v_inst_1942_, v_inst_1943_, v_part_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v_res_1949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1949_, 0, _res.v0);
}
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg(lean_object* v_inst_1950_, lean_object* v_inst_1951_){
_start:
{
lean_object* v___f_1952_; 
v___f_1952_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1952_, 0, v_inst_1950_);
lean_closure_set(v___f_1952_, 1, v_inst_1951_);
return v___f_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock(lean_object* v_i_1953_, lean_object* v_b_1954_, lean_object* v_p_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_){
_start:
{
lean_object* v___f_1958_; 
v___f_1958_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1958_, 0, v_inst_1956_);
lean_closure_set(v___f_1958_, 1, v_inst_1957_);
return v___f_1958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkInlineMdRenderer___redArg(lean_object* v_inst_1959_, lean_object* v_f_1960_, lean_object* v_go_1961_, lean_object* v_val_1962_, lean_object* v_content_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v___x_1968_; lean_object* v_toApplicative_1969_; lean_object* v_toFunctor_1970_; lean_object* v_toSeq_1971_; lean_object* v_toSeqLeft_1972_; lean_object* v_toSeqRight_1973_; lean_object* v___f_1974_; lean_object* v___f_1975_; lean_object* v___f_1976_; lean_object* v___f_1977_; lean_object* v___x_1978_; lean_object* v___f_1979_; lean_object* v___f_1980_; lean_object* v___f_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1968_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1969_ = lean_ctor_get(v___x_1968_, 0);
v_toFunctor_1970_ = lean_ctor_get(v_toApplicative_1969_, 0);
v_toSeq_1971_ = lean_ctor_get(v_toApplicative_1969_, 2);
v_toSeqLeft_1972_ = lean_ctor_get(v_toApplicative_1969_, 3);
v_toSeqRight_1973_ = lean_ctor_get(v_toApplicative_1969_, 4);
v___f_1974_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1975_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1970_, 2);
v___f_1976_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1976_, 0, v_toFunctor_1970_);
v___f_1977_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1977_, 0, v_toFunctor_1970_);
v___x_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1978_, 0, v___f_1976_);
lean_ctor_set(v___x_1978_, 1, v___f_1977_);
lean_inc(v_toSeqRight_1973_);
v___f_1979_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1979_, 0, v_toSeqRight_1973_);
lean_inc(v_toSeqLeft_1972_);
v___f_1980_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1980_, 0, v_toSeqLeft_1972_);
lean_inc(v_toSeq_1971_);
v___f_1981_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1981_, 0, v_toSeq_1971_);
v___x_1982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1978_);
lean_ctor_set(v___x_1982_, 1, v___f_1974_);
lean_ctor_set(v___x_1982_, 2, v___f_1981_);
lean_ctor_set(v___x_1982_, 3, v___f_1980_);
lean_ctor_set(v___x_1982_, 4, v___f_1979_);
v___x_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
lean_ctor_set(v___x_1983_, 1, v___f_1975_);
v___x_1984_ = l_StateRefT_x27_instMonad___redArg(v___x_1983_);
v___x_1985_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_val_1962_, v_inst_1959_);
if (!lean_is_scalar(v___x_1985_))
{
lean_object* v_val_1995_; lean_object* v___x_1996_; 
lean_dec_ref(v___x_1984_);
v_val_1995_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v___x_1985_, 1);
lean_inc(v_a_1966_);
lean_inc_ref(v_a_1965_);
lean_inc(v_a_1964_);
v___x_1996_ = lean_apply_7(v_f_1960_, v_go_1961_, v_val_1995_, v_content_1963_, v_a_1964_, v_a_1965_, v_a_1966_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1996_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1996_);
lean_dec_ref(v___x_1996_);
return _res;
}
else
{
size_t v_sz_1986_; size_t v___x_1987_; lean_object* v___x_174__overap_1988_; lean_object* v___x_1989_; 
lean_dec_ref(v_f_1960_);
v_sz_1986_ = lean_array_size(v_content_1963_);
v___x_1987_ = ((size_t)0ULL);
v___x_174__overap_1988_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1984_, v_go_1961_, v_sz_1986_, v___x_1987_, v_content_1963_);
lean_inc(v_a_1966_);
lean_inc_ref(v_a_1965_);
lean_inc(v_a_1964_);
v___x_1989_ = lean_apply_4(v___x_174__overap_1988_, v_a_1964_, v_a_1965_, v_a_1966_, lean_box(0));
if (lean_ptr_tag(v___x_1989_) == 0)
{
lean_object* v_a_1990_; lean_object* v___x_1991_; uint8_t v_tag_1992_; 
v_a_1990_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_a_1990_);
lean_dec_ref_known(v___x_1989_, 1);
v___x_1991_ = l_Lean_Doc_joinInlines(v_a_1990_);
lean_dec(v_a_1990_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1991_, v_tag_1992_};
return _res;
}
else
{
lean_object* v_a_1993_; uint8_t v_tag_1994_; 
v_a_1993_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_a_1993_);
lean_dec_ref_known(v___x_1989_, 1);
v_tag_1994_ = 1;
struct lean_results_1 _res = {v_a_1993_, v_tag_1994_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg___boxed(lean_object* v_inst_1997_, lean_object* v_f_1998_, lean_object* v_go_1999_, lean_object* v_val_2000_, lean_object* v_content_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_){
_start:
{
lean_object* v_res_2006_; 
{
struct lean_results_1 _res = l_Lean_Doc_mkInlineMdRenderer___redArg(v_inst_1997_, v_f_1998_, v_go_1999_, v_val_2000_, v_content_2001_, v_a_2002_, v_a_2003_, v_a_2004_);
v_res_2006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2006_, 0, _res.v0);
}
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
lean_dec(v_a_2002_);
lean_dec(v_val_2000_);
lean_dec(v_inst_1997_);
return v_res_2006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkInlineMdRenderer(lean_object* v_00_u03b1_2007_, lean_object* v_inst_2008_, lean_object* v_f_2009_, lean_object* v_go_2010_, lean_object* v_val_2011_, lean_object* v_content_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_){
_start:
{
return l_Lean_Doc_mkInlineMdRenderer___redArg(v_inst_2008_, v_f_2009_, v_go_2010_, v_val_2011_, v_content_2012_, v_a_2013_, v_a_2014_, v_a_2015_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___boxed(lean_object* v_00_u03b1_2019_, lean_object* v_inst_2020_, lean_object* v_f_2021_, lean_object* v_go_2022_, lean_object* v_val_2023_, lean_object* v_content_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v_res_2029_; 
{
struct lean_results_1 _res = l_Lean_Doc_mkInlineMdRenderer(v_00_u03b1_2019_, v_inst_2020_, v_f_2021_, v_go_2022_, v_val_2023_, v_content_2024_, v_a_2025_, v_a_2026_, v_a_2027_);
v_res_2029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2029_, 0, _res.v0);
}
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
lean_dec(v_a_2025_);
lean_dec(v_val_2023_);
lean_dec(v_inst_2020_);
return v_res_2029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkBlockMdRenderer___redArg(lean_object* v_inst_2030_, lean_object* v_f_2031_, lean_object* v_goI_2032_, lean_object* v_goB_2033_, lean_object* v_val_2034_, lean_object* v_content_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_){
_start:
{
lean_object* v___x_2040_; lean_object* v_toApplicative_2041_; lean_object* v_toFunctor_2042_; lean_object* v_toSeq_2043_; lean_object* v_toSeqLeft_2044_; lean_object* v_toSeqRight_2045_; lean_object* v___f_2046_; lean_object* v___f_2047_; lean_object* v___f_2048_; lean_object* v___f_2049_; lean_object* v___x_2050_; lean_object* v___f_2051_; lean_object* v___f_2052_; lean_object* v___f_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
v___x_2040_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2041_ = lean_ctor_get(v___x_2040_, 0);
v_toFunctor_2042_ = lean_ctor_get(v_toApplicative_2041_, 0);
v_toSeq_2043_ = lean_ctor_get(v_toApplicative_2041_, 2);
v_toSeqLeft_2044_ = lean_ctor_get(v_toApplicative_2041_, 3);
v_toSeqRight_2045_ = lean_ctor_get(v_toApplicative_2041_, 4);
v___f_2046_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2047_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2042_, 2);
v___f_2048_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2048_, 0, v_toFunctor_2042_);
v___f_2049_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2049_, 0, v_toFunctor_2042_);
v___x_2050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2050_, 0, v___f_2048_);
lean_ctor_set(v___x_2050_, 1, v___f_2049_);
lean_inc(v_toSeqRight_2045_);
v___f_2051_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2051_, 0, v_toSeqRight_2045_);
lean_inc(v_toSeqLeft_2044_);
v___f_2052_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2052_, 0, v_toSeqLeft_2044_);
lean_inc(v_toSeq_2043_);
v___f_2053_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2053_, 0, v_toSeq_2043_);
v___x_2054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2050_);
lean_ctor_set(v___x_2054_, 1, v___f_2046_);
lean_ctor_set(v___x_2054_, 2, v___f_2053_);
lean_ctor_set(v___x_2054_, 3, v___f_2052_);
lean_ctor_set(v___x_2054_, 4, v___f_2051_);
v___x_2055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2054_);
lean_ctor_set(v___x_2055_, 1, v___f_2047_);
v___x_2056_ = l_StateRefT_x27_instMonad___redArg(v___x_2055_);
v___x_2057_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_val_2034_, v_inst_2030_);
if (!lean_is_scalar(v___x_2057_))
{
lean_object* v_val_2067_; lean_object* v___x_2068_; 
lean_dec_ref(v___x_2056_);
v_val_2067_ = lean_ctor_get(v___x_2057_, 0);
lean_inc(v_val_2067_);
lean_dec_ref_known(v___x_2057_, 1);
lean_inc(v_a_2038_);
lean_inc_ref(v_a_2037_);
lean_inc(v_a_2036_);
v___x_2068_ = lean_apply_8(v_f_2031_, v_goI_2032_, v_goB_2033_, v_val_2067_, v_content_2035_, v_a_2036_, v_a_2037_, v_a_2038_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2068_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2068_);
lean_dec_ref(v___x_2068_);
return _res;
}
else
{
size_t v_sz_2058_; size_t v___x_2059_; lean_object* v___x_174__overap_2060_; lean_object* v___x_2061_; 
lean_dec_ref(v_goI_2032_);
lean_dec_ref(v_f_2031_);
v_sz_2058_ = lean_array_size(v_content_2035_);
v___x_2059_ = ((size_t)0ULL);
v___x_174__overap_2060_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2056_, v_goB_2033_, v_sz_2058_, v___x_2059_, v_content_2035_);
lean_inc(v_a_2038_);
lean_inc_ref(v_a_2037_);
lean_inc(v_a_2036_);
v___x_2061_ = lean_apply_4(v___x_174__overap_2060_, v_a_2036_, v_a_2037_, v_a_2038_, lean_box(0));
if (lean_ptr_tag(v___x_2061_) == 0)
{
lean_object* v_a_2062_; lean_object* v___x_2063_; uint8_t v_tag_2064_; 
v_a_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_a_2062_);
lean_dec_ref_known(v___x_2061_, 1);
v___x_2063_ = l_Lean_Doc_joinBlocks(v_a_2062_);
lean_dec(v_a_2062_);
v_tag_2064_ = 0;
struct lean_results_1 _res = {v___x_2063_, v_tag_2064_};
return _res;
}
else
{
lean_object* v_a_2065_; uint8_t v_tag_2066_; 
v_a_2065_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_a_2065_);
lean_dec_ref_known(v___x_2061_, 1);
v_tag_2066_ = 1;
struct lean_results_1 _res = {v_a_2065_, v_tag_2066_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg___boxed(lean_object* v_inst_2069_, lean_object* v_f_2070_, lean_object* v_goI_2071_, lean_object* v_goB_2072_, lean_object* v_val_2073_, lean_object* v_content_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_res_2079_; 
{
struct lean_results_1 _res = l_Lean_Doc_mkBlockMdRenderer___redArg(v_inst_2069_, v_f_2070_, v_goI_2071_, v_goB_2072_, v_val_2073_, v_content_2074_, v_a_2075_, v_a_2076_, v_a_2077_);
v_res_2079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2079_, 0, _res.v0);
}
lean_dec(v_a_2077_);
lean_dec_ref(v_a_2076_);
lean_dec(v_a_2075_);
lean_dec(v_val_2073_);
lean_dec(v_inst_2069_);
return v_res_2079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_mkBlockMdRenderer(lean_object* v_00_u03b1_2080_, lean_object* v_inst_2081_, lean_object* v_f_2082_, lean_object* v_goI_2083_, lean_object* v_goB_2084_, lean_object* v_val_2085_, lean_object* v_content_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_){
_start:
{
return l_Lean_Doc_mkBlockMdRenderer___redArg(v_inst_2081_, v_f_2082_, v_goI_2083_, v_goB_2084_, v_val_2085_, v_content_2086_, v_a_2087_, v_a_2088_, v_a_2089_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___boxed(lean_object* v_00_u03b1_2093_, lean_object* v_inst_2094_, lean_object* v_f_2095_, lean_object* v_goI_2096_, lean_object* v_goB_2097_, lean_object* v_val_2098_, lean_object* v_content_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v_res_2104_; 
{
struct lean_results_1 _res = l_Lean_Doc_mkBlockMdRenderer(v_00_u03b1_2093_, v_inst_2094_, v_f_2095_, v_goI_2096_, v_goB_2097_, v_val_2098_, v_content_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_a_2100_);
lean_dec(v_val_2098_);
lean_dec(v_inst_2094_);
return v_res_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(lean_object* v_as_2109_, size_t v_i_2110_, size_t v_stop_2111_, lean_object* v_b_2112_){
_start:
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_usize_dec_eq(v_i_2110_, v_stop_2111_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; lean_object* v_fst_2115_; lean_object* v_snd_2116_; lean_object* v___x_2117_; size_t v___x_2118_; size_t v___x_2119_; 
v___x_2114_ = lean_array_uget_borrowed(v_as_2109_, v_i_2110_);
v_fst_2115_ = lean_ctor_get(v___x_2114_, 0);
v_snd_2116_ = lean_ctor_get(v___x_2114_, 1);
lean_inc(v_snd_2116_);
lean_inc(v_fst_2115_);
v___x_2117_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2115_, v_snd_2116_, v_b_2112_);
v___x_2118_ = ((size_t)1ULL);
v___x_2119_ = lean_usize_add(v_i_2110_, v___x_2118_);
v_i_2110_ = v___x_2119_;
v_b_2112_ = v___x_2117_;
goto _start;
}
else
{
return v_b_2112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0___boxed(lean_object* v_as_2121_, lean_object* v_i_2122_, lean_object* v_stop_2123_, lean_object* v_b_2124_){
_start:
{
size_t v_i_boxed_2125_; size_t v_stop_boxed_2126_; lean_object* v_res_2127_; 
v_i_boxed_2125_ = lean_unbox_usize(v_i_2122_);
lean_dec(v_i_2122_);
v_stop_boxed_2126_ = lean_unbox_usize(v_stop_2123_);
lean_dec(v_stop_2123_);
v_res_2127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(v_as_2121_, v_i_boxed_2125_, v_stop_boxed_2126_, v_b_2124_);
lean_dec_ref(v_as_2121_);
return v_res_2127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(lean_object* v_as_2128_, size_t v_i_2129_, size_t v_stop_2130_, lean_object* v_b_2131_){
_start:
{
lean_object* v___y_2133_; uint8_t v___x_2137_; 
v___x_2137_ = lean_usize_dec_eq(v_i_2129_, v_stop_2130_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; uint8_t v___x_2141_; 
v___x_2138_ = lean_array_uget_borrowed(v_as_2128_, v_i_2129_);
v___x_2139_ = lean_unsigned_to_nat(0u);
v___x_2140_ = lean_array_get_size(v___x_2138_);
v___x_2141_ = lean_nat_dec_lt(v___x_2139_, v___x_2140_);
if (v___x_2141_ == 0)
{
v___y_2133_ = v_b_2131_;
goto v___jp_2132_;
}
else
{
size_t v___x_2142_; size_t v___x_2143_; lean_object* v___x_2144_; 
v___x_2142_ = ((size_t)0ULL);
v___x_2143_ = lean_usize_of_nat(v___x_2140_);
v___x_2144_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(v___x_2138_, v___x_2142_, v___x_2143_, v_b_2131_);
v___y_2133_ = v___x_2144_;
goto v___jp_2132_;
}
}
else
{
return v_b_2131_;
}
v___jp_2132_:
{
size_t v___x_2134_; size_t v___x_2135_; 
v___x_2134_ = ((size_t)1ULL);
v___x_2135_ = lean_usize_add(v_i_2129_, v___x_2134_);
v_i_2129_ = v___x_2135_;
v_b_2131_ = v___y_2133_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1___boxed(lean_object* v_as_2145_, lean_object* v_i_2146_, lean_object* v_stop_2147_, lean_object* v_b_2148_){
_start:
{
size_t v_i_boxed_2149_; size_t v_stop_boxed_2150_; lean_object* v_res_2151_; 
v_i_boxed_2149_ = lean_unbox_usize(v_i_2146_);
lean_dec(v_i_2146_);
v_stop_boxed_2150_ = lean_unbox_usize(v_stop_2147_);
lean_dec(v_stop_2147_);
v_res_2151_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(v_as_2145_, v_i_boxed_2149_, v_stop_boxed_2150_, v_b_2148_);
lean_dec_ref(v_as_2145_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(lean_object* v_init_2152_, lean_object* v_es_2153_){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; uint8_t v___x_2156_; 
v___x_2154_ = lean_unsigned_to_nat(0u);
v___x_2155_ = lean_array_get_size(v_es_2153_);
v___x_2156_ = lean_nat_dec_lt(v___x_2154_, v___x_2155_);
if (v___x_2156_ == 0)
{
return v_init_2152_;
}
else
{
size_t v___x_2157_; size_t v___x_2158_; lean_object* v___x_2159_; 
v___x_2157_ = ((size_t)0ULL);
v___x_2158_ = lean_usize_of_nat(v___x_2155_);
v___x_2159_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(v_es_2153_, v___x_2157_, v___x_2158_, v_init_2152_);
return v___x_2159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries___boxed(lean_object* v_init_2160_, lean_object* v_es_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(v_init_2160_, v_es_2161_);
lean_dec_ref(v_es_2161_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_2163_, lean_object* v_x_2164_){
_start:
{
if (!lean_is_scalar(v_x_2164_))
{
lean_object* v_k_2165_; lean_object* v_v_2166_; lean_object* v_l_2167_; lean_object* v_r_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v_k_2165_ = lean_ctor_get(v_x_2164_, 1);
v_v_2166_ = lean_ctor_get(v_x_2164_, 2);
v_l_2167_ = lean_ctor_get(v_x_2164_, 3);
v_r_2168_ = lean_ctor_get(v_x_2164_, 4);
v___x_2169_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2163_, v_l_2167_);
lean_inc(v_v_2166_);
lean_inc(v_k_2165_);
v___x_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2170_, 0, v_k_2165_);
lean_ctor_set(v___x_2170_, 1, v_v_2166_);
v___x_2171_ = lean_array_push(v___x_2169_, v___x_2170_);
v_init_2163_ = v___x_2171_;
v_x_2164_ = v_r_2168_;
goto _start;
}
else
{
return v_init_2163_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_2173_, lean_object* v_x_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2173_, v_x_2174_);
lean_dec(v_x_2174_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_s_2178_){
_start:
{
lean_object* v_current_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v_current_2179_ = lean_ctor_get(v_s_2178_, 1);
v___x_2180_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
v___x_2181_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v___x_2180_, v_current_2179_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_s_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_s_2182_);
lean_dec_ref(v_s_2182_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_x_2184_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = lean_box(0);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_x_2186_){
_start:
{
lean_object* v_res_2187_; 
v_res_2187_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_x_2186_);
lean_dec_ref(v_x_2186_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_x_2188_, lean_object* v_s_2189_){
_start:
{
lean_object* v_current_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v_current_2190_ = lean_ctor_get(v_s_2189_, 1);
v___x_2191_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
v___x_2192_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v___x_2191_, v_current_2190_);
lean_inc_ref_n(v___x_2192_, 2);
v___x_2193_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2192_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
lean_ctor_set(v___x_2193_, 2, v___x_2192_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_x_2194_, lean_object* v_s_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_x_2194_, v_s_2195_);
lean_dec_ref(v_s_2195_);
lean_dec_ref(v_x_2194_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_s_2197_, lean_object* v_x_2198_){
_start:
{
lean_object* v_fst_2199_; lean_object* v_snd_2200_; lean_object* v_imported_2201_; lean_object* v_current_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2210_; 
v_fst_2199_ = lean_ctor_get(v_x_2198_, 0);
lean_inc(v_fst_2199_);
v_snd_2200_ = lean_ctor_get(v_x_2198_, 1);
lean_inc(v_snd_2200_);
lean_dec_ref(v_x_2198_);
v_imported_2201_ = lean_ctor_get(v_s_2197_, 0);
v_current_2202_ = lean_ctor_get(v_s_2197_, 1);
v_isSharedCheck_2210_ = !lean_is_exclusive(v_s_2197_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2204_ = v_s_2197_;
v_isShared_2205_ = v_isSharedCheck_2210_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_current_2202_);
lean_inc(v_imported_2201_);
lean_dec(v_s_2197_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2210_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2206_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2199_, v_snd_2200_, v_current_2202_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 1, v___x_2206_);
v___x_2208_ = v___x_2204_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_imported_2201_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v___x_2211_, lean_object* v_es_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; uint8_t v_tag_2217_; 
lean_inc(v___x_2211_);
v___x_2215_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(v___x_2211_, v_es_2212_);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set(v___x_2216_, 1, v___x_2211_);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v___x_2216_, v_tag_2217_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v___x_2218_, lean_object* v_es_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v_res_2222_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v___x_2218_, v_es_2219_, v___y_2220_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec_ref(v___y_2220_);
lean_dec_ref(v_es_2219_);
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v___x_2223_){
_start:
{
uint8_t v_tag_2225_; 
v_tag_2225_ = 0;
struct lean_results_1 _res = {v___x_2223_, v_tag_2225_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v___x_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v_res_2228_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v___x_2226_);
v_res_2228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2228_, 0, _res.v0);
}
return v_res_2228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__11_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2258_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_a_2261_){
_start:
{
lean_object* v_res_2262_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_();
v_res_2262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2262_, 0, _res.v0);
}
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0(lean_object* v_init_2263_, lean_object* v_t_2264_){
_start:
{
lean_object* v___x_2265_; 
v___x_2265_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2263_, v_t_2264_);
return v___x_2265_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_2266_, lean_object* v_t_2267_){
_start:
{
lean_object* v_res_2268_; 
v_res_2268_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0(v_init_2266_, v_t_2267_);
lean_dec(v_t_2267_);
return v_res_2268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2288_; 
v___x_2288_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_));
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2288_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2____boxed(lean_object* v_a_2291_){
_start:
{
lean_object* v_res_2292_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_();
v_res_2292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2292_, 0, _res.v0);
}
return v_res_2292_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; uint8_t v_tag_2296_; 
v___x_2294_ = lean_box(1);
v___x_2295_ = lean_st_mk_ref(v___x_2294_);
v_tag_2296_ = 0;
struct lean_results_1 _res = {v___x_2295_, v_tag_2296_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2____boxed(lean_object* v_a_2297_){
_start:
{
lean_object* v_res_2298_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_();
v_res_2298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2298_, 0, _res.v0);
}
return v_res_2298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; uint8_t v_tag_2302_; 
v___x_2300_ = lean_box(1);
v___x_2301_ = lean_st_mk_ref(v___x_2300_);
v_tag_2302_ = 0;
struct lean_results_1 _res = {v___x_2301_, v_tag_2302_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2____boxed(lean_object* v_a_2303_){
_start:
{
lean_object* v_res_2304_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_();
v_res_2304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2304_, 0, _res.v0);
}
return v_res_2304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_addBuiltinInlineMdRenderer(lean_object* v_type_2305_, lean_object* v_r_2306_){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; uint8_t v_tag_2312_; 
v___x_2308_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
v___x_2309_ = lean_st_ref_take(v___x_2308_);
v___x_2310_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_type_2305_, v_r_2306_, v___x_2309_);
v___x_2311_ = lean_st_ref_put(v___x_2308_, v___x_2310_);
v_tag_2312_ = 0;
struct lean_results_1 _res = {v___x_2311_, v_tag_2312_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer___boxed(lean_object* v_type_2313_, lean_object* v_r_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v_res_2316_; 
{
struct lean_results_1 _res = l_Lean_Doc_addBuiltinInlineMdRenderer(v_type_2313_, v_r_2314_);
v_res_2316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2316_, 0, _res.v0);
}
return v_res_2316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_addBuiltinBlockMdRenderer(lean_object* v_type_2317_, lean_object* v_r_2318_){
_start:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; uint8_t v_tag_2324_; 
v___x_2320_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
v___x_2321_ = lean_st_ref_take(v___x_2320_);
v___x_2322_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_type_2317_, v_r_2318_, v___x_2321_);
v___x_2323_ = lean_st_ref_put(v___x_2320_, v___x_2322_);
v_tag_2324_ = 0;
struct lean_results_1 _res = {v___x_2323_, v_tag_2324_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinBlockMdRenderer___boxed(lean_object* v_type_2325_, lean_object* v_r_2326_, lean_object* v_a_2327_){
_start:
{
lean_object* v_res_2328_; 
{
struct lean_results_1 _res = l_Lean_Doc_addBuiltinBlockMdRenderer(v_type_2325_, v_r_2326_);
v_res_2328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2328_, 0, _res.v0);
}
return v_res_2328_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2329_; 
v___x_2329_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2329_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2330_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_2331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
return v___x_2331_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; 
v___x_2332_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_2333_ = lean_unsigned_to_nat(0u);
v___x_2334_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2333_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
lean_ctor_set(v___x_2334_, 2, v___x_2333_);
lean_ctor_set(v___x_2334_, 3, v___x_2333_);
lean_ctor_set(v___x_2334_, 4, v___x_2332_);
lean_ctor_set(v___x_2334_, 5, v___x_2332_);
lean_ctor_set(v___x_2334_, 6, v___x_2332_);
lean_ctor_set(v___x_2334_, 7, v___x_2332_);
lean_ctor_set(v___x_2334_, 8, v___x_2332_);
lean_ctor_set(v___x_2334_, 9, v___x_2332_);
lean_ctor_set(v___x_2334_, 10, v___x_2332_);
return v___x_2334_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2335_ = lean_unsigned_to_nat(32u);
v___x_2336_ = lean_mk_empty_array_with_capacity(v___x_2335_);
v___x_2337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2336_);
return v___x_2337_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2338_ = ((size_t)5ULL);
v___x_2339_ = lean_unsigned_to_nat(0u);
v___x_2340_ = lean_unsigned_to_nat(32u);
v___x_2341_ = lean_mk_empty_array_with_capacity(v___x_2340_);
v___x_2342_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_2343_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
lean_ctor_set(v___x_2343_, 1, v___x_2341_);
lean_ctor_set(v___x_2343_, 2, v___x_2339_);
lean_ctor_set(v___x_2343_, 3, v___x_2339_);
lean_ctor_set_usize(v___x_2343_, 4, v___x_2338_);
return v___x_2343_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2344_ = lean_box(1);
v___x_2345_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_2346_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_2347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
lean_ctor_set(v___x_2347_, 1, v___x_2345_);
lean_ctor_set(v___x_2347_, 2, v___x_2344_);
return v___x_2347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
lean_object* v___x_2352_; lean_object* v_toCold_2353_; lean_object* v_env_2354_; lean_object* v_options_2355_; uint8_t v___x_2356_; lean_object* v_env_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; uint8_t v_tag_2362_; 
v___x_2352_ = lean_st_ref_get(v___y_2350_);
v_toCold_2353_ = lean_ctor_get(v___y_2349_, 0);
v_env_2354_ = lean_ctor_get(v___x_2352_, 0);
lean_inc_ref(v_env_2354_);
lean_dec(v___x_2352_);
v_options_2355_ = lean_ctor_get(v_toCold_2353_, 2);
v___x_2356_ = 0;
v_env_2357_ = l_Lean_Environment_setRecordingDeps(v_env_2354_, v___x_2356_);
v___x_2358_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_2359_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_2355_);
v___x_2360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2360_, 0, v_env_2357_);
lean_ctor_set(v___x_2360_, 1, v___x_2358_);
lean_ctor_set(v___x_2360_, 2, v___x_2359_);
lean_ctor_set(v___x_2360_, 3, v_options_2355_);
v___x_2361_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2360_);
lean_ctor_set(v___x_2361_, 1, v_msgData_2348_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_){
_start:
{
lean_object* v_res_2367_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(v_msgData_2363_, v___y_2364_, v___y_2365_);
v_res_2367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2367_, 0, _res.v0);
}
lean_dec(v___y_2365_);
lean_dec_ref(v___y_2364_);
return v_res_2367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v_ref_2372_; lean_object* v___y_2373_; uint8_t v___y_2374_; lean_object* v___x_2375_; uint8_t v_tag_2376_; 
v_ref_2372_ = lean_ctor_get(v___y_2369_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_2368_, v___y_2369_, v___y_2370_);
v___y_2373_ = _res.v0;
v___y_2374_ = _res.v1;
}
lean_inc(v_ref_2372_);
v___x_2375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2375_, 0, v_ref_2372_);
lean_ctor_set(v___x_2375_, 1, v___y_2373_);
v_tag_2376_ = 1;
struct lean_results_1 _res = {v___x_2375_, v_tag_2376_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_){
_start:
{
lean_object* v_res_2381_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_2377_, v___y_2378_, v___y_2379_);
v_res_2381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2381_, 0, _res.v0);
}
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
return v_res_2381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(lean_object* v_x_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
if (lean_ptr_tag(v_x_2382_) == 0)
{
lean_object* v_a_2386_; lean_object* v___x_2387_; 
v_a_2386_ = lean_ctor_get(v_x_2382_, 0);
lean_inc(v_a_2386_);
lean_dec_ref_known(v_x_2382_, 1);
v___x_2387_ = l_Lean_stringToMessageData(v_a_2386_);
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v___x_2387_, v___y_2383_, v___y_2384_);
}
else
{
lean_object* v_a_2390_; uint8_t v_tag_2391_; 
v_a_2390_ = lean_ctor_get(v_x_2382_, 0);
lean_inc(v_a_2390_);
lean_dec_ref_known(v_x_2382_, 1);
v_tag_2391_ = 0;
struct lean_results_1 _res = {v_a_2390_, v_tag_2391_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg___boxed(lean_object* v_x_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_){
_start:
{
lean_object* v_res_2396_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v_x_2392_, v___y_2393_, v___y_2394_);
v_res_2396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2396_, 0, _res.v0);
}
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
return v_res_2396_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2397_ = lean_box(0);
v___x_2398_ = l_Lean_Elab_abortCommandExceptionId;
v___x_2399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2398_);
lean_ctor_set(v___x_2399_, 1, v___x_2397_);
return v___x_2399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_2401_; uint8_t v_tag_2402_; 
v___x_2401_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___x_2401_, v_tag_2402_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_2403_){
_start:
{
lean_object* v_res_2404_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
v_res_2404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2404_, 0, _res.v0);
}
return v_res_2404_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(lean_object* v_opts_2405_, lean_object* v_opt_2406_){
_start:
{
lean_object* v_name_2407_; lean_object* v_defValue_2408_; lean_object* v_map_2409_; lean_object* v___x_2410_; 
v_name_2407_ = lean_ctor_get(v_opt_2406_, 0);
v_defValue_2408_ = lean_ctor_get(v_opt_2406_, 1);
v_map_2409_ = lean_ctor_get(v_opts_2405_, 0);
v___x_2410_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2409_, v_name_2407_);
if (!lean_is_scalar(v___x_2410_))
{
lean_object* v_val_2412_; 
v_val_2412_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_val_2412_);
lean_dec_ref_known(v___x_2410_, 1);
if (lean_obj_tag(v_val_2412_) == 1)
{
uint8_t v_v_2413_; 
v_v_2413_ = lean_ctor_get_uint8(v_val_2412_, 0);
lean_dec_ref_known(v_val_2412_, 0);
return v_v_2413_;
}
else
{
uint8_t v___x_2414_; 
lean_dec(v_val_2412_);
v___x_2414_ = lean_unbox(v_defValue_2408_);
return v___x_2414_;
}
}
else
{
uint8_t v___x_2411_; 
v___x_2411_ = lean_unbox(v_defValue_2408_);
return v___x_2411_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_2415_, lean_object* v_opt_2416_){
_start:
{
uint8_t v_res_2417_; lean_object* v_r_2418_; 
v_res_2417_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(v_opts_2415_, v_opt_2416_);
lean_dec_ref(v_opt_2416_);
lean_dec_ref(v_opts_2415_);
v_r_2418_ = lean_box(v_res_2417_);
return v_r_2418_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2420_; lean_object* v___x_2421_; 
v___x_2420_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__0));
v___x_2421_ = l_Lean_stringToMessageData(v___x_2420_);
return v___x_2421_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2423_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__2));
v___x_2424_ = l_Lean_stringToMessageData(v___x_2423_);
return v___x_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(lean_object* v_constName_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_){
_start:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2429_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2426_);
v___x_2430_ = l_Lean_meta_restrict;
v___x_2431_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(v___x_2429_, v___x_2430_);
lean_dec_ref(v___x_2429_);
if (v___x_2431_ == 0)
{
lean_dec(v_constName_2425_);
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
}
else
{
lean_object* v___x_2434_; uint8_t v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___y_2440_; uint8_t v___y_2441_; uint8_t v_tag_2442_; 
v___x_2434_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1);
v___x_2435_ = 0;
v___x_2436_ = l_Lean_MessageData_ofConstName(v_constName_2425_, v___x_2435_);
v___x_2437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2434_);
lean_ctor_set(v___x_2437_, 1, v___x_2436_);
v___x_2438_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3);
v___x_2439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2437_);
lean_ctor_set(v___x_2439_, 1, v___x_2438_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v___x_2439_, v___y_2426_, v___y_2427_);
v___y_2440_ = _res.v0;
v___y_2441_ = _res.v1;
}
v_tag_2442_ = 1;
struct lean_results_1 _res = {v___y_2440_, v_tag_2442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___boxed(lean_object* v_constName_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_){
_start:
{
lean_object* v_res_2447_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2443_, v___y_2444_, v___y_2445_);
v_res_2447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2447_, 0, _res.v0);
}
lean_dec(v___y_2445_);
lean_dec_ref(v___y_2444_);
return v_res_2447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(lean_object* v_constName_2448_, uint8_t v_checkMeta_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_){
_start:
{
lean_object* v___x_2453_; lean_object* v_env_2454_; uint8_t v___x_2455_; 
v___x_2453_ = lean_st_ref_get(v___y_2451_);
v_env_2454_ = lean_ctor_get(v___x_2453_, 0);
lean_inc_ref(v_env_2454_);
lean_dec(v___x_2453_);
v___x_2455_ = lean_has_compile_error(v_env_2454_, v_constName_2448_);
lean_dec_ref(v_env_2454_);
if (v___x_2455_ == 0)
{
lean_object* v___x_2456_; lean_object* v_env_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2456_ = lean_st_ref_get(v___y_2451_);
v_env_2457_ = lean_ctor_get(v___x_2456_, 0);
lean_inc_ref(v_env_2457_);
lean_dec(v___x_2456_);
v___x_2458_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2450_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_2457_, v___x_2458_, v_constName_2448_, v_checkMeta_2449_);
v___x_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2459_, 0, _res.v0);
}
lean_dec(v_constName_2448_);
lean_dec_ref(v___x_2458_);
lean_dec_ref(v_env_2457_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v___x_2459_, v___y_2450_, v___y_2451_);
}
else
{
lean_object* v___y_2462_; uint8_t v___y_2463_; 
lean_inc(v_constName_2448_);
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2448_, v___y_2450_, v___y_2451_);
v___y_2462_ = _res.v0;
v___y_2463_ = _res.v1;
}
if (v___y_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v_env_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; 
lean_dec(v___y_2462_);
v___x_2464_ = lean_st_ref_get(v___y_2451_);
v_env_2465_ = lean_ctor_get(v___x_2464_, 0);
lean_inc_ref(v_env_2465_);
lean_dec(v___x_2464_);
v___x_2466_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2450_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_2465_, v___x_2466_, v_constName_2448_, v_checkMeta_2449_);
v___x_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2467_, 0, _res.v0);
}
lean_dec(v_constName_2448_);
lean_dec_ref(v___x_2466_);
lean_dec_ref(v_env_2465_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v___x_2467_, v___y_2450_, v___y_2451_);
}
else
{
uint8_t v_tag_2470_; 
lean_dec(v_constName_2448_);
v_tag_2470_ = 1;
struct lean_results_1 _res = {v___y_2462_, v_tag_2470_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg___boxed(lean_object* v_constName_2471_, lean_object* v_checkMeta_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
uint8_t v_checkMeta_boxed_2476_; lean_object* v_res_2477_; 
v_checkMeta_boxed_2476_ = lean_unbox(v_checkMeta_2472_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_constName_2471_, v_checkMeta_boxed_2476_, v___y_2473_, v___y_2474_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
return v_res_2477_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0(void){
_start:
{
lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2478_ = ((lean_object*)(l_Lean_Doc_instInhabitedMdRendererState_default));
v___x_2479_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2478_);
return v___x_2479_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(lean_object* v_type_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_){
_start:
{
lean_object* v___x_2484_; lean_object* v_val_2486_; lean_object* v_env_2493_; lean_object* v___x_2494_; lean_object* v_toEnvExtension_2495_; lean_object* v_asyncMode_2496_; lean_object* v___x_2497_; uint8_t v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v_state_2501_; lean_object* v_imported_2502_; lean_object* v_current_2503_; lean_object* v___x_2504_; 
v___x_2484_ = lean_st_ref_get(v_a_2482_);
v_env_2493_ = lean_ctor_get(v___x_2484_, 0);
lean_inc_ref(v_env_2493_);
lean_dec(v___x_2484_);
v___x_2494_ = l_Lean_Doc_docInlineMdExt;
v_toEnvExtension_2495_ = lean_ctor_get(v___x_2494_, 0);
v_asyncMode_2496_ = lean_ctor_get(v_toEnvExtension_2495_, 2);
v___x_2497_ = lean_box(0);
v___x_2498_ = 0;
v___x_2499_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0);
v___x_2500_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2499_, v_toEnvExtension_2495_, v_env_2493_, v_asyncMode_2496_, v___x_2497_, v___x_2498_);
lean_dec_ref(v_env_2493_);
v_state_2501_ = lean_ctor_get(v___x_2500_, 1);
lean_inc(v_state_2501_);
lean_dec(v___x_2500_);
v_imported_2502_ = lean_ctor_get(v_state_2501_, 0);
lean_inc(v_imported_2502_);
v_current_2503_ = lean_ctor_get(v_state_2501_, 1);
lean_inc(v_current_2503_);
lean_dec(v_state_2501_);
v___x_2504_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_current_2503_, v_type_2480_);
lean_dec(v_current_2503_);
if (!lean_is_scalar(v___x_2504_))
{
lean_object* v_val_2511_; 
lean_dec(v_imported_2502_);
v_val_2511_ = lean_ctor_get(v___x_2504_, 0);
lean_inc(v_val_2511_);
lean_dec_ref_known(v___x_2504_, 1);
v_val_2486_ = v_val_2511_;
goto v___jp_2485_;
}
else
{
lean_object* v___x_2505_; 
v___x_2505_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_imported_2502_, v_type_2480_);
lean_dec(v_imported_2502_);
if (!lean_is_scalar(v___x_2505_))
{
lean_object* v_val_2510_; 
v_val_2510_ = lean_ctor_get(v___x_2505_, 0);
lean_inc(v_val_2510_);
lean_dec_ref_known(v___x_2505_, 1);
v_val_2486_ = v_val_2510_;
goto v___jp_2485_;
}
else
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v_tag_2509_; 
v___x_2506_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
v___x_2507_ = lean_st_ref_get(v___x_2506_);
v___x_2508_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2507_, v_type_2480_);
lean_dec(v___x_2507_);
v_tag_2509_ = 0;
struct lean_results_1 _res = {v___x_2508_, v_tag_2509_};
return _res;
}
}
v___jp_2485_:
{
uint8_t v___x_2487_; lean_object* v___y_2488_; uint8_t v___y_2489_; 
v___x_2487_ = 1;
{
struct lean_results_1 _res = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_val_2486_, v___x_2487_, v_a_2481_, v_a_2482_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
lean_object* v___x_2490_; uint8_t v_tag_2491_; 
v___x_2490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2490_, 0, v___y_2488_);
v_tag_2491_ = 0;
struct lean_results_1 _res = {v___x_2490_, v_tag_2491_};
return _res;
}
else
{
uint8_t v_tag_2492_; 
v_tag_2492_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2492_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___boxed(lean_object* v_type_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v_res_2516_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v_type_2512_, v_a_2513_, v_a_2514_);
v_res_2516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2516_, 0, _res.v0);
}
lean_dec(v_a_2514_);
lean_dec_ref(v_a_2513_);
lean_dec(v_type_2512_);
return v_res_2516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(lean_object* v_00_u03b1_2517_, lean_object* v_constName_2518_, uint8_t v_checkMeta_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
return l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_constName_2518_, v_checkMeta_2519_, v___y_2520_, v___y_2521_);
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___boxed(lean_object* v_00_u03b1_2525_, lean_object* v_constName_2526_, lean_object* v_checkMeta_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
uint8_t v_checkMeta_boxed_2531_; lean_object* v_res_2532_; 
v_checkMeta_boxed_2531_ = lean_unbox(v_checkMeta_2527_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(v_00_u03b1_2525_, v_constName_2526_, v_checkMeta_boxed_2531_, v___y_2528_, v___y_2529_);
v_res_2532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2532_, 0, _res.v0);
}
lean_dec(v___y_2529_);
lean_dec_ref(v___y_2528_);
return v_res_2532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(lean_object* v_00_u03b1_2533_, lean_object* v_x_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_){
_start:
{
return l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v_x_2534_, v___y_2535_, v___y_2536_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2540_, lean_object* v_x_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_){
_start:
{
lean_object* v_res_2545_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(v_00_u03b1_2540_, v_x_2541_, v___y_2542_, v___y_2543_);
v_res_2545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2545_, 0, _res.v0);
}
lean_dec(v___y_2543_);
lean_dec_ref(v___y_2542_);
return v_res_2545_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(v_00_u03b1_2552_, v___y_2553_, v___y_2554_);
v_res_2556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2556_, 0, _res.v0);
}
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
return v_res_2556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(lean_object* v_00_u03b1_2557_, lean_object* v_constName_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
return l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2558_, v___y_2559_, v___y_2560_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2564_, lean_object* v_constName_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
lean_object* v_res_2569_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(v_00_u03b1_2564_, v_constName_2565_, v___y_2566_, v___y_2567_);
v_res_2569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2569_, 0, _res.v0);
}
lean_dec(v___y_2567_);
lean_dec_ref(v___y_2566_);
return v_res_2569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2570_, lean_object* v_msg_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_2571_, v___y_2572_, v___y_2573_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2577_, lean_object* v_msg_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
lean_object* v_res_2582_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(v_00_u03b1_2577_, v_msg_2578_, v___y_2579_, v___y_2580_);
v_res_2582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2582_, 0, _res.v0);
}
lean_dec(v___y_2580_);
lean_dec_ref(v___y_2579_);
return v_res_2582_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(lean_object* v_typeName_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
lean_object* v___x_2587_; lean_object* v_val_2589_; lean_object* v_env_2596_; lean_object* v___x_2597_; lean_object* v_toEnvExtension_2598_; lean_object* v_asyncMode_2599_; lean_object* v___x_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v_state_2604_; lean_object* v_imported_2605_; lean_object* v_current_2606_; lean_object* v___x_2607_; 
v___x_2587_ = lean_st_ref_get(v_a_2585_);
v_env_2596_ = lean_ctor_get(v___x_2587_, 0);
lean_inc_ref(v_env_2596_);
lean_dec(v___x_2587_);
v___x_2597_ = l_Lean_Doc_docBlockMdExt;
v_toEnvExtension_2598_ = lean_ctor_get(v___x_2597_, 0);
v_asyncMode_2599_ = lean_ctor_get(v_toEnvExtension_2598_, 2);
v___x_2600_ = lean_box(0);
v___x_2601_ = 0;
v___x_2602_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0);
v___x_2603_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2602_, v_toEnvExtension_2598_, v_env_2596_, v_asyncMode_2599_, v___x_2600_, v___x_2601_);
lean_dec_ref(v_env_2596_);
v_state_2604_ = lean_ctor_get(v___x_2603_, 1);
lean_inc(v_state_2604_);
lean_dec(v___x_2603_);
v_imported_2605_ = lean_ctor_get(v_state_2604_, 0);
lean_inc(v_imported_2605_);
v_current_2606_ = lean_ctor_get(v_state_2604_, 1);
lean_inc(v_current_2606_);
lean_dec(v_state_2604_);
v___x_2607_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_current_2606_, v_typeName_2583_);
lean_dec(v_current_2606_);
if (!lean_is_scalar(v___x_2607_))
{
lean_object* v_val_2614_; 
lean_dec(v_imported_2605_);
v_val_2614_ = lean_ctor_get(v___x_2607_, 0);
lean_inc(v_val_2614_);
lean_dec_ref_known(v___x_2607_, 1);
v_val_2589_ = v_val_2614_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_imported_2605_, v_typeName_2583_);
lean_dec(v_imported_2605_);
if (!lean_is_scalar(v___x_2608_))
{
lean_object* v_val_2613_; 
v_val_2613_ = lean_ctor_get(v___x_2608_, 0);
lean_inc(v_val_2613_);
lean_dec_ref_known(v___x_2608_, 1);
v_val_2589_ = v_val_2613_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; uint8_t v_tag_2612_; 
v___x_2609_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
v___x_2610_ = lean_st_ref_get(v___x_2609_);
v___x_2611_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2610_, v_typeName_2583_);
lean_dec(v___x_2610_);
v_tag_2612_ = 0;
struct lean_results_1 _res = {v___x_2611_, v_tag_2612_};
return _res;
}
}
v___jp_2588_:
{
uint8_t v___x_2590_; lean_object* v___y_2591_; uint8_t v___y_2592_; 
v___x_2590_ = 1;
{
struct lean_results_1 _res = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_val_2589_, v___x_2590_, v_a_2584_, v_a_2585_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v___x_2593_; uint8_t v_tag_2594_; 
v___x_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___y_2591_);
v_tag_2594_ = 0;
struct lean_results_1 _res = {v___x_2593_, v_tag_2594_};
return _res;
}
else
{
uint8_t v_tag_2595_; 
v_tag_2595_ = 1;
struct lean_results_1 _res = {v___y_2591_, v_tag_2595_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe___boxed(lean_object* v_typeName_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_){
_start:
{
lean_object* v_res_2619_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v_typeName_2615_, v_a_2616_, v_a_2617_);
v_res_2619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2619_, 0, _res.v0);
}
lean_dec(v_a_2617_);
lean_dec_ref(v_a_2616_);
lean_dec(v_typeName_2615_);
return v_res_2619_;
}
}
static lean_object* _init_l_Lean_Doc_mdRendererHeartbeats(void){
_start:
{
lean_object* v___x_2620_; 
v___x_2620_ = lean_unsigned_to_nat(200000u);
return v___x_2620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withMdRendererBudget___redArg(lean_object* v_x_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_){
_start:
{
lean_object* v___x_2626_; lean_object* v_toCold_2627_; lean_object* v_currRecDepth_2628_; lean_object* v_ref_2629_; uint16_t v_optionFlags_2630_; uint8_t v_suppressElabErrors_2631_; uint8_t v_checkDeprecated_2632_; uint8_t v_isRecordingDeps_2633_; lean_object* v_fileName_2634_; lean_object* v_fileMap_2635_; lean_object* v_options_2636_; lean_object* v_maxRecDepth_2637_; lean_object* v_currNamespace_2638_; lean_object* v_openDecls_2639_; lean_object* v_quotContext_2640_; lean_object* v_currMacroScope_2641_; lean_object* v_cancelTk_x3f_2642_; lean_object* v_inheritedTraceOptions_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2626_ = lean_io_get_num_heartbeats();
v_toCold_2627_ = lean_ctor_get(v_a_2623_, 0);
v_currRecDepth_2628_ = lean_ctor_get(v_a_2623_, 1);
v_ref_2629_ = lean_ctor_get(v_a_2623_, 2);
v_optionFlags_2630_ = lean_ctor_get_uint16(v_a_2623_, sizeof(void*)*3);
v_suppressElabErrors_2631_ = lean_ctor_get_uint8(v_a_2623_, sizeof(void*)*3 + 2);
v_checkDeprecated_2632_ = lean_ctor_get_uint8(v_a_2623_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2633_ = lean_ctor_get_uint8(v_a_2623_, sizeof(void*)*3 + 4);
v_fileName_2634_ = lean_ctor_get(v_toCold_2627_, 0);
v_fileMap_2635_ = lean_ctor_get(v_toCold_2627_, 1);
v_options_2636_ = lean_ctor_get(v_toCold_2627_, 2);
v_maxRecDepth_2637_ = lean_ctor_get(v_toCold_2627_, 3);
v_currNamespace_2638_ = lean_ctor_get(v_toCold_2627_, 4);
v_openDecls_2639_ = lean_ctor_get(v_toCold_2627_, 5);
v_quotContext_2640_ = lean_ctor_get(v_toCold_2627_, 8);
v_currMacroScope_2641_ = lean_ctor_get(v_toCold_2627_, 9);
v_cancelTk_x3f_2642_ = lean_ctor_get(v_toCold_2627_, 10);
v_inheritedTraceOptions_2643_ = lean_ctor_get(v_toCold_2627_, 11);
v___x_2644_ = lean_unsigned_to_nat(200000u);
lean_inc_ref(v_inheritedTraceOptions_2643_);
lean_inc(v_cancelTk_x3f_2642_);
lean_inc(v_currMacroScope_2641_);
lean_inc(v_quotContext_2640_);
lean_inc(v_openDecls_2639_);
lean_inc(v_currNamespace_2638_);
lean_inc(v_maxRecDepth_2637_);
lean_inc_ref(v_options_2636_);
lean_inc_ref(v_fileMap_2635_);
lean_inc_ref(v_fileName_2634_);
v___x_2645_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2645_, 0, v_fileName_2634_);
lean_ctor_set(v___x_2645_, 1, v_fileMap_2635_);
lean_ctor_set(v___x_2645_, 2, v_options_2636_);
lean_ctor_set(v___x_2645_, 3, v_maxRecDepth_2637_);
lean_ctor_set(v___x_2645_, 4, v_currNamespace_2638_);
lean_ctor_set(v___x_2645_, 5, v_openDecls_2639_);
lean_ctor_set(v___x_2645_, 6, v___x_2626_);
lean_ctor_set(v___x_2645_, 7, v___x_2644_);
lean_ctor_set(v___x_2645_, 8, v_quotContext_2640_);
lean_ctor_set(v___x_2645_, 9, v_currMacroScope_2641_);
lean_ctor_set(v___x_2645_, 10, v_cancelTk_x3f_2642_);
lean_ctor_set(v___x_2645_, 11, v_inheritedTraceOptions_2643_);
lean_inc(v_ref_2629_);
lean_inc(v_currRecDepth_2628_);
v___x_2646_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
lean_ctor_set(v___x_2646_, 1, v_currRecDepth_2628_);
lean_ctor_set(v___x_2646_, 2, v_ref_2629_);
lean_ctor_set_uint16(v___x_2646_, sizeof(void*)*3, v_optionFlags_2630_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 2, v_suppressElabErrors_2631_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 3, v_checkDeprecated_2632_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 4, v_isRecordingDeps_2633_);
lean_inc(v_a_2624_);
lean_inc(v_a_2622_);
v___x_2647_ = lean_apply_4(v_x_2621_, v_a_2622_, v___x_2646_, v_a_2624_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2647_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2647_);
lean_dec_ref(v___x_2647_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg___boxed(lean_object* v_x_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_){
_start:
{
lean_object* v_res_2653_; 
{
struct lean_results_1 _res = l_Lean_Doc_withMdRendererBudget___redArg(v_x_2648_, v_a_2649_, v_a_2650_, v_a_2651_);
v_res_2653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2653_, 0, _res.v0);
}
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
lean_dec(v_a_2649_);
return v_res_2653_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withMdRendererBudget(lean_object* v_00_u03b1_2654_, lean_object* v_x_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_){
_start:
{
return l_Lean_Doc_withMdRendererBudget___redArg(v_x_2655_, v_a_2656_, v_a_2657_, v_a_2658_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___boxed(lean_object* v_00_u03b1_2662_, lean_object* v_x_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_){
_start:
{
lean_object* v_res_2668_; 
{
struct lean_results_1 _res = l_Lean_Doc_withMdRendererBudget(v_00_u03b1_2662_, v_x_2663_, v_a_2664_, v_a_2665_, v_a_2666_);
v_res_2668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2668_, 0, _res.v0);
}
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
lean_dec(v_a_2664_);
return v_res_2668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_withRendererFallback(lean_object* v_fallback_2669_, lean_object* v_act_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v___x_2675_; lean_object* v___y_2676_; uint8_t v___y_2677_; 
v___x_2675_ = lean_st_ref_get(v_a_2671_);
{
struct lean_results_1 _res = l_Lean_Doc_withMdRendererBudget___redArg(v_act_2670_, v_a_2671_, v_a_2672_, v_a_2673_);
v___y_2676_ = _res.v0;
v___y_2677_ = _res.v1;
}
if (v___y_2677_ == 0)
{
lean_dec(v___x_2675_);
lean_dec_ref(v_fallback_2669_);
struct lean_results_1 _res = {v___y_2676_, v___y_2677_};
return _res;
}
else
{
uint8_t v___x_2678_; 
v___x_2678_ = l_Lean_Exception_isInterrupt(v___y_2676_);
if (v___x_2678_ == 0)
{
lean_object* v___x_2679_; lean_object* v___x_2680_; 
lean_dec(v___y_2676_);
v___x_2679_ = lean_st_ref_swap(v_a_2671_, v___x_2675_);
lean_dec(v___x_2679_);
lean_inc(v_a_2673_);
lean_inc_ref(v_a_2672_);
lean_inc(v_a_2671_);
v___x_2680_ = lean_apply_4(v_fallback_2669_, v_a_2671_, v_a_2672_, v_a_2673_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2680_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2680_);
lean_dec_ref(v___x_2680_);
return _res;
}
else
{
lean_dec(v___x_2675_);
lean_dec_ref(v_fallback_2669_);
struct lean_results_1 _res = {v___y_2676_, v___y_2677_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback___boxed(lean_object* v_fallback_2681_, lean_object* v_act_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_){
_start:
{
lean_object* v_res_2687_; 
{
struct lean_results_1 _res = l_Lean_Doc_withRendererFallback(v_fallback_2681_, v_act_2682_, v_a_2683_, v_a_2684_, v_a_2685_);
v_res_2687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2687_, 0, _res.v0);
}
lean_dec(v_a_2685_);
lean_dec_ref(v_a_2684_);
lean_dec(v_a_2683_);
return v_res_2687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineElabInline___lam__0(lean_object* v_____do__lift_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_){
_start:
{
lean_object* v___x_2693_; uint8_t v_tag_2694_; 
v___x_2693_ = l_Lean_Doc_joinInlines(v_____do__lift_2688_);
v_tag_2694_ = 0;
struct lean_results_1 _res = {v___x_2693_, v_tag_2694_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed(lean_object* v_____do__lift_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownInlineElabInline___lam__0(v_____do__lift_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v_____do__lift_2695_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownInlineElabInline___lam__1(lean_object* v___x_2701_, lean_object* v___x_2702_, lean_object* v___f_2703_, lean_object* v_go_2704_, lean_object* v_container_2705_, lean_object* v_content_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
if (lean_ptr_tag(v_container_2705_) == 0)
{
lean_object* v_val_2711_; size_t v_sz_2712_; size_t v___x_2713_; lean_object* v___x_2714_; lean_object* v_fallback_2715_; lean_object* v___x_2716_; lean_object* v___y_2717_; uint8_t v___y_2718_; 
v_val_2711_ = lean_ctor_get(v_container_2705_, 0);
lean_inc(v_val_2711_);
lean_dec_ref_known(v_container_2705_, 1);
v_sz_2712_ = lean_array_size(v_content_2706_);
v___x_2713_ = ((size_t)0ULL);
lean_inc_ref(v_content_2706_);
lean_inc_ref(v_go_2704_);
lean_inc_ref(v___x_2701_);
v___x_2714_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2701_, v_go_2704_, v_sz_2712_, v___x_2713_, v_content_2706_);
lean_inc_ref(v___f_2703_);
v_fallback_2715_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v_fallback_2715_, 0, lean_box(0));
lean_closure_set(v_fallback_2715_, 1, lean_box(0));
lean_closure_set(v_fallback_2715_, 2, v___x_2702_);
lean_closure_set(v_fallback_2715_, 3, lean_box(0));
lean_closure_set(v_fallback_2715_, 4, lean_box(0));
lean_closure_set(v_fallback_2715_, 5, v___x_2714_);
lean_closure_set(v_fallback_2715_, 6, v___f_2703_);
v___x_2716_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_2711_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v___x_2716_, v___y_2708_, v___y_2709_);
v___y_2717_ = _res.v0;
v___y_2718_ = _res.v1;
}
lean_dec(v___x_2716_);
if (v___y_2718_ == 0)
{
if (!lean_is_scalar(v___y_2717_))
{
lean_object* v_val_2725_; lean_object* v___x_2726_; 
lean_dec_ref(v___f_2703_);
lean_dec_ref(v___x_2701_);
v_val_2725_ = lean_ctor_get(v___y_2717_, 0);
lean_inc(v_val_2725_);
lean_dec_ref_known(v___y_2717_, 1);
v___x_2726_ = lean_apply_3(v_val_2725_, v_go_2704_, v_val_2711_, v_content_2706_);
return l_Lean_Doc_withRendererFallback(v_fallback_2715_, v___x_2726_, v___y_2707_, v___y_2708_, v___y_2709_);
}
else
{
lean_object* v___x_449__overap_2719_; lean_object* v___x_2720_; 
lean_dec_ref(v_fallback_2715_);
lean_dec(v_val_2711_);
v___x_449__overap_2719_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2701_, v_go_2704_, v_sz_2712_, v___x_2713_, v_content_2706_);
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
v___x_2720_ = lean_apply_4(v___x_449__overap_2719_, v___y_2707_, v___y_2708_, v___y_2709_, lean_box(0));
if (lean_ptr_tag(v___x_2720_) == 0)
{
lean_object* v_a_2721_; lean_object* v___x_2722_; 
v_a_2721_ = lean_ctor_get(v___x_2720_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2720_, 1);
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
v___x_2722_ = lean_apply_5(v___f_2703_, v_a_2721_, v___y_2707_, v___y_2708_, v___y_2709_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2722_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2722_);
lean_dec_ref(v___x_2722_);
return _res;
}
else
{
lean_object* v_a_2723_; uint8_t v_tag_2724_; 
lean_dec_ref(v___f_2703_);
v_a_2723_ = lean_ctor_get(v___x_2720_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v___x_2720_, 1);
v_tag_2724_ = 1;
struct lean_results_1 _res = {v_a_2723_, v_tag_2724_};
return _res;
}
}
}
else
{
uint8_t v_tag_2729_; 
lean_dec_ref(v_fallback_2715_);
lean_dec(v_val_2711_);
lean_dec_ref(v_content_2706_);
lean_dec_ref(v_go_2704_);
lean_dec_ref(v___f_2703_);
lean_dec_ref(v___x_2701_);
v_tag_2729_ = 1;
struct lean_results_1 _res = {v___y_2717_, v_tag_2729_};
return _res;
}
}
else
{
size_t v_sz_2730_; size_t v___x_2731_; lean_object* v___x_464__overap_2732_; lean_object* v___x_2733_; 
lean_dec_ref_known(v_container_2705_, 1);
lean_dec_ref(v___f_2703_);
lean_dec_ref(v___x_2702_);
v_sz_2730_ = lean_array_size(v_content_2706_);
v___x_2731_ = ((size_t)0ULL);
v___x_464__overap_2732_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2701_, v_go_2704_, v_sz_2730_, v___x_2731_, v_content_2706_);
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
v___x_2733_ = lean_apply_4(v___x_464__overap_2732_, v___y_2707_, v___y_2708_, v___y_2709_, lean_box(0));
if (lean_ptr_tag(v___x_2733_) == 0)
{
lean_object* v_a_2734_; lean_object* v___x_2735_; uint8_t v_tag_2736_; 
v_a_2734_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_a_2734_);
lean_dec_ref_known(v___x_2733_, 1);
v___x_2735_ = l_Lean_Doc_joinInlines(v_a_2734_);
lean_dec(v_a_2734_);
v_tag_2736_ = 0;
struct lean_results_1 _res = {v___x_2735_, v_tag_2736_};
return _res;
}
else
{
lean_object* v_a_2737_; uint8_t v_tag_2738_; 
v_a_2737_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_a_2737_);
lean_dec_ref_known(v___x_2733_, 1);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v_a_2737_, v_tag_2738_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed(lean_object* v___x_2739_, lean_object* v___x_2740_, lean_object* v___f_2741_, lean_object* v_go_2742_, lean_object* v_container_2743_, lean_object* v_content_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v_res_2749_; 
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownInlineElabInline___lam__1(v___x_2739_, v___x_2740_, v___f_2741_, v_go_2742_, v_container_2743_, v_content_2744_, v___y_2745_, v___y_2746_, v___y_2747_);
v_res_2749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2749_, 0, _res.v0);
}
lean_dec(v___y_2747_);
lean_dec_ref(v___y_2746_);
lean_dec(v___y_2745_);
return v_res_2749_;
}
}
static lean_object* _init_l_Lean_Doc_instMarkdownInlineElabInline(void){
_start:
{
lean_object* v___x_2751_; lean_object* v_toApplicative_2752_; lean_object* v_toFunctor_2753_; lean_object* v_toSeq_2754_; lean_object* v_toSeqLeft_2755_; lean_object* v_toSeqRight_2756_; lean_object* v___f_2757_; lean_object* v___f_2758_; lean_object* v___f_2759_; lean_object* v___f_2760_; lean_object* v___f_2761_; lean_object* v___x_2762_; lean_object* v___f_2763_; lean_object* v___f_2764_; lean_object* v___f_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___f_2769_; 
v___x_2751_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2752_ = lean_ctor_get(v___x_2751_, 0);
v_toFunctor_2753_ = lean_ctor_get(v_toApplicative_2752_, 0);
v_toSeq_2754_ = lean_ctor_get(v_toApplicative_2752_, 2);
v_toSeqLeft_2755_ = lean_ctor_get(v_toApplicative_2752_, 3);
v_toSeqRight_2756_ = lean_ctor_get(v_toApplicative_2752_, 4);
v___f_2757_ = ((lean_object*)(l_Lean_Doc_instMarkdownInlineElabInline___closed__0));
v___f_2758_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2759_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2753_, 2);
v___f_2760_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2760_, 0, v_toFunctor_2753_);
v___f_2761_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2761_, 0, v_toFunctor_2753_);
v___x_2762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2762_, 0, v___f_2760_);
lean_ctor_set(v___x_2762_, 1, v___f_2761_);
lean_inc(v_toSeqRight_2756_);
v___f_2763_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2763_, 0, v_toSeqRight_2756_);
lean_inc(v_toSeqLeft_2755_);
v___f_2764_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2764_, 0, v_toSeqLeft_2755_);
lean_inc(v_toSeq_2754_);
v___f_2765_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2765_, 0, v_toSeq_2754_);
v___x_2766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2762_);
lean_ctor_set(v___x_2766_, 1, v___f_2758_);
lean_ctor_set(v___x_2766_, 2, v___f_2765_);
lean_ctor_set(v___x_2766_, 3, v___f_2764_);
lean_ctor_set(v___x_2766_, 4, v___f_2763_);
v___x_2767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
lean_ctor_set(v___x_2767_, 1, v___f_2759_);
lean_inc_ref(v___x_2767_);
v___x_2768_ = l_StateRefT_x27_instMonad___redArg(v___x_2767_);
v___f_2769_ = lean_alloc_closure((void*)(l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed), 10, 3);
lean_closure_set(v___f_2769_, 0, v___x_2768_);
lean_closure_set(v___f_2769_, 1, v___x_2767_);
lean_closure_set(v___f_2769_, 2, v___f_2757_);
return v___f_2769_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(lean_object* v_____do__lift_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
lean_object* v___x_2775_; uint8_t v_tag_2776_; 
v___x_2775_ = l_Lean_Doc_joinBlocks(v_____do__lift_2770_);
v_tag_2776_ = 0;
struct lean_results_1 _res = {v___x_2775_, v_tag_2776_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed(lean_object* v_____do__lift_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_){
_start:
{
lean_object* v_res_2782_; 
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(v_____do__lift_2777_, v___y_2778_, v___y_2779_, v___y_2780_);
v_res_2782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2782_, 0, _res.v0);
}
lean_dec(v___y_2780_);
lean_dec_ref(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec_ref(v_____do__lift_2777_);
return v_res_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(lean_object* v___x_2783_, lean_object* v___x_2784_, lean_object* v___f_2785_, lean_object* v_goI_2786_, lean_object* v_goB_2787_, lean_object* v_container_2788_, lean_object* v_content_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_){
_start:
{
if (lean_ptr_tag(v_container_2788_) == 0)
{
lean_object* v_val_2794_; size_t v_sz_2795_; size_t v___x_2796_; lean_object* v___x_2797_; lean_object* v_fallback_2798_; lean_object* v___x_2799_; lean_object* v___y_2800_; uint8_t v___y_2801_; 
v_val_2794_ = lean_ctor_get(v_container_2788_, 0);
lean_inc(v_val_2794_);
lean_dec_ref_known(v_container_2788_, 1);
v_sz_2795_ = lean_array_size(v_content_2789_);
v___x_2796_ = ((size_t)0ULL);
lean_inc_ref(v_content_2789_);
lean_inc_ref(v_goB_2787_);
lean_inc_ref(v___x_2783_);
v___x_2797_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2783_, v_goB_2787_, v_sz_2795_, v___x_2796_, v_content_2789_);
lean_inc_ref(v___f_2785_);
v_fallback_2798_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v_fallback_2798_, 0, lean_box(0));
lean_closure_set(v_fallback_2798_, 1, lean_box(0));
lean_closure_set(v_fallback_2798_, 2, v___x_2784_);
lean_closure_set(v_fallback_2798_, 3, lean_box(0));
lean_closure_set(v_fallback_2798_, 4, lean_box(0));
lean_closure_set(v_fallback_2798_, 5, v___x_2797_);
lean_closure_set(v_fallback_2798_, 6, v___f_2785_);
v___x_2799_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_2794_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v___x_2799_, v___y_2791_, v___y_2792_);
v___y_2800_ = _res.v0;
v___y_2801_ = _res.v1;
}
lean_dec(v___x_2799_);
if (v___y_2801_ == 0)
{
if (!lean_is_scalar(v___y_2800_))
{
lean_object* v_val_2808_; lean_object* v___x_2809_; 
lean_dec_ref(v___f_2785_);
lean_dec_ref(v___x_2783_);
v_val_2808_ = lean_ctor_get(v___y_2800_, 0);
lean_inc(v_val_2808_);
lean_dec_ref_known(v___y_2800_, 1);
v___x_2809_ = lean_apply_4(v_val_2808_, v_goI_2786_, v_goB_2787_, v_val_2794_, v_content_2789_);
return l_Lean_Doc_withRendererFallback(v_fallback_2798_, v___x_2809_, v___y_2790_, v___y_2791_, v___y_2792_);
}
else
{
lean_object* v___x_449__overap_2802_; lean_object* v___x_2803_; 
lean_dec_ref(v_fallback_2798_);
lean_dec(v_val_2794_);
lean_dec_ref(v_goI_2786_);
v___x_449__overap_2802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2783_, v_goB_2787_, v_sz_2795_, v___x_2796_, v_content_2789_);
lean_inc(v___y_2792_);
lean_inc_ref(v___y_2791_);
lean_inc(v___y_2790_);
v___x_2803_ = lean_apply_4(v___x_449__overap_2802_, v___y_2790_, v___y_2791_, v___y_2792_, lean_box(0));
if (lean_ptr_tag(v___x_2803_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2805_; 
v_a_2804_ = lean_ctor_get(v___x_2803_, 0);
lean_inc(v_a_2804_);
lean_dec_ref_known(v___x_2803_, 1);
lean_inc(v___y_2792_);
lean_inc_ref(v___y_2791_);
lean_inc(v___y_2790_);
v___x_2805_ = lean_apply_5(v___f_2785_, v_a_2804_, v___y_2790_, v___y_2791_, v___y_2792_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2805_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2805_);
lean_dec_ref(v___x_2805_);
return _res;
}
else
{
lean_object* v_a_2806_; uint8_t v_tag_2807_; 
lean_dec_ref(v___f_2785_);
v_a_2806_ = lean_ctor_get(v___x_2803_, 0);
lean_inc(v_a_2806_);
lean_dec_ref_known(v___x_2803_, 1);
v_tag_2807_ = 1;
struct lean_results_1 _res = {v_a_2806_, v_tag_2807_};
return _res;
}
}
}
else
{
uint8_t v_tag_2812_; 
lean_dec_ref(v_fallback_2798_);
lean_dec(v_val_2794_);
lean_dec_ref(v_content_2789_);
lean_dec_ref(v_goB_2787_);
lean_dec_ref(v_goI_2786_);
lean_dec_ref(v___f_2785_);
lean_dec_ref(v___x_2783_);
v_tag_2812_ = 1;
struct lean_results_1 _res = {v___y_2800_, v_tag_2812_};
return _res;
}
}
else
{
size_t v_sz_2813_; size_t v___x_2814_; lean_object* v___x_464__overap_2815_; lean_object* v___x_2816_; 
lean_dec_ref_known(v_container_2788_, 1);
lean_dec_ref(v_goI_2786_);
lean_dec_ref(v___f_2785_);
lean_dec_ref(v___x_2784_);
v_sz_2813_ = lean_array_size(v_content_2789_);
v___x_2814_ = ((size_t)0ULL);
v___x_464__overap_2815_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2783_, v_goB_2787_, v_sz_2813_, v___x_2814_, v_content_2789_);
lean_inc(v___y_2792_);
lean_inc_ref(v___y_2791_);
lean_inc(v___y_2790_);
v___x_2816_ = lean_apply_4(v___x_464__overap_2815_, v___y_2790_, v___y_2791_, v___y_2792_, lean_box(0));
if (lean_ptr_tag(v___x_2816_) == 0)
{
lean_object* v_a_2817_; lean_object* v___x_2818_; uint8_t v_tag_2819_; 
v_a_2817_ = lean_ctor_get(v___x_2816_, 0);
lean_inc(v_a_2817_);
lean_dec_ref_known(v___x_2816_, 1);
v___x_2818_ = l_Lean_Doc_joinBlocks(v_a_2817_);
lean_dec(v_a_2817_);
v_tag_2819_ = 0;
struct lean_results_1 _res = {v___x_2818_, v_tag_2819_};
return _res;
}
else
{
lean_object* v_a_2820_; uint8_t v_tag_2821_; 
v_a_2820_ = lean_ctor_get(v___x_2816_, 0);
lean_inc(v_a_2820_);
lean_dec_ref_known(v___x_2816_, 1);
v_tag_2821_ = 1;
struct lean_results_1 _res = {v_a_2820_, v_tag_2821_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed(lean_object* v___x_2822_, lean_object* v___x_2823_, lean_object* v___f_2824_, lean_object* v_goI_2825_, lean_object* v_goB_2826_, lean_object* v_container_2827_, lean_object* v_content_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v_res_2833_; 
{
struct lean_results_1 _res = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(v___x_2822_, v___x_2823_, v___f_2824_, v_goI_2825_, v_goB_2826_, v_container_2827_, v_content_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
v_res_2833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2833_, 0, _res.v0);
}
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
return v_res_2833_;
}
}
static lean_object* _init_l_Lean_Doc_instMarkdownBlockElabInlineElabBlock(void){
_start:
{
lean_object* v___x_2835_; lean_object* v_toApplicative_2836_; lean_object* v_toFunctor_2837_; lean_object* v_toSeq_2838_; lean_object* v_toSeqLeft_2839_; lean_object* v_toSeqRight_2840_; lean_object* v___f_2841_; lean_object* v___f_2842_; lean_object* v___f_2843_; lean_object* v___f_2844_; lean_object* v___f_2845_; lean_object* v___x_2846_; lean_object* v___f_2847_; lean_object* v___f_2848_; lean_object* v___f_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___f_2853_; 
v___x_2835_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2836_ = lean_ctor_get(v___x_2835_, 0);
v_toFunctor_2837_ = lean_ctor_get(v_toApplicative_2836_, 0);
v_toSeq_2838_ = lean_ctor_get(v_toApplicative_2836_, 2);
v_toSeqLeft_2839_ = lean_ctor_get(v_toApplicative_2836_, 3);
v_toSeqRight_2840_ = lean_ctor_get(v_toApplicative_2836_, 4);
v___f_2841_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0));
v___f_2842_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2843_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2837_, 2);
v___f_2844_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2844_, 0, v_toFunctor_2837_);
v___f_2845_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2845_, 0, v_toFunctor_2837_);
v___x_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___f_2844_);
lean_ctor_set(v___x_2846_, 1, v___f_2845_);
lean_inc(v_toSeqRight_2840_);
v___f_2847_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2847_, 0, v_toSeqRight_2840_);
lean_inc(v_toSeqLeft_2839_);
v___f_2848_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2848_, 0, v_toSeqLeft_2839_);
lean_inc(v_toSeq_2838_);
v___f_2849_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2849_, 0, v_toSeq_2838_);
v___x_2850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2850_, 0, v___x_2846_);
lean_ctor_set(v___x_2850_, 1, v___f_2842_);
lean_ctor_set(v___x_2850_, 2, v___f_2849_);
lean_ctor_set(v___x_2850_, 3, v___f_2848_);
lean_ctor_set(v___x_2850_, 4, v___f_2847_);
v___x_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
lean_ctor_set(v___x_2851_, 1, v___f_2843_);
lean_inc_ref(v___x_2851_);
v___x_2852_ = l_StateRefT_x27_instMonad___redArg(v___x_2851_);
v___f_2853_ = lean_alloc_closure((void*)(l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed), 11, 3);
lean_closure_set(v___f_2853_, 0, v___x_2852_);
lean_closure_set(v___f_2853_, 1, v___x_2851_);
lean_closure_set(v___f_2853_, 2, v___f_2841_);
return v___f_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownVersoDocString___lam__0(lean_object* v___x_2854_, lean_object* v___x_2855_, lean_object* v_part_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_){
_start:
{
lean_object* v___x_2861_; 
v___x_2861_ = lean_unsigned_to_nat(0u);
return l_Lean_Doc_partMarkdown___redArg(v___x_2854_, v___x_2855_, v___x_2861_, v_part_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed(lean_object* v___x_2864_, lean_object* v___x_2865_, lean_object* v_part_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_){
_start:
{
lean_object* v_res_2871_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownVersoDocString___lam__0(v___x_2864_, v___x_2865_, v_part_2866_, v___y_2867_, v___y_2868_, v___y_2869_);
v_res_2871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2871_, 0, _res.v0);
}
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec(v___y_2867_);
return v_res_2871_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownVersoDocString___lam__1(lean_object* v___x_2872_, lean_object* v___x_2873_, lean_object* v___x_2874_, lean_object* v___f_2875_, lean_object* v_x_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
lean_object* v_text_2881_; lean_object* v_subsections_2882_; lean_object* v___x_2883_; size_t v_sz_2884_; size_t v___x_2885_; lean_object* v___x_365__overap_2886_; lean_object* v___x_2887_; 
v_text_2881_ = lean_ctor_get(v_x_2876_, 0);
lean_inc_ref(v_text_2881_);
v_subsections_2882_ = lean_ctor_get(v_x_2876_, 1);
lean_inc_ref(v_subsections_2882_);
lean_dec_ref(v_x_2876_);
v___x_2883_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_2883_, 0, lean_box(0));
lean_closure_set(v___x_2883_, 1, lean_box(0));
lean_closure_set(v___x_2883_, 2, v___x_2872_);
lean_closure_set(v___x_2883_, 3, v___x_2873_);
v_sz_2884_ = lean_array_size(v_text_2881_);
v___x_2885_ = ((size_t)0ULL);
lean_inc_ref(v___x_2874_);
v___x_365__overap_2886_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2874_, v___x_2883_, v_sz_2884_, v___x_2885_, v_text_2881_);
lean_inc(v___y_2879_);
lean_inc_ref(v___y_2878_);
lean_inc(v___y_2877_);
v___x_2887_ = lean_apply_4(v___x_365__overap_2886_, v___y_2877_, v___y_2878_, v___y_2879_, lean_box(0));
if (lean_ptr_tag(v___x_2887_) == 0)
{
lean_object* v_a_2888_; size_t v_sz_2889_; lean_object* v___x_368__overap_2890_; lean_object* v___x_2891_; 
v_a_2888_ = lean_ctor_get(v___x_2887_, 0);
lean_inc(v_a_2888_);
lean_dec_ref_known(v___x_2887_, 1);
v_sz_2889_ = lean_array_size(v_subsections_2882_);
v___x_368__overap_2890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2874_, v___f_2875_, v_sz_2889_, v___x_2885_, v_subsections_2882_);
lean_inc(v___y_2879_);
lean_inc_ref(v___y_2878_);
lean_inc(v___y_2877_);
v___x_2891_ = lean_apply_4(v___x_368__overap_2890_, v___y_2877_, v___y_2878_, v___y_2879_, lean_box(0));
if (lean_ptr_tag(v___x_2891_) == 0)
{
lean_object* v_a_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v_tag_2895_; 
v_a_2892_ = lean_ctor_get(v___x_2891_, 0);
lean_inc(v_a_2892_);
lean_dec_ref_known(v___x_2891_, 1);
v___x_2893_ = l_Array_append___redArg(v_a_2888_, v_a_2892_);
lean_dec(v_a_2892_);
v___x_2894_ = l_Lean_Doc_joinBlocks(v___x_2893_);
lean_dec_ref(v___x_2893_);
v_tag_2895_ = 0;
struct lean_results_1 _res = {v___x_2894_, v_tag_2895_};
return _res;
}
else
{
lean_object* v_a_2896_; uint8_t v_tag_2897_; 
lean_dec(v_a_2888_);
v_a_2896_ = lean_ctor_get(v___x_2891_, 0);
lean_inc(v_a_2896_);
lean_dec_ref_known(v___x_2891_, 1);
v_tag_2897_ = 1;
struct lean_results_1 _res = {v_a_2896_, v_tag_2897_};
return _res;
}
}
else
{
lean_object* v_a_2898_; uint8_t v_tag_2899_; 
lean_dec_ref(v_subsections_2882_);
lean_dec_ref(v___f_2875_);
lean_dec_ref(v___x_2874_);
v_a_2898_ = lean_ctor_get(v___x_2887_, 0);
lean_inc(v_a_2898_);
lean_dec_ref_known(v___x_2887_, 1);
v_tag_2899_ = 1;
struct lean_results_1 _res = {v_a_2898_, v_tag_2899_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed(lean_object* v___x_2900_, lean_object* v___x_2901_, lean_object* v___x_2902_, lean_object* v___f_2903_, lean_object* v_x_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_){
_start:
{
lean_object* v_res_2909_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownVersoDocString___lam__1(v___x_2900_, v___x_2901_, v___x_2902_, v___f_2903_, v_x_2904_, v___y_2905_, v___y_2906_, v___y_2907_);
v_res_2909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2909_, 0, _res.v0);
}
lean_dec(v___y_2907_);
lean_dec_ref(v___y_2906_);
lean_dec(v___y_2905_);
return v_res_2909_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownVersoDocString___closed__0(void){
_start:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___f_2912_; 
v___x_2910_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___x_2911_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___f_2912_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2912_, 0, v___x_2911_);
lean_closure_set(v___f_2912_, 1, v___x_2910_);
return v___f_2912_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownVersoDocString(void){
_start:
{
lean_object* v___x_2913_; lean_object* v_toApplicative_2914_; lean_object* v_toFunctor_2915_; lean_object* v_toSeq_2916_; lean_object* v_toSeqLeft_2917_; lean_object* v_toSeqRight_2918_; lean_object* v___f_2919_; lean_object* v___f_2920_; lean_object* v___f_2921_; lean_object* v___f_2922_; lean_object* v___x_2923_; lean_object* v___f_2924_; lean_object* v___f_2925_; lean_object* v___f_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___f_2932_; lean_object* v___f_2933_; 
v___x_2913_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2914_ = lean_ctor_get(v___x_2913_, 0);
v_toFunctor_2915_ = lean_ctor_get(v_toApplicative_2914_, 0);
v_toSeq_2916_ = lean_ctor_get(v_toApplicative_2914_, 2);
v_toSeqLeft_2917_ = lean_ctor_get(v_toApplicative_2914_, 3);
v_toSeqRight_2918_ = lean_ctor_get(v_toApplicative_2914_, 4);
v___f_2919_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2920_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2915_, 2);
v___f_2921_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2921_, 0, v_toFunctor_2915_);
v___f_2922_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2922_, 0, v_toFunctor_2915_);
v___x_2923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___f_2921_);
lean_ctor_set(v___x_2923_, 1, v___f_2922_);
lean_inc(v_toSeqRight_2918_);
v___f_2924_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2924_, 0, v_toSeqRight_2918_);
lean_inc(v_toSeqLeft_2917_);
v___f_2925_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2925_, 0, v_toSeqLeft_2917_);
lean_inc(v_toSeq_2916_);
v___f_2926_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2926_, 0, v_toSeq_2916_);
v___x_2927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2923_);
lean_ctor_set(v___x_2927_, 1, v___f_2919_);
lean_ctor_set(v___x_2927_, 2, v___f_2926_);
lean_ctor_set(v___x_2927_, 3, v___f_2925_);
lean_ctor_set(v___x_2927_, 4, v___f_2924_);
v___x_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2928_, 0, v___x_2927_);
lean_ctor_set(v___x_2928_, 1, v___f_2920_);
v___x_2929_ = l_StateRefT_x27_instMonad___redArg(v___x_2928_);
v___x_2930_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___x_2931_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___f_2932_ = lean_obj_once(&l_Lean_Doc_instToMarkdownVersoDocString___closed__0, &l_Lean_Doc_instToMarkdownVersoDocString___closed__0_once, _init_l_Lean_Doc_instToMarkdownVersoDocString___closed__0);
v___f_2933_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed), 9, 4);
lean_closure_set(v___f_2933_, 0, v___x_2930_);
lean_closure_set(v___f_2933_, 1, v___x_2931_);
lean_closure_set(v___f_2933_, 2, v___x_2929_);
lean_closure_set(v___f_2933_, 3, v___f_2932_);
return v___f_2933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownSnippet___lam__0(lean_object* v___x_2934_, lean_object* v___x_2935_, lean_object* v_x_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v_snd_2941_; lean_object* v_fst_2942_; lean_object* v_snd_2943_; lean_object* v___y_2944_; uint8_t v___y_2945_; 
v_snd_2941_ = lean_ctor_get(v_x_2936_, 1);
lean_inc(v_snd_2941_);
v_fst_2942_ = lean_ctor_get(v_x_2936_, 0);
lean_inc(v_fst_2942_);
lean_dec_ref(v_x_2936_);
v_snd_2943_ = lean_ctor_get(v_snd_2941_, 1);
lean_inc(v_snd_2943_);
lean_dec(v_snd_2941_);
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___redArg(v___x_2934_, v___x_2935_, v_fst_2942_, v_snd_2943_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2944_ = _res.v0;
v___y_2945_ = _res.v1;
}
lean_dec(v_fst_2942_);
struct lean_results_1 _res = {v___y_2944_, v___y_2945_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed(lean_object* v___x_2946_, lean_object* v___x_2947_, lean_object* v_x_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v_res_2953_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownSnippet___lam__0(v___x_2946_, v___x_2947_, v_x_2948_, v___y_2949_, v___y_2950_, v___y_2951_);
v_res_2953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2953_, 0, _res.v0);
}
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
lean_dec(v___y_2949_);
return v_res_2953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_instToMarkdownSnippet___lam__1(lean_object* v___x_2954_, lean_object* v___x_2955_, lean_object* v___x_2956_, lean_object* v___f_2957_, lean_object* v_x_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_){
_start:
{
lean_object* v_text_2963_; lean_object* v_sections_2964_; lean_object* v___x_2965_; size_t v_sz_2966_; size_t v___x_2967_; lean_object* v___x_412__overap_2968_; lean_object* v___x_2969_; 
v_text_2963_ = lean_ctor_get(v_x_2958_, 0);
lean_inc_ref(v_text_2963_);
v_sections_2964_ = lean_ctor_get(v_x_2958_, 1);
lean_inc_ref(v_sections_2964_);
lean_dec_ref(v_x_2958_);
v___x_2965_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_2965_, 0, lean_box(0));
lean_closure_set(v___x_2965_, 1, lean_box(0));
lean_closure_set(v___x_2965_, 2, v___x_2954_);
lean_closure_set(v___x_2965_, 3, v___x_2955_);
v_sz_2966_ = lean_array_size(v_text_2963_);
v___x_2967_ = ((size_t)0ULL);
lean_inc_ref(v___x_2956_);
v___x_412__overap_2968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2956_, v___x_2965_, v_sz_2966_, v___x_2967_, v_text_2963_);
lean_inc(v___y_2961_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2959_);
v___x_2969_ = lean_apply_4(v___x_412__overap_2968_, v___y_2959_, v___y_2960_, v___y_2961_, lean_box(0));
if (lean_ptr_tag(v___x_2969_) == 0)
{
lean_object* v_a_2970_; size_t v_sz_2971_; lean_object* v___x_415__overap_2972_; lean_object* v___x_2973_; 
v_a_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2970_);
lean_dec_ref_known(v___x_2969_, 1);
v_sz_2971_ = lean_array_size(v_sections_2964_);
v___x_415__overap_2972_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2956_, v___f_2957_, v_sz_2971_, v___x_2967_, v_sections_2964_);
lean_inc(v___y_2961_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2959_);
v___x_2973_ = lean_apply_4(v___x_415__overap_2972_, v___y_2959_, v___y_2960_, v___y_2961_, lean_box(0));
if (lean_ptr_tag(v___x_2973_) == 0)
{
lean_object* v_a_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; uint8_t v_tag_2977_; 
v_a_2974_ = lean_ctor_get(v___x_2973_, 0);
lean_inc(v_a_2974_);
lean_dec_ref_known(v___x_2973_, 1);
v___x_2975_ = l_Array_append___redArg(v_a_2970_, v_a_2974_);
lean_dec(v_a_2974_);
v___x_2976_ = l_Lean_Doc_joinBlocks(v___x_2975_);
lean_dec_ref(v___x_2975_);
v_tag_2977_ = 0;
struct lean_results_1 _res = {v___x_2976_, v_tag_2977_};
return _res;
}
else
{
lean_object* v_a_2978_; uint8_t v_tag_2979_; 
lean_dec(v_a_2970_);
v_a_2978_ = lean_ctor_get(v___x_2973_, 0);
lean_inc(v_a_2978_);
lean_dec_ref_known(v___x_2973_, 1);
v_tag_2979_ = 1;
struct lean_results_1 _res = {v_a_2978_, v_tag_2979_};
return _res;
}
}
else
{
lean_object* v_a_2980_; uint8_t v_tag_2981_; 
lean_dec_ref(v_sections_2964_);
lean_dec_ref(v___f_2957_);
lean_dec_ref(v___x_2956_);
v_a_2980_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2980_);
lean_dec_ref_known(v___x_2969_, 1);
v_tag_2981_ = 1;
struct lean_results_1 _res = {v_a_2980_, v_tag_2981_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed(lean_object* v___x_2982_, lean_object* v___x_2983_, lean_object* v___x_2984_, lean_object* v___f_2985_, lean_object* v_x_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
lean_object* v_res_2991_; 
{
struct lean_results_1 _res = l_Lean_Doc_instToMarkdownSnippet___lam__1(v___x_2982_, v___x_2983_, v___x_2984_, v___f_2985_, v_x_2986_, v___y_2987_, v___y_2988_, v___y_2989_);
v_res_2991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2991_, 0, _res.v0);
}
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v___y_2987_);
return v_res_2991_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownSnippet___closed__0(void){
_start:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___f_2994_; 
v___x_2992_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___x_2993_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2994_, 0, v___x_2993_);
lean_closure_set(v___f_2994_, 1, v___x_2992_);
return v___f_2994_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownSnippet(void){
_start:
{
lean_object* v___x_2995_; lean_object* v_toApplicative_2996_; lean_object* v_toFunctor_2997_; lean_object* v_toSeq_2998_; lean_object* v_toSeqLeft_2999_; lean_object* v_toSeqRight_3000_; lean_object* v___f_3001_; lean_object* v___f_3002_; lean_object* v___f_3003_; lean_object* v___f_3004_; lean_object* v___x_3005_; lean_object* v___f_3006_; lean_object* v___f_3007_; lean_object* v___f_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___f_3014_; lean_object* v___f_3015_; 
v___x_2995_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2996_ = lean_ctor_get(v___x_2995_, 0);
v_toFunctor_2997_ = lean_ctor_get(v_toApplicative_2996_, 0);
v_toSeq_2998_ = lean_ctor_get(v_toApplicative_2996_, 2);
v_toSeqLeft_2999_ = lean_ctor_get(v_toApplicative_2996_, 3);
v_toSeqRight_3000_ = lean_ctor_get(v_toApplicative_2996_, 4);
v___f_3001_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_3002_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2997_, 2);
v___f_3003_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3003_, 0, v_toFunctor_2997_);
v___f_3004_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3004_, 0, v_toFunctor_2997_);
v___x_3005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___f_3003_);
lean_ctor_set(v___x_3005_, 1, v___f_3004_);
lean_inc(v_toSeqRight_3000_);
v___f_3006_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3006_, 0, v_toSeqRight_3000_);
lean_inc(v_toSeqLeft_2999_);
v___f_3007_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3007_, 0, v_toSeqLeft_2999_);
lean_inc(v_toSeq_2998_);
v___f_3008_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3008_, 0, v_toSeq_2998_);
v___x_3009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3009_, 0, v___x_3005_);
lean_ctor_set(v___x_3009_, 1, v___f_3001_);
lean_ctor_set(v___x_3009_, 2, v___f_3008_);
lean_ctor_set(v___x_3009_, 3, v___f_3007_);
lean_ctor_set(v___x_3009_, 4, v___f_3006_);
v___x_3010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3010_, 0, v___x_3009_);
lean_ctor_set(v___x_3010_, 1, v___f_3002_);
v___x_3011_ = l_StateRefT_x27_instMonad___redArg(v___x_3010_);
v___x_3012_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___x_3013_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___f_3014_ = lean_obj_once(&l_Lean_Doc_instToMarkdownSnippet___closed__0, &l_Lean_Doc_instToMarkdownSnippet___closed__0_once, _init_l_Lean_Doc_instToMarkdownSnippet___closed__0);
v___f_3015_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed), 9, 4);
lean_closure_set(v___f_3015_, 0, v___x_3012_);
lean_closure_set(v___f_3015_, 1, v___x_3013_);
lean_closure_set(v___f_3015_, 2, v___x_3011_);
lean_closure_set(v___f_3015_, 3, v___f_3014_);
return v___f_3015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(lean_object* v_opts_3016_, lean_object* v_opt_3017_){
_start:
{
lean_object* v_name_3018_; lean_object* v_defValue_3019_; lean_object* v_map_3020_; lean_object* v___x_3021_; 
v_name_3018_ = lean_ctor_get(v_opt_3017_, 0);
v_defValue_3019_ = lean_ctor_get(v_opt_3017_, 1);
v_map_3020_ = lean_ctor_get(v_opts_3016_, 0);
v___x_3021_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3020_, v_name_3018_);
if (!lean_is_scalar(v___x_3021_))
{
lean_object* v_val_3022_; 
v_val_3022_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_val_3022_);
lean_dec_ref_known(v___x_3021_, 1);
if (lean_obj_tag(v_val_3022_) == 3)
{
lean_object* v_v_3023_; 
v_v_3023_ = lean_ctor_get(v_val_3022_, 0);
lean_inc(v_v_3023_);
lean_dec_ref_known(v_val_3022_, 1);
return v_v_3023_;
}
else
{
lean_dec(v_val_3022_);
lean_inc(v_defValue_3019_);
return v_defValue_3019_;
}
}
else
{
lean_inc(v_defValue_3019_);
return v_defValue_3019_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0___boxed(lean_object* v_opts_3024_, lean_object* v_opt_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(v_opts_3024_, v_opt_3025_);
lean_dec_ref(v_opt_3025_);
lean_dec_ref(v_opts_3024_);
return v_res_3026_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__1(void){
_start:
{
lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3028_ = lean_unsigned_to_nat(1u);
v___x_3029_ = l_Lean_firstFrontendMacroScope;
v___x_3030_ = lean_nat_add(v___x_3029_, v___x_3028_);
return v___x_3030_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__6(void){
_start:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3041_ = lean_unsigned_to_nat(32u);
v___x_3042_ = lean_mk_empty_array_with_capacity(v___x_3041_);
v___x_3043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3043_, 0, v___x_3042_);
return v___x_3043_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__7(void){
_start:
{
size_t v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3044_ = ((size_t)5ULL);
v___x_3045_ = lean_unsigned_to_nat(0u);
v___x_3046_ = lean_unsigned_to_nat(32u);
v___x_3047_ = lean_mk_empty_array_with_capacity(v___x_3046_);
v___x_3048_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__6, &l_Lean_Doc_runMarkdown___redArg___closed__6_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__6);
v___x_3049_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3049_, 0, v___x_3048_);
lean_ctor_set(v___x_3049_, 1, v___x_3047_);
lean_ctor_set(v___x_3049_, 2, v___x_3045_);
lean_ctor_set(v___x_3049_, 3, v___x_3045_);
lean_ctor_set_usize(v___x_3049_, 4, v___x_3044_);
return v___x_3049_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__8(void){
_start:
{
lean_object* v___x_3050_; uint64_t v___x_3051_; lean_object* v___x_3052_; 
v___x_3050_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3051_ = 0ULL;
v___x_3052_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3052_, 0, v___x_3050_);
lean_ctor_set_uint64(v___x_3052_, sizeof(void*)*1, v___x_3051_);
return v___x_3052_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__9(void){
_start:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3053_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_3054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3054_, 0, v___x_3053_);
return v___x_3054_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__10(void){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3055_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__9, &l_Lean_Doc_runMarkdown___redArg___closed__9_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__9);
v___x_3056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3055_);
lean_ctor_set(v___x_3056_, 1, v___x_3055_);
return v___x_3056_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__12(void){
_start:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3059_ = lean_unsigned_to_nat(0u);
v___x_3060_ = l_Lean_Options_empty;
v___x_3061_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__11));
v___x_3062_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
lean_ctor_set(v___x_3062_, 1, v___x_3060_);
lean_ctor_set(v___x_3062_, 2, v___x_3061_);
lean_ctor_set(v___x_3062_, 3, v___x_3059_);
lean_ctor_set(v___x_3062_, 4, v___x_3059_);
lean_ctor_set(v___x_3062_, 5, v___x_3059_);
lean_ctor_set(v___x_3062_, 6, v___x_3061_);
lean_ctor_set(v___x_3062_, 7, v___x_3061_);
return v___x_3062_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__13(void){
_start:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; 
v___x_3063_ = l_Lean_NameSet_empty;
v___x_3064_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3065_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3064_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
lean_ctor_set(v___x_3065_, 2, v___x_3063_);
return v___x_3065_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__14(void){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; lean_object* v___x_3069_; 
v___x_3066_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3067_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__9, &l_Lean_Doc_runMarkdown___redArg___closed__9_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__9);
v___x_3068_ = 1;
v___x_3069_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3069_, 0, v___x_3067_);
lean_ctor_set(v___x_3069_, 1, v___x_3067_);
lean_ctor_set(v___x_3069_, 2, v___x_3066_);
lean_ctor_set_uint8(v___x_3069_, sizeof(void*)*3, v___x_3068_);
return v___x_3069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_runMarkdown___redArg(lean_object* v_env_3073_, lean_object* v_act_3074_, lean_object* v_options_3075_, lean_object* v_currNamespace_3076_, lean_object* v_openDecls_3077_, lean_object* v_cancelTk_x3f_3078_){
_start:
{
lean_object* v_a_3081_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint16_t v___x_3091_; uint8_t v___x_3092_; uint8_t v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; uint8_t v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v_fileName_3108_; lean_object* v_fileMap_3109_; lean_object* v_currNamespace_3110_; lean_object* v_openDecls_3111_; lean_object* v_initHeartbeats_3112_; lean_object* v_maxHeartbeats_3113_; lean_object* v_quotContext_3114_; lean_object* v_currMacroScope_3115_; lean_object* v_cancelTk_x3f_3116_; lean_object* v_inheritedTraceOptions_3117_; lean_object* v_currRecDepth_3118_; lean_object* v_ref_3119_; uint8_t v_suppressElabErrors_3120_; uint8_t v_checkDeprecated_3121_; uint8_t v_isRecordingDeps_3122_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; uint8_t v___y_3151_; lean_object* v_env_3172_; uint8_t v___x_3173_; uint16_t v___x_3174_; uint16_t v___x_3175_; uint16_t v___x_3176_; uint8_t v___x_3177_; 
v___x_3084_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__0));
v___x_3085_ = l_Lean_instInhabitedFileMap_default;
v___x_3086_ = lean_unsigned_to_nat(0u);
v___x_3087_ = l_Lean_Core_getMaxHeartbeats(v_options_3075_);
v___x_3088_ = lean_box(0);
v___x_3089_ = l_Lean_firstFrontendMacroScope;
v___x_3090_ = lean_box(0);
v___x_3091_ = l_Lean_OptionFlags_ofOptions(v_options_3075_);
v___x_3092_ = 0;
v___x_3093_ = 0;
v___x_3094_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__1, &l_Lean_Doc_runMarkdown___redArg___closed__1_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__1);
v___x_3095_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__4));
v___x_3096_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__5));
v___x_3097_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__8, &l_Lean_Doc_runMarkdown___redArg___closed__8_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__8);
v___x_3098_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__10, &l_Lean_Doc_runMarkdown___redArg___closed__10_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__10);
v___x_3099_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__11));
v___x_3100_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__12, &l_Lean_Doc_runMarkdown___redArg___closed__12_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__12);
v___x_3101_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__13, &l_Lean_Doc_runMarkdown___redArg___closed__13_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__13);
v___x_3102_ = 1;
v___x_3103_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__14, &l_Lean_Doc_runMarkdown___redArg___closed__14_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__14);
v___x_3104_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3104_, 0, v_env_3073_);
lean_ctor_set(v___x_3104_, 1, v___x_3094_);
lean_ctor_set(v___x_3104_, 2, v___x_3095_);
lean_ctor_set(v___x_3104_, 3, v___x_3096_);
lean_ctor_set(v___x_3104_, 4, v___x_3097_);
lean_ctor_set(v___x_3104_, 5, v___x_3098_);
lean_ctor_set(v___x_3104_, 6, v___x_3100_);
lean_ctor_set(v___x_3104_, 7, v___x_3101_);
lean_ctor_set(v___x_3104_, 8, v___x_3103_);
lean_ctor_set(v___x_3104_, 9, v___x_3099_);
v___x_3105_ = lean_io_get_num_heartbeats();
v___x_3106_ = lean_st_mk_ref(v___x_3104_);
v___x_3147_ = l_Lean_inheritedTraceOptions;
v___x_3148_ = lean_st_ref_get(v___x_3147_);
v___x_3149_ = lean_st_ref_get(v___x_3106_);
v_env_3172_ = lean_ctor_get(v___x_3149_, 0);
lean_inc_ref(v_env_3172_);
lean_dec(v___x_3149_);
v___x_3173_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3172_);
lean_dec_ref(v_env_3172_);
v___x_3174_ = 512;
v___x_3175_ = lean_uint16_land(v___x_3091_, v___x_3174_);
v___x_3176_ = 0;
v___x_3177_ = lean_uint16_dec_eq(v___x_3175_, v___x_3176_);
if (v___x_3177_ == 0)
{
if (v___x_3173_ == 0)
{
v___y_3151_ = v___x_3102_;
goto v___jp_3150_;
}
else
{
v_fileName_3108_ = v___x_3084_;
v_fileMap_3109_ = v___x_3085_;
v_currNamespace_3110_ = v_currNamespace_3076_;
v_openDecls_3111_ = v_openDecls_3077_;
v_initHeartbeats_3112_ = v___x_3105_;
v_maxHeartbeats_3113_ = v___x_3087_;
v_quotContext_3114_ = v___x_3088_;
v_currMacroScope_3115_ = v___x_3089_;
v_cancelTk_x3f_3116_ = v_cancelTk_x3f_3078_;
v_inheritedTraceOptions_3117_ = v___x_3148_;
v_currRecDepth_3118_ = v___x_3086_;
v_ref_3119_ = v___x_3090_;
v_suppressElabErrors_3120_ = v___x_3092_;
v_checkDeprecated_3121_ = v___x_3093_;
v_isRecordingDeps_3122_ = v___x_3092_;
goto v___jp_3107_;
}
}
else
{
if (v___x_3173_ == 0)
{
v_fileName_3108_ = v___x_3084_;
v_fileMap_3109_ = v___x_3085_;
v_currNamespace_3110_ = v_currNamespace_3076_;
v_openDecls_3111_ = v_openDecls_3077_;
v_initHeartbeats_3112_ = v___x_3105_;
v_maxHeartbeats_3113_ = v___x_3087_;
v_quotContext_3114_ = v___x_3088_;
v_currMacroScope_3115_ = v___x_3089_;
v_cancelTk_x3f_3116_ = v_cancelTk_x3f_3078_;
v_inheritedTraceOptions_3117_ = v___x_3148_;
v_currRecDepth_3118_ = v___x_3086_;
v_ref_3119_ = v___x_3090_;
v_suppressElabErrors_3120_ = v___x_3092_;
v_checkDeprecated_3121_ = v___x_3093_;
v_isRecordingDeps_3122_ = v___x_3092_;
goto v___jp_3107_;
}
else
{
v___y_3151_ = v___x_3092_;
goto v___jp_3150_;
}
}
v___jp_3080_:
{
lean_object* v___x_3082_; uint8_t v_tag_3083_; 
v___x_3082_ = lean_mk_io_user_error(v_a_3081_);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___x_3082_, v_tag_3083_};
return _res;
}
v___jp_3107_:
{
lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3123_ = l_Lean_maxRecDepth;
v___x_3124_ = l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(v_options_3075_, v___x_3123_);
lean_inc(v_currMacroScope_3115_);
lean_inc(v_quotContext_3114_);
lean_inc_ref(v_fileMap_3109_);
lean_inc_ref(v_fileName_3108_);
v___x_3125_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3125_, 0, v_fileName_3108_);
lean_ctor_set(v___x_3125_, 1, v_fileMap_3109_);
lean_ctor_set(v___x_3125_, 2, v_options_3075_);
lean_ctor_set(v___x_3125_, 3, v___x_3124_);
lean_ctor_set(v___x_3125_, 4, v_currNamespace_3110_);
lean_ctor_set(v___x_3125_, 5, v_openDecls_3111_);
lean_ctor_set(v___x_3125_, 6, v_initHeartbeats_3112_);
lean_ctor_set(v___x_3125_, 7, v_maxHeartbeats_3113_);
lean_ctor_set(v___x_3125_, 8, v_quotContext_3114_);
lean_ctor_set(v___x_3125_, 9, v_currMacroScope_3115_);
lean_ctor_set(v___x_3125_, 10, v_cancelTk_x3f_3116_);
lean_ctor_set(v___x_3125_, 11, v_inheritedTraceOptions_3117_);
lean_inc(v_ref_3119_);
v___x_3126_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3126_, 0, v___x_3125_);
lean_ctor_set(v___x_3126_, 1, v_currRecDepth_3118_);
lean_ctor_set(v___x_3126_, 2, v_ref_3119_);
lean_ctor_set_uint16(v___x_3126_, sizeof(void*)*3, v___x_3091_);
lean_ctor_set_uint8(v___x_3126_, sizeof(void*)*3 + 2, v_suppressElabErrors_3120_);
lean_ctor_set_uint8(v___x_3126_, sizeof(void*)*3 + 3, v_checkDeprecated_3121_);
lean_ctor_set_uint8(v___x_3126_, sizeof(void*)*3 + 4, v_isRecordingDeps_3122_);
lean_inc(v___x_3106_);
v___x_3127_ = lean_apply_3(v_act_3074_, v___x_3126_, v___x_3106_, lean_box(0));
if (lean_ptr_tag(v___x_3127_) == 0)
{
lean_object* v_a_3128_; lean_object* v___x_3129_; uint8_t v_tag_3130_; 
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3127_, 1);
v___x_3129_ = lean_st_ref_get(v___x_3106_);
lean_dec(v___x_3106_);
lean_dec(v___x_3129_);
v_tag_3130_ = 0;
struct lean_results_1 _res = {v_a_3128_, v_tag_3130_};
return _res;
}
else
{
lean_object* v_a_3131_; 
lean_dec(v___x_3106_);
v_a_3131_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3131_);
lean_dec_ref_known(v___x_3127_, 1);
if (lean_obj_tag(v_a_3131_) == 0)
{
lean_object* v_msg_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; uint8_t v_tag_3135_; 
v_msg_3132_ = lean_ctor_get(v_a_3131_, 1);
lean_inc_ref(v_msg_3132_);
lean_dec_ref_known(v_a_3131_, 2);
v___x_3133_ = l_Lean_MessageData_toString(v_msg_3132_);
v___x_3134_ = lean_mk_io_user_error(v___x_3133_);
v_tag_3135_ = 1;
struct lean_results_1 _res = {v___x_3134_, v_tag_3135_};
return _res;
}
else
{
lean_object* v_id_3136_; lean_object* v___y_3137_; uint8_t v___y_3138_; 
v_id_3136_ = lean_ctor_get(v_a_3131_, 0);
lean_inc(v_id_3136_);
lean_dec_ref_known(v_a_3131_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_3136_);
v___y_3137_ = _res.v0;
v___y_3138_ = _res.v1;
}
if (v___y_3138_ == 0)
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
lean_dec(v_id_3136_);
v___x_3139_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__15));
v___x_3140_ = l_Lean_Name_toString(v___y_3137_, v___x_3102_);
v___x_3141_ = lean_string_append(v___x_3139_, v___x_3140_);
lean_dec_ref(v___x_3140_);
v_a_3081_ = v___x_3141_;
goto v___jp_3080_;
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
lean_dec(v___y_3137_);
v___x_3142_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__16));
v___x_3143_ = l_Nat_reprFast(v_id_3136_);
lean_dec(v_id_3136_);
v___x_3144_ = lean_string_append(v___x_3142_, v___x_3143_);
lean_dec_ref(v___x_3143_);
v___x_3145_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__17));
v___x_3146_ = lean_string_append(v___x_3144_, v___x_3145_);
v_a_3081_ = v___x_3146_;
goto v___jp_3080_;
}
}
}
}
v___jp_3150_:
{
lean_object* v___x_3152_; lean_object* v_env_3153_; lean_object* v_nextMacroScope_3154_; lean_object* v_ngen_3155_; lean_object* v_auxDeclNGen_3156_; lean_object* v_traceState_3157_; lean_object* v_recordedDeps_3158_; lean_object* v_messages_3159_; lean_object* v_infoState_3160_; lean_object* v_snapshotTasks_3161_; lean_object* v___x_3163_; uint8_t v_isShared_3164_; uint8_t v_isSharedCheck_3170_; 
v___x_3152_ = lean_st_ref_take(v___x_3106_);
v_env_3153_ = lean_ctor_get(v___x_3152_, 0);
v_nextMacroScope_3154_ = lean_ctor_get(v___x_3152_, 1);
v_ngen_3155_ = lean_ctor_get(v___x_3152_, 2);
v_auxDeclNGen_3156_ = lean_ctor_get(v___x_3152_, 3);
v_traceState_3157_ = lean_ctor_get(v___x_3152_, 4);
v_recordedDeps_3158_ = lean_ctor_get(v___x_3152_, 6);
v_messages_3159_ = lean_ctor_get(v___x_3152_, 7);
v_infoState_3160_ = lean_ctor_get(v___x_3152_, 8);
v_snapshotTasks_3161_ = lean_ctor_get(v___x_3152_, 9);
v_isSharedCheck_3170_ = !lean_is_exclusive(v___x_3152_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; 
v_unused_3171_ = lean_ctor_get(v___x_3152_, 5);
lean_dec(v_unused_3171_);
v___x_3163_ = v___x_3152_;
v_isShared_3164_ = v_isSharedCheck_3170_;
goto v_resetjp_3162_;
}
else
{
lean_inc(v_snapshotTasks_3161_);
lean_inc(v_infoState_3160_);
lean_inc(v_messages_3159_);
lean_inc(v_recordedDeps_3158_);
lean_inc(v_traceState_3157_);
lean_inc(v_auxDeclNGen_3156_);
lean_inc(v_ngen_3155_);
lean_inc(v_nextMacroScope_3154_);
lean_inc(v_env_3153_);
lean_dec(v___x_3152_);
v___x_3163_ = lean_box(0);
v_isShared_3164_ = v_isSharedCheck_3170_;
goto v_resetjp_3162_;
}
v_resetjp_3162_:
{
lean_object* v___x_3165_; lean_object* v___x_3167_; 
v___x_3165_ = l_Lean_Kernel_enableDiag(v_env_3153_, v___y_3151_);
if (v_isShared_3164_ == 0)
{
lean_ctor_set(v___x_3163_, 5, v___x_3098_);
lean_ctor_set(v___x_3163_, 0, v___x_3165_);
v___x_3167_ = v___x_3163_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___x_3165_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v_nextMacroScope_3154_);
lean_ctor_set(v_reuseFailAlloc_3169_, 2, v_ngen_3155_);
lean_ctor_set(v_reuseFailAlloc_3169_, 3, v_auxDeclNGen_3156_);
lean_ctor_set(v_reuseFailAlloc_3169_, 4, v_traceState_3157_);
lean_ctor_set(v_reuseFailAlloc_3169_, 5, v___x_3098_);
lean_ctor_set(v_reuseFailAlloc_3169_, 6, v_recordedDeps_3158_);
lean_ctor_set(v_reuseFailAlloc_3169_, 7, v_messages_3159_);
lean_ctor_set(v_reuseFailAlloc_3169_, 8, v_infoState_3160_);
lean_ctor_set(v_reuseFailAlloc_3169_, 9, v_snapshotTasks_3161_);
v___x_3167_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
lean_object* v___x_3168_; 
v___x_3168_ = lean_st_ref_put(v___x_3106_, v___x_3167_);
v_fileName_3108_ = v___x_3084_;
v_fileMap_3109_ = v___x_3085_;
v_currNamespace_3110_ = v_currNamespace_3076_;
v_openDecls_3111_ = v_openDecls_3077_;
v_initHeartbeats_3112_ = v___x_3105_;
v_maxHeartbeats_3113_ = v___x_3087_;
v_quotContext_3114_ = v___x_3088_;
v_currMacroScope_3115_ = v___x_3089_;
v_cancelTk_x3f_3116_ = v_cancelTk_x3f_3078_;
v_inheritedTraceOptions_3117_ = v___x_3148_;
v_currRecDepth_3118_ = v___x_3086_;
v_ref_3119_ = v___x_3090_;
v_suppressElabErrors_3120_ = v___x_3092_;
v_checkDeprecated_3121_ = v___x_3093_;
v_isRecordingDeps_3122_ = v___x_3092_;
goto v___jp_3107_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg___boxed(lean_object* v_env_3178_, lean_object* v_act_3179_, lean_object* v_options_3180_, lean_object* v_currNamespace_3181_, lean_object* v_openDecls_3182_, lean_object* v_cancelTk_x3f_3183_, lean_object* v_a_3184_){
_start:
{
lean_object* v_res_3185_; 
{
struct lean_results_1 _res = l_Lean_Doc_runMarkdown___redArg(v_env_3178_, v_act_3179_, v_options_3180_, v_currNamespace_3181_, v_openDecls_3182_, v_cancelTk_x3f_3183_);
v_res_3185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3185_, 0, _res.v0);
}
return v_res_3185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_runMarkdown(lean_object* v_00_u03b1_3186_, lean_object* v_env_3187_, lean_object* v_act_3188_, lean_object* v_options_3189_, lean_object* v_currNamespace_3190_, lean_object* v_openDecls_3191_, lean_object* v_cancelTk_x3f_3192_){
_start:
{
return l_Lean_Doc_runMarkdown___redArg(v_env_3187_, v_act_3188_, v_options_3189_, v_currNamespace_3190_, v_openDecls_3191_, v_cancelTk_x3f_3192_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___boxed(lean_object* v_00_u03b1_3196_, lean_object* v_env_3197_, lean_object* v_act_3198_, lean_object* v_options_3199_, lean_object* v_currNamespace_3200_, lean_object* v_openDecls_3201_, lean_object* v_cancelTk_x3f_3202_, lean_object* v_a_3203_){
_start:
{
lean_object* v_res_3204_; 
{
struct lean_results_1 _res = l_Lean_Doc_runMarkdown(v_00_u03b1_3196_, v_env_3197_, v_act_3198_, v_options_3199_, v_currNamespace_3200_, v_openDecls_3201_, v_cancelTk_x3f_3202_);
v_res_3204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3204_, 0, _res.v0);
}
return v_res_3204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(lean_object* v_x_3205_, size_t v_sz_3206_, size_t v_i_3207_, lean_object* v_bs_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_){
_start:
{
uint8_t v___x_3213_; 
v___x_3213_ = lean_usize_dec_lt(v_i_3207_, v_sz_3206_);
if (v___x_3213_ == 0)
{
uint8_t v_tag_3214_; 
lean_dec_ref(v_x_3205_);
v_tag_3214_ = 0;
struct lean_results_1 _res = {v_bs_3208_, v_tag_3214_};
return _res;
}
else
{
lean_object* v_v_3215_; lean_object* v___x_3216_; lean_object* v_bs_x27_3217_; lean_object* v___y_3218_; uint8_t v___y_3219_; 
v_v_3215_ = lean_array_uget(v_bs_3208_, v_i_3207_);
v___x_3216_ = lean_unsigned_to_nat(0u);
v_bs_x27_3217_ = lean_array_uset(v_bs_3208_, v_i_3207_, v___x_3216_);
lean_inc_ref(v_x_3205_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3205_, v_v_3215_, v___y_3209_, v___y_3210_, v___y_3211_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
size_t v___x_3220_; size_t v___x_3221_; lean_object* v___x_3222_; 
v___x_3220_ = ((size_t)1ULL);
v___x_3221_ = lean_usize_add(v_i_3207_, v___x_3220_);
v___x_3222_ = lean_array_uset(v_bs_x27_3217_, v_i_3207_, v___y_3218_);
v_i_3207_ = v___x_3221_;
v_bs_3208_ = v___x_3222_;
goto _start;
}
else
{
uint8_t v_tag_3225_; 
lean_dec_ref(v_bs_x27_3217_);
lean_dec_ref(v_x_3205_);
v_tag_3225_ = 1;
struct lean_results_1 _res = {v___y_3218_, v_tag_3225_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed(lean_object* v_x_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_){
_start:
{
lean_object* v_res_3232_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(v_x_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
v_res_3232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3232_, 0, _res.v0);
}
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec(v___y_3228_);
return v_res_3232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(lean_object* v_x_3235_, size_t v_sz_3236_, size_t v___x_3237_, lean_object* v_content_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_){
_start:
{
lean_object* v___y_3243_; uint8_t v___y_3244_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3235_, v_sz_3236_, v___x_3237_, v_content_3238_, v___y_3239_, v___y_3240_, v___y_3241_);
v___y_3243_ = _res.v0;
v___y_3244_ = _res.v1;
}
if (v___y_3244_ == 0)
{
lean_object* v___x_3245_; uint8_t v_tag_3246_; 
v___x_3245_ = l_Lean_Doc_joinInlines(v___y_3243_);
lean_dec(v___y_3243_);
v_tag_3246_ = 0;
struct lean_results_1 _res = {v___x_3245_, v_tag_3246_};
return _res;
}
else
{
uint8_t v_tag_3247_; 
v_tag_3247_ = 1;
struct lean_results_1 _res = {v___y_3243_, v_tag_3247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed(lean_object* v_x_3248_, lean_object* v_sz_3249_, lean_object* v___x_3250_, lean_object* v_content_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_){
_start:
{
size_t v_sz_boxed_3256_; size_t v___x_3436__boxed_3257_; lean_object* v_res_3258_; 
v_sz_boxed_3256_ = lean_unbox_usize(v_sz_3249_);
lean_dec(v_sz_3249_);
v___x_3436__boxed_3257_ = lean_unbox_usize(v___x_3250_);
lean_dec(v___x_3250_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(v_x_3248_, v_sz_boxed_3256_, v___x_3436__boxed_3257_, v_content_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v_res_3258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3258_, 0, _res.v0);
}
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
return v_res_3258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(lean_object* v_x_3259_, lean_object* v_x_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v_pieces_3266_; lean_object* v_pieces_3270_; 
switch(lean_ptr_tag(v_x_3260_))
{
case 0:
{
lean_object* v_string_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; uint8_t v_tag_3278_; 
lean_dec_ref(v_x_3259_);
v_string_3273_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_string_3273_);
lean_dec_ref_known(v_x_3260_, 1);
v___x_3274_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_string_3273_);
lean_dec_ref(v_string_3273_);
v___x_3275_ = lean_unsigned_to_nat(1u);
v___x_3276_ = lean_mk_empty_array_with_capacity(v___x_3275_);
v___x_3277_ = lean_array_push(v___x_3276_, v___x_3274_);
v_tag_3278_ = 0;
struct lean_results_1 _res = {v___x_3277_, v_tag_3278_};
return _res;
}
case 1:
{
lean_object* v_content_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3334_; 
v_content_3279_ = lean_ctor_get(v_x_3260_, 0);
v_isSharedCheck_3334_ = !lean_is_exclusive(v_x_3260_);
if (v_isSharedCheck_3334_ == 0)
{
v___x_3281_ = v_x_3260_;
v_isShared_3282_ = v_isSharedCheck_3334_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_content_3279_);
lean_dec(v_x_3260_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3334_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v___x_3284_; 
if (v_isShared_3282_ == 0)
{
lean_ctor_set_tag(v___x_3281_, 9);
v___x_3284_ = v___x_3281_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v_content_3279_);
v___x_3284_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
lean_object* v___x_3285_; lean_object* v_snd_3286_; lean_object* v_fst_3287_; lean_object* v_fst_3288_; lean_object* v_snd_3289_; lean_object* v_pieces_3291_; uint8_t v_inEmph_3299_; uint8_t v_inBold_3300_; uint8_t v_inLink_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3332_; 
v___x_3285_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_3284_);
v_snd_3286_ = lean_ctor_get(v___x_3285_, 1);
lean_inc(v_snd_3286_);
v_fst_3287_ = lean_ctor_get(v___x_3285_, 0);
lean_inc(v_fst_3287_);
lean_dec_ref(v___x_3285_);
v_fst_3288_ = lean_ctor_get(v_snd_3286_, 0);
lean_inc(v_fst_3288_);
v_snd_3289_ = lean_ctor_get(v_snd_3286_, 1);
lean_inc(v_snd_3289_);
lean_dec(v_snd_3286_);
v_inEmph_3299_ = lean_ctor_get_uint8(v_x_3259_, 0);
v_inBold_3300_ = lean_ctor_get_uint8(v_x_3259_, 1);
v_inLink_3301_ = lean_ctor_get_uint8(v_x_3259_, 2);
v_isSharedCheck_3332_ = !lean_is_exclusive(v_x_3259_);
if (v_isSharedCheck_3332_ == 0)
{
v___x_3303_ = v_x_3259_;
v_isShared_3304_ = v_isSharedCheck_3332_;
goto v_resetjp_3302_;
}
else
{
lean_dec(v_x_3259_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3332_;
goto v_resetjp_3302_;
}
v___jp_3290_:
{
lean_object* v___x_3292_; lean_object* v___x_3293_; uint8_t v___x_3294_; 
v___x_3292_ = lean_string_utf8_byte_size(v_snd_3289_);
v___x_3293_ = lean_unsigned_to_nat(0u);
v___x_3294_ = lean_nat_dec_eq(v___x_3292_, v___x_3293_);
if (v___x_3294_ == 0)
{
lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3295_ = lean_unsigned_to_nat(1u);
v___x_3296_ = lean_mk_empty_array_with_capacity(v___x_3295_);
v___x_3297_ = lean_array_push(v___x_3296_, v_snd_3289_);
v___x_3298_ = lean_array_push(v_pieces_3291_, v___x_3297_);
v_pieces_3270_ = v___x_3298_;
goto v___jp_3269_;
}
else
{
lean_dec(v_snd_3289_);
v_pieces_3270_ = v_pieces_3291_;
goto v___jp_3269_;
}
}
v_resetjp_3302_:
{
uint8_t v___x_3305_; lean_object* v___x_3307_; 
v___x_3305_ = 1;
if (v_isShared_3304_ == 0)
{
v___x_3307_ = v___x_3303_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3331_; 
v_reuseFailAlloc_3331_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3331_, 1, v_inBold_3300_);
lean_ctor_set_uint8(v_reuseFailAlloc_3331_, 2, v_inLink_3301_);
v___x_3307_ = v_reuseFailAlloc_3331_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
lean_object* v___y_3308_; uint8_t v___y_3309_; 
lean_ctor_set_uint8(v___x_3307_, 0, v___x_3305_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3307_, v_fst_3288_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3308_ = _res.v0;
v___y_3309_ = _res.v1;
}
if (v___y_3309_ == 0)
{
lean_object* v_pieces_3311_; lean_object* v_pieces_3318_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; 
v___x_3323_ = lean_unsigned_to_nat(0u);
v___x_3324_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_3325_ = lean_string_utf8_byte_size(v_fst_3287_);
v___x_3326_ = lean_nat_dec_eq(v___x_3325_, v___x_3323_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3327_ = lean_unsigned_to_nat(1u);
v___x_3328_ = lean_mk_empty_array_with_capacity(v___x_3327_);
v___x_3329_ = lean_array_push(v___x_3328_, v_fst_3287_);
v___x_3330_ = lean_array_push(v___x_3324_, v___x_3329_);
v_pieces_3318_ = v___x_3330_;
goto v___jp_3317_;
}
else
{
lean_dec(v_fst_3287_);
v_pieces_3318_ = v___x_3324_;
goto v___jp_3317_;
}
v___jp_3310_:
{
lean_object* v___x_3312_; 
v___x_3312_ = lean_array_push(v_pieces_3311_, v___y_3308_);
if (v_inEmph_3299_ == 0)
{
lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3313_ = lean_unsigned_to_nat(1u);
v___x_3314_ = lean_mk_empty_array_with_capacity(v___x_3313_);
lean_dec_ref(v___x_3314_);
v___x_3315_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_3316_ = lean_array_push(v___x_3312_, v___x_3315_);
v_pieces_3291_ = v___x_3316_;
goto v___jp_3290_;
}
else
{
v_pieces_3291_ = v___x_3312_;
goto v___jp_3290_;
}
}
v___jp_3317_:
{
if (v_inEmph_3299_ == 0)
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
v___x_3319_ = lean_unsigned_to_nat(1u);
v___x_3320_ = lean_mk_empty_array_with_capacity(v___x_3319_);
lean_dec_ref(v___x_3320_);
v___x_3321_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_3322_ = lean_array_push(v_pieces_3318_, v___x_3321_);
v_pieces_3311_ = v___x_3322_;
goto v___jp_3310_;
}
else
{
v_pieces_3311_ = v_pieces_3318_;
goto v___jp_3310_;
}
}
}
else
{
lean_dec(v_snd_3289_);
lean_dec(v_fst_3287_);
struct lean_results_1 _res = {v___y_3308_, v___y_3309_};
return _res;
}
}
}
}
}
}
case 2:
{
lean_object* v_content_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3390_; 
v_content_3335_ = lean_ctor_get(v_x_3260_, 0);
v_isSharedCheck_3390_ = !lean_is_exclusive(v_x_3260_);
if (v_isSharedCheck_3390_ == 0)
{
v___x_3337_ = v_x_3260_;
v_isShared_3338_ = v_isSharedCheck_3390_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_content_3335_);
lean_dec(v_x_3260_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3390_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3340_; 
if (v_isShared_3338_ == 0)
{
lean_ctor_set_tag(v___x_3337_, 9);
v___x_3340_ = v___x_3337_;
goto v_reusejp_3339_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v_content_3335_);
v___x_3340_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3339_;
}
v_reusejp_3339_:
{
lean_object* v___x_3341_; lean_object* v_snd_3342_; lean_object* v_fst_3343_; lean_object* v_fst_3344_; lean_object* v_snd_3345_; lean_object* v_pieces_3347_; uint8_t v_inEmph_3355_; uint8_t v_inBold_3356_; uint8_t v_inLink_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3388_; 
v___x_3341_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_3340_);
v_snd_3342_ = lean_ctor_get(v___x_3341_, 1);
lean_inc(v_snd_3342_);
v_fst_3343_ = lean_ctor_get(v___x_3341_, 0);
lean_inc(v_fst_3343_);
lean_dec_ref(v___x_3341_);
v_fst_3344_ = lean_ctor_get(v_snd_3342_, 0);
lean_inc(v_fst_3344_);
v_snd_3345_ = lean_ctor_get(v_snd_3342_, 1);
lean_inc(v_snd_3345_);
lean_dec(v_snd_3342_);
v_inEmph_3355_ = lean_ctor_get_uint8(v_x_3259_, 0);
v_inBold_3356_ = lean_ctor_get_uint8(v_x_3259_, 1);
v_inLink_3357_ = lean_ctor_get_uint8(v_x_3259_, 2);
v_isSharedCheck_3388_ = !lean_is_exclusive(v_x_3259_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3359_ = v_x_3259_;
v_isShared_3360_ = v_isSharedCheck_3388_;
goto v_resetjp_3358_;
}
else
{
lean_dec(v_x_3259_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3388_;
goto v_resetjp_3358_;
}
v___jp_3346_:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; uint8_t v___x_3350_; 
v___x_3348_ = lean_string_utf8_byte_size(v_snd_3345_);
v___x_3349_ = lean_unsigned_to_nat(0u);
v___x_3350_ = lean_nat_dec_eq(v___x_3348_, v___x_3349_);
if (v___x_3350_ == 0)
{
lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3351_ = lean_unsigned_to_nat(1u);
v___x_3352_ = lean_mk_empty_array_with_capacity(v___x_3351_);
v___x_3353_ = lean_array_push(v___x_3352_, v_snd_3345_);
v___x_3354_ = lean_array_push(v_pieces_3347_, v___x_3353_);
v_pieces_3266_ = v___x_3354_;
goto v___jp_3265_;
}
else
{
lean_dec(v_snd_3345_);
v_pieces_3266_ = v_pieces_3347_;
goto v___jp_3265_;
}
}
v_resetjp_3358_:
{
uint8_t v___x_3361_; lean_object* v___x_3363_; 
v___x_3361_ = 1;
if (v_isShared_3360_ == 0)
{
v___x_3363_ = v___x_3359_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3387_, 0, v_inEmph_3355_);
lean_ctor_set_uint8(v_reuseFailAlloc_3387_, 2, v_inLink_3357_);
v___x_3363_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
lean_object* v___y_3364_; uint8_t v___y_3365_; 
lean_ctor_set_uint8(v___x_3363_, 1, v___x_3361_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3363_, v_fst_3344_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3364_ = _res.v0;
v___y_3365_ = _res.v1;
}
if (v___y_3365_ == 0)
{
lean_object* v_pieces_3367_; lean_object* v_pieces_3374_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; uint8_t v___x_3382_; 
v___x_3379_ = lean_unsigned_to_nat(0u);
v___x_3380_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_3381_ = lean_string_utf8_byte_size(v_fst_3343_);
v___x_3382_ = lean_nat_dec_eq(v___x_3381_, v___x_3379_);
if (v___x_3382_ == 0)
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3383_ = lean_unsigned_to_nat(1u);
v___x_3384_ = lean_mk_empty_array_with_capacity(v___x_3383_);
v___x_3385_ = lean_array_push(v___x_3384_, v_fst_3343_);
v___x_3386_ = lean_array_push(v___x_3380_, v___x_3385_);
v_pieces_3374_ = v___x_3386_;
goto v___jp_3373_;
}
else
{
lean_dec(v_fst_3343_);
v_pieces_3374_ = v___x_3380_;
goto v___jp_3373_;
}
v___jp_3366_:
{
lean_object* v___x_3368_; 
v___x_3368_ = lean_array_push(v_pieces_3367_, v___y_3364_);
if (v_inBold_3356_ == 0)
{
lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; 
v___x_3369_ = lean_unsigned_to_nat(1u);
v___x_3370_ = lean_mk_empty_array_with_capacity(v___x_3369_);
lean_dec_ref(v___x_3370_);
v___x_3371_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_3372_ = lean_array_push(v___x_3368_, v___x_3371_);
v_pieces_3347_ = v___x_3372_;
goto v___jp_3346_;
}
else
{
v_pieces_3347_ = v___x_3368_;
goto v___jp_3346_;
}
}
v___jp_3373_:
{
if (v_inBold_3356_ == 0)
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3375_ = lean_unsigned_to_nat(1u);
v___x_3376_ = lean_mk_empty_array_with_capacity(v___x_3375_);
lean_dec_ref(v___x_3376_);
v___x_3377_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_3378_ = lean_array_push(v_pieces_3374_, v___x_3377_);
v_pieces_3367_ = v___x_3378_;
goto v___jp_3366_;
}
else
{
v_pieces_3367_ = v_pieces_3374_;
goto v___jp_3366_;
}
}
}
else
{
lean_dec(v_snd_3345_);
lean_dec(v_fst_3343_);
struct lean_results_1 _res = {v___y_3364_, v___y_3365_};
return _res;
}
}
}
}
}
}
case 3:
{
lean_object* v_string_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v_tag_3396_; 
lean_dec_ref(v_x_3259_);
v_string_3391_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_string_3391_);
lean_dec_ref_known(v_x_3260_, 1);
v___x_3392_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(v_string_3391_);
v___x_3393_ = lean_unsigned_to_nat(1u);
v___x_3394_ = lean_mk_empty_array_with_capacity(v___x_3393_);
v___x_3395_ = lean_array_push(v___x_3394_, v___x_3392_);
v_tag_3396_ = 0;
struct lean_results_1 _res = {v___x_3395_, v_tag_3396_};
return _res;
}
case 4:
{
uint8_t v_mode_3397_; 
lean_dec_ref(v_x_3259_);
v_mode_3397_ = lean_ctor_get_uint8(v_x_3260_, sizeof(void*)*1);
if (v_mode_3397_ == 0)
{
lean_object* v_string_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; uint8_t v_tag_3405_; 
v_string_3398_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_string_3398_);
lean_dec_ref_known(v_x_3260_, 1);
v___x_3399_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9));
v___x_3400_ = lean_string_append(v___x_3399_, v_string_3398_);
lean_dec_ref(v_string_3398_);
v___x_3401_ = lean_string_append(v___x_3400_, v___x_3399_);
v___x_3402_ = lean_unsigned_to_nat(1u);
v___x_3403_ = lean_mk_empty_array_with_capacity(v___x_3402_);
v___x_3404_ = lean_array_push(v___x_3403_, v___x_3401_);
v_tag_3405_ = 0;
struct lean_results_1 _res = {v___x_3404_, v_tag_3405_};
return _res;
}
else
{
lean_object* v_string_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; uint8_t v_tag_3413_; 
v_string_3406_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_string_3406_);
lean_dec_ref_known(v_x_3260_, 1);
v___x_3407_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10));
v___x_3408_ = lean_string_append(v___x_3407_, v_string_3406_);
lean_dec_ref(v_string_3406_);
v___x_3409_ = lean_string_append(v___x_3408_, v___x_3407_);
v___x_3410_ = lean_unsigned_to_nat(1u);
v___x_3411_ = lean_mk_empty_array_with_capacity(v___x_3410_);
v___x_3412_ = lean_array_push(v___x_3411_, v___x_3409_);
v_tag_3413_ = 0;
struct lean_results_1 _res = {v___x_3412_, v_tag_3413_};
return _res;
}
}
case 5:
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; uint8_t v_tag_3417_; 
lean_dec_ref_known(v_x_3260_, 1);
lean_dec_ref(v_x_3259_);
v___x_3414_ = lean_unsigned_to_nat(2u);
v___x_3415_ = lean_mk_empty_array_with_capacity(v___x_3414_);
lean_dec_ref(v___x_3415_);
v___x_3416_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11));
v_tag_3417_ = 0;
struct lean_results_1 _res = {v___x_3416_, v_tag_3417_};
return _res;
}
case 6:
{
uint8_t v_inLink_3418_; 
v_inLink_3418_ = lean_ctor_get_uint8(v_x_3259_, 2);
if (v_inLink_3418_ == 0)
{
lean_object* v_content_3419_; lean_object* v_url_3420_; uint8_t v_inEmph_3421_; uint8_t v_inBold_3422_; lean_object* v___x_3424_; uint8_t v_isShared_3425_; uint8_t v_isSharedCheck_3447_; 
v_content_3419_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_content_3419_);
v_url_3420_ = lean_ctor_get(v_x_3260_, 1);
lean_inc_ref(v_url_3420_);
lean_dec_ref_known(v_x_3260_, 2);
v_inEmph_3421_ = lean_ctor_get_uint8(v_x_3259_, 0);
v_inBold_3422_ = lean_ctor_get_uint8(v_x_3259_, 1);
v_isSharedCheck_3447_ = !lean_is_exclusive(v_x_3259_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3424_ = v_x_3259_;
v_isShared_3425_ = v_isSharedCheck_3447_;
goto v_resetjp_3423_;
}
else
{
lean_dec(v_x_3259_);
v___x_3424_ = lean_box(0);
v_isShared_3425_ = v_isSharedCheck_3447_;
goto v_resetjp_3423_;
}
v_resetjp_3423_:
{
uint8_t v___x_3426_; lean_object* v___x_3428_; 
v___x_3426_ = 1;
if (v_isShared_3425_ == 0)
{
v___x_3428_ = v___x_3424_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3446_, 0, v_inEmph_3421_);
lean_ctor_set_uint8(v_reuseFailAlloc_3446_, 1, v_inBold_3422_);
v___x_3428_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
lean_object* v___x_3429_; lean_object* v___y_3430_; uint8_t v___y_3431_; 
lean_ctor_set_uint8(v___x_3428_, 2, v___x_3426_);
v___x_3429_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_3429_, 0, v_content_3419_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3428_, v___x_3429_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3430_ = _res.v0;
v___y_3431_ = _res.v1;
}
if (v___y_3431_ == 0)
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; uint8_t v_tag_3445_; 
v___x_3432_ = lean_unsigned_to_nat(1u);
v___x_3433_ = lean_mk_empty_array_with_capacity(v___x_3432_);
v___x_3434_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_3435_ = lean_string_append(v___x_3434_, v_url_3420_);
lean_dec_ref(v_url_3420_);
v___x_3436_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_3437_ = lean_string_append(v___x_3435_, v___x_3436_);
v___x_3438_ = lean_array_push(v___x_3433_, v___x_3437_);
v___x_3439_ = lean_unsigned_to_nat(3u);
v___x_3440_ = lean_mk_empty_array_with_capacity(v___x_3439_);
lean_dec_ref(v___x_3440_);
v___x_3441_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16);
v___x_3442_ = lean_array_push(v___x_3441_, v___y_3430_);
v___x_3443_ = lean_array_push(v___x_3442_, v___x_3438_);
v___x_3444_ = l_Lean_Doc_joinInlines(v___x_3443_);
lean_dec_ref(v___x_3443_);
v_tag_3445_ = 0;
struct lean_results_1 _res = {v___x_3444_, v_tag_3445_};
return _res;
}
else
{
lean_dec_ref(v_url_3420_);
struct lean_results_1 _res = {v___y_3430_, v___y_3431_};
return _res;
}
}
}
}
else
{
lean_object* v_content_3448_; size_t v_sz_3449_; size_t v___x_3450_; lean_object* v___y_3451_; uint8_t v___y_3452_; 
v_content_3448_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_content_3448_);
lean_dec_ref_known(v_x_3260_, 2);
v_sz_3449_ = lean_array_size(v_content_3448_);
v___x_3450_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3259_, v_sz_3449_, v___x_3450_, v_content_3448_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3451_ = _res.v0;
v___y_3452_ = _res.v1;
}
if (v___y_3452_ == 0)
{
lean_object* v___x_3453_; uint8_t v_tag_3454_; 
v___x_3453_ = l_Lean_Doc_joinInlines(v___y_3451_);
lean_dec(v___y_3451_);
v_tag_3454_ = 0;
struct lean_results_1 _res = {v___x_3453_, v_tag_3454_};
return _res;
}
else
{
uint8_t v_tag_3455_; 
v_tag_3455_ = 1;
struct lean_results_1 _res = {v___y_3451_, v_tag_3455_};
return _res;
}
}
}
case 7:
{
lean_object* v_name_3456_; lean_object* v_content_3457_; size_t v_sz_3458_; size_t v___x_3459_; lean_object* v___y_3460_; uint8_t v___y_3461_; 
v_name_3456_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_name_3456_);
v_content_3457_ = lean_ctor_get(v_x_3260_, 1);
lean_inc_ref(v_content_3457_);
lean_dec_ref_known(v_x_3260_, 2);
v_sz_3458_ = lean_array_size(v_content_3457_);
v___x_3459_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3259_, v_sz_3458_, v___x_3459_, v_content_3457_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3460_ = _res.v0;
v___y_3461_ = _res.v1;
}
if (v___y_3461_ == 0)
{
lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___y_3466_; uint8_t v___y_3467_; 
v___x_3462_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_3463_ = l_Lean_Doc_joinInlines(v___y_3460_);
lean_dec(v___y_3460_);
v___x_3464_ = lean_array_to_list(v___x_3463_);
v___x_3465_ = l_String_intercalate(v___x_3462_, v___x_3464_);
lean_inc_ref(v_name_3456_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_3456_, v___x_3465_, v_a_3261_);
v___y_3466_ = _res.v0;
v___y_3467_ = _res.v1;
}
if (v___y_3467_ == 0)
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; uint8_t v_tag_3475_; 
lean_dec(v___y_3466_);
v___x_3468_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_3469_ = lean_string_append(v___x_3468_, v_name_3456_);
lean_dec_ref(v_name_3456_);
v___x_3470_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17));
v___x_3471_ = lean_string_append(v___x_3469_, v___x_3470_);
v___x_3472_ = lean_unsigned_to_nat(1u);
v___x_3473_ = lean_mk_empty_array_with_capacity(v___x_3472_);
v___x_3474_ = lean_array_push(v___x_3473_, v___x_3471_);
v_tag_3475_ = 0;
struct lean_results_1 _res = {v___x_3474_, v_tag_3475_};
return _res;
}
else
{
uint8_t v_tag_3476_; 
lean_dec_ref(v_name_3456_);
v_tag_3476_ = 1;
struct lean_results_1 _res = {v___y_3466_, v_tag_3476_};
return _res;
}
}
else
{
uint8_t v_tag_3477_; 
lean_dec_ref(v_name_3456_);
v_tag_3477_ = 1;
struct lean_results_1 _res = {v___y_3460_, v_tag_3477_};
return _res;
}
}
case 8:
{
lean_object* v_alt_3478_; lean_object* v_url_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; uint8_t v_tag_3491_; 
lean_dec_ref(v_x_3259_);
v_alt_3478_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_alt_3478_);
v_url_3479_ = lean_ctor_get(v_x_3260_, 1);
lean_inc_ref(v_url_3479_);
lean_dec_ref_known(v_x_3260_, 2);
v___x_3480_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18));
v___x_3481_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_alt_3478_);
lean_dec_ref(v_alt_3478_);
v___x_3482_ = lean_string_append(v___x_3480_, v___x_3481_);
lean_dec_ref(v___x_3481_);
v___x_3483_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_3484_ = lean_string_append(v___x_3482_, v___x_3483_);
v___x_3485_ = lean_string_append(v___x_3484_, v_url_3479_);
lean_dec_ref(v_url_3479_);
v___x_3486_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_3487_ = lean_string_append(v___x_3485_, v___x_3486_);
v___x_3488_ = lean_unsigned_to_nat(1u);
v___x_3489_ = lean_mk_empty_array_with_capacity(v___x_3488_);
v___x_3490_ = lean_array_push(v___x_3489_, v___x_3487_);
v_tag_3491_ = 0;
struct lean_results_1 _res = {v___x_3490_, v_tag_3491_};
return _res;
}
case 9:
{
lean_object* v_content_3492_; size_t v_sz_3493_; size_t v___x_3494_; lean_object* v___y_3495_; uint8_t v___y_3496_; 
v_content_3492_ = lean_ctor_get(v_x_3260_, 0);
lean_inc_ref(v_content_3492_);
lean_dec_ref_known(v_x_3260_, 1);
v_sz_3493_ = lean_array_size(v_content_3492_);
v___x_3494_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3259_, v_sz_3493_, v___x_3494_, v_content_3492_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3495_ = _res.v0;
v___y_3496_ = _res.v1;
}
if (v___y_3496_ == 0)
{
lean_object* v___x_3497_; uint8_t v_tag_3498_; 
v___x_3497_ = l_Lean_Doc_joinInlines(v___y_3495_);
lean_dec(v___y_3495_);
v_tag_3498_ = 0;
struct lean_results_1 _res = {v___x_3497_, v_tag_3498_};
return _res;
}
else
{
uint8_t v_tag_3499_; 
v_tag_3499_ = 1;
struct lean_results_1 _res = {v___y_3495_, v_tag_3499_};
return _res;
}
}
case 10:
{
lean_object* v_container_3500_; 
v_container_3500_ = lean_ctor_get(v_x_3260_, 0);
if (lean_obj_tag(v_container_3500_) == 0)
{
lean_object* v_content_3501_; lean_object* v_val_3502_; lean_object* v___f_3503_; size_t v_sz_3504_; size_t v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v_fallback_3508_; lean_object* v___x_3509_; lean_object* v___y_3510_; uint8_t v___y_3511_; 
lean_inc_ref(v_container_3500_);
v_content_3501_ = lean_ctor_get(v_x_3260_, 1);
lean_inc_ref_n(v_content_3501_, 2);
lean_dec_ref_known(v_x_3260_, 2);
v_val_3502_ = lean_ctor_get(v_container_3500_, 0);
lean_inc(v_val_3502_);
lean_dec_ref_known(v_container_3500_, 1);
lean_inc_ref_n(v_x_3259_, 2);
v___f_3503_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3503_, 0, v_x_3259_);
v_sz_3504_ = lean_array_size(v_content_3501_);
v___x_3505_ = ((size_t)0ULL);
v___x_3506_ = lean_box_usize(v_sz_3504_);
v___x_3507_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1));
v_fallback_3508_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v_fallback_3508_, 0, v_x_3259_);
lean_closure_set(v_fallback_3508_, 1, v___x_3506_);
lean_closure_set(v_fallback_3508_, 2, v___x_3507_);
lean_closure_set(v_fallback_3508_, 3, v_content_3501_);
v___x_3509_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_3502_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v___x_3509_, v_a_3262_, v_a_3263_);
v___y_3510_ = _res.v0;
v___y_3511_ = _res.v1;
}
lean_dec(v___x_3509_);
if (v___y_3511_ == 0)
{
if (!lean_is_scalar(v___y_3510_))
{
lean_object* v_val_3517_; lean_object* v___x_3518_; 
lean_dec_ref(v_x_3259_);
v_val_3517_ = lean_ctor_get(v___y_3510_, 0);
lean_inc(v_val_3517_);
lean_dec_ref_known(v___y_3510_, 1);
v___x_3518_ = lean_apply_3(v_val_3517_, v___f_3503_, v_val_3502_, v_content_3501_);
return l_Lean_Doc_withRendererFallback(v_fallback_3508_, v___x_3518_, v_a_3261_, v_a_3262_, v_a_3263_);
}
else
{
lean_object* v___y_3512_; uint8_t v___y_3513_; 
lean_dec_ref(v_fallback_3508_);
lean_dec_ref(v___f_3503_);
lean_dec(v_val_3502_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3259_, v_sz_3504_, v___x_3505_, v_content_3501_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3512_ = _res.v0;
v___y_3513_ = _res.v1;
}
if (v___y_3513_ == 0)
{
lean_object* v___x_3514_; uint8_t v_tag_3515_; 
v___x_3514_ = l_Lean_Doc_joinInlines(v___y_3512_);
lean_dec(v___y_3512_);
v_tag_3515_ = 0;
struct lean_results_1 _res = {v___x_3514_, v_tag_3515_};
return _res;
}
else
{
uint8_t v_tag_3516_; 
v_tag_3516_ = 1;
struct lean_results_1 _res = {v___y_3512_, v_tag_3516_};
return _res;
}
}
}
else
{
uint8_t v_tag_3521_; 
lean_dec_ref(v_fallback_3508_);
lean_dec_ref(v___f_3503_);
lean_dec(v_val_3502_);
lean_dec_ref(v_content_3501_);
lean_dec_ref(v_x_3259_);
v_tag_3521_ = 1;
struct lean_results_1 _res = {v___y_3510_, v_tag_3521_};
return _res;
}
}
else
{
lean_object* v_content_3522_; size_t v_sz_3523_; size_t v___x_3524_; lean_object* v___y_3525_; uint8_t v___y_3526_; 
v_content_3522_ = lean_ctor_get(v_x_3260_, 1);
lean_inc_ref(v_content_3522_);
lean_dec_ref_known(v_x_3260_, 2);
v_sz_3523_ = lean_array_size(v_content_3522_);
v___x_3524_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3259_, v_sz_3523_, v___x_3524_, v_content_3522_, v_a_3261_, v_a_3262_, v_a_3263_);
v___y_3525_ = _res.v0;
v___y_3526_ = _res.v1;
}
if (v___y_3526_ == 0)
{
lean_object* v___x_3527_; uint8_t v_tag_3528_; 
v___x_3527_ = l_Lean_Doc_joinInlines(v___y_3525_);
lean_dec(v___y_3525_);
v_tag_3528_ = 0;
struct lean_results_1 _res = {v___x_3527_, v_tag_3528_};
return _res;
}
else
{
uint8_t v_tag_3529_; 
v_tag_3529_ = 1;
struct lean_results_1 _res = {v___y_3525_, v_tag_3529_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3265_:
{
lean_object* v___x_3267_; uint8_t v_tag_3268_; 
v___x_3267_ = l_Lean_Doc_joinInlines(v_pieces_3266_);
lean_dec_ref(v_pieces_3266_);
v_tag_3268_ = 0;
struct lean_results_1 _res = {v___x_3267_, v_tag_3268_};
return _res;
}
v___jp_3269_:
{
lean_object* v___x_3271_; uint8_t v_tag_3272_; 
v___x_3271_ = l_Lean_Doc_joinInlines(v_pieces_3270_);
lean_dec_ref(v_pieces_3270_);
v_tag_3272_ = 0;
struct lean_results_1 _res = {v___x_3271_, v_tag_3272_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(lean_object* v_x_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3538_, lean_object* v_sz_3539_, lean_object* v_i_3540_, lean_object* v_bs_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_){
_start:
{
size_t v_sz_boxed_3546_; size_t v_i_boxed_3547_; lean_object* v_res_3548_; 
v_sz_boxed_3546_ = lean_unbox_usize(v_sz_3539_);
lean_dec(v_sz_3539_);
v_i_boxed_3547_ = lean_unbox_usize(v_i_3540_);
lean_dec(v_i_3540_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3538_, v_sz_boxed_3546_, v_i_boxed_3547_, v_bs_3541_, v___y_3542_, v___y_3543_, v___y_3544_);
v_res_3548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3548_, 0, _res.v0);
}
lean_dec(v___y_3544_);
lean_dec_ref(v___y_3543_);
lean_dec(v___y_3542_);
return v_res_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed(lean_object* v_x_3549_, lean_object* v_x_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_){
_start:
{
lean_object* v_res_3555_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3549_, v_x_3550_, v_a_3551_, v_a_3552_, v_a_3553_);
v_res_3555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3555_, 0, _res.v0);
}
lean_dec(v_a_3553_);
lean_dec_ref(v_a_3552_);
lean_dec(v_a_3551_);
return v_res_3555_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(lean_object* v___x_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed(lean_object* v___x_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_){
_start:
{
lean_object* v_res_3570_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(v___x_3564_, v___y_3565_, v___y_3566_, v___y_3567_, v___y_3568_);
v_res_3570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3570_, 0, _res.v0);
}
lean_dec(v___y_3568_);
lean_dec_ref(v___y_3567_);
lean_dec(v___y_3566_);
return v_res_3570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(lean_object* v_x_3571_, lean_object* v_x_3572_){
_start:
{
lean_object* v_zero_3573_; uint8_t v_isZero_3574_; 
v_zero_3573_ = lean_unsigned_to_nat(0u);
v_isZero_3574_ = lean_nat_dec_eq(v_x_3571_, v_zero_3573_);
if (v_isZero_3574_ == 1)
{
lean_dec(v_x_3571_);
return v_x_3572_;
}
else
{
uint32_t v___x_3575_; lean_object* v_one_3576_; lean_object* v_n_3577_; lean_object* v___x_3578_; 
v___x_3575_ = 32;
v_one_3576_ = lean_unsigned_to_nat(1u);
v_n_3577_ = lean_nat_sub(v_x_3571_, v_one_3576_);
lean_dec(v_x_3571_);
v___x_3578_ = lean_string_push(v_x_3572_, v___x_3575_);
v_x_3571_ = v_n_3577_;
v_x_3572_ = v___x_3578_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(size_t v_sz_3580_, size_t v_i_3581_, lean_object* v_bs_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_){
_start:
{
uint8_t v___x_3587_; 
v___x_3587_ = lean_usize_dec_lt(v_i_3581_, v_sz_3580_);
if (v___x_3587_ == 0)
{
uint8_t v_tag_3588_; 
v_tag_3588_ = 0;
struct lean_results_1 _res = {v_bs_3582_, v_tag_3588_};
return _res;
}
else
{
lean_object* v_v_3589_; lean_object* v___x_3590_; lean_object* v_bs_x27_3591_; size_t v_sz_3592_; size_t v___x_3593_; lean_object* v___y_3594_; uint8_t v___y_3595_; 
v_v_3589_ = lean_array_uget(v_bs_3582_, v_i_3581_);
v___x_3590_ = lean_unsigned_to_nat(0u);
v_bs_x27_3591_ = lean_array_uset(v_bs_3582_, v_i_3581_, v___x_3590_);
v_sz_3592_ = lean_array_size(v_v_3589_);
v___x_3593_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3592_, v___x_3593_, v_v_3589_, v___y_3583_, v___y_3584_, v___y_3585_);
v___y_3594_ = _res.v0;
v___y_3595_ = _res.v1;
}
if (v___y_3595_ == 0)
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; size_t v___x_3600_; size_t v___x_3601_; lean_object* v___x_3602_; 
v___x_3596_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_3597_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_3598_ = l_Lean_Doc_joinBlocks(v___y_3594_);
lean_dec(v___y_3594_);
v___x_3599_ = l_Lean_Doc_prefixListLines(v___x_3596_, v___x_3597_, v___x_3598_);
v___x_3600_ = ((size_t)1ULL);
v___x_3601_ = lean_usize_add(v_i_3581_, v___x_3600_);
v___x_3602_ = lean_array_uset(v_bs_x27_3591_, v_i_3581_, v___x_3599_);
v_i_3581_ = v___x_3601_;
v_bs_3582_ = v___x_3602_;
goto _start;
}
else
{
lean_dec_ref(v_bs_x27_3591_);
struct lean_results_1 _res = {v___y_3594_, v___y_3595_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(lean_object* v_as_3605_, size_t v_sz_3606_, size_t v_i_3607_, lean_object* v_b_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_){
_start:
{
uint8_t v___x_3613_; 
v___x_3613_ = lean_usize_dec_lt(v_i_3607_, v_sz_3606_);
if (v___x_3613_ == 0)
{
uint8_t v_tag_3614_; 
v_tag_3614_ = 0;
struct lean_results_1 _res = {v_b_3608_, v_tag_3614_};
return _res;
}
else
{
lean_object* v_fst_3615_; lean_object* v_snd_3616_; lean_object* v___x_3618_; uint8_t v_isShared_3619_; uint8_t v_isSharedCheck_3644_; 
v_fst_3615_ = lean_ctor_get(v_b_3608_, 0);
v_snd_3616_ = lean_ctor_get(v_b_3608_, 1);
v_isSharedCheck_3644_ = !lean_is_exclusive(v_b_3608_);
if (v_isSharedCheck_3644_ == 0)
{
v___x_3618_ = v_b_3608_;
v_isShared_3619_ = v_isSharedCheck_3644_;
goto v_resetjp_3617_;
}
else
{
lean_inc(v_snd_3616_);
lean_inc(v_fst_3615_);
lean_dec(v_b_3608_);
v___x_3618_ = lean_box(0);
v_isShared_3619_ = v_isSharedCheck_3644_;
goto v_resetjp_3617_;
}
v_resetjp_3617_:
{
lean_object* v___x_3620_; lean_object* v_a_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; size_t v_sz_3628_; size_t v___x_3629_; lean_object* v___y_3630_; uint8_t v___y_3631_; 
v___x_3620_ = lean_unsigned_to_nat(1u);
v_a_3621_ = lean_array_uget_borrowed(v_as_3605_, v_i_3607_);
v___x_3622_ = l_Nat_reprFast(v_snd_3616_);
v___x_3623_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0));
v___x_3624_ = lean_string_append(v___x_3622_, v___x_3623_);
v___x_3625_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_3626_ = lean_string_utf8_byte_size(v___x_3624_);
v___x_3627_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(v___x_3626_, v___x_3625_);
v_sz_3628_ = lean_array_size(v_a_3621_);
v___x_3629_ = ((size_t)0ULL);
lean_inc(v_a_3621_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3628_, v___x_3629_, v_a_3621_, v___y_3609_, v___y_3610_, v___y_3611_);
v___y_3630_ = _res.v0;
v___y_3631_ = _res.v1;
}
if (v___y_3631_ == 0)
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3637_; 
v___x_3632_ = l_Lean_Doc_joinBlocks(v___y_3630_);
lean_dec(v___y_3630_);
v___x_3633_ = l_Lean_Doc_prefixListLines(v___x_3624_, v___x_3627_, v___x_3632_);
v___x_3634_ = lean_array_push(v_fst_3615_, v___x_3633_);
v___x_3635_ = lean_nat_add(v_snd_3616_, v___x_3620_);
lean_dec(v_snd_3616_);
if (v_isShared_3619_ == 0)
{
lean_ctor_set(v___x_3618_, 1, v___x_3635_);
lean_ctor_set(v___x_3618_, 0, v___x_3634_);
v___x_3637_ = v___x_3618_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3642_; 
v_reuseFailAlloc_3642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3642_, 0, v___x_3634_);
lean_ctor_set(v_reuseFailAlloc_3642_, 1, v___x_3635_);
v___x_3637_ = v_reuseFailAlloc_3642_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
size_t v___x_3638_; size_t v___x_3639_; 
v___x_3638_ = ((size_t)1ULL);
v___x_3639_ = lean_usize_add(v_i_3607_, v___x_3638_);
v_i_3607_ = v___x_3639_;
v_b_3608_ = v___x_3637_;
goto _start;
}
}
else
{
uint8_t v_tag_3643_; 
lean_dec_ref(v___x_3627_);
lean_dec_ref(v___x_3624_);
lean_del_object(v___x_3618_);
lean_dec(v_snd_3616_);
lean_dec(v_fst_3615_);
v_tag_3643_ = 1;
struct lean_results_1 _res = {v___y_3630_, v_tag_3643_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(size_t v_sz_3645_, size_t v_i_3646_, lean_object* v_bs_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_){
_start:
{
uint8_t v___x_3652_; 
v___x_3652_ = lean_usize_dec_lt(v_i_3646_, v_sz_3645_);
if (v___x_3652_ == 0)
{
uint8_t v_tag_3653_; 
v_tag_3653_ = 0;
struct lean_results_1 _res = {v_bs_3647_, v_tag_3653_};
return _res;
}
else
{
lean_object* v_v_3654_; lean_object* v___x_3655_; lean_object* v_term_3656_; lean_object* v_desc_3657_; lean_object* v___x_3658_; lean_object* v_bs_x27_3659_; lean_object* v___x_3660_; lean_object* v___y_3661_; uint8_t v___y_3662_; 
v_v_3654_ = lean_array_uget_borrowed(v_bs_3647_, v_i_3646_);
v___x_3655_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v_term_3656_ = lean_ctor_get(v_v_3654_, 0);
lean_inc_ref(v_term_3656_);
v_desc_3657_ = lean_ctor_get(v_v_3654_, 1);
lean_inc_ref(v_desc_3657_);
v___x_3658_ = lean_unsigned_to_nat(0u);
v_bs_x27_3659_ = lean_array_uset(v_bs_3647_, v_i_3646_, v___x_3658_);
v___x_3660_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3660_, 0, v_term_3656_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3655_, v___x_3660_, v___y_3648_, v___y_3649_, v___y_3650_);
v___y_3661_ = _res.v0;
v___y_3662_ = _res.v1;
}
if (v___y_3662_ == 0)
{
size_t v_sz_3663_; size_t v___x_3664_; lean_object* v___y_3665_; uint8_t v___y_3666_; 
v_sz_3663_ = lean_array_size(v_desc_3657_);
v___x_3664_ = ((size_t)0ULL);
lean_inc_ref(v_desc_3657_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3663_, v___x_3664_, v_desc_3657_, v___y_3648_, v___y_3649_, v___y_3650_);
v___y_3665_ = _res.v0;
v___y_3666_ = _res.v1;
}
if (v___y_3666_ == 0)
{
lean_object* v___y_3668_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; uint8_t v___x_3686_; 
v___x_3677_ = lean_unsigned_to_nat(1u);
v___x_3678_ = lean_mk_empty_array_with_capacity(v___x_3677_);
v___x_3679_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1));
v___x_3680_ = lean_unsigned_to_nat(2u);
v___x_3681_ = lean_mk_empty_array_with_capacity(v___x_3680_);
v___x_3682_ = lean_array_push(v___x_3681_, v___y_3661_);
v___x_3683_ = lean_array_push(v___x_3682_, v___x_3679_);
v___x_3684_ = l_Lean_Doc_joinInlines(v___x_3683_);
lean_dec_ref(v___x_3683_);
v___x_3685_ = lean_array_get_size(v_desc_3657_);
lean_dec_ref(v_desc_3657_);
v___x_3686_ = lean_nat_dec_le(v___x_3685_, v___x_3677_);
if (v___x_3686_ == 0)
{
lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
v___x_3687_ = lean_array_push(v___x_3678_, v___x_3684_);
v___x_3688_ = l_Array_append___redArg(v___x_3687_, v___y_3665_);
lean_dec(v___y_3665_);
v___x_3689_ = l_Lean_Doc_joinBlocks(v___x_3688_);
lean_dec_ref(v___x_3688_);
v___y_3668_ = v___x_3689_;
goto v___jp_3667_;
}
else
{
lean_object* v___x_3690_; lean_object* v___x_3691_; 
lean_dec_ref(v___x_3678_);
v___x_3690_ = l_Lean_Doc_joinBlocks(v___y_3665_);
lean_dec(v___y_3665_);
v___x_3691_ = l_Array_append___redArg(v___x_3684_, v___x_3690_);
lean_dec_ref(v___x_3690_);
v___y_3668_ = v___x_3691_;
goto v___jp_3667_;
}
v___jp_3667_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; size_t v___x_3672_; size_t v___x_3673_; lean_object* v___x_3674_; 
v___x_3669_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_3670_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_3671_ = l_Lean_Doc_prefixListLines(v___x_3669_, v___x_3670_, v___y_3668_);
v___x_3672_ = ((size_t)1ULL);
v___x_3673_ = lean_usize_add(v_i_3646_, v___x_3672_);
v___x_3674_ = lean_array_uset(v_bs_x27_3659_, v_i_3646_, v___x_3671_);
v_i_3646_ = v___x_3673_;
v_bs_3647_ = v___x_3674_;
goto _start;
}
}
else
{
lean_dec(v___y_3661_);
lean_dec_ref(v_bs_x27_3659_);
lean_dec_ref(v_desc_3657_);
struct lean_results_1 _res = {v___y_3665_, v___y_3666_};
return _res;
}
}
else
{
uint8_t v_tag_3692_; 
lean_dec_ref(v_bs_x27_3659_);
lean_dec_ref(v_desc_3657_);
v_tag_3692_ = 1;
struct lean_results_1 _res = {v___y_3661_, v_tag_3692_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed(lean_object* v_x_3693_, lean_object* v_a_3694_, lean_object* v_a_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_){
_start:
{
lean_object* v_res_3698_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(v_x_3693_, v_a_3694_, v_a_3695_, v_a_3696_);
v_res_3698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3698_, 0, _res.v0);
}
lean_dec(v_a_3696_);
lean_dec_ref(v_a_3695_);
lean_dec(v_a_3694_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed(lean_object* v_sz_3701_, lean_object* v___x_3702_, lean_object* v_content_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_){
_start:
{
size_t v_sz_boxed_3708_; size_t v___x_4152__boxed_3709_; lean_object* v_res_3710_; 
v_sz_boxed_3708_ = lean_unbox_usize(v_sz_3701_);
lean_dec(v_sz_3701_);
v___x_4152__boxed_3709_ = lean_unbox_usize(v___x_3702_);
lean_dec(v___x_3702_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(v_sz_boxed_3708_, v___x_4152__boxed_3709_, v_content_3703_, v___y_3704_, v___y_3705_, v___y_3706_);
v_res_3710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3710_, 0, _res.v0);
}
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec(v___y_3704_);
return v_res_3710_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(lean_object* v_x_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
switch(lean_ptr_tag(v_x_3711_))
{
case 0:
{
lean_object* v_contents_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3726_; 
v_contents_3716_ = lean_ctor_get(v_x_3711_, 0);
v_isSharedCheck_3726_ = !lean_is_exclusive(v_x_3711_);
if (v_isSharedCheck_3726_ == 0)
{
v___x_3718_ = v_x_3711_;
v_isShared_3719_ = v_isSharedCheck_3726_;
goto v_resetjp_3717_;
}
else
{
lean_inc(v_contents_3716_);
lean_dec(v_x_3711_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3726_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___x_3720_; lean_object* v___x_3722_; 
v___x_3720_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
if (v_isShared_3719_ == 0)
{
lean_ctor_set_tag(v___x_3718_, 9);
v___x_3722_ = v___x_3718_;
goto v_reusejp_3721_;
}
else
{
lean_object* v_reuseFailAlloc_3725_; 
v_reuseFailAlloc_3725_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3725_, 0, v_contents_3716_);
v___x_3722_ = v_reuseFailAlloc_3725_;
goto v_reusejp_3721_;
}
v_reusejp_3721_:
{
return l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3720_, v___x_3722_, v_a_3712_, v_a_3713_, v_a_3714_);
}
}
}
case 1:
{
lean_object* v_content_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; uint8_t v_tag_3730_; 
v_content_3727_ = lean_ctor_get(v_x_3711_, 0);
lean_inc_ref(v_content_3727_);
lean_dec_ref_known(v_x_3711_, 1);
v___x_3728_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_3729_ = l_Lean_Doc_codeBlockLines(v_content_3727_, v___x_3728_);
v_tag_3730_ = 0;
struct lean_results_1 _res = {v___x_3729_, v_tag_3730_};
return _res;
}
case 2:
{
lean_object* v_items_3731_; size_t v_sz_3732_; size_t v___x_3733_; lean_object* v___y_3734_; uint8_t v___y_3735_; 
v_items_3731_ = lean_ctor_get(v_x_3711_, 0);
lean_inc_ref(v_items_3731_);
lean_dec_ref_known(v_x_3711_, 1);
v_sz_3732_ = lean_array_size(v_items_3731_);
v___x_3733_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(v_sz_3732_, v___x_3733_, v_items_3731_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3734_ = _res.v0;
v___y_3735_ = _res.v1;
}
if (v___y_3735_ == 0)
{
lean_object* v___x_3736_; uint8_t v_tag_3737_; 
v___x_3736_ = l_Lean_Doc_joinBlocks(v___y_3734_);
lean_dec(v___y_3734_);
v_tag_3737_ = 0;
struct lean_results_1 _res = {v___x_3736_, v_tag_3737_};
return _res;
}
else
{
uint8_t v_tag_3738_; 
v_tag_3738_ = 1;
struct lean_results_1 _res = {v___y_3734_, v_tag_3738_};
return _res;
}
}
case 3:
{
lean_object* v_start_3739_; lean_object* v_items_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3761_; 
v_start_3739_ = lean_ctor_get(v_x_3711_, 0);
v_items_3740_ = lean_ctor_get(v_x_3711_, 1);
v_isSharedCheck_3761_ = !lean_is_exclusive(v_x_3711_);
if (v_isSharedCheck_3761_ == 0)
{
v___x_3742_ = v_x_3711_;
v_isShared_3743_ = v_isSharedCheck_3761_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_items_3740_);
lean_inc(v_start_3739_);
lean_dec(v_x_3711_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3761_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
lean_object* v_out_3744_; lean_object* v___y_3746_; lean_object* v___x_3758_; lean_object* v___x_3759_; uint8_t v___x_3760_; 
v_out_3744_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_3758_ = lean_unsigned_to_nat(1u);
v___x_3759_ = l_Int_toNat(v_start_3739_);
lean_dec(v_start_3739_);
v___x_3760_ = lean_nat_dec_le(v___x_3758_, v___x_3759_);
if (v___x_3760_ == 0)
{
lean_dec(v___x_3759_);
v___y_3746_ = v___x_3758_;
goto v___jp_3745_;
}
else
{
v___y_3746_ = v___x_3759_;
goto v___jp_3745_;
}
v___jp_3745_:
{
lean_object* v___x_3748_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set_tag(v___x_3742_, 0);
lean_ctor_set(v___x_3742_, 1, v___y_3746_);
lean_ctor_set(v___x_3742_, 0, v_out_3744_);
v___x_3748_ = v___x_3742_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3757_; 
v_reuseFailAlloc_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3757_, 0, v_out_3744_);
lean_ctor_set(v_reuseFailAlloc_3757_, 1, v___y_3746_);
v___x_3748_ = v_reuseFailAlloc_3757_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
size_t v_sz_3749_; size_t v___x_3750_; lean_object* v___y_3751_; uint8_t v___y_3752_; 
v_sz_3749_ = lean_array_size(v_items_3740_);
v___x_3750_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(v_items_3740_, v_sz_3749_, v___x_3750_, v___x_3748_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3751_ = _res.v0;
v___y_3752_ = _res.v1;
}
lean_dec_ref(v_items_3740_);
if (v___y_3752_ == 0)
{
lean_object* v_fst_3753_; lean_object* v___x_3754_; uint8_t v_tag_3755_; 
v_fst_3753_ = lean_ctor_get(v___y_3751_, 0);
lean_inc(v_fst_3753_);
lean_dec(v___y_3751_);
v___x_3754_ = l_Lean_Doc_joinBlocks(v_fst_3753_);
lean_dec(v_fst_3753_);
v_tag_3755_ = 0;
struct lean_results_1 _res = {v___x_3754_, v_tag_3755_};
return _res;
}
else
{
uint8_t v_tag_3756_; 
v_tag_3756_ = 1;
struct lean_results_1 _res = {v___y_3751_, v_tag_3756_};
return _res;
}
}
}
}
}
case 4:
{
lean_object* v_items_3762_; size_t v_sz_3763_; size_t v___x_3764_; lean_object* v___y_3765_; uint8_t v___y_3766_; 
v_items_3762_ = lean_ctor_get(v_x_3711_, 0);
lean_inc_ref(v_items_3762_);
lean_dec_ref_known(v_x_3711_, 1);
v_sz_3763_ = lean_array_size(v_items_3762_);
v___x_3764_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(v_sz_3763_, v___x_3764_, v_items_3762_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3765_ = _res.v0;
v___y_3766_ = _res.v1;
}
if (v___y_3766_ == 0)
{
lean_object* v___x_3767_; uint8_t v_tag_3768_; 
v___x_3767_ = l_Lean_Doc_joinBlocks(v___y_3765_);
lean_dec(v___y_3765_);
v_tag_3768_ = 0;
struct lean_results_1 _res = {v___x_3767_, v_tag_3768_};
return _res;
}
else
{
uint8_t v_tag_3769_; 
v_tag_3769_ = 1;
struct lean_results_1 _res = {v___y_3765_, v_tag_3769_};
return _res;
}
}
case 5:
{
lean_object* v_items_3770_; size_t v_sz_3771_; size_t v___x_3772_; lean_object* v___y_3773_; uint8_t v___y_3774_; 
v_items_3770_ = lean_ctor_get(v_x_3711_, 0);
lean_inc_ref(v_items_3770_);
lean_dec_ref_known(v_x_3711_, 1);
v_sz_3771_ = lean_array_size(v_items_3770_);
v___x_3772_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3771_, v___x_3772_, v_items_3770_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3773_ = _res.v0;
v___y_3774_ = _res.v1;
}
if (v___y_3774_ == 0)
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; uint8_t v_tag_3778_; 
v___x_3775_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0));
v___x_3776_ = l_Lean_Doc_joinBlocks(v___y_3773_);
lean_dec(v___y_3773_);
v___x_3777_ = l_Lean_Doc_prefixLines(v___x_3775_, v___x_3776_);
v_tag_3778_ = 0;
struct lean_results_1 _res = {v___x_3777_, v_tag_3778_};
return _res;
}
else
{
uint8_t v_tag_3779_; 
v_tag_3779_ = 1;
struct lean_results_1 _res = {v___y_3773_, v_tag_3779_};
return _res;
}
}
case 6:
{
lean_object* v_content_3780_; size_t v_sz_3781_; size_t v___x_3782_; lean_object* v___y_3783_; uint8_t v___y_3784_; 
v_content_3780_ = lean_ctor_get(v_x_3711_, 0);
lean_inc_ref(v_content_3780_);
lean_dec_ref_known(v_x_3711_, 1);
v_sz_3781_ = lean_array_size(v_content_3780_);
v___x_3782_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3781_, v___x_3782_, v_content_3780_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3783_ = _res.v0;
v___y_3784_ = _res.v1;
}
if (v___y_3784_ == 0)
{
lean_object* v___x_3785_; uint8_t v_tag_3786_; 
v___x_3785_ = l_Lean_Doc_joinBlocks(v___y_3783_);
lean_dec(v___y_3783_);
v_tag_3786_ = 0;
struct lean_results_1 _res = {v___x_3785_, v_tag_3786_};
return _res;
}
else
{
uint8_t v_tag_3787_; 
v_tag_3787_ = 1;
struct lean_results_1 _res = {v___y_3783_, v_tag_3787_};
return _res;
}
}
case 7:
{
lean_object* v_container_3788_; 
v_container_3788_ = lean_ctor_get(v_x_3711_, 0);
if (lean_obj_tag(v_container_3788_) == 0)
{
lean_object* v_content_3789_; lean_object* v_val_3790_; lean_object* v___f_3791_; lean_object* v___f_3792_; size_t v_sz_3793_; size_t v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v_fallback_3797_; lean_object* v___x_3798_; lean_object* v___y_3799_; uint8_t v___y_3800_; 
lean_inc_ref(v_container_3788_);
v_content_3789_ = lean_ctor_get(v_x_3711_, 1);
lean_inc_ref_n(v_content_3789_, 2);
lean_dec_ref_known(v_x_3711_, 2);
v_val_3790_ = lean_ctor_get(v_container_3788_, 0);
lean_inc(v_val_3790_);
lean_dec_ref_known(v_container_3788_, 1);
v___f_3791_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed), 5, 0);
v___f_3792_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0));
v_sz_3793_ = lean_array_size(v_content_3789_);
v___x_3794_ = ((size_t)0ULL);
v___x_3795_ = lean_box_usize(v_sz_3793_);
v___x_3796_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1));
v_fallback_3797_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed), 7, 3);
lean_closure_set(v_fallback_3797_, 0, v___x_3795_);
lean_closure_set(v_fallback_3797_, 1, v___x_3796_);
lean_closure_set(v_fallback_3797_, 2, v_content_3789_);
v___x_3798_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_3790_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v___x_3798_, v_a_3713_, v_a_3714_);
v___y_3799_ = _res.v0;
v___y_3800_ = _res.v1;
}
lean_dec(v___x_3798_);
if (v___y_3800_ == 0)
{
if (!lean_is_scalar(v___y_3799_))
{
lean_object* v_val_3806_; lean_object* v___x_3807_; 
v_val_3806_ = lean_ctor_get(v___y_3799_, 0);
lean_inc(v_val_3806_);
lean_dec_ref_known(v___y_3799_, 1);
v___x_3807_ = lean_apply_4(v_val_3806_, v___f_3792_, v___f_3791_, v_val_3790_, v_content_3789_);
return l_Lean_Doc_withRendererFallback(v_fallback_3797_, v___x_3807_, v_a_3712_, v_a_3713_, v_a_3714_);
}
else
{
lean_object* v___y_3801_; uint8_t v___y_3802_; 
lean_dec_ref(v_fallback_3797_);
lean_dec_ref(v___f_3791_);
lean_dec(v_val_3790_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3793_, v___x_3794_, v_content_3789_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3801_ = _res.v0;
v___y_3802_ = _res.v1;
}
if (v___y_3802_ == 0)
{
lean_object* v___x_3803_; uint8_t v_tag_3804_; 
v___x_3803_ = l_Lean_Doc_joinBlocks(v___y_3801_);
lean_dec(v___y_3801_);
v_tag_3804_ = 0;
struct lean_results_1 _res = {v___x_3803_, v_tag_3804_};
return _res;
}
else
{
uint8_t v_tag_3805_; 
v_tag_3805_ = 1;
struct lean_results_1 _res = {v___y_3801_, v_tag_3805_};
return _res;
}
}
}
else
{
uint8_t v_tag_3810_; 
lean_dec_ref(v_fallback_3797_);
lean_dec_ref(v___f_3791_);
lean_dec(v_val_3790_);
lean_dec_ref(v_content_3789_);
v_tag_3810_ = 1;
struct lean_results_1 _res = {v___y_3799_, v_tag_3810_};
return _res;
}
}
else
{
lean_object* v_content_3811_; size_t v_sz_3812_; size_t v___x_3813_; lean_object* v___y_3814_; uint8_t v___y_3815_; 
v_content_3811_ = lean_ctor_get(v_x_3711_, 1);
lean_inc_ref(v_content_3811_);
lean_dec_ref_known(v_x_3711_, 2);
v_sz_3812_ = lean_array_size(v_content_3811_);
v___x_3813_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3812_, v___x_3813_, v_content_3811_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3814_ = _res.v0;
v___y_3815_ = _res.v1;
}
if (v___y_3815_ == 0)
{
lean_object* v___x_3816_; uint8_t v_tag_3817_; 
v___x_3816_ = l_Lean_Doc_joinBlocks(v___y_3814_);
lean_dec(v___y_3814_);
v_tag_3817_ = 0;
struct lean_results_1 _res = {v___x_3816_, v_tag_3817_};
return _res;
}
else
{
uint8_t v_tag_3818_; 
v_tag_3818_ = 1;
struct lean_results_1 _res = {v___y_3814_, v_tag_3818_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(size_t v_sz_3819_, size_t v_i_3820_, lean_object* v_bs_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_){
_start:
{
uint8_t v___x_3826_; 
v___x_3826_ = lean_usize_dec_lt(v_i_3820_, v_sz_3819_);
if (v___x_3826_ == 0)
{
uint8_t v_tag_3827_; 
v_tag_3827_ = 0;
struct lean_results_1 _res = {v_bs_3821_, v_tag_3827_};
return _res;
}
else
{
lean_object* v_v_3828_; lean_object* v___x_3829_; lean_object* v_bs_x27_3830_; lean_object* v___y_3831_; uint8_t v___y_3832_; 
v_v_3828_ = lean_array_uget(v_bs_3821_, v_i_3820_);
v___x_3829_ = lean_unsigned_to_nat(0u);
v_bs_x27_3830_ = lean_array_uset(v_bs_3821_, v_i_3820_, v___x_3829_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(v_v_3828_, v___y_3822_, v___y_3823_, v___y_3824_);
v___y_3831_ = _res.v0;
v___y_3832_ = _res.v1;
}
if (v___y_3832_ == 0)
{
size_t v___x_3833_; size_t v___x_3834_; lean_object* v___x_3835_; 
v___x_3833_ = ((size_t)1ULL);
v___x_3834_ = lean_usize_add(v_i_3820_, v___x_3833_);
v___x_3835_ = lean_array_uset(v_bs_x27_3830_, v_i_3820_, v___y_3831_);
v_i_3820_ = v___x_3834_;
v_bs_3821_ = v___x_3835_;
goto _start;
}
else
{
uint8_t v_tag_3838_; 
lean_dec_ref(v_bs_x27_3830_);
v_tag_3838_ = 1;
struct lean_results_1 _res = {v___y_3831_, v_tag_3838_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(size_t v_sz_3839_, size_t v___x_3840_, lean_object* v_content_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_){
_start:
{
lean_object* v___y_3846_; uint8_t v___y_3847_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3839_, v___x_3840_, v_content_3841_, v___y_3842_, v___y_3843_, v___y_3844_);
v___y_3846_ = _res.v0;
v___y_3847_ = _res.v1;
}
if (v___y_3847_ == 0)
{
lean_object* v___x_3848_; uint8_t v_tag_3849_; 
v___x_3848_ = l_Lean_Doc_joinBlocks(v___y_3846_);
lean_dec(v___y_3846_);
v_tag_3849_ = 0;
struct lean_results_1 _res = {v___x_3848_, v_tag_3849_};
return _res;
}
else
{
uint8_t v_tag_3850_; 
v_tag_3850_ = 1;
struct lean_results_1 _res = {v___y_3846_, v_tag_3850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2___boxed(lean_object* v_sz_3851_, lean_object* v_i_3852_, lean_object* v_bs_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_){
_start:
{
size_t v_sz_boxed_3858_; size_t v_i_boxed_3859_; lean_object* v_res_3860_; 
v_sz_boxed_3858_ = lean_unbox_usize(v_sz_3851_);
lean_dec(v_sz_3851_);
v_i_boxed_3859_ = lean_unbox_usize(v_i_3852_);
lean_dec(v_i_3852_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_boxed_3858_, v_i_boxed_3859_, v_bs_3853_, v___y_3854_, v___y_3855_, v___y_3856_);
v_res_3860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3860_, 0, _res.v0);
}
lean_dec(v___y_3856_);
lean_dec_ref(v___y_3855_);
lean_dec(v___y_3854_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5___boxed(lean_object* v_sz_3861_, lean_object* v_i_3862_, lean_object* v_bs_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_){
_start:
{
size_t v_sz_boxed_3868_; size_t v_i_boxed_3869_; lean_object* v_res_3870_; 
v_sz_boxed_3868_ = lean_unbox_usize(v_sz_3861_);
lean_dec(v_sz_3861_);
v_i_boxed_3869_ = lean_unbox_usize(v_i_3862_);
lean_dec(v_i_3862_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(v_sz_boxed_3868_, v_i_boxed_3869_, v_bs_3863_, v___y_3864_, v___y_3865_, v___y_3866_);
v_res_3870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3870_, 0, _res.v0);
}
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec(v___y_3864_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7___boxed(lean_object* v_as_3871_, lean_object* v_sz_3872_, lean_object* v_i_3873_, lean_object* v_b_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_){
_start:
{
size_t v_sz_boxed_3879_; size_t v_i_boxed_3880_; lean_object* v_res_3881_; 
v_sz_boxed_3879_ = lean_unbox_usize(v_sz_3872_);
lean_dec(v_sz_3872_);
v_i_boxed_3880_ = lean_unbox_usize(v_i_3873_);
lean_dec(v_i_3873_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(v_as_3871_, v_sz_boxed_3879_, v_i_boxed_3880_, v_b_3874_, v___y_3875_, v___y_3876_, v___y_3877_);
v_res_3881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3881_, 0, _res.v0);
}
lean_dec(v___y_3877_);
lean_dec_ref(v___y_3876_);
lean_dec(v___y_3875_);
lean_dec_ref(v_as_3871_);
return v_res_3881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8___boxed(lean_object* v_sz_3882_, lean_object* v_i_3883_, lean_object* v_bs_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_){
_start:
{
size_t v_sz_boxed_3889_; size_t v_i_boxed_3890_; lean_object* v_res_3891_; 
v_sz_boxed_3889_ = lean_unbox_usize(v_sz_3882_);
lean_dec(v_sz_3882_);
v_i_boxed_3890_ = lean_unbox_usize(v_i_3883_);
lean_dec(v_i_3883_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(v_sz_boxed_3889_, v_i_boxed_3890_, v_bs_3884_, v___y_3885_, v___y_3886_, v___y_3887_);
v_res_3891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3891_, 0, _res.v0);
}
lean_dec(v___y_3887_);
lean_dec_ref(v___y_3886_);
lean_dec(v___y_3885_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(lean_object* v_x_3892_, lean_object* v_x_3893_){
_start:
{
lean_object* v_zero_3894_; uint8_t v_isZero_3895_; 
v_zero_3894_ = lean_unsigned_to_nat(0u);
v_isZero_3895_ = lean_nat_dec_eq(v_x_3892_, v_zero_3894_);
if (v_isZero_3895_ == 1)
{
lean_dec(v_x_3892_);
return v_x_3893_;
}
else
{
uint32_t v___x_3896_; lean_object* v_one_3897_; lean_object* v_n_3898_; lean_object* v___x_3899_; 
v___x_3896_ = 35;
v_one_3897_ = lean_unsigned_to_nat(1u);
v_n_3898_ = lean_nat_sub(v_x_3892_, v_one_3897_);
lean_dec(v_x_3892_);
v___x_3899_ = lean_string_push(v_x_3893_, v___x_3896_);
v_x_3892_ = v_n_3898_;
v_x_3893_ = v___x_3899_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(size_t v_sz_3901_, size_t v_i_3902_, lean_object* v_bs_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_){
_start:
{
uint8_t v___x_3908_; 
v___x_3908_ = lean_usize_dec_lt(v_i_3902_, v_sz_3901_);
if (v___x_3908_ == 0)
{
uint8_t v_tag_3909_; 
v_tag_3909_ = 0;
struct lean_results_1 _res = {v_bs_3903_, v_tag_3909_};
return _res;
}
else
{
lean_object* v_v_3910_; lean_object* v___x_3911_; lean_object* v_bs_x27_3912_; lean_object* v___x_3913_; lean_object* v___y_3914_; uint8_t v___y_3915_; 
v_v_3910_ = lean_array_uget(v_bs_3903_, v_i_3902_);
v___x_3911_ = lean_unsigned_to_nat(0u);
v_bs_x27_3912_ = lean_array_uset(v_bs_3903_, v_i_3902_, v___x_3911_);
v___x_3913_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
{
struct lean_results_1 _res = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3913_, v_v_3910_, v___y_3904_, v___y_3905_, v___y_3906_);
v___y_3914_ = _res.v0;
v___y_3915_ = _res.v1;
}
if (v___y_3915_ == 0)
{
size_t v___x_3916_; size_t v___x_3917_; lean_object* v___x_3918_; 
v___x_3916_ = ((size_t)1ULL);
v___x_3917_ = lean_usize_add(v_i_3902_, v___x_3916_);
v___x_3918_ = lean_array_uset(v_bs_x27_3912_, v_i_3902_, v___y_3914_);
v_i_3902_ = v___x_3917_;
v_bs_3903_ = v___x_3918_;
goto _start;
}
else
{
uint8_t v_tag_3921_; 
lean_dec_ref(v_bs_x27_3912_);
v_tag_3921_ = 1;
struct lean_results_1 _res = {v___y_3914_, v_tag_3921_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1___boxed(lean_object* v_sz_3922_, lean_object* v_i_3923_, lean_object* v_bs_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_){
_start:
{
size_t v_sz_boxed_3929_; size_t v_i_boxed_3930_; lean_object* v_res_3931_; 
v_sz_boxed_3929_ = lean_unbox_usize(v_sz_3922_);
lean_dec(v_sz_3922_);
v_i_boxed_3930_ = lean_unbox_usize(v_i_3923_);
lean_dec(v_i_3923_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(v_sz_boxed_3929_, v_i_boxed_3930_, v_bs_3924_, v___y_3925_, v___y_3926_, v___y_3927_);
v_res_3931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3931_, 0, _res.v0);
}
lean_dec(v___y_3927_);
lean_dec_ref(v___y_3926_);
lean_dec(v___y_3925_);
return v_res_3931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(lean_object* v_level_3932_, lean_object* v_part_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_){
_start:
{
lean_object* v_title_3938_; lean_object* v_content_3939_; lean_object* v_subParts_3940_; size_t v_sz_3941_; size_t v___x_3942_; lean_object* v___y_3943_; uint8_t v___y_3944_; 
v_title_3938_ = lean_ctor_get(v_part_3933_, 0);
lean_inc_ref(v_title_3938_);
v_content_3939_ = lean_ctor_get(v_part_3933_, 3);
lean_inc_ref(v_content_3939_);
v_subParts_3940_ = lean_ctor_get(v_part_3933_, 4);
lean_inc_ref(v_subParts_3940_);
lean_dec_ref(v_part_3933_);
v_sz_3941_ = lean_array_size(v_title_3938_);
v___x_3942_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(v_sz_3941_, v___x_3942_, v_title_3938_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3943_ = _res.v0;
v___y_3944_ = _res.v1;
}
if (v___y_3944_ == 0)
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; size_t v_sz_3956_; lean_object* v___y_3957_; uint8_t v___y_3958_; 
v___x_3945_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_3946_ = lean_unsigned_to_nat(1u);
v___x_3947_ = lean_nat_add(v_level_3932_, v___x_3946_);
lean_inc(v___x_3947_);
v___x_3948_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(v___x_3947_, v___x_3945_);
v___x_3949_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_3950_ = lean_string_append(v___x_3948_, v___x_3949_);
v___x_3951_ = lean_mk_empty_array_with_capacity(v___x_3946_);
lean_inc_ref_n(v___x_3951_, 2);
v___x_3952_ = lean_array_push(v___x_3951_, v___x_3950_);
v___x_3953_ = lean_array_push(v___x_3951_, v___x_3952_);
v___x_3954_ = l_Array_append___redArg(v___x_3953_, v___y_3943_);
lean_dec(v___y_3943_);
v___x_3955_ = l_Lean_Doc_joinInlines(v___x_3954_);
lean_dec_ref(v___x_3954_);
v_sz_3956_ = lean_array_size(v_content_3939_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_3956_, v___x_3942_, v_content_3939_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3957_ = _res.v0;
v___y_3958_ = _res.v1;
}
if (v___y_3958_ == 0)
{
size_t v_sz_3959_; lean_object* v___y_3960_; uint8_t v___y_3961_; 
v_sz_3959_ = lean_array_size(v_subParts_3940_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_3947_, v_sz_3959_, v___x_3942_, v_subParts_3940_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3960_ = _res.v0;
v___y_3961_ = _res.v1;
}
lean_dec(v___x_3947_);
if (v___y_3961_ == 0)
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; uint8_t v_tag_3966_; 
v___x_3962_ = lean_array_push(v___x_3951_, v___x_3955_);
v___x_3963_ = l_Array_append___redArg(v___x_3962_, v___y_3957_);
lean_dec(v___y_3957_);
v___x_3964_ = l_Array_append___redArg(v___x_3963_, v___y_3960_);
lean_dec(v___y_3960_);
v___x_3965_ = l_Lean_Doc_joinBlocks(v___x_3964_);
lean_dec_ref(v___x_3964_);
v_tag_3966_ = 0;
struct lean_results_1 _res = {v___x_3965_, v_tag_3966_};
return _res;
}
else
{
uint8_t v_tag_3967_; 
lean_dec(v___y_3957_);
lean_dec_ref(v___x_3955_);
lean_dec_ref(v___x_3951_);
v_tag_3967_ = 1;
struct lean_results_1 _res = {v___y_3960_, v_tag_3967_};
return _res;
}
}
else
{
uint8_t v_tag_3968_; 
lean_dec_ref(v___x_3955_);
lean_dec_ref(v___x_3951_);
lean_dec(v___x_3947_);
lean_dec_ref(v_subParts_3940_);
v_tag_3968_ = 1;
struct lean_results_1 _res = {v___y_3957_, v_tag_3968_};
return _res;
}
}
else
{
uint8_t v_tag_3969_; 
lean_dec_ref(v_subParts_3940_);
lean_dec_ref(v_content_3939_);
v_tag_3969_ = 1;
struct lean_results_1 _res = {v___y_3943_, v_tag_3969_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(lean_object* v___x_3970_, size_t v_sz_3971_, size_t v_i_3972_, lean_object* v_bs_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_){
_start:
{
uint8_t v___x_3978_; 
v___x_3978_ = lean_usize_dec_lt(v_i_3972_, v_sz_3971_);
if (v___x_3978_ == 0)
{
uint8_t v_tag_3979_; 
v_tag_3979_ = 0;
struct lean_results_1 _res = {v_bs_3973_, v_tag_3979_};
return _res;
}
else
{
lean_object* v_v_3980_; lean_object* v___x_3981_; lean_object* v_bs_x27_3982_; lean_object* v___y_3983_; uint8_t v___y_3984_; 
v_v_3980_ = lean_array_uget(v_bs_3973_, v_i_3972_);
v___x_3981_ = lean_unsigned_to_nat(0u);
v_bs_x27_3982_ = lean_array_uset(v_bs_3973_, v_i_3972_, v___x_3981_);
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v___x_3970_, v_v_3980_, v___y_3974_, v___y_3975_, v___y_3976_);
v___y_3983_ = _res.v0;
v___y_3984_ = _res.v1;
}
if (v___y_3984_ == 0)
{
size_t v___x_3985_; size_t v___x_3986_; lean_object* v___x_3987_; 
v___x_3985_ = ((size_t)1ULL);
v___x_3986_ = lean_usize_add(v_i_3972_, v___x_3985_);
v___x_3987_ = lean_array_uset(v_bs_x27_3982_, v_i_3972_, v___y_3983_);
v_i_3972_ = v___x_3986_;
v_bs_3973_ = v___x_3987_;
goto _start;
}
else
{
uint8_t v_tag_3990_; 
lean_dec_ref(v_bs_x27_3982_);
v_tag_3990_ = 1;
struct lean_results_1 _res = {v___y_3983_, v_tag_3990_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg___boxed(lean_object* v___x_3991_, lean_object* v_sz_3992_, lean_object* v_i_3993_, lean_object* v_bs_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_){
_start:
{
size_t v_sz_boxed_3999_; size_t v_i_boxed_4000_; lean_object* v_res_4001_; 
v_sz_boxed_3999_ = lean_unbox_usize(v_sz_3992_);
lean_dec(v_sz_3992_);
v_i_boxed_4000_ = lean_unbox_usize(v_i_3993_);
lean_dec(v_i_3993_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_3991_, v_sz_boxed_3999_, v_i_boxed_4000_, v_bs_3994_, v___y_3995_, v___y_3996_, v___y_3997_);
v_res_4001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4001_, 0, _res.v0);
}
lean_dec(v___y_3997_);
lean_dec_ref(v___y_3996_);
lean_dec(v___y_3995_);
lean_dec(v___x_3991_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg___boxed(lean_object* v_level_4002_, lean_object* v_part_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_){
_start:
{
lean_object* v_res_4008_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v_level_4002_, v_part_4003_, v_a_4004_, v_a_4005_, v_a_4006_);
v_res_4008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4008_, 0, _res.v0);
}
lean_dec(v_a_4006_);
lean_dec_ref(v_a_4005_);
lean_dec(v_a_4004_);
lean_dec(v_level_4002_);
return v_res_4008_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(size_t v_sz_4009_, size_t v_i_4010_, lean_object* v_bs_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_){
_start:
{
uint8_t v___x_4016_; 
v___x_4016_ = lean_usize_dec_lt(v_i_4010_, v_sz_4009_);
if (v___x_4016_ == 0)
{
uint8_t v_tag_4017_; 
v_tag_4017_ = 0;
struct lean_results_1 _res = {v_bs_4011_, v_tag_4017_};
return _res;
}
else
{
lean_object* v_v_4018_; lean_object* v___x_4019_; lean_object* v_bs_x27_4020_; lean_object* v___y_4021_; uint8_t v___y_4022_; 
v_v_4018_ = lean_array_uget(v_bs_4011_, v_i_4010_);
v___x_4019_ = lean_unsigned_to_nat(0u);
v_bs_x27_4020_ = lean_array_uset(v_bs_4011_, v_i_4010_, v___x_4019_);
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v___x_4019_, v_v_4018_, v___y_4012_, v___y_4013_, v___y_4014_);
v___y_4021_ = _res.v0;
v___y_4022_ = _res.v1;
}
if (v___y_4022_ == 0)
{
size_t v___x_4023_; size_t v___x_4024_; lean_object* v___x_4025_; 
v___x_4023_ = ((size_t)1ULL);
v___x_4024_ = lean_usize_add(v_i_4010_, v___x_4023_);
v___x_4025_ = lean_array_uset(v_bs_x27_4020_, v_i_4010_, v___y_4021_);
v_i_4010_ = v___x_4024_;
v_bs_4011_ = v___x_4025_;
goto _start;
}
else
{
uint8_t v_tag_4028_; 
lean_dec_ref(v_bs_x27_4020_);
v_tag_4028_ = 1;
struct lean_results_1 _res = {v___y_4021_, v_tag_4028_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3___boxed(lean_object* v_sz_4029_, lean_object* v_i_4030_, lean_object* v_bs_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_){
_start:
{
size_t v_sz_boxed_4036_; size_t v_i_boxed_4037_; lean_object* v_res_4038_; 
v_sz_boxed_4036_ = lean_unbox_usize(v_sz_4029_);
lean_dec(v_sz_4029_);
v_i_boxed_4037_ = lean_unbox_usize(v_i_4030_);
lean_dec(v_i_4030_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(v_sz_boxed_4036_, v_i_boxed_4037_, v_bs_4031_, v___y_4032_, v___y_4033_, v___y_4034_);
v_res_4038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4038_, 0, _res.v0);
}
lean_dec(v___y_4034_);
lean_dec_ref(v___y_4033_);
lean_dec(v___y_4032_);
return v_res_4038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findSimpleDocString_x3f___lam__0(lean_object* v_val_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_){
_start:
{
lean_object* v_text_4044_; lean_object* v_subsections_4045_; size_t v_sz_4046_; size_t v___x_4047_; lean_object* v___y_4048_; uint8_t v___y_4049_; 
v_text_4044_ = lean_ctor_get(v_val_4039_, 0);
lean_inc_ref(v_text_4044_);
v_subsections_4045_ = lean_ctor_get(v_val_4039_, 1);
lean_inc_ref(v_subsections_4045_);
lean_dec_ref(v_val_4039_);
v_sz_4046_ = lean_array_size(v_text_4044_);
v___x_4047_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4046_, v___x_4047_, v_text_4044_, v___y_4040_, v___y_4041_, v___y_4042_);
v___y_4048_ = _res.v0;
v___y_4049_ = _res.v1;
}
if (v___y_4049_ == 0)
{
size_t v_sz_4050_; lean_object* v___y_4051_; uint8_t v___y_4052_; 
v_sz_4050_ = lean_array_size(v_subsections_4045_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(v_sz_4050_, v___x_4047_, v_subsections_4045_, v___y_4040_, v___y_4041_, v___y_4042_);
v___y_4051_ = _res.v0;
v___y_4052_ = _res.v1;
}
if (v___y_4052_ == 0)
{
lean_object* v___x_4053_; lean_object* v___x_4054_; uint8_t v_tag_4055_; 
v___x_4053_ = l_Array_append___redArg(v___y_4048_, v___y_4051_);
lean_dec(v___y_4051_);
v___x_4054_ = l_Lean_Doc_joinBlocks(v___x_4053_);
lean_dec_ref(v___x_4053_);
v_tag_4055_ = 0;
struct lean_results_1 _res = {v___x_4054_, v_tag_4055_};
return _res;
}
else
{
uint8_t v_tag_4056_; 
lean_dec(v___y_4048_);
v_tag_4056_ = 1;
struct lean_results_1 _res = {v___y_4051_, v_tag_4056_};
return _res;
}
}
else
{
uint8_t v_tag_4057_; 
lean_dec_ref(v_subsections_4045_);
v_tag_4057_ = 1;
struct lean_results_1 _res = {v___y_4048_, v_tag_4057_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0___boxed(lean_object* v_val_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v_res_4063_; 
{
struct lean_results_1 _res = l_Lean_findSimpleDocString_x3f___lam__0(v_val_4058_, v___y_4059_, v___y_4060_, v___y_4061_);
v_res_4063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4063_, 0, _res.v0);
}
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
lean_dec(v___y_4059_);
return v_res_4063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findSimpleDocString_x3f(lean_object* v_env_4064_, lean_object* v_declName_4065_, uint8_t v_includeBuiltin_4066_, lean_object* v_options_4067_, lean_object* v_currNamespace_4068_, lean_object* v_openDecls_4069_, lean_object* v_cancelTk_x3f_4070_){
_start:
{
lean_object* v___y_4072_; uint8_t v___y_4073_; 
{
struct lean_results_1 _res = l_Lean_findInternalDocString_x3f(v_env_4064_, v_declName_4065_, v_includeBuiltin_4066_);
v___y_4072_ = _res.v0;
v___y_4073_ = _res.v1;
}
if (v___y_4073_ == 0)
{
if (!lean_is_scalar(v___y_4072_))
{
lean_object* v_val_4076_; lean_object* v___x_4078_; uint8_t v_isShared_4079_; uint8_t v_isSharedCheck_4095_; 
v_val_4076_ = lean_ctor_get(v___y_4072_, 0);
v_isSharedCheck_4095_ = !lean_is_exclusive(v___y_4072_);
if (v_isSharedCheck_4095_ == 0)
{
v___x_4078_ = v___y_4072_;
v_isShared_4079_ = v_isSharedCheck_4095_;
goto v_resetjp_4077_;
}
else
{
lean_inc(v_val_4076_);
lean_dec(v___y_4072_);
v___x_4078_ = lean_box(0);
v_isShared_4079_ = v_isSharedCheck_4095_;
goto v_resetjp_4077_;
}
v_resetjp_4077_:
{
if (lean_obj_tag(v_val_4076_) == 0)
{
lean_object* v_val_4080_; lean_object* v___x_4082_; 
lean_dec(v_cancelTk_x3f_4070_);
lean_dec(v_openDecls_4069_);
lean_dec(v_currNamespace_4068_);
lean_dec_ref(v_options_4067_);
lean_dec_ref(v_env_4064_);
v_val_4080_ = lean_ctor_get(v_val_4076_, 0);
lean_inc(v_val_4080_);
lean_dec_ref_known(v_val_4076_, 1);
if (v_isShared_4079_ == 0)
{
lean_ctor_set(v___x_4078_, 0, v_val_4080_);
v___x_4082_ = v___x_4078_;
goto v_reusejp_4081_;
}
else
{
lean_object* v_reuseFailAlloc_4084_; 
v_reuseFailAlloc_4084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4084_, 0, v_val_4080_);
v___x_4082_ = v_reuseFailAlloc_4084_;
goto v_reusejp_4081_;
}
v_reusejp_4081_:
{
uint8_t v_tag_4083_; 
v_tag_4083_ = 0;
struct lean_results_1 _res = {v___x_4082_, v_tag_4083_};
return _res;
}
}
else
{
lean_object* v_val_4085_; lean_object* v___f_4086_; lean_object* v___x_4087_; lean_object* v___y_4088_; uint8_t v___y_4089_; 
v_val_4085_ = lean_ctor_get(v_val_4076_, 0);
lean_inc(v_val_4085_);
lean_dec_ref_known(v_val_4076_, 1);
v___f_4086_ = lean_alloc_closure((void*)(l_Lean_findSimpleDocString_x3f___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4086_, 0, v_val_4085_);
v___x_4087_ = lean_alloc_closure((void*)(l_Lean_Doc_MarkdownM_run_x27___boxed), 4, 1);
lean_closure_set(v___x_4087_, 0, v___f_4086_);
{
struct lean_results_1 _res = l_Lean_Doc_runMarkdown___redArg(v_env_4064_, v___x_4087_, v_options_4067_, v_currNamespace_4068_, v_openDecls_4069_, v_cancelTk_x3f_4070_);
v___y_4088_ = _res.v0;
v___y_4089_ = _res.v1;
}
if (v___y_4089_ == 0)
{
lean_object* v___x_4091_; 
if (v_isShared_4079_ == 0)
{
lean_ctor_set(v___x_4078_, 0, v___y_4088_);
v___x_4091_ = v___x_4078_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v___y_4088_);
v___x_4091_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
uint8_t v_tag_4092_; 
v_tag_4092_ = 0;
struct lean_results_1 _res = {v___x_4091_, v_tag_4092_};
return _res;
}
}
else
{
uint8_t v_tag_4094_; 
lean_del_object(v___x_4078_);
v_tag_4094_ = 1;
struct lean_results_1 _res = {v___y_4088_, v_tag_4094_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4074_; uint8_t v_tag_4075_; 
lean_dec(v_cancelTk_x3f_4070_);
lean_dec(v_openDecls_4069_);
lean_dec(v_currNamespace_4068_);
lean_dec_ref(v_options_4067_);
lean_dec_ref(v_env_4064_);
v___x_4074_ = lean_box(0);
v_tag_4075_ = 0;
struct lean_results_1 _res = {v___x_4074_, v_tag_4075_};
return _res;
}
}
else
{
uint8_t v_tag_4096_; 
lean_dec(v_cancelTk_x3f_4070_);
lean_dec(v_openDecls_4069_);
lean_dec(v_currNamespace_4068_);
lean_dec_ref(v_options_4067_);
lean_dec_ref(v_env_4064_);
v_tag_4096_ = 1;
struct lean_results_1 _res = {v___y_4072_, v_tag_4096_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___boxed(lean_object* v_env_4097_, lean_object* v_declName_4098_, lean_object* v_includeBuiltin_4099_, lean_object* v_options_4100_, lean_object* v_currNamespace_4101_, lean_object* v_openDecls_4102_, lean_object* v_cancelTk_x3f_4103_, lean_object* v_a_4104_){
_start:
{
uint8_t v_includeBuiltin_boxed_4105_; lean_object* v_res_4106_; 
v_includeBuiltin_boxed_4105_ = lean_unbox(v_includeBuiltin_4099_);
{
struct lean_results_1 _res = l_Lean_findSimpleDocString_x3f(v_env_4097_, v_declName_4098_, v_includeBuiltin_boxed_4105_, v_options_4100_, v_currNamespace_4101_, v_openDecls_4102_, v_cancelTk_x3f_4103_);
v_res_4106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4106_, 0, _res.v0);
}
return v_res_4106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(lean_object* v_p_4107_, lean_object* v_level_4108_, lean_object* v_part_4109_, lean_object* v_a_4110_, lean_object* v_a_4111_, lean_object* v_a_4112_){
_start:
{
return l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v_level_4108_, v_part_4109_, v_a_4110_, v_a_4111_, v_a_4112_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___boxed(lean_object* v_p_4116_, lean_object* v_level_4117_, lean_object* v_part_4118_, lean_object* v_a_4119_, lean_object* v_a_4120_, lean_object* v_a_4121_, lean_object* v_a_4122_){
_start:
{
lean_object* v_res_4123_; 
{
struct lean_results_1 _res = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(v_p_4116_, v_level_4117_, v_part_4118_, v_a_4119_, v_a_4120_, v_a_4121_);
v_res_4123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4123_, 0, _res.v0);
}
lean_dec(v_a_4121_);
lean_dec_ref(v_a_4120_);
lean_dec(v_a_4119_);
lean_dec(v_level_4117_);
return v_res_4123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(lean_object* v_p_4124_, lean_object* v___x_4125_, size_t v_sz_4126_, size_t v_i_4127_, lean_object* v_bs_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_4125_, v_sz_4126_, v_i_4127_, v_bs_4128_, v___y_4129_, v___y_4130_, v___y_4131_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___boxed(lean_object* v_p_4135_, lean_object* v___x_4136_, lean_object* v_sz_4137_, lean_object* v_i_4138_, lean_object* v_bs_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_){
_start:
{
size_t v_sz_boxed_4144_; size_t v_i_boxed_4145_; lean_object* v_res_4146_; 
v_sz_boxed_4144_ = lean_unbox_usize(v_sz_4137_);
lean_dec(v_sz_4137_);
v_i_boxed_4145_ = lean_unbox_usize(v_i_4138_);
lean_dec(v_i_4138_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(v_p_4135_, v___x_4136_, v_sz_boxed_4144_, v_i_boxed_4145_, v_bs_4139_, v___y_4140_, v___y_4141_, v___y_4142_);
v_res_4146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4146_, 0, _res.v0);
}
lean_dec(v___y_4142_);
lean_dec_ref(v___y_4141_);
lean_dec(v___y_4140_);
lean_dec(v___x_4136_);
return v_res_4146_;
}
}
lean_object* runtime_initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DocString_Markdown(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1 = _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1);
l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1 = _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1);
l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1 = _init_l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1();
lean_mark_persistent(l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Doc_docInlineMdExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Doc_docInlineMdExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Doc_docBlockMdExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Doc_docBlockMdExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers);
lean_dec_ref(res);
l_Lean_Doc_mdRendererHeartbeats = _init_l_Lean_Doc_mdRendererHeartbeats();
lean_mark_persistent(l_Lean_Doc_mdRendererHeartbeats);
l_Lean_Doc_instMarkdownInlineElabInline = _init_l_Lean_Doc_instMarkdownInlineElabInline();
lean_mark_persistent(l_Lean_Doc_instMarkdownInlineElabInline);
l_Lean_Doc_instMarkdownBlockElabInlineElabBlock = _init_l_Lean_Doc_instMarkdownBlockElabInlineElabBlock();
lean_mark_persistent(l_Lean_Doc_instMarkdownBlockElabInlineElabBlock);
l_Lean_Doc_instToMarkdownVersoDocString = _init_l_Lean_Doc_instToMarkdownVersoDocString();
lean_mark_persistent(l_Lean_Doc_instToMarkdownVersoDocString);
l_Lean_Doc_instToMarkdownSnippet = _init_l_Lean_Doc_instToMarkdownSnippet();
lean_mark_persistent(l_Lean_Doc_instToMarkdownSnippet);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DocString_Markdown(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DocString_Markdown(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Markdown(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DocString_Markdown(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DocString_Markdown(builtin);
}
#ifdef __cplusplus
}
#endif
