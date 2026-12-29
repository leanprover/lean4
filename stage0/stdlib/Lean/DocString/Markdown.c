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
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_io_get_num_heartbeats();
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_findInternalDocString_x3f(lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Doc_MarkdownM_run_x27(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownInlineEmpty___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Doc_instMarkdownInlineEmpty = (const lean_object*)&l_Lean_Doc_instMarkdownInlineEmpty___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value;
static const lean_array_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "> "};
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1;
static lean_once_cell_t l_Lean_Doc_partMarkdown___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_partMarkdown___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_docBlockMdExt;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinBlockMdRenderer(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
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
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_mdRendererHeartbeats;
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownInlineElabInline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownInlineElabInline___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownInlineElabInline___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0 = (const lean_object*)&l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Doc_instToMarkdownVersoDocString___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instToMarkdownVersoDocString___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString;
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0_value)} };
static const lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(lean_object* v_name_1_, lean_object* v_body_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_5_ = lean_st_ref_take(v_a_3_);
v___x_6_ = lean_box(0);
v___x_7_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7_, 0, v_name_1_);
lean_ctor_set(v___x_7_, 1, v_body_2_);
v___x_8_ = lean_array_push(v___x_5_, v___x_7_);
v___x_9_ = lean_st_ref_put(v_a_3_, v___x_8_);
v___x_10_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_10_, 0, v___x_6_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg___boxed(lean_object* v_name_11_, lean_object* v_body_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_11_, v_body_12_, v_a_13_);
lean_dec(v_a_13_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(lean_object* v_name_16_, lean_object* v_body_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_16_, v_body_17_, v_a_18_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___boxed(lean_object* v_name_23_, lean_object* v_body_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote(v_name_23_, v_body_24_, v_a_25_, v_a_26_, v_a_27_);
lean_dec(v_a_27_);
lean_dec_ref(v_a_26_);
lean_dec(v_a_25_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0(lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
if (!lean_is_scalar(v_a_36_))
{
lean_object* v_head_39_; lean_object* v_tail_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_55_; 
v_head_39_ = lean_ctor_get(v_a_36_, 0);
v_tail_40_ = lean_ctor_get(v_a_36_, 1);
v_isSharedCheck_55_ = !lean_is_exclusive(v_a_36_);
if (v_isSharedCheck_55_ == 0)
{
v___x_42_ = v_a_36_;
v_isShared_43_ = v_isSharedCheck_55_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_tail_40_);
lean_inc(v_head_39_);
lean_dec(v_a_36_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_55_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v_fst_44_; lean_object* v_snd_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_52_; 
v_fst_44_ = lean_ctor_get(v_head_39_, 0);
lean_inc(v_fst_44_);
v_snd_45_ = lean_ctor_get(v_head_39_, 1);
lean_inc(v_snd_45_);
lean_dec(v_head_39_);
v___x_46_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_47_ = lean_string_append(v___x_46_, v_fst_44_);
lean_dec(v_fst_44_);
v___x_48_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__1));
v___x_49_ = lean_string_append(v___x_47_, v___x_48_);
v___x_50_ = lean_string_append(v___x_49_, v_snd_45_);
lean_dec(v_snd_45_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v_a_37_);
lean_ctor_set(v___x_42_, 0, v___x_50_);
v___x_52_ = v___x_42_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_a_37_);
v___x_52_ = v_reuseFailAlloc_54_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
v_a_36_ = v_tail_40_;
v_a_37_ = v___x_52_;
goto _start;
}
}
}
else
{
lean_object* v___x_38_; 
v___x_38_ = l_List_reverse___redArg(v_a_37_);
return v___x_38_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_MarkdownM_run_x27(lean_object* v_act_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__0));
v___x_66_ = lean_st_mk_ref(v___x_65_);
lean_inc(v_a_62_);
lean_inc_ref(v_a_61_);
lean_inc(v___x_66_);
v___x_67_ = lean_apply_4(v_act_60_, v___x_66_, v_a_61_, v_a_62_, lean_box(0));
if (lean_ptr_tag(v___x_67_) == 0)
{
lean_object* v_a_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_91_; 
v_a_68_ = lean_ctor_get(v___x_67_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_91_ == 0)
{
v___x_70_ = v___x_67_;
v_isShared_71_ = v_isSharedCheck_91_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_a_68_);
lean_dec(v___x_67_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_91_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_72_ = lean_st_ref_get(v___x_66_);
lean_dec(v___x_66_);
v___x_73_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_74_ = lean_array_to_list(v_a_68_);
v___x_75_ = l_String_intercalate(v___x_73_, v___x_74_);
v___x_76_ = lean_array_get_size(v___x_72_);
v___x_77_ = lean_nat_dec_eq(v___x_76_, v___x_64_);
if (v___x_77_ == 0)
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_78_ = lean_array_to_list(v___x_72_);
v___x_79_ = lean_box(0);
v___x_80_ = l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0(v___x_78_, v___x_79_);
v___x_81_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__2));
v___x_82_ = lean_string_append(v___x_75_, v___x_81_);
v___x_83_ = l_String_intercalate(v___x_81_, v___x_80_);
v___x_84_ = lean_string_append(v___x_82_, v___x_83_);
lean_dec_ref(v___x_83_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v___x_84_);
v___x_86_ = v___x_70_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_84_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
else
{
lean_object* v___x_89_; 
lean_dec(v___x_72_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v___x_75_);
v___x_89_ = v___x_70_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v___x_75_);
v___x_89_ = v_reuseFailAlloc_90_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
return v___x_89_;
}
}
}
}
else
{
lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_99_; 
lean_dec(v___x_66_);
v_a_92_ = lean_ctor_get(v___x_67_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_99_ == 0)
{
v___x_94_ = v___x_67_;
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_dec(v___x_67_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_97_; 
if (v_isShared_95_ == 0)
{
v___x_97_ = v___x_94_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_a_92_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_MarkdownM_run_x27___boxed(lean_object* v_act_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Lean_Doc_MarkdownM_run_x27(v_act_100_, v_a_101_, v_a_102_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(lean_object* v_s_105_, lean_object* v_pos_106_){
_start:
{
lean_object* v_str_107_; lean_object* v_startInclusive_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v_decide_112_; 
v_str_107_ = lean_ctor_get(v_s_105_, 0);
v_startInclusive_108_ = lean_ctor_get(v_s_105_, 1);
v___x_109_ = lean_nat_add(v_startInclusive_108_, v_pos_106_);
v___x_110_ = lean_nat_sub(v___x_109_, v_startInclusive_108_);
v___x_111_ = lean_unsigned_to_nat(0u);
v_decide_112_ = lean_nat_dec_eq(v___x_110_, v___x_111_);
if (v_decide_112_ == 0)
{
uint32_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint32_t v___x_119_; uint8_t v___x_120_; 
v___x_113_ = 32;
lean_inc(v_startInclusive_108_);
lean_inc_ref(v_str_107_);
v___x_114_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_114_, 0, v_str_107_);
lean_ctor_set(v___x_114_, 1, v_startInclusive_108_);
lean_ctor_set(v___x_114_, 2, v___x_109_);
v___x_115_ = lean_unsigned_to_nat(1u);
v___x_116_ = lean_nat_sub(v___x_110_, v___x_115_);
lean_dec(v___x_110_);
v___x_117_ = l_String_Slice_posLE(v___x_114_, v___x_116_);
lean_dec_ref_known(v___x_114_, 3);
v___x_118_ = lean_nat_add(v_startInclusive_108_, v___x_117_);
v___x_119_ = lean_string_utf8_get_fast(v_str_107_, v___x_118_);
lean_dec(v___x_118_);
v___x_120_ = lean_uint32_dec_eq(v___x_119_, v___x_113_);
if (v___x_120_ == 0)
{
lean_dec(v___x_117_);
return v_pos_106_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = lean_nat_dec_lt(v___x_117_, v_pos_106_);
if (v___x_121_ == 0)
{
lean_dec(v___x_117_);
return v_pos_106_;
}
else
{
lean_dec(v_pos_106_);
v_pos_106_ = v___x_117_;
goto _start;
}
}
}
else
{
lean_dec(v___x_110_);
lean_dec(v___x_109_);
return v_pos_106_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0___boxed(lean_object* v_s_123_, lean_object* v_pos_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(v_s_123_, v_pos_124_);
lean_dec_ref(v_s_123_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(lean_object* v_s_126_){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_string_utf8_byte_size(v_s_126_);
lean_inc_ref(v_s_126_);
v___x_129_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_129_, 0, v_s_126_);
lean_ctor_set(v___x_129_, 1, v___x_127_);
lean_ctor_set(v___x_129_, 2, v___x_128_);
v___x_130_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces_spec__0(v___x_129_, v___x_128_);
lean_dec_ref_known(v___x_129_, 3);
v___x_131_ = lean_string_utf8_extract_fast(v_s_126_, v___x_127_, v___x_130_);
lean_dec(v___x_130_);
lean_dec_ref(v_s_126_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(lean_object* v_p_132_, lean_object* v_pTrim_133_, size_t v_sz_134_, size_t v_i_135_, lean_object* v_bs_136_){
_start:
{
uint8_t v___x_137_; 
v___x_137_ = lean_usize_dec_lt(v_i_135_, v_sz_134_);
if (v___x_137_ == 0)
{
lean_dec_ref(v_pTrim_133_);
lean_dec_ref(v_p_132_);
return v_bs_136_;
}
else
{
lean_object* v_v_138_; lean_object* v___x_139_; lean_object* v_bs_x27_140_; lean_object* v___y_142_; lean_object* v___x_147_; uint8_t v___x_148_; 
v_v_138_ = lean_array_uget(v_bs_136_, v_i_135_);
v___x_139_ = lean_unsigned_to_nat(0u);
v_bs_x27_140_ = lean_array_uset(v_bs_136_, v_i_135_, v___x_139_);
v___x_147_ = lean_string_utf8_byte_size(v_v_138_);
v___x_148_ = lean_nat_dec_eq(v___x_147_, v___x_139_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; 
lean_inc_ref(v_p_132_);
v___x_149_ = lean_string_append(v_p_132_, v_v_138_);
lean_dec(v_v_138_);
v___y_142_ = v___x_149_;
goto v___jp_141_;
}
else
{
lean_dec(v_v_138_);
lean_inc_ref(v_pTrim_133_);
v___y_142_ = v_pTrim_133_;
goto v___jp_141_;
}
v___jp_141_:
{
size_t v___x_143_; size_t v___x_144_; lean_object* v___x_145_; 
v___x_143_ = ((size_t)1ULL);
v___x_144_ = lean_usize_add(v_i_135_, v___x_143_);
v___x_145_ = lean_array_uset(v_bs_x27_140_, v_i_135_, v___y_142_);
v_i_135_ = v___x_144_;
v_bs_136_ = v___x_145_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0___boxed(lean_object* v_p_150_, lean_object* v_pTrim_151_, lean_object* v_sz_152_, lean_object* v_i_153_, lean_object* v_bs_154_){
_start:
{
size_t v_sz_boxed_155_; size_t v_i_boxed_156_; lean_object* v_res_157_; 
v_sz_boxed_155_ = lean_unbox_usize(v_sz_152_);
lean_dec(v_sz_152_);
v_i_boxed_156_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_res_157_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(v_p_150_, v_pTrim_151_, v_sz_boxed_155_, v_i_boxed_156_, v_bs_154_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_prefixLines(lean_object* v_p_158_, lean_object* v_lines_159_){
_start:
{
lean_object* v_pTrim_160_; size_t v_sz_161_; size_t v___x_162_; lean_object* v___x_163_; 
lean_inc_ref(v_p_158_);
v_pTrim_160_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_p_158_);
v_sz_161_ = lean_array_size(v_lines_159_);
v___x_162_ = ((size_t)0ULL);
v___x_163_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_prefixLines_spec__0(v_p_158_, v_pTrim_160_, v_sz_161_, v___x_162_, v_lines_159_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(lean_object* v_rest_164_, lean_object* v_restTrim_165_, lean_object* v_head_166_, lean_object* v_headTrim_167_, size_t v_sz_168_, size_t v_i_169_, lean_object* v_bs_170_){
_start:
{
uint8_t v___x_171_; 
v___x_171_ = lean_usize_dec_lt(v_i_169_, v_sz_168_);
if (v___x_171_ == 0)
{
lean_dec_ref(v_headTrim_167_);
lean_dec_ref(v_head_166_);
lean_dec_ref(v_restTrim_165_);
lean_dec_ref(v_rest_164_);
return v_bs_170_;
}
else
{
lean_object* v_v_172_; lean_object* v___x_173_; lean_object* v_bs_x27_174_; lean_object* v___y_176_; lean_object* v_fst_182_; lean_object* v_snd_183_; lean_object* v___x_187_; uint8_t v___x_188_; 
v_v_172_ = lean_array_uget(v_bs_170_, v_i_169_);
v___x_173_ = lean_unsigned_to_nat(0u);
v_bs_x27_174_ = lean_array_uset(v_bs_170_, v_i_169_, v___x_173_);
v___x_187_ = lean_usize_to_nat(v_i_169_);
v___x_188_ = lean_nat_dec_eq(v___x_187_, v___x_173_);
lean_dec(v___x_187_);
if (v___x_188_ == 0)
{
lean_inc_ref(v_restTrim_165_);
lean_inc_ref(v_rest_164_);
v_fst_182_ = v_rest_164_;
v_snd_183_ = v_restTrim_165_;
goto v___jp_181_;
}
else
{
lean_inc_ref(v_headTrim_167_);
lean_inc_ref(v_head_166_);
v_fst_182_ = v_head_166_;
v_snd_183_ = v_headTrim_167_;
goto v___jp_181_;
}
v___jp_175_:
{
size_t v___x_177_; size_t v___x_178_; lean_object* v___x_179_; 
v___x_177_ = ((size_t)1ULL);
v___x_178_ = lean_usize_add(v_i_169_, v___x_177_);
v___x_179_ = lean_array_uset(v_bs_x27_174_, v_i_169_, v___y_176_);
v_i_169_ = v___x_178_;
v_bs_170_ = v___x_179_;
goto _start;
}
v___jp_181_:
{
lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_184_ = lean_string_utf8_byte_size(v_v_172_);
v___x_185_ = lean_nat_dec_eq(v___x_184_, v___x_173_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; 
lean_dec_ref(v_snd_183_);
v___x_186_ = lean_string_append(v_fst_182_, v_v_172_);
lean_dec(v_v_172_);
v___y_176_ = v___x_186_;
goto v___jp_175_;
}
else
{
lean_dec_ref(v_fst_182_);
lean_dec(v_v_172_);
v___y_176_ = v_snd_183_;
goto v___jp_175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg___boxed(lean_object* v_rest_189_, lean_object* v_restTrim_190_, lean_object* v_head_191_, lean_object* v_headTrim_192_, lean_object* v_sz_193_, lean_object* v_i_194_, lean_object* v_bs_195_){
_start:
{
size_t v_sz_boxed_196_; size_t v_i_boxed_197_; lean_object* v_res_198_; 
v_sz_boxed_196_ = lean_unbox_usize(v_sz_193_);
lean_dec(v_sz_193_);
v_i_boxed_197_ = lean_unbox_usize(v_i_194_);
lean_dec(v_i_194_);
v_res_198_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_189_, v_restTrim_190_, v_head_191_, v_headTrim_192_, v_sz_boxed_196_, v_i_boxed_197_, v_bs_195_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_prefixListLines(lean_object* v_head_199_, lean_object* v_rest_200_, lean_object* v_lines_201_){
_start:
{
lean_object* v_headTrim_202_; lean_object* v_restTrim_203_; size_t v_sz_204_; size_t v___x_205_; lean_object* v___x_206_; 
lean_inc_ref(v_head_199_);
v_headTrim_202_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_head_199_);
lean_inc_ref(v_rest_200_);
v_restTrim_203_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimEndSpaces(v_rest_200_);
v_sz_204_ = lean_array_size(v_lines_201_);
v___x_205_ = ((size_t)0ULL);
v___x_206_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_200_, v_restTrim_203_, v_head_199_, v_headTrim_202_, v_sz_204_, v___x_205_, v_lines_201_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0(lean_object* v_rest_207_, lean_object* v_restTrim_208_, lean_object* v_head_209_, lean_object* v_headTrim_210_, lean_object* v_as_211_, size_t v_sz_212_, size_t v_i_213_, lean_object* v_bs_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___redArg(v_rest_207_, v_restTrim_208_, v_head_209_, v_headTrim_210_, v_sz_212_, v_i_213_, v_bs_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0___boxed(lean_object* v_rest_216_, lean_object* v_restTrim_217_, lean_object* v_head_218_, lean_object* v_headTrim_219_, lean_object* v_as_220_, lean_object* v_sz_221_, lean_object* v_i_222_, lean_object* v_bs_223_){
_start:
{
size_t v_sz_boxed_224_; size_t v_i_boxed_225_; lean_object* v_res_226_; 
v_sz_boxed_224_ = lean_unbox_usize(v_sz_221_);
lean_dec(v_sz_221_);
v_i_boxed_225_ = lean_unbox_usize(v_i_222_);
lean_dec(v_i_222_);
v_res_226_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Doc_prefixListLines_spec__0(v_rest_216_, v_restTrim_217_, v_head_218_, v_headTrim_219_, v_as_220_, v_sz_boxed_224_, v_i_boxed_225_, v_bs_223_);
lean_dec_ref(v_as_220_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(lean_object* v_as_228_, size_t v_i_229_, size_t v_stop_230_, lean_object* v_b_231_){
_start:
{
lean_object* v___y_233_; uint8_t v___x_237_; 
v___x_237_ = lean_usize_dec_eq(v_i_229_, v_stop_230_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_238_ = lean_array_uget_borrowed(v_as_228_, v_i_229_);
v___x_239_ = lean_array_get_size(v___x_238_);
v___x_240_ = lean_unsigned_to_nat(0u);
v___x_241_ = lean_nat_dec_eq(v___x_239_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = lean_array_get_size(v_b_231_);
v___x_243_ = lean_nat_dec_eq(v___x_242_, v___x_240_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_244_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_245_ = lean_array_push(v_b_231_, v___x_244_);
v___x_246_ = l_Array_append___redArg(v___x_245_, v___x_238_);
v___y_233_ = v___x_246_;
goto v___jp_232_;
}
else
{
lean_dec_ref(v_b_231_);
lean_inc(v___x_238_);
v___y_233_ = v___x_238_;
goto v___jp_232_;
}
}
else
{
v___y_233_ = v_b_231_;
goto v___jp_232_;
}
}
else
{
return v_b_231_;
}
v___jp_232_:
{
size_t v___x_234_; size_t v___x_235_; 
v___x_234_ = ((size_t)1ULL);
v___x_235_ = lean_usize_add(v_i_229_, v___x_234_);
v_i_229_ = v___x_235_;
v_b_231_ = v___y_233_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___boxed(lean_object* v_as_247_, lean_object* v_i_248_, lean_object* v_stop_249_, lean_object* v_b_250_){
_start:
{
size_t v_i_boxed_251_; size_t v_stop_boxed_252_; lean_object* v_res_253_; 
v_i_boxed_251_ = lean_unbox_usize(v_i_248_);
lean_dec(v_i_248_);
v_stop_boxed_252_ = lean_unbox_usize(v_stop_249_);
lean_dec(v_stop_249_);
v_res_253_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(v_as_247_, v_i_boxed_251_, v_stop_boxed_252_, v_b_250_);
lean_dec_ref(v_as_247_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks(lean_object* v_blocks_256_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_257_ = lean_unsigned_to_nat(0u);
v___x_258_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_259_ = lean_array_get_size(v_blocks_256_);
v___x_260_ = lean_nat_dec_lt(v___x_257_, v___x_259_);
if (v___x_260_ == 0)
{
return v___x_258_;
}
else
{
size_t v___x_261_; size_t v___x_262_; lean_object* v___x_263_; 
v___x_261_ = ((size_t)0ULL);
v___x_262_ = lean_usize_of_nat(v___x_259_);
v___x_263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0(v_blocks_256_, v___x_261_, v___x_262_, v___x_258_);
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinBlocks___boxed(lean_object* v_blocks_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_Doc_joinBlocks(v_blocks_264_);
lean_dec_ref(v_blocks_264_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(lean_object* v_l_268_, lean_object* v_r_269_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_270_ = lean_string_utf8_byte_size(v_l_268_);
v___x_271_ = lean_unsigned_to_nat(1u);
v___x_272_ = lean_nat_dec_le(v___x_271_, v___x_270_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
v___x_273_ = lean_string_append(v_l_268_, v_r_269_);
return v___x_273_;
}
else
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_274_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_275_ = lean_unsigned_to_nat(0u);
v___x_276_ = lean_nat_sub(v___x_270_, v___x_271_);
v___x_277_ = lean_string_memcmp(v_l_268_, v___x_274_, v___x_276_, v___x_275_, v___x_271_);
lean_dec(v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; 
v___x_278_ = lean_string_append(v_l_268_, v_r_269_);
return v___x_278_;
}
else
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_string_utf8_byte_size(v_r_269_);
v___x_280_ = lean_nat_dec_le(v___x_271_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; 
v___x_281_ = lean_string_append(v_l_268_, v_r_269_);
return v___x_281_;
}
else
{
uint8_t v___x_282_; 
v___x_282_ = lean_string_memcmp(v_r_269_, v___x_274_, v___x_275_, v___x_275_, v___x_271_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
v___x_283_ = lean_string_append(v_l_268_, v_r_269_);
return v___x_283_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__1));
v___x_285_ = lean_string_append(v_l_268_, v___x_284_);
v___x_286_ = lean_string_append(v___x_285_, v_r_269_);
return v___x_286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___boxed(lean_object* v_l_287_, lean_object* v_r_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(v_l_287_, v_r_288_);
lean_dec_ref(v_r_288_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(lean_object* v_as_290_, size_t v_i_291_, size_t v_stop_292_, lean_object* v_b_293_){
_start:
{
lean_object* v___y_295_; uint8_t v___x_299_; 
v___x_299_ = lean_usize_dec_eq(v_i_291_, v_stop_292_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_300_ = lean_array_uget_borrowed(v_as_290_, v_i_291_);
v___x_301_ = lean_array_get_size(v___x_300_);
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_nat_dec_eq(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = lean_array_get_size(v_b_293_);
v___x_305_ = lean_nat_dec_eq(v___x_304_, v___x_302_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; lean_object* v_lastIdx_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v_glued_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_306_ = lean_unsigned_to_nat(1u);
v_lastIdx_307_ = lean_nat_sub(v___x_304_, v___x_306_);
v___x_308_ = lean_array_fget_borrowed(v_b_293_, v_lastIdx_307_);
v___x_309_ = lean_array_fget_borrowed(v___x_300_, v___x_302_);
lean_inc(v___x_308_);
v_glued_310_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary(v___x_308_, v___x_309_);
v___x_311_ = lean_array_fset(v_b_293_, v_lastIdx_307_, v_glued_310_);
lean_dec(v_lastIdx_307_);
v___x_312_ = l_Array_extract___redArg(v___x_300_, v___x_306_, v___x_301_);
v___x_313_ = l_Array_append___redArg(v___x_311_, v___x_312_);
lean_dec_ref(v___x_312_);
v___y_295_ = v___x_313_;
goto v___jp_294_;
}
else
{
lean_dec_ref(v_b_293_);
lean_inc(v___x_300_);
v___y_295_ = v___x_300_;
goto v___jp_294_;
}
}
else
{
v___y_295_ = v_b_293_;
goto v___jp_294_;
}
}
else
{
return v_b_293_;
}
v___jp_294_:
{
size_t v___x_296_; size_t v___x_297_; 
v___x_296_ = ((size_t)1ULL);
v___x_297_ = lean_usize_add(v_i_291_, v___x_296_);
v_i_291_ = v___x_297_;
v_b_293_ = v___y_295_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0___boxed(lean_object* v_as_314_, lean_object* v_i_315_, lean_object* v_stop_316_, lean_object* v_b_317_){
_start:
{
size_t v_i_boxed_318_; size_t v_stop_boxed_319_; lean_object* v_res_320_; 
v_i_boxed_318_ = lean_unbox_usize(v_i_315_);
lean_dec(v_i_315_);
v_stop_boxed_319_ = lean_unbox_usize(v_stop_316_);
lean_dec(v_stop_316_);
v_res_320_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(v_as_314_, v_i_boxed_318_, v_stop_boxed_319_, v_b_317_);
lean_dec_ref(v_as_314_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines(lean_object* v_parts_321_){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_322_ = lean_unsigned_to_nat(0u);
v___x_323_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_324_ = lean_array_get_size(v_parts_321_);
v___x_325_ = lean_nat_dec_lt(v___x_322_, v___x_324_);
if (v___x_325_ == 0)
{
return v___x_323_;
}
else
{
size_t v___x_326_; size_t v___x_327_; lean_object* v___x_328_; 
v___x_326_ = ((size_t)0ULL);
v___x_327_ = lean_usize_of_nat(v___x_324_);
v___x_328_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinInlines_spec__0(v_parts_321_, v___x_326_, v___x_327_, v___x_323_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_joinInlines___boxed(lean_object* v_parts_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Lean_Doc_joinInlines(v_parts_329_);
lean_dec_ref(v_parts_329_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0(lean_object* v_a_331_, uint8_t v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed(lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
uint8_t v_a_19__boxed_345_; lean_object* v_res_346_; 
v_a_19__boxed_345_ = lean_unbox(v_a_339_);
v_res_346_ = l_Lean_Doc_instMarkdownInlineEmpty___lam__0(v_a_338_, v_a_19__boxed_345_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec_ref(v_a_338_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(lean_object* v_a_349_, lean_object* v_a_350_, uint8_t v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0___boxed(lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
uint8_t v_a_41__boxed_365_; lean_object* v_res_366_; 
v_a_41__boxed_365_ = lean_unbox(v_a_359_);
v_res_366_ = l_Lean_Doc_instMarkdownBlockEmpty___redArg___lam__0(v_a_357_, v_a_358_, v_a_41__boxed_365_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
lean_dec(v_a_363_);
lean_dec_ref(v_a_362_);
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec_ref(v_a_358_);
lean_dec_ref(v_a_357_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg(){
_start:
{
lean_object* v___f_369_; 
v___f_369_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0));
return v___f_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty___redArg___boxed(lean_object* v___dummy_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_Doc_instMarkdownBlockEmpty___redArg();
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockEmpty(lean_object* v_i_372_){
_start:
{
lean_object* v___f_373_; 
v___f_373_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockEmpty___redArg___closed__0));
return v___f_373_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(lean_object* v_x_374_, lean_object* v_x_375_){
_start:
{
if (!lean_is_scalar(v_x_374_))
{
if (!lean_is_scalar(v_x_375_))
{
lean_object* v_val_379_; lean_object* v_val_380_; uint32_t v___x_381_; uint32_t v___x_382_; uint8_t v___x_383_; 
v_val_379_ = lean_ctor_get(v_x_374_, 0);
v_val_380_ = lean_ctor_get(v_x_375_, 0);
v___x_381_ = lean_unbox_uint32(v_val_379_);
v___x_382_ = lean_unbox_uint32(v_val_380_);
v___x_383_ = lean_uint32_dec_eq(v___x_381_, v___x_382_);
return v___x_383_;
}
else
{
uint8_t v___x_378_; 
v___x_378_ = 0;
return v___x_378_;
}
}
else
{
if (!lean_is_scalar(v_x_375_))
{
uint8_t v___x_377_; 
v___x_377_ = 0;
return v___x_377_;
}
else
{
uint8_t v___x_376_; 
v___x_376_ = 1;
return v___x_376_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1___boxed(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
uint8_t v_res_386_; lean_object* v_r_387_; 
v_res_386_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_x_384_, v_x_385_);
lean_dec(v_x_385_);
lean_dec(v_x_384_);
v_r_387_ = lean_box(v_res_386_);
return v_r_387_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(lean_object* v_s_388_, uint32_t v_c_389_, lean_object* v_a_390_, uint8_t v_b_391_){
_start:
{
lean_object* v_str_392_; lean_object* v_startInclusive_393_; lean_object* v_endExclusive_394_; lean_object* v___x_395_; uint8_t v_decide_396_; 
v_str_392_ = lean_ctor_get(v_s_388_, 0);
v_startInclusive_393_ = lean_ctor_get(v_s_388_, 1);
v_endExclusive_394_ = lean_ctor_get(v_s_388_, 2);
v___x_395_ = lean_nat_sub(v_endExclusive_394_, v_startInclusive_393_);
v_decide_396_ = lean_nat_dec_eq(v_a_390_, v___x_395_);
lean_dec(v___x_395_);
if (v_decide_396_ == 0)
{
lean_object* v___x_397_; uint32_t v___x_398_; uint8_t v___x_399_; 
v___x_397_ = lean_nat_add(v_startInclusive_393_, v_a_390_);
lean_dec(v_a_390_);
v___x_398_ = lean_string_utf8_get_fast(v_str_392_, v___x_397_);
v___x_399_ = lean_uint32_dec_eq(v___x_398_, v_c_389_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_400_ = lean_string_utf8_next_fast(v_str_392_, v___x_397_);
lean_dec(v___x_397_);
v___x_401_ = lean_nat_sub(v___x_400_, v_startInclusive_393_);
v_a_390_ = v___x_401_;
v_b_391_ = v___x_399_;
goto _start;
}
else
{
lean_dec(v___x_397_);
return v___x_399_;
}
}
else
{
lean_dec(v_a_390_);
return v_b_391_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg___boxed(lean_object* v_s_403_, lean_object* v_c_404_, lean_object* v_a_405_, lean_object* v_b_406_){
_start:
{
uint32_t v_c_boxed_407_; uint8_t v_b_boxed_408_; uint8_t v_res_409_; lean_object* v_r_410_; 
v_c_boxed_407_ = lean_unbox_uint32(v_c_404_);
lean_dec(v_c_404_);
v_b_boxed_408_ = lean_unbox(v_b_406_);
v_res_409_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_403_, v_c_boxed_407_, v_a_405_, v_b_boxed_408_);
lean_dec_ref(v_s_403_);
v_r_410_ = lean_box(v_res_409_);
return v_r_410_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(uint32_t v_c_411_, lean_object* v_s_412_){
_start:
{
lean_object* v_searcher_413_; uint8_t v___x_414_; uint8_t v___x_415_; 
v_searcher_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = 0;
v___x_415_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_412_, v_c_411_, v_searcher_413_, v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0___boxed(lean_object* v_c_416_, lean_object* v_s_417_){
_start:
{
uint32_t v_c_boxed_418_; uint8_t v_res_419_; lean_object* v_r_420_; 
v_c_boxed_418_ = lean_unbox_uint32(v_c_416_);
lean_dec(v_c_416_);
v_res_419_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v_c_boxed_418_, v_s_417_);
lean_dec_ref(v_s_417_);
v_r_420_ = lean_box(v_res_419_);
return v_r_420_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_426_; lean_object* v___x_427_; 
v___x_426_ = 91;
v___x_427_ = lean_box_uint32(v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2___boxed__const__1;
v___x_429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(uint32_t v_c_430_, lean_object* v_next_x3f_431_){
_start:
{
uint32_t v___x_432_; uint8_t v___x_433_; 
v___x_432_ = 33;
v___x_433_ = lean_uint32_dec_eq(v_c_430_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_434_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__1));
v___x_435_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v_c_430_, v___x_434_);
return v___x_435_;
}
else
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2, &l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___closed__2);
v___x_437_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_next_x3f_431_, v___x_436_);
return v___x_437_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial___boxed(lean_object* v_c_438_, lean_object* v_next_x3f_439_){
_start:
{
uint32_t v_c_boxed_440_; uint8_t v_res_441_; lean_object* v_r_442_; 
v_c_boxed_440_ = lean_unbox_uint32(v_c_438_);
lean_dec(v_c_438_);
v_res_441_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v_c_boxed_440_, v_next_x3f_439_);
lean_dec(v_next_x3f_439_);
v_r_442_ = lean_box(v_res_441_);
return v_r_442_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0(lean_object* v_s_443_, uint32_t v_c_444_, lean_object* v_inst_445_, lean_object* v_R_446_, lean_object* v_a_447_, uint8_t v_b_448_, lean_object* v_c_449_){
_start:
{
uint8_t v___x_450_; 
v___x_450_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___redArg(v_s_443_, v_c_444_, v_a_447_, v_b_448_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0___boxed(lean_object* v_s_451_, lean_object* v_c_452_, lean_object* v_inst_453_, lean_object* v_R_454_, lean_object* v_a_455_, lean_object* v_b_456_, lean_object* v_c_457_){
_start:
{
uint32_t v_c_boxed_458_; uint8_t v_b_boxed_459_; uint8_t v_res_460_; lean_object* v_r_461_; 
v_c_boxed_458_ = lean_unbox_uint32(v_c_452_);
lean_dec(v_c_452_);
v_b_boxed_459_ = lean_unbox(v_b_456_);
v_res_460_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0_spec__0(v_s_451_, v_c_boxed_458_, v_inst_453_, v_R_454_, v_a_455_, v_b_boxed_459_, v_c_457_);
lean_dec_ref(v_s_451_);
v_r_461_ = lean_box(v_res_460_);
return v_r_461_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_462_; lean_object* v___x_463_; 
v___x_462_ = 32;
v___x_463_ = lean_box_uint32(v___x_462_);
return v___x_463_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1;
v___x_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(lean_object* v_prev_x3f_466_, uint32_t v_c_467_, lean_object* v_next_x3f_468_){
_start:
{
uint8_t v___y_470_; lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_487_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0);
v___x_488_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__1(v_next_x3f_468_, v___x_487_);
if (v___x_488_ == 0)
{
if (!lean_is_scalar(v_next_x3f_468_))
{
v___y_470_ = v___x_488_;
goto v___jp_469_;
}
else
{
uint8_t v___x_489_; 
v___x_489_ = 1;
v___y_470_ = v___x_489_;
goto v___jp_469_;
}
}
else
{
v___y_470_ = v___x_488_;
goto v___jp_469_;
}
v___jp_469_:
{
uint32_t v___x_471_; uint8_t v___x_472_; 
v___x_471_ = 62;
v___x_472_ = lean_uint32_dec_eq(v_c_467_, v___x_471_);
if (v___x_472_ == 0)
{
uint32_t v___x_473_; uint8_t v___x_474_; 
v___x_473_ = 45;
v___x_474_ = lean_uint32_dec_eq(v_c_467_, v___x_473_);
if (v___x_474_ == 0)
{
uint32_t v___x_475_; uint8_t v___x_476_; 
v___x_475_ = 43;
v___x_476_ = lean_uint32_dec_eq(v_c_467_, v___x_475_);
if (v___x_476_ == 0)
{
uint32_t v___x_477_; uint8_t v___x_478_; 
v___x_477_ = 46;
v___x_478_ = lean_uint32_dec_eq(v_c_467_, v___x_477_);
if (v___x_478_ == 0)
{
uint8_t v___x_479_; 
v___x_479_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v_c_467_, v_next_x3f_468_);
return v___x_479_;
}
else
{
if (!lean_is_scalar(v_prev_x3f_466_))
{
lean_object* v_val_480_; uint32_t v___x_481_; uint32_t v___x_482_; uint8_t v___x_483_; 
v_val_480_ = lean_ctor_get(v_prev_x3f_466_, 0);
v___x_481_ = 48;
v___x_482_ = lean_unbox_uint32(v_val_480_);
v___x_483_ = lean_uint32_dec_le(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
return v___x_483_;
}
else
{
uint32_t v___x_484_; uint32_t v___x_485_; uint8_t v___x_486_; 
v___x_484_ = 57;
v___x_485_ = lean_unbox_uint32(v_val_480_);
v___x_486_ = lean_uint32_dec_le(v___x_485_, v___x_484_);
if (v___x_486_ == 0)
{
return v___x_486_;
}
else
{
return v___y_470_;
}
}
}
else
{
return v___x_476_;
}
}
}
else
{
return v___y_470_;
}
}
else
{
return v___y_470_;
}
}
else
{
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___boxed(lean_object* v_prev_x3f_490_, lean_object* v_c_491_, lean_object* v_next_x3f_492_){
_start:
{
uint32_t v_c_boxed_493_; uint8_t v_res_494_; lean_object* v_r_495_; 
v_c_boxed_493_ = lean_unbox_uint32(v_c_491_);
lean_dec(v_c_491_);
v_res_494_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(v_prev_x3f_490_, v_c_boxed_493_, v_next_x3f_492_);
lean_dec(v_next_x3f_492_);
lean_dec(v_prev_x3f_490_);
v_r_495_ = lean_box(v_res_494_);
return v_r_495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0(uint32_t v___x_501_, lean_object* v___x_502_, lean_object* v_____r_503_, lean_object* v_s_x27_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint32_t v___x_518_; uint8_t v___x_519_; 
v___x_505_ = lean_string_push(v_s_x27_504_, v___x_501_);
v___x_506_ = lean_box_uint32(v___x_501_);
v___x_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
v___x_518_ = 48;
v___x_519_ = lean_uint32_dec_le(v___x_518_, v___x_501_);
if (v___x_519_ == 0)
{
goto v___jp_512_;
}
else
{
uint32_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 57;
v___x_521_ = lean_uint32_dec_le(v___x_501_, v___x_520_);
if (v___x_521_ == 0)
{
goto v___jp_512_;
}
else
{
goto v___jp_508_;
}
}
v___jp_508_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_502_);
lean_ctor_set(v___x_509_, 1, v___x_507_);
v___x_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_505_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
v___x_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
return v___x_511_;
}
v___jp_512_:
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___closed__1));
v___x_514_ = l_String_Slice_contains___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial_spec__0(v___x_501_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_502_);
lean_ctor_set(v___x_515_, 1, v___x_507_);
v___x_516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_505_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
return v___x_517_;
}
else
{
goto v___jp_508_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___boxed(lean_object* v___x_522_, lean_object* v___x_523_, lean_object* v_____r_524_, lean_object* v_s_x27_525_){
_start:
{
uint32_t v___x_1533__boxed_526_; lean_object* v_res_527_; 
v___x_1533__boxed_526_ = lean_unbox_uint32(v___x_522_);
lean_dec(v___x_522_);
v_res_527_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0(v___x_1533__boxed_526_, v___x_523_, v_____r_524_, v_s_x27_525_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(lean_object* v_s_528_, lean_object* v_a_529_){
_start:
{
lean_object* v___y_531_; lean_object* v_snd_535_; lean_object* v_fst_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_573_; 
v_snd_535_ = lean_ctor_get(v_a_529_, 1);
v_fst_536_ = lean_ctor_get(v_a_529_, 0);
v_isSharedCheck_573_ = !lean_is_exclusive(v_a_529_);
if (v_isSharedCheck_573_ == 0)
{
v___x_538_ = v_a_529_;
v_isShared_539_ = v_isSharedCheck_573_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_snd_535_);
lean_inc(v_fst_536_);
lean_dec(v_a_529_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_573_;
goto v_resetjp_537_;
}
v___jp_530_:
{
if (lean_ptr_tag(v___y_531_) == 0)
{
lean_object* v_a_532_; 
v_a_532_ = lean_ctor_get(v___y_531_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___y_531_, 1);
return v_a_532_;
}
else
{
lean_object* v_a_533_; 
v_a_533_ = lean_ctor_get(v___y_531_, 0);
lean_inc(v_a_533_);
lean_dec_ref_known(v___y_531_, 1);
v_a_529_ = v_a_533_;
goto _start;
}
}
v_resetjp_537_:
{
lean_object* v_fst_540_; lean_object* v_snd_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_572_; 
v_fst_540_ = lean_ctor_get(v_snd_535_, 0);
v_snd_541_ = lean_ctor_get(v_snd_535_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_snd_535_);
if (v_isSharedCheck_572_ == 0)
{
v___x_543_ = v_snd_535_;
v_isShared_544_ = v_isSharedCheck_572_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_snd_541_);
lean_inc(v_fst_540_);
lean_dec(v_snd_535_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_572_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; uint8_t v_decide_546_; 
v___x_545_ = lean_string_utf8_byte_size(v_s_528_);
v_decide_546_ = lean_nat_dec_eq(v_fst_540_, v___x_545_);
if (v_decide_546_ == 0)
{
uint32_t v___x_547_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___f_560_; uint8_t v_decide_561_; 
lean_del_object(v___x_543_);
lean_del_object(v___x_538_);
v___x_547_ = lean_string_utf8_get_fast(v_s_528_, v_fst_540_);
v___x_558_ = lean_string_utf8_next_fast(v_s_528_, v_fst_540_);
lean_dec(v_fst_540_);
v___x_559_ = lean_box_uint32(v___x_547_);
v___f_560_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_560_, 0, v___x_559_);
lean_closure_set(v___f_560_, 1, v___x_558_);
v_decide_561_ = lean_nat_dec_eq(v___x_558_, v___x_545_);
if (v_decide_561_ == 0)
{
uint32_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_562_ = lean_string_utf8_get_fast(v_s_528_, v___x_558_);
v___x_563_ = lean_box_uint32(v___x_562_);
v___x_564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
v___y_549_ = v___f_560_;
v___y_550_ = v___x_564_;
goto v___jp_548_;
}
else
{
lean_object* v_prev_x3f_565_; 
v_prev_x3f_565_ = lean_box(0);
v___y_549_ = v___f_560_;
v___y_550_ = v_prev_x3f_565_;
goto v___jp_548_;
}
v___jp_548_:
{
uint8_t v___x_551_; 
v___x_551_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial(v_snd_541_, v___x_547_, v___y_550_);
lean_dec(v___y_550_);
lean_dec(v_snd_541_);
if (v___x_551_ == 0)
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = lean_box(0);
v___x_553_ = lean_apply_2(v___y_549_, v___x_552_, v_fst_536_);
v___y_531_ = v___x_553_;
goto v___jp_530_;
}
else
{
uint32_t v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_554_ = 92;
v___x_555_ = lean_string_push(v_fst_536_, v___x_554_);
v___x_556_ = lean_box(0);
v___x_557_ = lean_apply_2(v___y_549_, v___x_556_, v___x_555_);
v___y_531_ = v___x_557_;
goto v___jp_530_;
}
}
}
else
{
lean_object* v___x_567_; 
if (v_isShared_544_ == 0)
{
v___x_567_ = v___x_543_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_fst_540_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_snd_541_);
v___x_567_ = v_reuseFailAlloc_571_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_569_; 
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v___x_567_);
v___x_569_ = v___x_538_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_fst_536_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v___x_567_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg___boxed(lean_object* v_s_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_574_, v_a_575_);
lean_dec_ref(v_s_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(uint32_t v___x_577_, lean_object* v___x_578_, lean_object* v_____r_579_, lean_object* v_s_x27_580_){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_581_ = lean_string_push(v_s_x27_580_, v___x_577_);
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v___x_578_);
v___x_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_583_, 0, v___x_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0___boxed(lean_object* v___x_584_, lean_object* v___x_585_, lean_object* v_____r_586_, lean_object* v_s_x27_587_){
_start:
{
uint32_t v___x_1659__boxed_588_; lean_object* v_res_589_; 
v___x_1659__boxed_588_ = lean_unbox_uint32(v___x_584_);
lean_dec(v___x_584_);
v_res_589_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_1659__boxed_588_, v___x_585_, v_____r_586_, v_s_x27_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(lean_object* v_s_590_, lean_object* v_a_591_){
_start:
{
lean_object* v___y_593_; lean_object* v_fst_597_; lean_object* v_snd_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_623_; 
v_fst_597_ = lean_ctor_get(v_a_591_, 0);
v_snd_598_ = lean_ctor_get(v_a_591_, 1);
v_isSharedCheck_623_ = !lean_is_exclusive(v_a_591_);
if (v_isSharedCheck_623_ == 0)
{
v___x_600_ = v_a_591_;
v_isShared_601_ = v_isSharedCheck_623_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_snd_598_);
lean_inc(v_fst_597_);
lean_dec(v_a_591_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_623_;
goto v_resetjp_599_;
}
v___jp_592_:
{
if (lean_ptr_tag(v___y_593_) == 0)
{
lean_object* v_a_594_; 
v_a_594_ = lean_ctor_get(v___y_593_, 0);
lean_inc(v_a_594_);
lean_dec_ref_known(v___y_593_, 1);
return v_a_594_;
}
else
{
lean_object* v_a_595_; 
v_a_595_ = lean_ctor_get(v___y_593_, 0);
lean_inc(v_a_595_);
lean_dec_ref_known(v___y_593_, 1);
v_a_591_ = v_a_595_;
goto _start;
}
}
v_resetjp_599_:
{
lean_object* v___x_602_; uint8_t v_decide_603_; 
v___x_602_ = lean_string_utf8_byte_size(v_s_590_);
v_decide_603_ = lean_nat_dec_eq(v_snd_598_, v___x_602_);
if (v_decide_603_ == 0)
{
uint32_t v___x_604_; lean_object* v___x_605_; lean_object* v___y_607_; uint8_t v_decide_615_; 
lean_del_object(v___x_600_);
v___x_604_ = lean_string_utf8_get_fast(v_s_590_, v_snd_598_);
v___x_605_ = lean_string_utf8_next_fast(v_s_590_, v_snd_598_);
lean_dec(v_snd_598_);
v_decide_615_ = lean_nat_dec_eq(v___x_605_, v___x_602_);
if (v_decide_615_ == 0)
{
uint32_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = lean_string_utf8_get_fast(v_s_590_, v___x_605_);
v___x_617_ = lean_box_uint32(v___x_616_);
v___x_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
v___y_607_ = v___x_618_;
goto v___jp_606_;
}
else
{
lean_object* v_prev_x3f_619_; 
v_prev_x3f_619_ = lean_box(0);
v___y_607_ = v_prev_x3f_619_;
goto v___jp_606_;
}
v___jp_606_:
{
uint8_t v___x_608_; 
v___x_608_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_midLineSpecial(v___x_604_, v___y_607_);
lean_dec(v___y_607_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_609_ = lean_box(0);
v___x_610_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_604_, v___x_605_, v___x_609_, v_fst_597_);
v___y_593_ = v___x_610_;
goto v___jp_592_;
}
else
{
uint32_t v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_611_ = 92;
v___x_612_ = lean_string_push(v_fst_597_, v___x_611_);
v___x_613_ = lean_box(0);
v___x_614_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___lam__0(v___x_604_, v___x_605_, v___x_613_, v___x_612_);
v___y_593_ = v___x_614_;
goto v___jp_592_;
}
}
}
else
{
lean_object* v___x_621_; 
if (v_isShared_601_ == 0)
{
v___x_621_ = v___x_600_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_fst_597_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_snd_598_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg___boxed(lean_object* v_s_624_, lean_object* v_a_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_624_, v_a_625_);
lean_dec_ref(v_s_624_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(lean_object* v_s_633_){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v_snd_636_; lean_object* v_fst_637_; lean_object* v_fst_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_647_; 
v___x_634_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___closed__1));
v___x_635_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_633_, v___x_634_);
v_snd_636_ = lean_ctor_get(v___x_635_, 1);
lean_inc(v_snd_636_);
v_fst_637_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_fst_637_);
lean_dec_ref(v___x_635_);
v_fst_638_ = lean_ctor_get(v_snd_636_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v_snd_636_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; 
v_unused_648_ = lean_ctor_get(v_snd_636_, 1);
lean_dec(v_unused_648_);
v___x_640_ = v_snd_636_;
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_fst_638_);
lean_dec(v_snd_636_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_643_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v_fst_638_);
lean_ctor_set(v___x_640_, 0, v_fst_637_);
v___x_643_ = v___x_640_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_fst_637_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_fst_638_);
v___x_643_ = v_reuseFailAlloc_646_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_644_; lean_object* v_fst_645_; 
v___x_644_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_633_, v___x_643_);
v_fst_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_fst_645_);
lean_dec_ref(v___x_644_);
return v_fst_645_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_escape___boxed(lean_object* v_s_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_s_649_);
lean_dec_ref(v_s_649_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0(lean_object* v_s_651_, lean_object* v_inst_652_, lean_object* v_a_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___redArg(v_s_651_, v_a_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0___boxed(lean_object* v_s_655_, lean_object* v_inst_656_, lean_object* v_a_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__0(v_s_655_, v_inst_656_, v_a_657_);
lean_dec_ref(v_s_655_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1(lean_object* v_s_659_, lean_object* v_inst_660_, lean_object* v_a_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___redArg(v_s_659_, v_a_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1___boxed(lean_object* v_s_663_, lean_object* v_inst_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_escape_spec__1(v_s_663_, v_inst_664_, v_a_665_);
lean_dec_ref(v_s_663_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(lean_object* v_str_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_snd_669_; lean_object* v_fst_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_712_; 
v_snd_669_ = lean_ctor_get(v_a_668_, 1);
v_fst_670_ = lean_ctor_get(v_a_668_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v_a_668_);
if (v_isSharedCheck_712_ == 0)
{
v___x_672_ = v_a_668_;
v_isShared_673_ = v_isSharedCheck_712_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_snd_669_);
lean_inc(v_fst_670_);
lean_dec(v_a_668_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_712_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v_fst_674_; lean_object* v_snd_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_711_; 
v_fst_674_ = lean_ctor_get(v_snd_669_, 0);
v_snd_675_ = lean_ctor_get(v_snd_669_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v_snd_669_);
if (v_isSharedCheck_711_ == 0)
{
v___x_677_ = v_snd_669_;
v_isShared_678_ = v_isSharedCheck_711_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_snd_675_);
lean_inc(v_fst_674_);
lean_dec(v_snd_669_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_711_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_679_; uint8_t v_decide_680_; 
v___x_679_ = lean_string_utf8_byte_size(v_str_667_);
v_decide_680_ = lean_nat_dec_eq(v_snd_675_, v___x_679_);
if (v_decide_680_ == 0)
{
uint32_t v___x_681_; lean_object* v___x_682_; uint32_t v___x_683_; uint8_t v___x_684_; 
v___x_681_ = lean_string_utf8_get_fast(v_str_667_, v_snd_675_);
v___x_682_ = lean_string_utf8_next_fast(v_str_667_, v_snd_675_);
lean_dec(v_snd_675_);
v___x_683_ = 96;
v___x_684_ = lean_uint32_dec_eq(v___x_681_, v___x_683_);
if (v___x_684_ == 0)
{
lean_object* v_longest_685_; lean_object* v___y_687_; uint8_t v___x_695_; 
v_longest_685_ = lean_unsigned_to_nat(0u);
v___x_695_ = lean_nat_dec_le(v_fst_670_, v_fst_674_);
if (v___x_695_ == 0)
{
lean_dec(v_fst_674_);
v___y_687_ = v_fst_670_;
goto v___jp_686_;
}
else
{
lean_dec(v_fst_670_);
v___y_687_ = v_fst_674_;
goto v___jp_686_;
}
v___jp_686_:
{
lean_object* v___x_689_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_682_);
lean_ctor_set(v___x_677_, 0, v_longest_685_);
v___x_689_ = v___x_677_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_longest_685_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___x_682_);
v___x_689_ = v_reuseFailAlloc_694_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
lean_object* v___x_691_; 
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___x_689_);
lean_ctor_set(v___x_672_, 0, v___y_687_);
v___x_691_ = v___x_672_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___y_687_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v___x_689_);
v___x_691_ = v_reuseFailAlloc_693_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
v_a_668_ = v___x_691_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_696_ = lean_unsigned_to_nat(1u);
v___x_697_ = lean_nat_add(v_fst_674_, v___x_696_);
lean_dec(v_fst_674_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_682_);
lean_ctor_set(v___x_677_, 0, v___x_697_);
v___x_699_ = v___x_677_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_697_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_682_);
v___x_699_ = v_reuseFailAlloc_704_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_701_; 
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___x_699_);
v___x_701_ = v___x_672_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_fst_670_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v___x_699_);
v___x_701_ = v_reuseFailAlloc_703_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
v_a_668_ = v___x_701_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_706_; 
if (v_isShared_678_ == 0)
{
v___x_706_ = v___x_677_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_fst_674_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_snd_675_);
v___x_706_ = v_reuseFailAlloc_710_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___x_708_; 
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___x_706_);
v___x_708_ = v___x_672_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_fst_670_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg___boxed(lean_object* v_str_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_713_, v_a_714_);
lean_dec_ref(v_str_713_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(lean_object* v_str_721_){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v_snd_724_; lean_object* v_fst_725_; lean_object* v_fst_726_; uint8_t v___x_727_; 
v___x_722_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___closed__1));
v___x_723_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_721_, v___x_722_);
v_snd_724_ = lean_ctor_get(v___x_723_, 1);
lean_inc(v_snd_724_);
v_fst_725_ = lean_ctor_get(v___x_723_, 0);
lean_inc(v_fst_725_);
lean_dec_ref(v___x_723_);
v_fst_726_ = lean_ctor_get(v_snd_724_, 0);
lean_inc(v_fst_726_);
lean_dec(v_snd_724_);
v___x_727_ = lean_nat_dec_le(v_fst_725_, v_fst_726_);
if (v___x_727_ == 0)
{
lean_dec(v_fst_726_);
return v_fst_725_;
}
else
{
lean_dec(v_fst_725_);
return v_fst_726_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun___boxed(lean_object* v_str_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(v_str_728_);
lean_dec_ref(v_str_728_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0(lean_object* v_str_730_, lean_object* v_inst_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___redArg(v_str_730_, v_a_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0___boxed(lean_object* v_str_734_, lean_object* v_inst_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun_spec__0(v_str_734_, v_inst_735_, v_a_736_);
lean_dec_ref(v_str_734_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor_spec__0(lean_object* v_x_738_, lean_object* v_x_739_){
_start:
{
lean_object* v_zero_740_; uint8_t v_isZero_741_; 
v_zero_740_ = lean_unsigned_to_nat(0u);
v_isZero_741_ = lean_nat_dec_eq(v_x_738_, v_zero_740_);
if (v_isZero_741_ == 1)
{
lean_dec(v_x_738_);
return v_x_739_;
}
else
{
uint32_t v___x_742_; lean_object* v_one_743_; lean_object* v_n_744_; lean_object* v___x_745_; 
v___x_742_ = 96;
v_one_743_ = lean_unsigned_to_nat(1u);
v_n_744_ = lean_nat_sub(v_x_738_, v_one_743_);
lean_dec(v_x_738_);
v___x_745_ = lean_string_push(v_x_739_, v___x_742_);
v_x_738_ = v_n_744_;
v_x_739_ = v___x_745_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(lean_object* v_atLeast_747_, lean_object* v_str_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___y_751_; lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_749_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_755_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_longestBacktickRun(v_str_748_);
v___x_756_ = lean_nat_dec_le(v_atLeast_747_, v___x_755_);
if (v___x_756_ == 0)
{
lean_dec(v___x_755_);
v___y_751_ = v_atLeast_747_;
goto v___jp_750_;
}
else
{
lean_dec(v_atLeast_747_);
v___y_751_ = v___x_755_;
goto v___jp_750_;
}
v___jp_750_:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_752_ = lean_unsigned_to_nat(1u);
v___x_753_ = lean_nat_add(v___y_751_, v___x_752_);
lean_dec(v___y_751_);
v___x_754_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor_spec__0(v___x_753_, v___x_749_);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor___boxed(lean_object* v_atLeast_757_, lean_object* v_str_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v_atLeast_757_, v_str_758_);
lean_dec_ref(v_str_758_);
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(lean_object* v_str_761_){
_start:
{
lean_object* v___x_762_; lean_object* v_backticks_763_; lean_object* v___y_765_; lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v_backticks_763_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v___x_762_, v_str_761_);
v___x_779_ = lean_string_utf8_byte_size(v_str_761_);
v___x_780_ = lean_unsigned_to_nat(1u);
v___x_781_ = lean_nat_dec_le(v___x_780_, v___x_779_);
if (v___x_781_ == 0)
{
goto v___jp_772_;
}
else
{
lean_object* v___x_782_; uint8_t v___x_783_; 
v___x_782_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_783_ = lean_string_memcmp(v_str_761_, v___x_782_, v___x_762_, v___x_762_, v___x_780_);
if (v___x_783_ == 0)
{
goto v___jp_772_;
}
else
{
goto v___jp_768_;
}
}
v___jp_764_:
{
lean_object* v___x_766_; lean_object* v___x_767_; 
lean_inc_ref(v_backticks_763_);
v___x_766_ = lean_string_append(v_backticks_763_, v___y_765_);
lean_dec_ref(v___y_765_);
v___x_767_ = lean_string_append(v___x_766_, v_backticks_763_);
lean_dec_ref(v_backticks_763_);
return v___x_767_;
}
v___jp_768_:
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_769_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_770_ = lean_string_append(v___x_769_, v_str_761_);
lean_dec_ref(v_str_761_);
v___x_771_ = lean_string_append(v___x_770_, v___x_769_);
v___y_765_ = v___x_771_;
goto v___jp_764_;
}
v___jp_772_:
{
lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_773_ = lean_string_utf8_byte_size(v_str_761_);
v___x_774_ = lean_unsigned_to_nat(1u);
v___x_775_ = lean_nat_dec_le(v___x_774_, v___x_773_);
if (v___x_775_ == 0)
{
v___y_765_ = v_str_761_;
goto v___jp_764_;
}
else
{
lean_object* v___x_776_; lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_776_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_glueInlineBoundary___closed__0));
v___x_777_ = lean_nat_sub(v___x_773_, v___x_774_);
v___x_778_ = lean_string_memcmp(v_str_761_, v___x_776_, v___x_777_, v___x_762_, v___x_774_);
lean_dec(v___x_777_);
if (v___x_778_ == 0)
{
v___y_765_ = v_str_761_;
goto v___jp_764_;
}
else
{
goto v___jp_768_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___closed__0));
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg___boxed(lean_object* v___dummy_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg();
return v_res_789_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___redArg();
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0(lean_object* v_s_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___boxed(lean_object* v_s_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0(v_s_793_);
lean_dec_ref(v_s_793_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(lean_object* v_str_795_, lean_object* v___x_796_, lean_object* v___x_797_, lean_object* v_a_798_, lean_object* v_b_799_){
_start:
{
lean_object* v_it_801_; lean_object* v_startInclusive_802_; lean_object* v_endExclusive_803_; 
if (!lean_is_scalar(v_a_798_))
{
lean_object* v_currPos_807_; lean_object* v_searcher_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_831_; 
v_currPos_807_ = lean_ctor_get(v_a_798_, 0);
v_searcher_808_ = lean_ctor_get(v_a_798_, 1);
v_isSharedCheck_831_ = !lean_is_exclusive(v_a_798_);
if (v_isSharedCheck_831_ == 0)
{
v___x_810_ = v_a_798_;
v_isShared_811_ = v_isSharedCheck_831_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_searcher_808_);
lean_inc(v_currPos_807_);
lean_dec(v_a_798_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_831_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
uint8_t v_decide_812_; 
v_decide_812_ = lean_nat_dec_eq(v_searcher_808_, v___x_797_);
if (v_decide_812_ == 0)
{
uint32_t v___x_813_; uint32_t v___x_814_; uint8_t v___x_815_; 
v___x_813_ = 10;
v___x_814_ = lean_string_utf8_get_fast(v_str_795_, v_searcher_808_);
v___x_815_ = lean_uint32_dec_eq(v___x_814_, v___x_813_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_816_ = lean_string_utf8_next_fast(v_str_795_, v_searcher_808_);
lean_dec(v_searcher_808_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_816_);
v___x_818_ = v___x_810_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_currPos_807_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v___x_816_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
v_a_798_ = v___x_818_;
goto _start;
}
}
else
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v_slice_824_; lean_object* v_nextIt_826_; 
v___x_821_ = lean_string_utf8_next_fast(v_str_795_, v_searcher_808_);
v___x_822_ = lean_nat_sub(v___x_821_, v_searcher_808_);
v___x_823_ = lean_nat_add(v_searcher_808_, v___x_822_);
lean_dec(v___x_822_);
v_slice_824_ = l_String_Slice_subslice_x21(v___x_796_, v_currPos_807_, v_searcher_808_);
lean_inc(v___x_823_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_823_);
lean_ctor_set(v___x_810_, 0, v___x_823_);
v_nextIt_826_ = v___x_810_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_823_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v___x_823_);
v_nextIt_826_ = v_reuseFailAlloc_829_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
lean_object* v_startInclusive_827_; lean_object* v_endExclusive_828_; 
v_startInclusive_827_ = lean_ctor_get(v_slice_824_, 0);
lean_inc(v_startInclusive_827_);
v_endExclusive_828_ = lean_ctor_get(v_slice_824_, 1);
lean_inc(v_endExclusive_828_);
lean_dec_ref(v_slice_824_);
v_it_801_ = v_nextIt_826_;
v_startInclusive_802_ = v_startInclusive_827_;
v_endExclusive_803_ = v_endExclusive_828_;
goto v___jp_800_;
}
}
}
else
{
lean_object* v___x_830_; 
lean_del_object(v___x_810_);
lean_dec(v_searcher_808_);
v___x_830_ = lean_box(1);
lean_inc(v___x_797_);
v_it_801_ = v___x_830_;
v_startInclusive_802_ = v_currPos_807_;
v_endExclusive_803_ = v___x_797_;
goto v___jp_800_;
}
}
}
else
{
lean_dec(v___x_797_);
return v_b_799_;
}
v___jp_800_:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = lean_string_utf8_extract_fast(v_str_795_, v_startInclusive_802_, v_endExclusive_803_);
lean_dec(v_endExclusive_803_);
lean_dec(v_startInclusive_802_);
v___x_805_ = lean_array_push(v_b_799_, v___x_804_);
v_a_798_ = v_it_801_;
v_b_799_ = v___x_805_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg___boxed(lean_object* v_str_832_, lean_object* v___x_833_, lean_object* v___x_834_, lean_object* v_a_835_, lean_object* v_b_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_832_, v___x_833_, v___x_834_, v_a_835_, v_b_836_);
lean_dec_ref(v___x_833_);
lean_dec_ref(v_str_832_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines(lean_object* v_str_838_){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = lean_string_utf8_byte_size(v_str_838_);
lean_inc_ref(v_str_838_);
v___x_841_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_841_, 0, v_str_838_);
lean_ctor_set(v___x_841_, 1, v___x_839_);
lean_ctor_set(v___x_841_, 2, v___x_840_);
v___x_842_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__0___closed__0);
v___x_843_ = ((lean_object*)(l_Lean_Doc_joinBlocks___closed__0));
v___x_844_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_838_, v___x_841_, v___x_840_, v___x_842_, v___x_843_);
lean_dec_ref_known(v___x_841_, 3);
lean_dec_ref(v_str_838_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1(lean_object* v_str_845_, lean_object* v___x_846_, lean_object* v___x_847_, lean_object* v_inst_848_, lean_object* v_R_849_, lean_object* v_a_850_, lean_object* v_b_851_){
_start:
{
lean_object* v___x_852_; 
v___x_852_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___redArg(v_str_845_, v___x_846_, v___x_847_, v_a_850_, v_b_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1___boxed(lean_object* v_str_853_, lean_object* v___x_854_, lean_object* v___x_855_, lean_object* v_inst_856_, lean_object* v_R_857_, lean_object* v_a_858_, lean_object* v_b_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines_spec__1(v_str_853_, v___x_854_, v___x_855_, v_inst_856_, v_R_857_, v_a_858_, v_b_859_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v_str_853_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines(lean_object* v_str_861_, lean_object* v_info_862_){
_start:
{
lean_object* v___x_863_; lean_object* v_fence_864_; lean_object* v___y_866_; lean_object* v_body_874_; lean_object* v___x_875_; lean_object* v___x_876_; uint8_t v___x_877_; 
v___x_863_ = lean_unsigned_to_nat(2u);
v_fence_864_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_fenceFor(v___x_863_, v_str_861_);
v_body_874_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_splitNewlines(v_str_861_);
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = lean_array_get_size(v_body_874_);
v___x_877_ = lean_nat_dec_lt(v___x_875_, v___x_876_);
if (v___x_877_ == 0)
{
v___y_866_ = v_body_874_;
goto v___jp_865_;
}
else
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; uint8_t v___x_883_; 
v___x_878_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_879_ = lean_unsigned_to_nat(1u);
v___x_880_ = lean_nat_sub(v___x_876_, v___x_879_);
v___x_881_ = lean_array_get_borrowed(v___x_878_, v_body_874_, v___x_880_);
lean_dec(v___x_880_);
v___x_882_ = lean_string_utf8_byte_size(v___x_881_);
v___x_883_ = lean_nat_dec_eq(v___x_882_, v___x_875_);
if (v___x_883_ == 0)
{
v___y_866_ = v_body_874_;
goto v___jp_865_;
}
else
{
lean_object* v___x_884_; 
v___x_884_ = lean_array_pop(v_body_874_);
v___y_866_ = v___x_884_;
goto v___jp_865_;
}
}
v___jp_865_:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
lean_inc_ref(v_fence_864_);
v___x_867_ = lean_string_append(v_fence_864_, v_info_862_);
v___x_868_ = lean_unsigned_to_nat(1u);
v___x_869_ = lean_mk_empty_array_with_capacity(v___x_868_);
lean_inc_ref(v___x_869_);
v___x_870_ = lean_array_push(v___x_869_, v___x_867_);
v___x_871_ = l_Array_append___redArg(v___x_870_, v___y_866_);
lean_dec_ref(v___y_866_);
v___x_872_ = lean_array_push(v___x_869_, v_fence_864_);
v___x_873_ = l_Array_append___redArg(v___x_871_, v___x_872_);
lean_dec_ref(v___x_872_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_codeBlockLines___boxed(lean_object* v_str_885_, lean_object* v_info_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_Doc_codeBlockLines(v_str_885_, v_info_886_);
lean_dec_ref(v_info_886_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(lean_object* v_s_888_, lean_object* v_pos_889_){
_start:
{
lean_object* v_str_890_; lean_object* v_startInclusive_891_; lean_object* v_endExclusive_892_; lean_object* v___x_893_; lean_object* v___x_900_; lean_object* v___x_901_; uint8_t v_decide_902_; 
v_str_890_ = lean_ctor_get(v_s_888_, 0);
v_startInclusive_891_ = lean_ctor_get(v_s_888_, 1);
v_endExclusive_892_ = lean_ctor_get(v_s_888_, 2);
v___x_893_ = lean_nat_add(v_startInclusive_891_, v_pos_889_);
v___x_900_ = lean_unsigned_to_nat(0u);
v___x_901_ = lean_nat_sub(v_endExclusive_892_, v___x_893_);
v_decide_902_ = lean_nat_dec_eq(v___x_900_, v___x_901_);
lean_dec(v___x_901_);
if (v_decide_902_ == 0)
{
uint32_t v___x_903_; uint32_t v___x_904_; uint8_t v___x_905_; 
v___x_903_ = lean_string_utf8_get_fast(v_str_890_, v___x_893_);
v___x_904_ = 32;
v___x_905_ = lean_uint32_dec_eq(v___x_903_, v___x_904_);
if (v___x_905_ == 0)
{
uint32_t v___x_906_; uint8_t v___x_907_; 
v___x_906_ = 9;
v___x_907_ = lean_uint32_dec_eq(v___x_903_, v___x_906_);
if (v___x_907_ == 0)
{
uint32_t v___x_908_; uint8_t v___x_909_; 
v___x_908_ = 13;
v___x_909_ = lean_uint32_dec_eq(v___x_903_, v___x_908_);
if (v___x_909_ == 0)
{
uint32_t v___x_910_; uint8_t v___x_911_; 
v___x_910_ = 10;
v___x_911_ = lean_uint32_dec_eq(v___x_903_, v___x_910_);
if (v___x_911_ == 0)
{
lean_dec(v___x_893_);
return v_pos_889_;
}
else
{
goto v___jp_894_;
}
}
else
{
goto v___jp_894_;
}
}
else
{
goto v___jp_894_;
}
}
else
{
goto v___jp_894_;
}
}
else
{
lean_dec(v___x_893_);
return v_pos_889_;
}
v___jp_894_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; 
v___x_895_ = lean_string_utf8_next_fast(v_str_890_, v___x_893_);
v___x_896_ = lean_nat_sub(v___x_895_, v___x_893_);
lean_dec(v___x_893_);
v___x_897_ = lean_nat_add(v_pos_889_, v___x_896_);
lean_dec(v___x_896_);
v___x_898_ = lean_nat_dec_lt(v_pos_889_, v___x_897_);
if (v___x_898_ == 0)
{
lean_dec(v___x_897_);
return v_pos_889_;
}
else
{
lean_dec(v_pos_889_);
v_pos_889_ = v___x_897_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0___boxed(lean_object* v_s_912_, lean_object* v_pos_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v_s_912_, v_pos_913_);
lean_dec_ref(v_s_912_);
return v_res_914_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0(void){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_Lean_Doc_Inline_empty___redArg();
return v___x_915_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0);
v___x_917_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_917_);
lean_ctor_set(v___x_918_, 1, v___x_916_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(lean_object* v_a_919_){
_start:
{
if (!lean_is_scalar(v_a_919_))
{
lean_object* v_head_921_; 
v_head_921_ = lean_ctor_get(v_a_919_, 0);
lean_inc(v_head_921_);
switch(lean_obj_tag(v_head_921_))
{
case 0:
{
lean_object* v_tail_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_966_; 
v_tail_922_ = lean_ctor_get(v_a_919_, 1);
v_isSharedCheck_966_ = !lean_is_exclusive(v_a_919_);
if (v_isSharedCheck_966_ == 0)
{
lean_object* v_unused_967_; 
v_unused_967_ = lean_ctor_get(v_a_919_, 0);
lean_dec(v_unused_967_);
v___x_924_ = v_a_919_;
v_isShared_925_ = v_isSharedCheck_966_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_tail_922_);
lean_dec(v_a_919_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_966_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v_string_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_965_; 
v_string_926_ = lean_ctor_get(v_head_921_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v_head_921_);
if (v_isSharedCheck_965_ == 0)
{
v___x_928_ = v_head_921_;
v_isShared_929_ = v_isSharedCheck_965_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_string_926_);
lean_dec(v_head_921_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_965_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; uint8_t v_decide_934_; 
v___x_930_ = lean_unsigned_to_nat(0u);
v___x_931_ = lean_string_utf8_byte_size(v_string_926_);
lean_inc_ref(v_string_926_);
v___x_932_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_932_, 0, v_string_926_);
lean_ctor_set(v___x_932_, 1, v___x_930_);
lean_ctor_set(v___x_932_, 2, v___x_931_);
v___x_933_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v___x_932_, v___x_930_);
lean_dec_ref_known(v___x_932_, 3);
v_decide_934_ = lean_nat_dec_eq(v___x_933_, v___x_931_);
if (v_decide_934_ == 0)
{
lean_object* v_s1_935_; lean_object* v_s2_936_; lean_object* v___x_938_; 
v_s1_935_ = lean_string_utf8_extract_fast(v_string_926_, v___x_930_, v___x_933_);
v_s2_936_ = lean_string_utf8_extract_fast(v_string_926_, v___x_933_, v___x_931_);
lean_dec(v___x_933_);
lean_dec_ref(v_string_926_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 0, v_s2_936_);
v___x_938_ = v___x_928_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_s2_936_);
v___x_938_ = v_reuseFailAlloc_953_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_939_ = lean_array_mk(v_tail_922_);
v___x_940_ = lean_array_get_size(v___x_939_);
v___x_941_ = lean_nat_dec_eq(v___x_940_, v___x_930_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_948_; 
v___x_942_ = lean_unsigned_to_nat(1u);
v___x_943_ = lean_mk_empty_array_with_capacity(v___x_942_);
v___x_944_ = lean_array_push(v___x_943_, v___x_938_);
v___x_945_ = l_Array_append___redArg(v___x_944_, v___x_939_);
lean_dec_ref(v___x_939_);
v___x_946_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
if (v_isShared_925_ == 0)
{
lean_ctor_set_tag(v___x_924_, 0);
lean_ctor_set(v___x_924_, 1, v___x_946_);
lean_ctor_set(v___x_924_, 0, v_s1_935_);
v___x_948_ = v___x_924_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_s1_935_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v___x_946_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
else
{
lean_object* v___x_951_; 
lean_dec_ref(v___x_939_);
if (v_isShared_925_ == 0)
{
lean_ctor_set_tag(v___x_924_, 0);
lean_ctor_set(v___x_924_, 1, v___x_938_);
lean_ctor_set(v___x_924_, 0, v_s1_935_);
v___x_951_ = v___x_924_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_s1_935_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v___x_938_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
}
}
else
{
lean_object* v___x_954_; lean_object* v_fst_955_; lean_object* v_snd_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_964_; 
lean_dec(v___x_933_);
lean_del_object(v___x_928_);
lean_del_object(v___x_924_);
v___x_954_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v_tail_922_);
v_fst_955_ = lean_ctor_get(v___x_954_, 0);
v_snd_956_ = lean_ctor_get(v___x_954_, 1);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_954_);
if (v_isSharedCheck_964_ == 0)
{
v___x_958_ = v___x_954_;
v_isShared_959_ = v_isSharedCheck_964_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_snd_956_);
lean_inc(v_fst_955_);
lean_dec(v___x_954_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_964_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_960_ = lean_string_append(v_string_926_, v_fst_955_);
lean_dec(v_fst_955_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 0, v___x_960_);
v___x_962_ = v___x_958_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_snd_956_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
}
}
}
}
}
}
case 9:
{
lean_object* v_tail_968_; lean_object* v_content_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v_tail_968_ = lean_ctor_get(v_a_919_, 1);
lean_inc(v_tail_968_);
lean_dec_ref_known(v_a_919_, 2);
v_content_969_ = lean_ctor_get(v_head_921_, 0);
lean_inc_ref(v_content_969_);
lean_dec_ref_known(v_head_921_, 1);
v___x_970_ = lean_array_to_list(v_content_969_);
v___x_971_ = l_List_appendTR___redArg(v___x_970_, v_tail_968_);
v_a_919_ = v___x_971_;
goto _start;
}
default: 
{
lean_object* v_tail_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_1011_; 
v_tail_973_ = lean_ctor_get(v_a_919_, 1);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_a_919_);
if (v_isSharedCheck_1011_ == 0)
{
lean_object* v_unused_1012_; 
v_unused_1012_ = lean_ctor_get(v_a_919_, 0);
lean_dec(v_unused_1012_);
v___x_975_ = v_a_919_;
v_isShared_976_ = v_isSharedCheck_1011_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_tail_973_);
lean_dec(v_a_919_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_1011_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_978_ = lean_array_mk(v_tail_973_);
if (lean_obj_tag(v_head_921_) == 9)
{
lean_object* v_content_979_; lean_object* v___x_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
v_content_979_ = lean_ctor_get(v_head_921_, 0);
v___x_980_ = lean_array_get_size(v_content_979_);
v___x_981_ = lean_unsigned_to_nat(0u);
v___x_982_ = lean_nat_dec_eq(v___x_980_, v___x_981_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_983_ = lean_array_get_size(v___x_978_);
v___x_984_ = lean_nat_dec_eq(v___x_983_, v___x_981_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_988_; 
lean_inc_ref(v_content_979_);
lean_dec_ref_known(v_head_921_, 1);
v___x_985_ = l_Array_append___redArg(v_content_979_, v___x_978_);
lean_dec_ref(v___x_978_);
v___x_986_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
if (v_isShared_976_ == 0)
{
lean_ctor_set_tag(v___x_975_, 0);
lean_ctor_set(v___x_975_, 1, v___x_986_);
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_988_ = v___x_975_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v___x_986_);
v___x_988_ = v_reuseFailAlloc_989_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
return v___x_988_;
}
}
else
{
lean_object* v___x_991_; 
lean_dec_ref(v___x_978_);
if (v_isShared_976_ == 0)
{
lean_ctor_set_tag(v___x_975_, 0);
lean_ctor_set(v___x_975_, 1, v_head_921_);
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_991_ = v___x_975_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_head_921_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
}
else
{
lean_object* v___x_993_; lean_object* v___x_995_; 
lean_dec_ref_known(v_head_921_, 1);
v___x_993_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_993_, 0, v___x_978_);
if (v_isShared_976_ == 0)
{
lean_ctor_set_tag(v___x_975_, 0);
lean_ctor_set(v___x_975_, 1, v___x_993_);
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_995_ = v___x_975_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v___x_993_);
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
lean_object* v___x_997_; lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_997_ = lean_array_get_size(v___x_978_);
v___x_998_ = lean_unsigned_to_nat(0u);
v___x_999_ = lean_nat_dec_eq(v___x_997_, v___x_998_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1000_ = lean_unsigned_to_nat(1u);
v___x_1001_ = lean_mk_empty_array_with_capacity(v___x_1000_);
v___x_1002_ = lean_array_push(v___x_1001_, v_head_921_);
v___x_1003_ = l_Array_append___redArg(v___x_1002_, v___x_978_);
lean_dec_ref(v___x_978_);
v___x_1004_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
if (v_isShared_976_ == 0)
{
lean_ctor_set_tag(v___x_975_, 0);
lean_ctor_set(v___x_975_, 1, v___x_1004_);
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_1006_ = v___x_975_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
else
{
lean_object* v___x_1009_; 
lean_dec_ref(v___x_978_);
if (v_isShared_976_ == 0)
{
lean_ctor_set_tag(v___x_975_, 0);
lean_ctor_set(v___x_975_, 1, v_head_921_);
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_1009_ = v___x_975_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_head_921_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_920_; 
v___x_920_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__1);
return v___x_920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go(lean_object* v_i_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v_a_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(lean_object* v_inline_1016_){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1017_ = lean_box(0);
v___x_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1018_, 0, v_inline_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg(v___x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft(lean_object* v_i_1020_, lean_object* v_inline_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(v_inline_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(lean_object* v_s_1023_, lean_object* v_pos_1024_){
_start:
{
lean_object* v_str_1025_; lean_object* v_startInclusive_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; uint8_t v_decide_1030_; 
v_str_1025_ = lean_ctor_get(v_s_1023_, 0);
v_startInclusive_1026_ = lean_ctor_get(v_s_1023_, 1);
v___x_1027_ = lean_nat_add(v_startInclusive_1026_, v_pos_1024_);
v___x_1028_ = lean_nat_sub(v___x_1027_, v_startInclusive_1026_);
v___x_1029_ = lean_unsigned_to_nat(0u);
v_decide_1030_ = lean_nat_dec_eq(v___x_1028_, v___x_1029_);
if (v_decide_1030_ == 0)
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1038_; uint32_t v___x_1039_; uint32_t v___x_1040_; uint8_t v___x_1041_; 
lean_inc(v_startInclusive_1026_);
lean_inc_ref(v_str_1025_);
v___x_1031_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1031_, 0, v_str_1025_);
lean_ctor_set(v___x_1031_, 1, v_startInclusive_1026_);
lean_ctor_set(v___x_1031_, 2, v___x_1027_);
v___x_1032_ = lean_unsigned_to_nat(1u);
v___x_1033_ = lean_nat_sub(v___x_1028_, v___x_1032_);
lean_dec(v___x_1028_);
v___x_1034_ = l_String_Slice_posLE(v___x_1031_, v___x_1033_);
lean_dec_ref_known(v___x_1031_, 3);
v___x_1038_ = lean_nat_add(v_startInclusive_1026_, v___x_1034_);
v___x_1039_ = lean_string_utf8_get_fast(v_str_1025_, v___x_1038_);
lean_dec(v___x_1038_);
v___x_1040_ = 32;
v___x_1041_ = lean_uint32_dec_eq(v___x_1039_, v___x_1040_);
if (v___x_1041_ == 0)
{
uint32_t v___x_1042_; uint8_t v___x_1043_; 
v___x_1042_ = 9;
v___x_1043_ = lean_uint32_dec_eq(v___x_1039_, v___x_1042_);
if (v___x_1043_ == 0)
{
uint32_t v___x_1044_; uint8_t v___x_1045_; 
v___x_1044_ = 13;
v___x_1045_ = lean_uint32_dec_eq(v___x_1039_, v___x_1044_);
if (v___x_1045_ == 0)
{
uint32_t v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = 10;
v___x_1047_ = lean_uint32_dec_eq(v___x_1039_, v___x_1046_);
if (v___x_1047_ == 0)
{
lean_dec(v___x_1034_);
return v_pos_1024_;
}
else
{
goto v___jp_1035_;
}
}
else
{
goto v___jp_1035_;
}
}
else
{
goto v___jp_1035_;
}
}
else
{
goto v___jp_1035_;
}
v___jp_1035_:
{
uint8_t v___x_1036_; 
v___x_1036_ = lean_nat_dec_lt(v___x_1034_, v_pos_1024_);
if (v___x_1036_ == 0)
{
lean_dec(v___x_1034_);
return v_pos_1024_;
}
else
{
lean_dec(v_pos_1024_);
v_pos_1024_ = v___x_1034_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1028_);
lean_dec(v___x_1027_);
return v_pos_1024_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0___boxed(lean_object* v_s_1048_, lean_object* v_pos_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(v_s_1048_, v_pos_1049_);
lean_dec_ref(v_s_1048_);
return v_res_1050_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1052_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go___redArg___closed__0);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v___x_1051_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(lean_object* v_xs_1054_){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1055_ = lean_array_get_size(v_xs_1054_);
v___x_1056_ = lean_unsigned_to_nat(0u);
v___x_1057_ = lean_nat_dec_eq(v___x_1055_, v___x_1056_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = lean_unsigned_to_nat(1u);
v___x_1059_ = lean_nat_sub(v___x_1055_, v___x_1058_);
v___x_1060_ = lean_array_fget(v_xs_1054_, v___x_1059_);
lean_dec(v___x_1059_);
switch(lean_obj_tag(v___x_1060_))
{
case 0:
{
lean_object* v_string_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1091_; 
v_string_1061_ = lean_ctor_get(v___x_1060_, 0);
v_isSharedCheck_1091_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1063_ = v___x_1060_;
v_isShared_1064_ = v_isSharedCheck_1091_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_string_1061_);
lean_dec(v___x_1060_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1091_;
goto v_resetjp_1062_;
}
v_resetjp_1062_:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; uint8_t v_decide_1068_; 
v___x_1065_ = lean_string_utf8_byte_size(v_string_1061_);
lean_inc_ref(v_string_1061_);
v___x_1066_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1066_, 0, v_string_1061_);
lean_ctor_set(v___x_1066_, 1, v___x_1056_);
lean_ctor_set(v___x_1066_, 2, v___x_1065_);
v___x_1067_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft_go_spec__0(v___x_1066_, v___x_1056_);
v_decide_1068_ = lean_nat_dec_eq(v___x_1067_, v___x_1065_);
lean_dec(v___x_1067_);
if (v_decide_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1069_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go_spec__0(v___x_1066_, v___x_1065_);
lean_dec_ref_known(v___x_1066_, 3);
v___x_1070_ = lean_array_pop(v_xs_1054_);
v___x_1071_ = lean_string_utf8_extract_fast(v_string_1061_, v___x_1056_, v___x_1069_);
if (v_isShared_1064_ == 0)
{
lean_ctor_set(v___x_1063_, 0, v___x_1071_);
v___x_1073_ = v___x_1063_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_1071_);
v___x_1073_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1074_ = lean_array_push(v___x_1070_, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
v___x_1076_ = lean_string_utf8_extract_fast(v_string_1061_, v___x_1069_, v___x_1065_);
lean_dec(v___x_1069_);
lean_dec_ref(v_string_1061_);
v___x_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1075_);
lean_ctor_set(v___x_1077_, 1, v___x_1076_);
return v___x_1077_;
}
}
else
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v_fst_1081_; lean_object* v_snd_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1090_; 
lean_dec_ref_known(v___x_1066_, 3);
lean_del_object(v___x_1063_);
v___x_1079_ = lean_array_pop(v_xs_1054_);
v___x_1080_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v___x_1079_);
v_fst_1081_ = lean_ctor_get(v___x_1080_, 0);
v_snd_1082_ = lean_ctor_get(v___x_1080_, 1);
v_isSharedCheck_1090_ = !lean_is_exclusive(v___x_1080_);
if (v_isSharedCheck_1090_ == 0)
{
v___x_1084_ = v___x_1080_;
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_snd_1082_);
lean_inc(v_fst_1081_);
lean_dec(v___x_1080_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1086_; lean_object* v___x_1088_; 
v___x_1086_ = lean_string_append(v_snd_1082_, v_string_1061_);
lean_dec_ref(v_string_1061_);
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 1, v___x_1086_);
v___x_1088_ = v___x_1084_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_fst_1081_);
lean_ctor_set(v_reuseFailAlloc_1089_, 1, v___x_1086_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
return v___x_1088_;
}
}
}
}
}
case 9:
{
lean_object* v_content_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v_content_1092_ = lean_ctor_get(v___x_1060_, 0);
lean_inc_ref(v_content_1092_);
lean_dec_ref_known(v___x_1060_, 1);
v___x_1093_ = lean_array_pop(v_xs_1054_);
v___x_1094_ = l_Array_append___redArg(v___x_1093_, v_content_1092_);
lean_dec_ref(v_content_1092_);
v_xs_1054_ = v___x_1094_;
goto _start;
}
default: 
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec(v___x_1060_);
v___x_1096_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1096_, 0, v_xs_1054_);
v___x_1097_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
return v___x_1098_;
}
}
}
else
{
lean_object* v___x_1099_; 
lean_dec_ref(v_xs_1054_);
v___x_1099_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg___closed__0);
return v___x_1099_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go(lean_object* v_i_1100_, lean_object* v_xs_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v_xs_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(lean_object* v_inline_1103_){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1104_ = lean_unsigned_to_nat(1u);
v___x_1105_ = lean_mk_empty_array_with_capacity(v___x_1104_);
v___x_1106_ = lean_array_push(v___x_1105_, v_inline_1103_);
v___x_1107_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight_go___redArg(v___x_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight(lean_object* v_i_1108_, lean_object* v_inline_1109_){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(v_inline_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(lean_object* v_inline_1111_){
_start:
{
lean_object* v___x_1112_; lean_object* v_fst_1113_; lean_object* v_snd_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1122_; 
v___x_1112_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimLeft___redArg(v_inline_1111_);
v_fst_1113_ = lean_ctor_get(v___x_1112_, 0);
v_snd_1114_ = lean_ctor_get(v___x_1112_, 1);
v_isSharedCheck_1122_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1116_ = v___x_1112_;
v_isShared_1117_ = v_isSharedCheck_1122_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_snd_1114_);
lean_inc(v_fst_1113_);
lean_dec(v___x_1112_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1122_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; lean_object* v___x_1120_; 
v___x_1118_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trimRight___redArg(v_snd_1114_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1118_);
v___x_1120_ = v___x_1116_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_fst_1113_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_trim(lean_object* v_i_1123_, lean_object* v_inline_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v_inline_1124_);
return v___x_1125_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0(void){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = l_instMonadEIO___redArg();
return v___x_1126_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1(void){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1127_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__0);
v___x_1128_ = l_StateRefT_x27_instMonad___redArg(v___x_1127_);
return v___x_1128_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16(void){
_start:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1157_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__13));
v___x_1158_ = lean_unsigned_to_nat(3u);
v___x_1159_ = lean_mk_empty_array_with_capacity(v___x_1158_);
v___x_1160_ = lean_array_push(v___x_1159_, v___x_1157_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed(lean_object* v_inst_1163_, lean_object* v_x_1164_, lean_object* v_x_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_){
_start:
{
lean_object* v_res_1170_; 
v_res_1170_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1163_, v_x_1164_, v_x_1165_, v_a_1166_, v_a_1167_, v_a_1168_);
lean_dec(v_a_1168_);
lean_dec_ref(v_a_1167_);
lean_dec(v_a_1166_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(lean_object* v_inst_1171_, lean_object* v_x_1172_, lean_object* v_x_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
lean_object* v_pieces_1179_; lean_object* v_pieces_1183_; lean_object* v___x_1186_; lean_object* v_toApplicative_1187_; lean_object* v_toFunctor_1188_; lean_object* v_toSeq_1189_; lean_object* v_toSeqLeft_1190_; lean_object* v_toSeqRight_1191_; lean_object* v___f_1192_; lean_object* v___f_1193_; lean_object* v___f_1194_; lean_object* v___f_1195_; lean_object* v___x_1196_; lean_object* v___f_1197_; lean_object* v___f_1198_; lean_object* v___f_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1186_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1187_ = lean_ctor_get(v___x_1186_, 0);
v_toFunctor_1188_ = lean_ctor_get(v_toApplicative_1187_, 0);
v_toSeq_1189_ = lean_ctor_get(v_toApplicative_1187_, 2);
v_toSeqLeft_1190_ = lean_ctor_get(v_toApplicative_1187_, 3);
v_toSeqRight_1191_ = lean_ctor_get(v_toApplicative_1187_, 4);
v___f_1192_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1193_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1188_, 2);
v___f_1194_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1194_, 0, v_toFunctor_1188_);
v___f_1195_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1195_, 0, v_toFunctor_1188_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___f_1194_);
lean_ctor_set(v___x_1196_, 1, v___f_1195_);
lean_inc(v_toSeqRight_1191_);
v___f_1197_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1197_, 0, v_toSeqRight_1191_);
lean_inc(v_toSeqLeft_1190_);
v___f_1198_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1198_, 0, v_toSeqLeft_1190_);
lean_inc(v_toSeq_1189_);
v___f_1199_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1199_, 0, v_toSeq_1189_);
v___x_1200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1196_);
lean_ctor_set(v___x_1200_, 1, v___f_1192_);
lean_ctor_set(v___x_1200_, 2, v___f_1199_);
lean_ctor_set(v___x_1200_, 3, v___f_1198_);
lean_ctor_set(v___x_1200_, 4, v___f_1197_);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
lean_ctor_set(v___x_1201_, 1, v___f_1193_);
v___x_1202_ = l_StateRefT_x27_instMonad___redArg(v___x_1201_);
switch(lean_ptr_tag(v_x_1173_))
{
case 0:
{
lean_object* v_string_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
lean_dec_ref(v___x_1202_);
lean_dec_ref(v_x_1172_);
lean_dec_ref(v_inst_1171_);
v_string_1203_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_string_1203_);
lean_dec_ref_known(v_x_1173_, 1);
v___x_1204_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_string_1203_);
lean_dec_ref(v_string_1203_);
v___x_1205_ = lean_unsigned_to_nat(1u);
v___x_1206_ = lean_mk_empty_array_with_capacity(v___x_1205_);
v___x_1207_ = lean_array_push(v___x_1206_, v___x_1204_);
v___x_1208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
return v___x_1208_;
}
case 1:
{
lean_object* v_content_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1260_; 
lean_dec_ref(v___x_1202_);
v_content_1209_ = lean_ctor_get(v_x_1173_, 0);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_x_1173_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1211_ = v_x_1173_;
v_isShared_1212_ = v_isSharedCheck_1260_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_content_1209_);
lean_dec(v_x_1173_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1260_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
lean_ctor_set_tag(v___x_1211_, 9);
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_content_1209_);
v___x_1214_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
lean_object* v___x_1215_; lean_object* v_snd_1216_; lean_object* v_fst_1217_; lean_object* v_fst_1218_; lean_object* v_snd_1219_; lean_object* v_pieces_1221_; uint8_t v_inEmph_1229_; uint8_t v_inBold_1230_; uint8_t v_inLink_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1258_; 
v___x_1215_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_1214_);
v_snd_1216_ = lean_ctor_get(v___x_1215_, 1);
lean_inc(v_snd_1216_);
v_fst_1217_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_fst_1217_);
lean_dec_ref(v___x_1215_);
v_fst_1218_ = lean_ctor_get(v_snd_1216_, 0);
lean_inc(v_fst_1218_);
v_snd_1219_ = lean_ctor_get(v_snd_1216_, 1);
lean_inc(v_snd_1219_);
lean_dec(v_snd_1216_);
v_inEmph_1229_ = lean_ctor_get_uint8(v_x_1172_, 0);
v_inBold_1230_ = lean_ctor_get_uint8(v_x_1172_, 1);
v_inLink_1231_ = lean_ctor_get_uint8(v_x_1172_, 2);
v_isSharedCheck_1258_ = !lean_is_exclusive(v_x_1172_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1233_ = v_x_1172_;
v_isShared_1234_ = v_isSharedCheck_1258_;
goto v_resetjp_1232_;
}
else
{
lean_dec(v_x_1172_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1258_;
goto v_resetjp_1232_;
}
v___jp_1220_:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v___x_1224_; 
v___x_1222_ = lean_string_utf8_byte_size(v_snd_1219_);
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = lean_nat_dec_eq(v___x_1222_, v___x_1223_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1225_ = lean_unsigned_to_nat(1u);
v___x_1226_ = lean_mk_empty_array_with_capacity(v___x_1225_);
v___x_1227_ = lean_array_push(v___x_1226_, v_snd_1219_);
v___x_1228_ = lean_array_push(v_pieces_1221_, v___x_1227_);
v_pieces_1183_ = v___x_1228_;
goto v___jp_1182_;
}
else
{
lean_dec(v_snd_1219_);
v_pieces_1183_ = v_pieces_1221_;
goto v___jp_1182_;
}
}
v_resetjp_1232_:
{
uint8_t v___x_1235_; lean_object* v___x_1237_; 
v___x_1235_ = 1;
if (v_isShared_1234_ == 0)
{
v___x_1237_ = v___x_1233_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1257_, 1, v_inBold_1230_);
lean_ctor_set_uint8(v_reuseFailAlloc_1257_, 2, v_inLink_1231_);
v___x_1237_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
lean_object* v___x_1238_; 
lean_ctor_set_uint8(v___x_1237_, 0, v___x_1235_);
v___x_1238_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1171_, v___x_1237_, v_fst_1218_, v_a_1174_, v_a_1175_, v_a_1176_);
if (lean_ptr_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v_pieces_1241_; lean_object* v_pieces_1246_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_a_1239_);
lean_dec_ref_known(v___x_1238_, 1);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1251_ = lean_string_utf8_byte_size(v_fst_1217_);
v___x_1252_ = lean_nat_dec_eq(v___x_1251_, v___x_1249_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1253_ = lean_unsigned_to_nat(1u);
v___x_1254_ = lean_mk_empty_array_with_capacity(v___x_1253_);
v___x_1255_ = lean_array_push(v___x_1254_, v_fst_1217_);
v___x_1256_ = lean_array_push(v___x_1250_, v___x_1255_);
v_pieces_1246_ = v___x_1256_;
goto v___jp_1245_;
}
else
{
lean_dec(v_fst_1217_);
v_pieces_1246_ = v___x_1250_;
goto v___jp_1245_;
}
v___jp_1240_:
{
lean_object* v___x_1242_; 
v___x_1242_ = lean_array_push(v_pieces_1241_, v_a_1239_);
if (v_inEmph_1229_ == 0)
{
lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1243_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_1244_ = lean_array_push(v___x_1242_, v___x_1243_);
v_pieces_1221_ = v___x_1244_;
goto v___jp_1220_;
}
else
{
v_pieces_1221_ = v___x_1242_;
goto v___jp_1220_;
}
}
v___jp_1245_:
{
if (v_inEmph_1229_ == 0)
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_1248_ = lean_array_push(v_pieces_1246_, v___x_1247_);
v_pieces_1241_ = v___x_1248_;
goto v___jp_1240_;
}
else
{
v_pieces_1241_ = v_pieces_1246_;
goto v___jp_1240_;
}
}
}
else
{
lean_dec(v_snd_1219_);
lean_dec(v_fst_1217_);
return v___x_1238_;
}
}
}
}
}
}
case 2:
{
lean_object* v_content_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1312_; 
lean_dec_ref(v___x_1202_);
v_content_1261_ = lean_ctor_get(v_x_1173_, 0);
v_isSharedCheck_1312_ = !lean_is_exclusive(v_x_1173_);
if (v_isSharedCheck_1312_ == 0)
{
v___x_1263_ = v_x_1173_;
v_isShared_1264_ = v_isSharedCheck_1312_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_content_1261_);
lean_dec(v_x_1173_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1312_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1266_; 
if (v_isShared_1264_ == 0)
{
lean_ctor_set_tag(v___x_1263_, 9);
v___x_1266_ = v___x_1263_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v_content_1261_);
v___x_1266_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v_snd_1268_; lean_object* v_fst_1269_; lean_object* v_fst_1270_; lean_object* v_snd_1271_; lean_object* v_pieces_1273_; uint8_t v_inEmph_1281_; uint8_t v_inBold_1282_; uint8_t v_inLink_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1310_; 
v___x_1267_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_1266_);
v_snd_1268_ = lean_ctor_get(v___x_1267_, 1);
lean_inc(v_snd_1268_);
v_fst_1269_ = lean_ctor_get(v___x_1267_, 0);
lean_inc(v_fst_1269_);
lean_dec_ref(v___x_1267_);
v_fst_1270_ = lean_ctor_get(v_snd_1268_, 0);
lean_inc(v_fst_1270_);
v_snd_1271_ = lean_ctor_get(v_snd_1268_, 1);
lean_inc(v_snd_1271_);
lean_dec(v_snd_1268_);
v_inEmph_1281_ = lean_ctor_get_uint8(v_x_1172_, 0);
v_inBold_1282_ = lean_ctor_get_uint8(v_x_1172_, 1);
v_inLink_1283_ = lean_ctor_get_uint8(v_x_1172_, 2);
v_isSharedCheck_1310_ = !lean_is_exclusive(v_x_1172_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1285_ = v_x_1172_;
v_isShared_1286_ = v_isSharedCheck_1310_;
goto v_resetjp_1284_;
}
else
{
lean_dec(v_x_1172_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1310_;
goto v_resetjp_1284_;
}
v___jp_1272_:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1274_ = lean_string_utf8_byte_size(v_snd_1271_);
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = lean_nat_dec_eq(v___x_1274_, v___x_1275_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1277_ = lean_unsigned_to_nat(1u);
v___x_1278_ = lean_mk_empty_array_with_capacity(v___x_1277_);
v___x_1279_ = lean_array_push(v___x_1278_, v_snd_1271_);
v___x_1280_ = lean_array_push(v_pieces_1273_, v___x_1279_);
v_pieces_1179_ = v___x_1280_;
goto v___jp_1178_;
}
else
{
lean_dec(v_snd_1271_);
v_pieces_1179_ = v_pieces_1273_;
goto v___jp_1178_;
}
}
v_resetjp_1284_:
{
uint8_t v___x_1287_; lean_object* v___x_1289_; 
v___x_1287_ = 1;
if (v_isShared_1286_ == 0)
{
v___x_1289_ = v___x_1285_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1309_, 0, v_inEmph_1281_);
lean_ctor_set_uint8(v_reuseFailAlloc_1309_, 2, v_inLink_1283_);
v___x_1289_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1290_; 
lean_ctor_set_uint8(v___x_1289_, 1, v___x_1287_);
v___x_1290_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1171_, v___x_1289_, v_fst_1270_, v_a_1174_, v_a_1175_, v_a_1176_);
if (lean_ptr_tag(v___x_1290_) == 0)
{
lean_object* v_a_1291_; lean_object* v_pieces_1293_; lean_object* v_pieces_1298_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v_a_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_a_1291_);
lean_dec_ref_known(v___x_1290_, 1);
v___x_1301_ = lean_unsigned_to_nat(0u);
v___x_1302_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1303_ = lean_string_utf8_byte_size(v_fst_1269_);
v___x_1304_ = lean_nat_dec_eq(v___x_1303_, v___x_1301_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
v___x_1305_ = lean_unsigned_to_nat(1u);
v___x_1306_ = lean_mk_empty_array_with_capacity(v___x_1305_);
v___x_1307_ = lean_array_push(v___x_1306_, v_fst_1269_);
v___x_1308_ = lean_array_push(v___x_1302_, v___x_1307_);
v_pieces_1298_ = v___x_1308_;
goto v___jp_1297_;
}
else
{
lean_dec(v_fst_1269_);
v_pieces_1298_ = v___x_1302_;
goto v___jp_1297_;
}
v___jp_1292_:
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_array_push(v_pieces_1293_, v_a_1291_);
if (v_inBold_1282_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1295_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_1296_ = lean_array_push(v___x_1294_, v___x_1295_);
v_pieces_1273_ = v___x_1296_;
goto v___jp_1272_;
}
else
{
v_pieces_1273_ = v___x_1294_;
goto v___jp_1272_;
}
}
v___jp_1297_:
{
if (v_inBold_1282_ == 0)
{
lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1299_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_1300_ = lean_array_push(v_pieces_1298_, v___x_1299_);
v_pieces_1293_ = v___x_1300_;
goto v___jp_1292_;
}
else
{
v_pieces_1293_ = v_pieces_1298_;
goto v___jp_1292_;
}
}
}
else
{
lean_dec(v_snd_1271_);
lean_dec(v_fst_1269_);
return v___x_1290_;
}
}
}
}
}
}
case 3:
{
lean_object* v_string_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
lean_dec_ref(v___x_1202_);
lean_dec_ref(v_x_1172_);
lean_dec_ref(v_inst_1171_);
v_string_1313_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_string_1313_);
lean_dec_ref_known(v_x_1173_, 1);
v___x_1314_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(v_string_1313_);
v___x_1315_ = lean_unsigned_to_nat(1u);
v___x_1316_ = lean_mk_empty_array_with_capacity(v___x_1315_);
v___x_1317_ = lean_array_push(v___x_1316_, v___x_1314_);
v___x_1318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
return v___x_1318_;
}
case 4:
{
uint8_t v_mode_1319_; 
lean_dec_ref(v___x_1202_);
lean_dec_ref(v_x_1172_);
lean_dec_ref(v_inst_1171_);
v_mode_1319_ = lean_ctor_get_uint8(v_x_1173_, sizeof(void*)*1);
if (v_mode_1319_ == 0)
{
lean_object* v_string_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v_string_1320_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_string_1320_);
lean_dec_ref_known(v_x_1173_, 1);
v___x_1321_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9));
v___x_1322_ = lean_string_append(v___x_1321_, v_string_1320_);
lean_dec_ref(v_string_1320_);
v___x_1323_ = lean_string_append(v___x_1322_, v___x_1321_);
v___x_1324_ = lean_unsigned_to_nat(1u);
v___x_1325_ = lean_mk_empty_array_with_capacity(v___x_1324_);
v___x_1326_ = lean_array_push(v___x_1325_, v___x_1323_);
v___x_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
return v___x_1327_;
}
else
{
lean_object* v_string_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
v_string_1328_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_string_1328_);
lean_dec_ref_known(v_x_1173_, 1);
v___x_1329_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10));
v___x_1330_ = lean_string_append(v___x_1329_, v_string_1328_);
lean_dec_ref(v_string_1328_);
v___x_1331_ = lean_string_append(v___x_1330_, v___x_1329_);
v___x_1332_ = lean_unsigned_to_nat(1u);
v___x_1333_ = lean_mk_empty_array_with_capacity(v___x_1332_);
v___x_1334_ = lean_array_push(v___x_1333_, v___x_1331_);
v___x_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
return v___x_1335_;
}
}
case 5:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
lean_dec_ref_known(v_x_1173_, 1);
lean_dec_ref(v___x_1202_);
lean_dec_ref(v_x_1172_);
lean_dec_ref(v_inst_1171_);
v___x_1336_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11));
v___x_1337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
return v___x_1337_;
}
case 6:
{
uint8_t v_inLink_1338_; 
v_inLink_1338_ = lean_ctor_get_uint8(v_x_1172_, 2);
if (v_inLink_1338_ == 0)
{
lean_object* v_content_1339_; lean_object* v_url_1340_; uint8_t v_inEmph_1341_; uint8_t v_inBold_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1371_; 
lean_dec_ref(v___x_1202_);
v_content_1339_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_content_1339_);
v_url_1340_ = lean_ctor_get(v_x_1173_, 1);
lean_inc_ref(v_url_1340_);
lean_dec_ref_known(v_x_1173_, 2);
v_inEmph_1341_ = lean_ctor_get_uint8(v_x_1172_, 0);
v_inBold_1342_ = lean_ctor_get_uint8(v_x_1172_, 1);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_x_1172_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1344_ = v_x_1172_;
v_isShared_1345_ = v_isSharedCheck_1371_;
goto v_resetjp_1343_;
}
else
{
lean_dec(v_x_1172_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1371_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
uint8_t v___x_1346_; lean_object* v___x_1348_; 
v___x_1346_ = 1;
if (v_isShared_1345_ == 0)
{
v___x_1348_ = v___x_1344_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1370_, 0, v_inEmph_1341_);
lean_ctor_set_uint8(v_reuseFailAlloc_1370_, 1, v_inBold_1342_);
v___x_1348_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_ctor_set_uint8(v___x_1348_, 2, v___x_1346_);
v___x_1349_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1349_, 0, v_content_1339_);
v___x_1350_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1171_, v___x_1348_, v___x_1349_, v_a_1174_, v_a_1175_, v_a_1176_);
if (lean_ptr_tag(v___x_1350_) == 0)
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1369_; 
v_a_1351_ = lean_ctor_get(v___x_1350_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1353_ = v___x_1350_;
v_isShared_1354_ = v_isSharedCheck_1369_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1350_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1369_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1355_ = lean_unsigned_to_nat(1u);
v___x_1356_ = lean_mk_empty_array_with_capacity(v___x_1355_);
v___x_1357_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_1358_ = lean_string_append(v___x_1357_, v_url_1340_);
lean_dec_ref(v_url_1340_);
v___x_1359_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_1360_ = lean_string_append(v___x_1358_, v___x_1359_);
v___x_1361_ = lean_array_push(v___x_1356_, v___x_1360_);
v___x_1362_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16);
v___x_1363_ = lean_array_push(v___x_1362_, v_a_1351_);
v___x_1364_ = lean_array_push(v___x_1363_, v___x_1361_);
v___x_1365_ = l_Lean_Doc_joinInlines(v___x_1364_);
lean_dec_ref(v___x_1364_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 0, v___x_1365_);
v___x_1367_ = v___x_1353_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1365_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
}
else
{
lean_dec_ref(v_url_1340_);
return v___x_1350_;
}
}
}
}
else
{
lean_object* v_content_1372_; lean_object* v___x_1373_; size_t v_sz_1374_; size_t v___x_1375_; lean_object* v___x_3432__overap_1376_; lean_object* v___x_1377_; 
v_content_1372_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_content_1372_);
lean_dec_ref_known(v_x_1173_, 2);
v___x_1373_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1373_, 0, v_inst_1171_);
lean_closure_set(v___x_1373_, 1, v_x_1172_);
v_sz_1374_ = lean_array_size(v_content_1372_);
v___x_1375_ = ((size_t)0ULL);
v___x_3432__overap_1376_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1202_, v___x_1373_, v_sz_1374_, v___x_1375_, v_content_1372_);
lean_inc(v_a_1176_);
lean_inc_ref(v_a_1175_);
lean_inc(v_a_1174_);
v___x_1377_ = lean_apply_4(v___x_3432__overap_1376_, v_a_1174_, v_a_1175_, v_a_1176_, lean_box(0));
if (lean_ptr_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1386_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1380_ = v___x_1377_;
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1377_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; lean_object* v___x_1384_; 
v___x_1382_ = l_Lean_Doc_joinInlines(v_a_1378_);
lean_dec(v_a_1378_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 0, v___x_1382_);
v___x_1384_ = v___x_1380_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
v_a_1387_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1377_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1377_);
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
}
case 7:
{
lean_object* v_name_1395_; lean_object* v_content_1396_; lean_object* v___x_1397_; size_t v_sz_1398_; size_t v___x_1399_; lean_object* v___x_3435__overap_1400_; lean_object* v___x_1401_; 
v_name_1395_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_name_1395_);
v_content_1396_ = lean_ctor_get(v_x_1173_, 1);
lean_inc_ref(v_content_1396_);
lean_dec_ref_known(v_x_1173_, 2);
v___x_1397_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1397_, 0, v_inst_1171_);
lean_closure_set(v___x_1397_, 1, v_x_1172_);
v_sz_1398_ = lean_array_size(v_content_1396_);
v___x_1399_ = ((size_t)0ULL);
v___x_3435__overap_1400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1202_, v___x_1397_, v_sz_1398_, v___x_1399_, v_content_1396_);
lean_inc(v_a_1176_);
lean_inc_ref(v_a_1175_);
lean_inc(v_a_1174_);
v___x_1401_ = lean_apply_4(v___x_3435__overap_1400_, v_a_1174_, v_a_1175_, v_a_1176_, lean_box(0));
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1401_, 1);
v___x_1403_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_1404_ = l_Lean_Doc_joinInlines(v_a_1402_);
lean_dec(v_a_1402_);
v___x_1405_ = lean_array_to_list(v___x_1404_);
v___x_1406_ = l_String_intercalate(v___x_1403_, v___x_1405_);
lean_inc_ref(v_name_1395_);
v___x_1407_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_1395_, v___x_1406_, v_a_1174_);
if (lean_ptr_tag(v___x_1407_) == 0)
{
lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1421_; 
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1407_);
if (v_isSharedCheck_1421_ == 0)
{
lean_object* v_unused_1422_; 
v_unused_1422_ = lean_ctor_get(v___x_1407_, 0);
lean_dec(v_unused_1422_);
v___x_1409_ = v___x_1407_;
v_isShared_1410_ = v_isSharedCheck_1421_;
goto v_resetjp_1408_;
}
else
{
lean_dec(v___x_1407_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1421_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1411_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_1412_ = lean_string_append(v___x_1411_, v_name_1395_);
lean_dec_ref(v_name_1395_);
v___x_1413_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17));
v___x_1414_ = lean_string_append(v___x_1412_, v___x_1413_);
v___x_1415_ = lean_unsigned_to_nat(1u);
v___x_1416_ = lean_mk_empty_array_with_capacity(v___x_1415_);
v___x_1417_ = lean_array_push(v___x_1416_, v___x_1414_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 0, v___x_1417_);
v___x_1419_ = v___x_1409_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1417_);
v___x_1419_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
return v___x_1419_;
}
}
}
else
{
lean_object* v_a_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1430_; 
lean_dec_ref(v_name_1395_);
v_a_1423_ = lean_ctor_get(v___x_1407_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1407_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1425_ = v___x_1407_;
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_a_1423_);
lean_dec(v___x_1407_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v___x_1428_; 
if (v_isShared_1426_ == 0)
{
v___x_1428_ = v___x_1425_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v_a_1423_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
}
else
{
lean_object* v_a_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1438_; 
lean_dec_ref(v_name_1395_);
v_a_1431_ = lean_ctor_get(v___x_1401_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1433_ = v___x_1401_;
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_a_1431_);
lean_dec(v___x_1401_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1436_; 
if (v_isShared_1434_ == 0)
{
v___x_1436_ = v___x_1433_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_a_1431_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
}
}
case 8:
{
lean_object* v_alt_1439_; lean_object* v_url_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
lean_dec_ref(v___x_1202_);
lean_dec_ref(v_x_1172_);
lean_dec_ref(v_inst_1171_);
v_alt_1439_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_alt_1439_);
v_url_1440_ = lean_ctor_get(v_x_1173_, 1);
lean_inc_ref(v_url_1440_);
lean_dec_ref_known(v_x_1173_, 2);
v___x_1441_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18));
v___x_1442_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_alt_1439_);
lean_dec_ref(v_alt_1439_);
v___x_1443_ = lean_string_append(v___x_1441_, v___x_1442_);
lean_dec_ref(v___x_1442_);
v___x_1444_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_1445_ = lean_string_append(v___x_1443_, v___x_1444_);
v___x_1446_ = lean_string_append(v___x_1445_, v_url_1440_);
lean_dec_ref(v_url_1440_);
v___x_1447_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_1448_ = lean_string_append(v___x_1446_, v___x_1447_);
v___x_1449_ = lean_unsigned_to_nat(1u);
v___x_1450_ = lean_mk_empty_array_with_capacity(v___x_1449_);
v___x_1451_ = lean_array_push(v___x_1450_, v___x_1448_);
v___x_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
return v___x_1452_;
}
case 9:
{
lean_object* v_content_1453_; lean_object* v___x_1454_; size_t v_sz_1455_; size_t v___x_1456_; lean_object* v___x_3438__overap_1457_; lean_object* v___x_1458_; 
v_content_1453_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_content_1453_);
lean_dec_ref_known(v_x_1173_, 1);
v___x_1454_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1454_, 0, v_inst_1171_);
lean_closure_set(v___x_1454_, 1, v_x_1172_);
v_sz_1455_ = lean_array_size(v_content_1453_);
v___x_1456_ = ((size_t)0ULL);
v___x_3438__overap_1457_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1202_, v___x_1454_, v_sz_1455_, v___x_1456_, v_content_1453_);
lean_inc(v_a_1176_);
lean_inc_ref(v_a_1175_);
lean_inc(v_a_1174_);
v___x_1458_ = lean_apply_4(v___x_3438__overap_1457_, v_a_1174_, v_a_1175_, v_a_1176_, lean_box(0));
if (lean_ptr_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1467_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1461_ = v___x_1458_;
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1458_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1463_ = l_Lean_Doc_joinInlines(v_a_1459_);
lean_dec(v_a_1459_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 0, v___x_1463_);
v___x_1465_ = v___x_1461_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1463_);
v___x_1465_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
return v___x_1465_;
}
}
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1475_; 
v_a_1468_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1470_ = v___x_1458_;
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v___x_1458_);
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
case 10:
{
lean_object* v_container_1476_; lean_object* v_content_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_dec_ref(v___x_1202_);
v_container_1476_ = lean_ctor_get(v_x_1173_, 0);
lean_inc(v_container_1476_);
v_content_1477_ = lean_ctor_get(v_x_1173_, 1);
lean_inc_ref(v_content_1477_);
lean_dec_ref_known(v_x_1173_, 2);
lean_inc_ref(v_inst_1171_);
v___x_1478_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1478_, 0, v_inst_1171_);
lean_closure_set(v___x_1478_, 1, v_x_1172_);
lean_inc(v_a_1176_);
lean_inc_ref(v_a_1175_);
lean_inc(v_a_1174_);
v___x_1479_ = lean_apply_7(v_inst_1171_, v___x_1478_, v_container_1476_, v_content_1477_, v_a_1174_, v_a_1175_, v_a_1176_, lean_box(0));
return v___x_1479_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1178_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = l_Lean_Doc_joinInlines(v_pieces_1179_);
lean_dec_ref(v_pieces_1179_);
v___x_1181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
return v___x_1181_;
}
v___jp_1182_:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = l_Lean_Doc_joinInlines(v_pieces_1183_);
lean_dec_ref(v_pieces_1183_);
v___x_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
return v___x_1185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(lean_object* v_i_1480_, lean_object* v_inst_1481_, lean_object* v_x_1482_, lean_object* v_x_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1481_, v_x_1482_, v_x_1483_, v_a_1484_, v_a_1485_, v_a_1486_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed(lean_object* v_i_1489_, lean_object* v_inst_1490_, lean_object* v_x_1491_, lean_object* v_x_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown(v_i_1489_, v_inst_1490_, v_x_1491_, v_x_1492_, v_a_1493_, v_a_1494_, v_a_1495_);
lean_dec(v_a_1495_);
lean_dec_ref(v_a_1494_);
lean_dec(v_a_1493_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(lean_object* v_inst_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1504_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v___x_1505_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1498_, v___x_1504_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg___boxed(lean_object* v_inst_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___redArg(v_inst_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_);
lean_dec(v_a_1510_);
lean_dec_ref(v_a_1509_);
lean_dec(v_a_1508_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(lean_object* v_i_1513_, lean_object* v_inst_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v___x_1521_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1514_, v___x_1520_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed(lean_object* v_i_1522_, lean_object* v_inst_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1(v_i_1522_, v_inst_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
lean_dec(v_a_1525_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___redArg(lean_object* v_inst_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_1531_, 0, lean_box(0));
lean_closure_set(v___x_1531_, 1, v_inst_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownInlineOfMarkdownInline(lean_object* v_i_1532_, lean_object* v_inst_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_1534_, 0, lean_box(0));
lean_closure_set(v___x_1534_, 1, v_inst_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1(uint32_t v___x_1535_, lean_object* v_s_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_string_push(v_s_1536_, v___x_1535_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed(lean_object* v___x_1538_, lean_object* v_s_1539_){
_start:
{
uint32_t v___x_2011__boxed_1540_; lean_object* v_res_1541_; 
v___x_2011__boxed_1540_ = lean_unbox_uint32(v___x_1538_);
lean_dec(v___x_1538_);
v_res_1541_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1(v___x_2011__boxed_1540_, v_s_1539_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___boxed(lean_object* v_inst_1544_, lean_object* v_inst_1545_, lean_object* v___x_1546_, lean_object* v_item_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
lean_object* v_res_1552_; 
v_res_1552_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(v_inst_1544_, v_inst_1545_, v___x_1546_, v_item_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
return v_res_1552_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1554_; lean_object* v___f_1555_; 
v___x_1554_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_markerPrefixSpecial___closed__0___boxed__const__1;
v___f_1555_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1555_, 0, v___x_1554_);
return v___f_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(lean_object* v_inst_1556_, lean_object* v_inst_1557_, lean_object* v___x_1558_, lean_object* v___x_1559_, lean_object* v_a_1560_, lean_object* v_x_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_fst_1567_; lean_object* v_snd_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1608_; 
v_fst_1567_ = lean_ctor_get(v___y_1562_, 0);
v_snd_1568_ = lean_ctor_get(v___y_1562_, 1);
v_isSharedCheck_1608_ = !lean_is_exclusive(v___y_1562_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1570_ = v___y_1562_;
v_isShared_1571_ = v_isSharedCheck_1608_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_snd_1568_);
lean_inc(v_fst_1567_);
lean_dec(v___y_1562_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1608_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___f_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; size_t v_sz_1580_; size_t v___x_1581_; lean_object* v___x_1952__overap_1582_; lean_object* v___x_1583_; 
v___x_1572_ = l_Nat_reprFast(v_snd_1568_);
v___x_1573_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0));
v___x_1574_ = lean_string_append(v___x_1572_, v___x_1573_);
v___x_1575_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___f_1576_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__1);
v___x_1577_ = lean_string_utf8_byte_size(v___x_1574_);
v___x_1578_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_1576_, v___x_1577_, v___x_1575_);
v___x_1579_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1579_, 0, v_inst_1556_);
lean_closure_set(v___x_1579_, 1, v_inst_1557_);
v_sz_1580_ = lean_array_size(v_a_1560_);
v___x_1581_ = ((size_t)0ULL);
v___x_1952__overap_1582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1558_, v___x_1579_, v_sz_1580_, v___x_1581_, v_a_1560_);
lean_inc(v___y_1565_);
lean_inc_ref(v___y_1564_);
lean_inc(v___y_1563_);
v___x_1583_ = lean_apply_4(v___x_1952__overap_1582_, v___y_1563_, v___y_1564_, v___y_1565_, lean_box(0));
if (lean_ptr_tag(v___x_1583_) == 0)
{
lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1599_; 
v_a_1584_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1586_ = v___x_1583_;
v_isShared_1587_ = v_isSharedCheck_1599_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_dec(v___x_1583_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1599_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
v___x_1588_ = l_Lean_Doc_joinBlocks(v_a_1584_);
lean_dec(v_a_1584_);
v___x_1589_ = l_Lean_Doc_prefixListLines(v___x_1574_, v___x_1578_, v___x_1588_);
v___x_1590_ = lean_array_push(v_fst_1567_, v___x_1589_);
v___x_1591_ = lean_nat_add(v_snd_1568_, v___x_1559_);
lean_dec(v_snd_1568_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v___x_1591_);
lean_ctor_set(v___x_1570_, 0, v___x_1590_);
v___x_1593_ = v___x_1570_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___x_1594_; lean_object* v___x_1596_; 
v___x_1594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v___x_1594_);
v___x_1596_ = v___x_1586_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v___x_1594_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
return v___x_1596_;
}
}
}
}
else
{
lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
lean_dec(v___x_1578_);
lean_dec_ref(v___x_1574_);
lean_del_object(v___x_1570_);
lean_dec(v_snd_1568_);
lean_dec(v_fst_1567_);
v_a_1600_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1607_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1602_ = v___x_1583_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_dec(v___x_1583_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1605_; 
if (v_isShared_1603_ == 0)
{
v___x_1605_ = v___x_1602_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_a_1600_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed(lean_object* v_inst_1609_, lean_object* v_inst_1610_, lean_object* v___x_1611_, lean_object* v___x_1612_, lean_object* v_a_1613_, lean_object* v_x_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2(v_inst_1609_, v_inst_1610_, v___x_1611_, v___x_1612_, v_a_1613_, v_x_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec(v___x_1612_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(lean_object* v_inst_1626_, lean_object* v_inst_1627_, lean_object* v___x_1628_, lean_object* v_item_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
lean_object* v___x_1634_; lean_object* v_term_1635_; lean_object* v_desc_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1634_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v_term_1635_ = lean_ctor_get(v_item_1629_, 0);
lean_inc_ref(v_term_1635_);
v_desc_1636_ = lean_ctor_get(v_item_1629_, 1);
lean_inc_ref(v_desc_1636_);
lean_dec_ref(v_item_1629_);
v___x_1637_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1637_, 0, v_term_1635_);
lean_inc_ref(v_inst_1626_);
v___x_1638_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1626_, v___x_1634_, v___x_1637_, v___y_1630_, v___y_1631_, v___y_1632_);
if (lean_ptr_tag(v___x_1638_) == 0)
{
lean_object* v_a_1639_; lean_object* v___x_1640_; size_t v_sz_1641_; size_t v___x_1642_; lean_object* v___x_1980__overap_1643_; lean_object* v___x_1644_; 
v_a_1639_ = lean_ctor_get(v___x_1638_, 0);
lean_inc(v_a_1639_);
lean_dec_ref_known(v___x_1638_, 1);
v___x_1640_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1640_, 0, v_inst_1626_);
lean_closure_set(v___x_1640_, 1, v_inst_1627_);
v_sz_1641_ = lean_array_size(v_desc_1636_);
v___x_1642_ = ((size_t)0ULL);
lean_inc_ref(v_desc_1636_);
v___x_1980__overap_1643_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1628_, v___x_1640_, v_sz_1641_, v___x_1642_, v_desc_1636_);
lean_inc(v___y_1632_);
lean_inc_ref(v___y_1631_);
lean_inc(v___y_1630_);
v___x_1644_ = lean_apply_4(v___x_1980__overap_1643_, v___y_1630_, v___y_1631_, v___y_1632_, lean_box(0));
if (lean_ptr_tag(v___x_1644_) == 0)
{
lean_object* v_a_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1672_; 
v_a_1645_ = lean_ctor_get(v___x_1644_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1644_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1647_ = v___x_1644_;
v_isShared_1648_ = v_isSharedCheck_1672_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_a_1645_);
lean_dec(v___x_1644_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1672_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
lean_object* v___y_1650_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; uint8_t v___x_1666_; 
v___x_1657_ = lean_unsigned_to_nat(1u);
v___x_1658_ = lean_mk_empty_array_with_capacity(v___x_1657_);
v___x_1659_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1));
v___x_1660_ = lean_unsigned_to_nat(2u);
v___x_1661_ = lean_mk_empty_array_with_capacity(v___x_1660_);
v___x_1662_ = lean_array_push(v___x_1661_, v_a_1639_);
v___x_1663_ = lean_array_push(v___x_1662_, v___x_1659_);
v___x_1664_ = l_Lean_Doc_joinInlines(v___x_1663_);
lean_dec_ref(v___x_1663_);
v___x_1665_ = lean_array_get_size(v_desc_1636_);
lean_dec_ref(v_desc_1636_);
v___x_1666_ = lean_nat_dec_le(v___x_1665_, v___x_1657_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1667_ = lean_array_push(v___x_1658_, v___x_1664_);
v___x_1668_ = l_Array_append___redArg(v___x_1667_, v_a_1645_);
lean_dec(v_a_1645_);
v___x_1669_ = l_Lean_Doc_joinBlocks(v___x_1668_);
lean_dec_ref(v___x_1668_);
v___y_1650_ = v___x_1669_;
goto v___jp_1649_;
}
else
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_dec_ref(v___x_1658_);
v___x_1670_ = l_Lean_Doc_joinBlocks(v_a_1645_);
lean_dec(v_a_1645_);
v___x_1671_ = l_Array_append___redArg(v___x_1664_, v___x_1670_);
lean_dec_ref(v___x_1670_);
v___y_1650_ = v___x_1671_;
goto v___jp_1649_;
}
v___jp_1649_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1655_; 
v___x_1651_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_1652_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_1653_ = l_Lean_Doc_prefixListLines(v___x_1651_, v___x_1652_, v___y_1650_);
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 0, v___x_1653_);
v___x_1655_ = v___x_1647_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
else
{
lean_object* v_a_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1680_; 
lean_dec(v_a_1639_);
lean_dec_ref(v_desc_1636_);
v_a_1673_ = lean_ctor_get(v___x_1644_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v___x_1644_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1675_ = v___x_1644_;
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_a_1673_);
lean_dec(v___x_1644_);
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
else
{
lean_dec_ref(v_desc_1636_);
lean_dec_ref(v___x_1628_);
lean_dec_ref(v_inst_1627_);
lean_dec_ref(v_inst_1626_);
return v___x_1638_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed(lean_object* v_inst_1681_, lean_object* v_inst_1682_, lean_object* v___x_1683_, lean_object* v_item_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3(v_inst_1681_, v_inst_1682_, v___x_1683_, v_item_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
lean_dec(v___y_1687_);
lean_dec_ref(v___y_1686_);
lean_dec(v___y_1685_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(lean_object* v_inst_1691_, lean_object* v_inst_1692_, lean_object* v_x_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
lean_object* v___x_1698_; lean_object* v_toApplicative_1699_; lean_object* v_toFunctor_1700_; lean_object* v_toSeq_1701_; lean_object* v_toSeqLeft_1702_; lean_object* v_toSeqRight_1703_; lean_object* v___f_1704_; lean_object* v___f_1705_; lean_object* v___f_1706_; lean_object* v___f_1707_; lean_object* v___x_1708_; lean_object* v___f_1709_; lean_object* v___f_1710_; lean_object* v___f_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1698_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_1699_ = lean_ctor_get(v___x_1698_, 0);
v_toFunctor_1700_ = lean_ctor_get(v_toApplicative_1699_, 0);
v_toSeq_1701_ = lean_ctor_get(v_toApplicative_1699_, 2);
v_toSeqLeft_1702_ = lean_ctor_get(v_toApplicative_1699_, 3);
v_toSeqRight_1703_ = lean_ctor_get(v_toApplicative_1699_, 4);
v___f_1704_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_1705_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1700_, 2);
v___f_1706_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1706_, 0, v_toFunctor_1700_);
v___f_1707_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1707_, 0, v_toFunctor_1700_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___f_1706_);
lean_ctor_set(v___x_1708_, 1, v___f_1707_);
lean_inc(v_toSeqRight_1703_);
v___f_1709_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1709_, 0, v_toSeqRight_1703_);
lean_inc(v_toSeqLeft_1702_);
v___f_1710_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1710_, 0, v_toSeqLeft_1702_);
lean_inc(v_toSeq_1701_);
v___f_1711_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1711_, 0, v_toSeq_1701_);
v___x_1712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1708_);
lean_ctor_set(v___x_1712_, 1, v___f_1704_);
lean_ctor_set(v___x_1712_, 2, v___f_1711_);
lean_ctor_set(v___x_1712_, 3, v___f_1710_);
lean_ctor_set(v___x_1712_, 4, v___f_1709_);
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
lean_ctor_set(v___x_1713_, 1, v___f_1705_);
v___x_1714_ = l_StateRefT_x27_instMonad___redArg(v___x_1713_);
switch(lean_ptr_tag(v_x_1693_))
{
case 0:
{
lean_object* v_contents_1715_; lean_object* v___x_1717_; uint8_t v_isShared_1718_; uint8_t v_isSharedCheck_1724_; 
lean_dec_ref(v___x_1714_);
lean_dec_ref(v_inst_1692_);
v_contents_1715_ = lean_ctor_get(v_x_1693_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_x_1693_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1717_ = v_x_1693_;
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
else
{
lean_inc(v_contents_1715_);
lean_dec(v_x_1693_);
v___x_1717_ = lean_box(0);
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
v_resetjp_1716_:
{
lean_object* v___x_1719_; lean_object* v___x_1721_; 
v___x_1719_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
if (v_isShared_1718_ == 0)
{
lean_ctor_set_tag(v___x_1717_, 9);
v___x_1721_ = v___x_1717_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_contents_1715_);
v___x_1721_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
lean_object* v___x_1722_; 
v___x_1722_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg(v_inst_1691_, v___x_1719_, v___x_1721_, v_a_1694_, v_a_1695_, v_a_1696_);
return v___x_1722_;
}
}
}
case 1:
{
lean_object* v_content_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1734_; 
lean_dec_ref(v___x_1714_);
lean_dec_ref(v_inst_1692_);
lean_dec_ref(v_inst_1691_);
v_content_1725_ = lean_ctor_get(v_x_1693_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_x_1693_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1727_ = v_x_1693_;
v_isShared_1728_ = v_isSharedCheck_1734_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_content_1725_);
lean_dec(v_x_1693_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1734_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1732_; 
v___x_1729_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_1730_ = l_Lean_Doc_codeBlockLines(v_content_1725_, v___x_1729_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set_tag(v___x_1727_, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1730_);
v___x_1732_ = v___x_1727_;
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
case 2:
{
lean_object* v_items_1735_; lean_object* v___f_1736_; size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___x_1875__overap_1739_; lean_object* v___x_1740_; 
v_items_1735_ = lean_ctor_get(v_x_1693_, 0);
lean_inc_ref(v_items_1735_);
lean_dec_ref_known(v_x_1693_, 1);
lean_inc_ref(v___x_1714_);
v___f_1736_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1736_, 0, v_inst_1691_);
lean_closure_set(v___f_1736_, 1, v_inst_1692_);
lean_closure_set(v___f_1736_, 2, v___x_1714_);
v_sz_1737_ = lean_array_size(v_items_1735_);
v___x_1738_ = ((size_t)0ULL);
v___x_1875__overap_1739_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1714_, v___f_1736_, v_sz_1737_, v___x_1738_, v_items_1735_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1740_ = lean_apply_4(v___x_1875__overap_1739_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1740_) == 0)
{
lean_object* v_a_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1749_; 
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1743_ = v___x_1740_;
v_isShared_1744_ = v_isSharedCheck_1749_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_a_1741_);
lean_dec(v___x_1740_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1749_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1745_ = l_Lean_Doc_joinBlocks(v_a_1741_);
lean_dec(v_a_1741_);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 0, v___x_1745_);
v___x_1747_ = v___x_1743_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1745_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
else
{
lean_object* v_a_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1757_; 
v_a_1750_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1752_ = v___x_1740_;
v_isShared_1753_ = v_isSharedCheck_1757_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_a_1750_);
lean_dec(v___x_1740_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1757_;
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
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v_a_1750_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
}
case 3:
{
lean_object* v_start_1758_; lean_object* v_items_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1795_; 
v_start_1758_ = lean_ctor_get(v_x_1693_, 0);
v_items_1759_ = lean_ctor_get(v_x_1693_, 1);
v_isSharedCheck_1795_ = !lean_is_exclusive(v_x_1693_);
if (v_isSharedCheck_1795_ == 0)
{
v___x_1761_ = v_x_1693_;
v_isShared_1762_ = v_isSharedCheck_1795_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_items_1759_);
lean_inc(v_start_1758_);
lean_dec(v_x_1693_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1795_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v_out_1763_; lean_object* v___x_1764_; lean_object* v___f_1765_; lean_object* v___y_1767_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v_out_1763_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_1764_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v___x_1714_);
v___f_1765_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1765_, 0, v_inst_1691_);
lean_closure_set(v___f_1765_, 1, v_inst_1692_);
lean_closure_set(v___f_1765_, 2, v___x_1714_);
lean_closure_set(v___f_1765_, 3, v___x_1764_);
v___x_1793_ = l_Int_toNat(v_start_1758_);
lean_dec(v_start_1758_);
v___x_1794_ = lean_nat_dec_le(v___x_1764_, v___x_1793_);
if (v___x_1794_ == 0)
{
lean_dec(v___x_1793_);
v___y_1767_ = v___x_1764_;
goto v___jp_1766_;
}
else
{
v___y_1767_ = v___x_1793_;
goto v___jp_1766_;
}
v___jp_1766_:
{
lean_object* v___x_1769_; 
if (v_isShared_1762_ == 0)
{
lean_ctor_set_tag(v___x_1761_, 0);
lean_ctor_set(v___x_1761_, 1, v___y_1767_);
lean_ctor_set(v___x_1761_, 0, v_out_1763_);
v___x_1769_ = v___x_1761_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_out_1763_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v___y_1767_);
v___x_1769_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
size_t v_sz_1770_; size_t v___x_1771_; lean_object* v___x_1691__overap_1772_; lean_object* v___x_1773_; 
v_sz_1770_ = lean_array_size(v_items_1759_);
v___x_1771_ = ((size_t)0ULL);
v___x_1691__overap_1772_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1714_, v_items_1759_, v___f_1765_, v_sz_1770_, v___x_1771_, v___x_1769_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1773_ = lean_apply_4(v___x_1691__overap_1772_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1783_; 
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1773_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1776_ = v___x_1773_;
v_isShared_1777_ = v_isSharedCheck_1783_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1773_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1783_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v_fst_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v_fst_1778_ = lean_ctor_get(v_a_1774_, 0);
lean_inc(v_fst_1778_);
lean_dec(v_a_1774_);
v___x_1779_ = l_Lean_Doc_joinBlocks(v_fst_1778_);
lean_dec(v_fst_1778_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v___x_1779_);
v___x_1781_ = v___x_1776_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1791_; 
v_a_1784_ = lean_ctor_get(v___x_1773_, 0);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1773_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1786_ = v___x_1773_;
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v___x_1773_);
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
}
}
case 4:
{
lean_object* v_items_1796_; lean_object* v___f_1797_; size_t v_sz_1798_; size_t v___x_1799_; lean_object* v___x_1881__overap_1800_; lean_object* v___x_1801_; 
v_items_1796_ = lean_ctor_get(v_x_1693_, 0);
lean_inc_ref(v_items_1796_);
lean_dec_ref_known(v_x_1693_, 1);
lean_inc_ref(v___x_1714_);
v___f_1797_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___boxed), 8, 3);
lean_closure_set(v___f_1797_, 0, v_inst_1691_);
lean_closure_set(v___f_1797_, 1, v_inst_1692_);
lean_closure_set(v___f_1797_, 2, v___x_1714_);
v_sz_1798_ = lean_array_size(v_items_1796_);
v___x_1799_ = ((size_t)0ULL);
v___x_1881__overap_1800_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1714_, v___f_1797_, v_sz_1798_, v___x_1799_, v_items_1796_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1801_ = lean_apply_4(v___x_1881__overap_1800_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1801_) == 0)
{
lean_object* v_a_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1810_; 
v_a_1802_ = lean_ctor_get(v___x_1801_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1801_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1804_ = v___x_1801_;
v_isShared_1805_ = v_isSharedCheck_1810_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_a_1802_);
lean_dec(v___x_1801_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1810_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v___x_1806_; lean_object* v___x_1808_; 
v___x_1806_ = l_Lean_Doc_joinBlocks(v_a_1802_);
lean_dec(v_a_1802_);
if (v_isShared_1805_ == 0)
{
lean_ctor_set(v___x_1804_, 0, v___x_1806_);
v___x_1808_ = v___x_1804_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
else
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1818_; 
v_a_1811_ = lean_ctor_get(v___x_1801_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1801_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1813_ = v___x_1801_;
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v___x_1801_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
case 5:
{
lean_object* v_items_1819_; lean_object* v___x_1820_; size_t v_sz_1821_; size_t v___x_1822_; lean_object* v___x_1884__overap_1823_; lean_object* v___x_1824_; 
v_items_1819_ = lean_ctor_get(v_x_1693_, 0);
lean_inc_ref(v_items_1819_);
lean_dec_ref_known(v_x_1693_, 1);
v___x_1820_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1820_, 0, v_inst_1691_);
lean_closure_set(v___x_1820_, 1, v_inst_1692_);
v_sz_1821_ = lean_array_size(v_items_1819_);
v___x_1822_ = ((size_t)0ULL);
v___x_1884__overap_1823_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1714_, v___x_1820_, v_sz_1821_, v___x_1822_, v_items_1819_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1824_ = lean_apply_4(v___x_1884__overap_1823_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1824_) == 0)
{
lean_object* v_a_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1835_; 
v_a_1825_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1827_ = v___x_1824_;
v_isShared_1828_ = v_isSharedCheck_1835_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_a_1825_);
lean_dec(v___x_1824_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1835_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1833_; 
v___x_1829_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0));
v___x_1830_ = l_Lean_Doc_joinBlocks(v_a_1825_);
lean_dec(v_a_1825_);
v___x_1831_ = l_Lean_Doc_prefixLines(v___x_1829_, v___x_1830_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 0, v___x_1831_);
v___x_1833_ = v___x_1827_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v___x_1831_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
return v___x_1833_;
}
}
}
else
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1843_; 
v_a_1836_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1838_ = v___x_1824_;
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1824_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1839_ == 0)
{
v___x_1841_ = v___x_1838_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_a_1836_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
}
case 6:
{
lean_object* v_content_1844_; lean_object* v___x_1845_; size_t v_sz_1846_; size_t v___x_1847_; lean_object* v___x_1887__overap_1848_; lean_object* v___x_1849_; 
v_content_1844_ = lean_ctor_get(v_x_1693_, 0);
lean_inc_ref(v_content_1844_);
lean_dec_ref_known(v_x_1693_, 1);
v___x_1845_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1845_, 0, v_inst_1691_);
lean_closure_set(v___x_1845_, 1, v_inst_1692_);
v_sz_1846_ = lean_array_size(v_content_1844_);
v___x_1847_ = ((size_t)0ULL);
v___x_1887__overap_1848_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1714_, v___x_1845_, v_sz_1846_, v___x_1847_, v_content_1844_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1849_ = lean_apply_4(v___x_1887__overap_1848_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1849_) == 0)
{
lean_object* v_a_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1858_; 
v_a_1850_ = lean_ctor_get(v___x_1849_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1849_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1852_ = v___x_1849_;
v_isShared_1853_ = v_isSharedCheck_1858_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_a_1850_);
lean_dec(v___x_1849_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1858_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v___x_1854_; lean_object* v___x_1856_; 
v___x_1854_ = l_Lean_Doc_joinBlocks(v_a_1850_);
lean_dec(v_a_1850_);
if (v_isShared_1853_ == 0)
{
lean_ctor_set(v___x_1852_, 0, v___x_1854_);
v___x_1856_ = v___x_1852_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
else
{
lean_object* v_a_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1866_; 
v_a_1859_ = lean_ctor_get(v___x_1849_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v___x_1849_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1861_ = v___x_1849_;
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_a_1859_);
lean_dec(v___x_1849_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1864_; 
if (v_isShared_1862_ == 0)
{
v___x_1864_ = v___x_1861_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_a_1859_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
return v___x_1864_;
}
}
}
}
case 7:
{
lean_object* v_container_1867_; lean_object* v_content_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
lean_dec_ref(v___x_1714_);
v_container_1867_ = lean_ctor_get(v_x_1693_, 0);
lean_inc(v_container_1867_);
v_content_1868_ = lean_ctor_get(v_x_1693_, 1);
lean_inc_ref(v_content_1868_);
lean_dec_ref_known(v_x_1693_, 2);
v___x_1869_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
lean_inc_ref(v_inst_1691_);
v___x_1870_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___boxed), 8, 3);
lean_closure_set(v___x_1870_, 0, lean_box(0));
lean_closure_set(v___x_1870_, 1, v_inst_1691_);
lean_closure_set(v___x_1870_, 2, v___x_1869_);
lean_inc_ref(v_inst_1692_);
v___x_1871_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1871_, 0, v_inst_1691_);
lean_closure_set(v___x_1871_, 1, v_inst_1692_);
lean_inc(v_a_1696_);
lean_inc_ref(v_a_1695_);
lean_inc(v_a_1694_);
v___x_1872_ = lean_apply_8(v_inst_1692_, v___x_1870_, v___x_1871_, v_container_1867_, v_content_1868_, v_a_1694_, v_a_1695_, v_a_1696_, lean_box(0));
return v___x_1872_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed(lean_object* v_inst_1873_, lean_object* v_inst_1874_, lean_object* v_x_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1873_, v_inst_1874_, v_x_1875_, v_a_1876_, v_a_1877_, v_a_1878_);
lean_dec(v_a_1878_);
lean_dec_ref(v_a_1877_);
lean_dec(v_a_1876_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0(lean_object* v_inst_1881_, lean_object* v_inst_1882_, lean_object* v___x_1883_, lean_object* v_item_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
lean_object* v___x_1889_; size_t v_sz_1890_; size_t v___x_1891_; lean_object* v___x_1919__overap_1892_; lean_object* v___x_1893_; 
v___x_1889_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___boxed), 7, 2);
lean_closure_set(v___x_1889_, 0, v_inst_1881_);
lean_closure_set(v___x_1889_, 1, v_inst_1882_);
v_sz_1890_ = lean_array_size(v_item_1884_);
v___x_1891_ = ((size_t)0ULL);
v___x_1919__overap_1892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1883_, v___x_1889_, v_sz_1890_, v___x_1891_, v_item_1884_);
lean_inc(v___y_1887_);
lean_inc_ref(v___y_1886_);
lean_inc(v___y_1885_);
v___x_1893_ = lean_apply_4(v___x_1919__overap_1892_, v___y_1885_, v___y_1886_, v___y_1887_, lean_box(0));
if (lean_ptr_tag(v___x_1893_) == 0)
{
lean_object* v_a_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1905_; 
v_a_1894_ = lean_ctor_get(v___x_1893_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1893_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1896_ = v___x_1893_;
v_isShared_1897_ = v_isSharedCheck_1905_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_a_1894_);
lean_dec(v___x_1893_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1905_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1903_; 
v___x_1898_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_1899_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_1900_ = l_Lean_Doc_joinBlocks(v_a_1894_);
lean_dec(v_a_1894_);
v___x_1901_ = l_Lean_Doc_prefixListLines(v___x_1898_, v___x_1899_, v___x_1900_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 0, v___x_1901_);
v___x_1903_ = v___x_1896_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1901_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
else
{
lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1913_; 
v_a_1906_ = lean_ctor_get(v___x_1893_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v___x_1893_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1908_ = v___x_1893_;
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_dec(v___x_1893_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1911_; 
if (v_isShared_1909_ == 0)
{
v___x_1911_ = v___x_1908_;
goto v_reusejp_1910_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_a_1906_);
v___x_1911_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1910_;
}
v_reusejp_1910_:
{
return v___x_1911_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(lean_object* v_i_1914_, lean_object* v_b_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v_x_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1916_, v_inst_1917_, v_x_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___boxed(lean_object* v_i_1924_, lean_object* v_b_1925_, lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_x_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_){
_start:
{
lean_object* v_res_1933_; 
v_res_1933_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown(v_i_1924_, v_b_1925_, v_inst_1926_, v_inst_1927_, v_x_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
lean_dec(v_a_1931_);
lean_dec_ref(v_a_1930_);
lean_dec(v_a_1929_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(lean_object* v_inst_1934_, lean_object* v_inst_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_){
_start:
{
lean_object* v___x_1941_; 
v___x_1941_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1934_, v_inst_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg___boxed(lean_object* v_inst_1942_, lean_object* v_inst_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v_res_1949_; 
v_res_1949_ = l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___redArg(v_inst_1942_, v_inst_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec(v_a_1945_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(lean_object* v_i_1950_, lean_object* v_b_1951_, lean_object* v_inst_1952_, lean_object* v_inst_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg(v_inst_1952_, v_inst_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed(lean_object* v_i_1960_, lean_object* v_b_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1(v_i_1960_, v_b_1961_, v_inst_1962_, v_inst_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_);
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___redArg(lean_object* v_inst_1970_, lean_object* v_inst_1971_){
_start:
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_1972_, 0, lean_box(0));
lean_closure_set(v___x_1972_, 1, lean_box(0));
lean_closure_set(v___x_1972_, 2, v_inst_1970_);
lean_closure_set(v___x_1972_, 3, v_inst_1971_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock(lean_object* v_i_1973_, lean_object* v_b_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_1977_, 0, lean_box(0));
lean_closure_set(v___x_1977_, 1, lean_box(0));
lean_closure_set(v___x_1977_, 2, v_inst_1975_);
lean_closure_set(v___x_1977_, 3, v_inst_1976_);
return v___x_1977_;
}
}
static lean_object* _init_l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1978_; lean_object* v___x_1979_; 
v___x_1978_ = 35;
v___x_1979_ = lean_box_uint32(v___x_1978_);
return v___x_1979_;
}
}
static lean_object* _init_l_Lean_Doc_partMarkdown___redArg___closed__0(void){
_start:
{
lean_object* v___x_1980_; lean_object* v___f_1981_; 
v___x_1980_ = l_Lean_Doc_partMarkdown___redArg___closed__0___boxed__const__1;
v___f_1981_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1981_, 0, v___x_1980_);
return v___f_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg___boxed(lean_object* v_inst_1982_, lean_object* v_inst_1983_, lean_object* v_level_1984_, lean_object* v_part_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l_Lean_Doc_partMarkdown___redArg(v_inst_1982_, v_inst_1983_, v_level_1984_, v_part_1985_, v_a_1986_, v_a_1987_, v_a_1988_);
lean_dec(v_a_1988_);
lean_dec_ref(v_a_1987_);
lean_dec(v_a_1986_);
lean_dec(v_level_1984_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___redArg(lean_object* v_inst_1991_, lean_object* v_inst_1992_, lean_object* v_level_1993_, lean_object* v_part_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v___x_1999_; lean_object* v_toApplicative_2000_; lean_object* v_toFunctor_2001_; lean_object* v_toSeq_2002_; lean_object* v_toSeqLeft_2003_; lean_object* v_toSeqRight_2004_; lean_object* v___f_2005_; lean_object* v___f_2006_; lean_object* v___f_2007_; lean_object* v___f_2008_; lean_object* v___x_2009_; lean_object* v___f_2010_; lean_object* v___f_2011_; lean_object* v___f_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v_title_2016_; lean_object* v_content_2017_; lean_object* v_subParts_2018_; lean_object* v___x_2019_; size_t v_sz_2020_; size_t v___x_2021_; lean_object* v___x_590__overap_2022_; lean_object* v___x_2023_; 
v___x_1999_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2000_ = lean_ctor_get(v___x_1999_, 0);
v_toFunctor_2001_ = lean_ctor_get(v_toApplicative_2000_, 0);
v_toSeq_2002_ = lean_ctor_get(v_toApplicative_2000_, 2);
v_toSeqLeft_2003_ = lean_ctor_get(v_toApplicative_2000_, 3);
v_toSeqRight_2004_ = lean_ctor_get(v_toApplicative_2000_, 4);
v___f_2005_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2006_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2001_, 2);
v___f_2007_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2007_, 0, v_toFunctor_2001_);
v___f_2008_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2008_, 0, v_toFunctor_2001_);
v___x_2009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2009_, 0, v___f_2007_);
lean_ctor_set(v___x_2009_, 1, v___f_2008_);
lean_inc(v_toSeqRight_2004_);
v___f_2010_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2010_, 0, v_toSeqRight_2004_);
lean_inc(v_toSeqLeft_2003_);
v___f_2011_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2011_, 0, v_toSeqLeft_2003_);
lean_inc(v_toSeq_2002_);
v___f_2012_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2012_, 0, v_toSeq_2002_);
v___x_2013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2009_);
lean_ctor_set(v___x_2013_, 1, v___f_2005_);
lean_ctor_set(v___x_2013_, 2, v___f_2012_);
lean_ctor_set(v___x_2013_, 3, v___f_2011_);
lean_ctor_set(v___x_2013_, 4, v___f_2010_);
v___x_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
lean_ctor_set(v___x_2014_, 1, v___f_2006_);
v___x_2015_ = l_StateRefT_x27_instMonad___redArg(v___x_2014_);
v_title_2016_ = lean_ctor_get(v_part_1994_, 0);
lean_inc_ref(v_title_2016_);
v_content_2017_ = lean_ctor_get(v_part_1994_, 3);
lean_inc_ref(v_content_2017_);
v_subParts_2018_ = lean_ctor_get(v_part_1994_, 4);
lean_inc_ref(v_subParts_2018_);
lean_dec_ref(v_part_1994_);
lean_inc_ref(v_inst_1991_);
v___x_2019_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownInlineOfMarkdownInline___private__1___boxed), 7, 2);
lean_closure_set(v___x_2019_, 0, lean_box(0));
lean_closure_set(v___x_2019_, 1, v_inst_1991_);
v_sz_2020_ = lean_array_size(v_title_2016_);
v___x_2021_ = ((size_t)0ULL);
lean_inc_ref(v___x_2015_);
v___x_590__overap_2022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2015_, v___x_2019_, v_sz_2020_, v___x_2021_, v_title_2016_);
lean_inc(v_a_1997_);
lean_inc_ref(v_a_1996_);
lean_inc(v_a_1995_);
v___x_2023_ = lean_apply_4(v___x_590__overap_2022_, v_a_1995_, v_a_1996_, v_a_1997_, lean_box(0));
if (lean_ptr_tag(v___x_2023_) == 0)
{
lean_object* v_a_2024_; lean_object* v___x_2025_; lean_object* v___f_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; size_t v_sz_2038_; lean_object* v___x_593__overap_2039_; lean_object* v___x_2040_; 
v_a_2024_ = lean_ctor_get(v___x_2023_, 0);
lean_inc(v_a_2024_);
lean_dec_ref_known(v___x_2023_, 1);
v___x_2025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___f_2026_ = lean_obj_once(&l_Lean_Doc_partMarkdown___redArg___closed__0, &l_Lean_Doc_partMarkdown___redArg___closed__0_once, _init_l_Lean_Doc_partMarkdown___redArg___closed__0);
v___x_2027_ = lean_unsigned_to_nat(1u);
v___x_2028_ = lean_nat_add(v_level_1993_, v___x_2027_);
lean_inc(v___x_2028_);
v___x_2029_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_2026_, v___x_2028_, v___x_2025_);
v___x_2030_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_2031_ = lean_string_append(v___x_2029_, v___x_2030_);
v___x_2032_ = lean_mk_empty_array_with_capacity(v___x_2027_);
lean_inc_ref_n(v___x_2032_, 2);
v___x_2033_ = lean_array_push(v___x_2032_, v___x_2031_);
v___x_2034_ = lean_array_push(v___x_2032_, v___x_2033_);
v___x_2035_ = l_Array_append___redArg(v___x_2034_, v_a_2024_);
lean_dec(v_a_2024_);
v___x_2036_ = l_Lean_Doc_joinInlines(v___x_2035_);
lean_dec_ref(v___x_2035_);
lean_inc_ref(v_inst_1992_);
lean_inc_ref(v_inst_1991_);
v___x_2037_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_2037_, 0, lean_box(0));
lean_closure_set(v___x_2037_, 1, lean_box(0));
lean_closure_set(v___x_2037_, 2, v_inst_1991_);
lean_closure_set(v___x_2037_, 3, v_inst_1992_);
v_sz_2038_ = lean_array_size(v_content_2017_);
lean_inc_ref(v___x_2015_);
v___x_593__overap_2039_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2015_, v___x_2037_, v_sz_2038_, v___x_2021_, v_content_2017_);
lean_inc(v_a_1997_);
lean_inc_ref(v_a_1996_);
lean_inc(v_a_1995_);
v___x_2040_ = lean_apply_4(v___x_593__overap_2039_, v_a_1995_, v_a_1996_, v_a_1997_, lean_box(0));
if (lean_ptr_tag(v___x_2040_) == 0)
{
lean_object* v_a_2041_; lean_object* v___x_2042_; size_t v_sz_2043_; lean_object* v___x_596__overap_2044_; lean_object* v___x_2045_; 
v_a_2041_ = lean_ctor_get(v___x_2040_, 0);
lean_inc(v_a_2041_);
lean_dec_ref_known(v___x_2040_, 1);
v___x_2042_ = lean_alloc_closure((void*)(l_Lean_Doc_partMarkdown___redArg___boxed), 8, 3);
lean_closure_set(v___x_2042_, 0, v_inst_1991_);
lean_closure_set(v___x_2042_, 1, v_inst_1992_);
lean_closure_set(v___x_2042_, 2, v___x_2028_);
v_sz_2043_ = lean_array_size(v_subParts_2018_);
v___x_596__overap_2044_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2015_, v___x_2042_, v_sz_2043_, v___x_2021_, v_subParts_2018_);
lean_inc(v_a_1997_);
lean_inc_ref(v_a_1996_);
lean_inc(v_a_1995_);
v___x_2045_ = lean_apply_4(v___x_596__overap_2044_, v_a_1995_, v_a_1996_, v_a_1997_, lean_box(0));
if (lean_ptr_tag(v___x_2045_) == 0)
{
lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2057_; 
v_a_2046_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2048_ = v___x_2045_;
v_isShared_2049_ = v_isSharedCheck_2057_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_dec(v___x_2045_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2057_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2055_; 
v___x_2050_ = lean_array_push(v___x_2032_, v___x_2036_);
v___x_2051_ = l_Array_append___redArg(v___x_2050_, v_a_2041_);
lean_dec(v_a_2041_);
v___x_2052_ = l_Array_append___redArg(v___x_2051_, v_a_2046_);
lean_dec(v_a_2046_);
v___x_2053_ = l_Lean_Doc_joinBlocks(v___x_2052_);
lean_dec_ref(v___x_2052_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 0, v___x_2053_);
v___x_2055_ = v___x_2048_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v___x_2053_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
else
{
lean_object* v_a_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2065_; 
lean_dec(v_a_2041_);
lean_dec_ref(v___x_2036_);
lean_dec_ref(v___x_2032_);
v_a_2058_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2065_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2060_ = v___x_2045_;
v_isShared_2061_ = v_isSharedCheck_2065_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_a_2058_);
lean_dec(v___x_2045_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2065_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v___x_2063_; 
if (v_isShared_2061_ == 0)
{
v___x_2063_ = v___x_2060_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v_a_2058_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
}
}
else
{
lean_object* v_a_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2073_; 
lean_dec_ref(v___x_2036_);
lean_dec_ref(v___x_2032_);
lean_dec(v___x_2028_);
lean_dec_ref(v_subParts_2018_);
lean_dec_ref(v___x_2015_);
lean_dec_ref(v_inst_1992_);
lean_dec_ref(v_inst_1991_);
v_a_2066_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2073_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2073_ == 0)
{
v___x_2068_ = v___x_2040_;
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_a_2066_);
lean_dec(v___x_2040_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2071_; 
if (v_isShared_2069_ == 0)
{
v___x_2071_ = v___x_2068_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_a_2066_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
return v___x_2071_;
}
}
}
}
else
{
lean_object* v_a_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2081_; 
lean_dec_ref(v_subParts_2018_);
lean_dec_ref(v_content_2017_);
lean_dec_ref(v___x_2015_);
lean_dec_ref(v_inst_1992_);
lean_dec_ref(v_inst_1991_);
v_a_2074_ = lean_ctor_get(v___x_2023_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v___x_2023_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2076_ = v___x_2023_;
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_a_2074_);
lean_dec(v___x_2023_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2079_; 
if (v_isShared_2077_ == 0)
{
v___x_2079_ = v___x_2076_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_a_2074_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown(lean_object* v_i_2082_, lean_object* v_b_2083_, lean_object* v_p_2084_, lean_object* v_inst_2085_, lean_object* v_inst_2086_, lean_object* v_level_2087_, lean_object* v_part_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_){
_start:
{
lean_object* v___x_2093_; 
v___x_2093_ = l_Lean_Doc_partMarkdown___redArg(v_inst_2085_, v_inst_2086_, v_level_2087_, v_part_2088_, v_a_2089_, v_a_2090_, v_a_2091_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___boxed(lean_object* v_i_2094_, lean_object* v_b_2095_, lean_object* v_p_2096_, lean_object* v_inst_2097_, lean_object* v_inst_2098_, lean_object* v_level_2099_, lean_object* v_part_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_){
_start:
{
lean_object* v_res_2105_; 
v_res_2105_ = l_Lean_Doc_partMarkdown(v_i_2094_, v_b_2095_, v_p_2096_, v_inst_2097_, v_inst_2098_, v_level_2099_, v_part_2100_, v_a_2101_, v_a_2102_, v_a_2103_);
lean_dec(v_a_2103_);
lean_dec_ref(v_a_2102_);
lean_dec(v_a_2101_);
lean_dec(v_level_2099_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(lean_object* v_inst_2106_, lean_object* v_inst_2107_, lean_object* v_part_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = lean_unsigned_to_nat(0u);
v___x_2114_ = l_Lean_Doc_partMarkdown___redArg(v_inst_2106_, v_inst_2107_, v___x_2113_, v_part_2108_, v___y_2109_, v___y_2110_, v___y_2111_);
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed(lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_part_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v_res_2122_; 
v_res_2122_ = l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0(v_inst_2115_, v_inst_2116_, v_part_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg(lean_object* v_inst_2123_, lean_object* v_inst_2124_){
_start:
{
lean_object* v___f_2125_; 
v___f_2125_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2125_, 0, v_inst_2123_);
lean_closure_set(v___f_2125_, 1, v_inst_2124_);
return v___f_2125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock(lean_object* v_i_2126_, lean_object* v_b_2127_, lean_object* v_p_2128_, lean_object* v_inst_2129_, lean_object* v_inst_2130_){
_start:
{
lean_object* v___f_2131_; 
v___f_2131_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownPartOfMarkdownInlineOfMarkdownBlock___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2131_, 0, v_inst_2129_);
lean_closure_set(v___f_2131_, 1, v_inst_2130_);
return v___f_2131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg(lean_object* v_inst_2132_, lean_object* v_f_2133_, lean_object* v_go_2134_, lean_object* v_val_2135_, lean_object* v_content_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v___x_2141_; lean_object* v_toApplicative_2142_; lean_object* v_toFunctor_2143_; lean_object* v_toSeq_2144_; lean_object* v_toSeqLeft_2145_; lean_object* v_toSeqRight_2146_; lean_object* v___f_2147_; lean_object* v___f_2148_; lean_object* v___f_2149_; lean_object* v___f_2150_; lean_object* v___x_2151_; lean_object* v___f_2152_; lean_object* v___f_2153_; lean_object* v___f_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2141_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2142_ = lean_ctor_get(v___x_2141_, 0);
v_toFunctor_2143_ = lean_ctor_get(v_toApplicative_2142_, 0);
v_toSeq_2144_ = lean_ctor_get(v_toApplicative_2142_, 2);
v_toSeqLeft_2145_ = lean_ctor_get(v_toApplicative_2142_, 3);
v_toSeqRight_2146_ = lean_ctor_get(v_toApplicative_2142_, 4);
v___f_2147_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2148_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2143_, 2);
v___f_2149_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2149_, 0, v_toFunctor_2143_);
v___f_2150_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2150_, 0, v_toFunctor_2143_);
v___x_2151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2151_, 0, v___f_2149_);
lean_ctor_set(v___x_2151_, 1, v___f_2150_);
lean_inc(v_toSeqRight_2146_);
v___f_2152_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2152_, 0, v_toSeqRight_2146_);
lean_inc(v_toSeqLeft_2145_);
v___f_2153_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2153_, 0, v_toSeqLeft_2145_);
lean_inc(v_toSeq_2144_);
v___f_2154_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2154_, 0, v_toSeq_2144_);
v___x_2155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2151_);
lean_ctor_set(v___x_2155_, 1, v___f_2147_);
lean_ctor_set(v___x_2155_, 2, v___f_2154_);
lean_ctor_set(v___x_2155_, 3, v___f_2153_);
lean_ctor_set(v___x_2155_, 4, v___f_2152_);
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
lean_ctor_set(v___x_2156_, 1, v___f_2148_);
v___x_2157_ = l_StateRefT_x27_instMonad___redArg(v___x_2156_);
v___x_2158_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_val_2135_, v_inst_2132_);
if (!lean_is_scalar(v___x_2158_))
{
lean_object* v_val_2180_; lean_object* v___x_2181_; 
lean_dec_ref(v___x_2157_);
v_val_2180_ = lean_ctor_get(v___x_2158_, 0);
lean_inc(v_val_2180_);
lean_dec_ref_known(v___x_2158_, 1);
lean_inc(v_a_2139_);
lean_inc_ref(v_a_2138_);
lean_inc(v_a_2137_);
v___x_2181_ = lean_apply_7(v_f_2133_, v_go_2134_, v_val_2180_, v_content_2136_, v_a_2137_, v_a_2138_, v_a_2139_, lean_box(0));
return v___x_2181_;
}
else
{
size_t v_sz_2159_; size_t v___x_2160_; lean_object* v___x_174__overap_2161_; lean_object* v___x_2162_; 
lean_dec_ref(v_f_2133_);
v_sz_2159_ = lean_array_size(v_content_2136_);
v___x_2160_ = ((size_t)0ULL);
v___x_174__overap_2161_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2157_, v_go_2134_, v_sz_2159_, v___x_2160_, v_content_2136_);
lean_inc(v_a_2139_);
lean_inc_ref(v_a_2138_);
lean_inc(v_a_2137_);
v___x_2162_ = lean_apply_4(v___x_174__overap_2161_, v_a_2137_, v_a_2138_, v_a_2139_, lean_box(0));
if (lean_ptr_tag(v___x_2162_) == 0)
{
lean_object* v_a_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2171_; 
v_a_2163_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2165_ = v___x_2162_;
v_isShared_2166_ = v_isSharedCheck_2171_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_a_2163_);
lean_dec(v___x_2162_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2171_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2167_; lean_object* v___x_2169_; 
v___x_2167_ = l_Lean_Doc_joinInlines(v_a_2163_);
lean_dec(v_a_2163_);
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 0, v___x_2167_);
v___x_2169_ = v___x_2165_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2167_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
else
{
lean_object* v_a_2172_; lean_object* v___x_2174_; uint8_t v_isShared_2175_; uint8_t v_isSharedCheck_2179_; 
v_a_2172_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2179_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2174_ = v___x_2162_;
v_isShared_2175_ = v_isSharedCheck_2179_;
goto v_resetjp_2173_;
}
else
{
lean_inc(v_a_2172_);
lean_dec(v___x_2162_);
v___x_2174_ = lean_box(0);
v_isShared_2175_ = v_isSharedCheck_2179_;
goto v_resetjp_2173_;
}
v_resetjp_2173_:
{
lean_object* v___x_2177_; 
if (v_isShared_2175_ == 0)
{
v___x_2177_ = v___x_2174_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_a_2172_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___redArg___boxed(lean_object* v_inst_2182_, lean_object* v_f_2183_, lean_object* v_go_2184_, lean_object* v_val_2185_, lean_object* v_content_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_){
_start:
{
lean_object* v_res_2191_; 
v_res_2191_ = l_Lean_Doc_mkInlineMdRenderer___redArg(v_inst_2182_, v_f_2183_, v_go_2184_, v_val_2185_, v_content_2186_, v_a_2187_, v_a_2188_, v_a_2189_);
lean_dec(v_a_2189_);
lean_dec_ref(v_a_2188_);
lean_dec(v_a_2187_);
lean_dec(v_val_2185_);
lean_dec(v_inst_2182_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer(lean_object* v_00_u03b1_2192_, lean_object* v_inst_2193_, lean_object* v_f_2194_, lean_object* v_go_2195_, lean_object* v_val_2196_, lean_object* v_content_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = l_Lean_Doc_mkInlineMdRenderer___redArg(v_inst_2193_, v_f_2194_, v_go_2195_, v_val_2196_, v_content_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkInlineMdRenderer___boxed(lean_object* v_00_u03b1_2203_, lean_object* v_inst_2204_, lean_object* v_f_2205_, lean_object* v_go_2206_, lean_object* v_val_2207_, lean_object* v_content_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_Lean_Doc_mkInlineMdRenderer(v_00_u03b1_2203_, v_inst_2204_, v_f_2205_, v_go_2206_, v_val_2207_, v_content_2208_, v_a_2209_, v_a_2210_, v_a_2211_);
lean_dec(v_a_2211_);
lean_dec_ref(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec(v_val_2207_);
lean_dec(v_inst_2204_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg(lean_object* v_inst_2214_, lean_object* v_f_2215_, lean_object* v_goI_2216_, lean_object* v_goB_2217_, lean_object* v_val_2218_, lean_object* v_content_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v___x_2224_; lean_object* v_toApplicative_2225_; lean_object* v_toFunctor_2226_; lean_object* v_toSeq_2227_; lean_object* v_toSeqLeft_2228_; lean_object* v_toSeqRight_2229_; lean_object* v___f_2230_; lean_object* v___f_2231_; lean_object* v___f_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; lean_object* v___f_2235_; lean_object* v___f_2236_; lean_object* v___f_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2224_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_2225_ = lean_ctor_get(v___x_2224_, 0);
v_toFunctor_2226_ = lean_ctor_get(v_toApplicative_2225_, 0);
v_toSeq_2227_ = lean_ctor_get(v_toApplicative_2225_, 2);
v_toSeqLeft_2228_ = lean_ctor_get(v_toApplicative_2225_, 3);
v_toSeqRight_2229_ = lean_ctor_get(v_toApplicative_2225_, 4);
v___f_2230_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_2231_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2226_, 2);
v___f_2232_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2232_, 0, v_toFunctor_2226_);
v___f_2233_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2233_, 0, v_toFunctor_2226_);
v___x_2234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___f_2232_);
lean_ctor_set(v___x_2234_, 1, v___f_2233_);
lean_inc(v_toSeqRight_2229_);
v___f_2235_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2235_, 0, v_toSeqRight_2229_);
lean_inc(v_toSeqLeft_2228_);
v___f_2236_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2236_, 0, v_toSeqLeft_2228_);
lean_inc(v_toSeq_2227_);
v___f_2237_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2237_, 0, v_toSeq_2227_);
v___x_2238_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2234_);
lean_ctor_set(v___x_2238_, 1, v___f_2230_);
lean_ctor_set(v___x_2238_, 2, v___f_2237_);
lean_ctor_set(v___x_2238_, 3, v___f_2236_);
lean_ctor_set(v___x_2238_, 4, v___f_2235_);
v___x_2239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
lean_ctor_set(v___x_2239_, 1, v___f_2231_);
v___x_2240_ = l_StateRefT_x27_instMonad___redArg(v___x_2239_);
v___x_2241_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_val_2218_, v_inst_2214_);
if (!lean_is_scalar(v___x_2241_))
{
lean_object* v_val_2263_; lean_object* v___x_2264_; 
lean_dec_ref(v___x_2240_);
v_val_2263_ = lean_ctor_get(v___x_2241_, 0);
lean_inc(v_val_2263_);
lean_dec_ref_known(v___x_2241_, 1);
lean_inc(v_a_2222_);
lean_inc_ref(v_a_2221_);
lean_inc(v_a_2220_);
v___x_2264_ = lean_apply_8(v_f_2215_, v_goI_2216_, v_goB_2217_, v_val_2263_, v_content_2219_, v_a_2220_, v_a_2221_, v_a_2222_, lean_box(0));
return v___x_2264_;
}
else
{
size_t v_sz_2242_; size_t v___x_2243_; lean_object* v___x_174__overap_2244_; lean_object* v___x_2245_; 
lean_dec_ref(v_goI_2216_);
lean_dec_ref(v_f_2215_);
v_sz_2242_ = lean_array_size(v_content_2219_);
v___x_2243_ = ((size_t)0ULL);
v___x_174__overap_2244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2240_, v_goB_2217_, v_sz_2242_, v___x_2243_, v_content_2219_);
lean_inc(v_a_2222_);
lean_inc_ref(v_a_2221_);
lean_inc(v_a_2220_);
v___x_2245_ = lean_apply_4(v___x_174__overap_2244_, v_a_2220_, v_a_2221_, v_a_2222_, lean_box(0));
if (lean_ptr_tag(v___x_2245_) == 0)
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2254_; 
v_a_2246_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2248_ = v___x_2245_;
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v___x_2245_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2250_ = l_Lean_Doc_joinBlocks(v_a_2246_);
lean_dec(v_a_2246_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v___x_2250_);
v___x_2252_ = v___x_2248_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v___x_2250_);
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
lean_object* v_a_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2262_; 
v_a_2255_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2262_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2257_ = v___x_2245_;
v_isShared_2258_ = v_isSharedCheck_2262_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_a_2255_);
lean_dec(v___x_2245_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2262_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2260_; 
if (v_isShared_2258_ == 0)
{
v___x_2260_ = v___x_2257_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v_a_2255_);
v___x_2260_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
return v___x_2260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___redArg___boxed(lean_object* v_inst_2265_, lean_object* v_f_2266_, lean_object* v_goI_2267_, lean_object* v_goB_2268_, lean_object* v_val_2269_, lean_object* v_content_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l_Lean_Doc_mkBlockMdRenderer___redArg(v_inst_2265_, v_f_2266_, v_goI_2267_, v_goB_2268_, v_val_2269_, v_content_2270_, v_a_2271_, v_a_2272_, v_a_2273_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec(v_val_2269_);
lean_dec(v_inst_2265_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer(lean_object* v_00_u03b1_2276_, lean_object* v_inst_2277_, lean_object* v_f_2278_, lean_object* v_goI_2279_, lean_object* v_goB_2280_, lean_object* v_val_2281_, lean_object* v_content_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l_Lean_Doc_mkBlockMdRenderer___redArg(v_inst_2277_, v_f_2278_, v_goI_2279_, v_goB_2280_, v_val_2281_, v_content_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_mkBlockMdRenderer___boxed(lean_object* v_00_u03b1_2288_, lean_object* v_inst_2289_, lean_object* v_f_2290_, lean_object* v_goI_2291_, lean_object* v_goB_2292_, lean_object* v_val_2293_, lean_object* v_content_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_Doc_mkBlockMdRenderer(v_00_u03b1_2288_, v_inst_2289_, v_f_2290_, v_goI_2291_, v_goB_2292_, v_val_2293_, v_content_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
lean_dec(v_a_2297_);
lean_dec_ref(v_a_2296_);
lean_dec(v_a_2295_);
lean_dec(v_val_2293_);
lean_dec(v_inst_2289_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(lean_object* v_as_2304_, size_t v_i_2305_, size_t v_stop_2306_, lean_object* v_b_2307_){
_start:
{
uint8_t v___x_2308_; 
v___x_2308_ = lean_usize_dec_eq(v_i_2305_, v_stop_2306_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; lean_object* v_fst_2310_; lean_object* v_snd_2311_; lean_object* v___x_2312_; size_t v___x_2313_; size_t v___x_2314_; 
v___x_2309_ = lean_array_uget_borrowed(v_as_2304_, v_i_2305_);
v_fst_2310_ = lean_ctor_get(v___x_2309_, 0);
v_snd_2311_ = lean_ctor_get(v___x_2309_, 1);
lean_inc(v_snd_2311_);
lean_inc(v_fst_2310_);
v___x_2312_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2310_, v_snd_2311_, v_b_2307_);
v___x_2313_ = ((size_t)1ULL);
v___x_2314_ = lean_usize_add(v_i_2305_, v___x_2313_);
v_i_2305_ = v___x_2314_;
v_b_2307_ = v___x_2312_;
goto _start;
}
else
{
return v_b_2307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0___boxed(lean_object* v_as_2316_, lean_object* v_i_2317_, lean_object* v_stop_2318_, lean_object* v_b_2319_){
_start:
{
size_t v_i_boxed_2320_; size_t v_stop_boxed_2321_; lean_object* v_res_2322_; 
v_i_boxed_2320_ = lean_unbox_usize(v_i_2317_);
lean_dec(v_i_2317_);
v_stop_boxed_2321_ = lean_unbox_usize(v_stop_2318_);
lean_dec(v_stop_2318_);
v_res_2322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(v_as_2316_, v_i_boxed_2320_, v_stop_boxed_2321_, v_b_2319_);
lean_dec_ref(v_as_2316_);
return v_res_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(lean_object* v_as_2323_, size_t v_i_2324_, size_t v_stop_2325_, lean_object* v_b_2326_){
_start:
{
lean_object* v___y_2328_; uint8_t v___x_2332_; 
v___x_2332_ = lean_usize_dec_eq(v_i_2324_, v_stop_2325_);
if (v___x_2332_ == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2333_ = lean_array_uget_borrowed(v_as_2323_, v_i_2324_);
v___x_2334_ = lean_unsigned_to_nat(0u);
v___x_2335_ = lean_array_get_size(v___x_2333_);
v___x_2336_ = lean_nat_dec_lt(v___x_2334_, v___x_2335_);
if (v___x_2336_ == 0)
{
v___y_2328_ = v_b_2326_;
goto v___jp_2327_;
}
else
{
size_t v___x_2337_; size_t v___x_2338_; lean_object* v___x_2339_; 
v___x_2337_ = ((size_t)0ULL);
v___x_2338_ = lean_usize_of_nat(v___x_2335_);
v___x_2339_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__0(v___x_2333_, v___x_2337_, v___x_2338_, v_b_2326_);
v___y_2328_ = v___x_2339_;
goto v___jp_2327_;
}
}
else
{
return v_b_2326_;
}
v___jp_2327_:
{
size_t v___x_2329_; size_t v___x_2330_; 
v___x_2329_ = ((size_t)1ULL);
v___x_2330_ = lean_usize_add(v_i_2324_, v___x_2329_);
v_i_2324_ = v___x_2330_;
v_b_2326_ = v___y_2328_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1___boxed(lean_object* v_as_2340_, lean_object* v_i_2341_, lean_object* v_stop_2342_, lean_object* v_b_2343_){
_start:
{
size_t v_i_boxed_2344_; size_t v_stop_boxed_2345_; lean_object* v_res_2346_; 
v_i_boxed_2344_ = lean_unbox_usize(v_i_2341_);
lean_dec(v_i_2341_);
v_stop_boxed_2345_ = lean_unbox_usize(v_stop_2342_);
lean_dec(v_stop_2342_);
v_res_2346_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(v_as_2340_, v_i_boxed_2344_, v_stop_boxed_2345_, v_b_2343_);
lean_dec_ref(v_as_2340_);
return v_res_2346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(lean_object* v_init_2347_, lean_object* v_es_2348_){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; uint8_t v___x_2351_; 
v___x_2349_ = lean_unsigned_to_nat(0u);
v___x_2350_ = lean_array_get_size(v_es_2348_);
v___x_2351_ = lean_nat_dec_lt(v___x_2349_, v___x_2350_);
if (v___x_2351_ == 0)
{
return v_init_2347_;
}
else
{
size_t v___x_2352_; size_t v___x_2353_; lean_object* v___x_2354_; 
v___x_2352_ = ((size_t)0ULL);
v___x_2353_ = lean_usize_of_nat(v___x_2350_);
v___x_2354_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries_spec__1(v_es_2348_, v___x_2352_, v___x_2353_, v_init_2347_);
return v___x_2354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries___boxed(lean_object* v_init_2355_, lean_object* v_es_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(v_init_2355_, v_es_2356_);
lean_dec_ref(v_es_2356_);
return v_res_2357_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_2358_, lean_object* v_x_2359_){
_start:
{
if (!lean_is_scalar(v_x_2359_))
{
lean_object* v_k_2360_; lean_object* v_v_2361_; lean_object* v_l_2362_; lean_object* v_r_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v_k_2360_ = lean_ctor_get(v_x_2359_, 1);
v_v_2361_ = lean_ctor_get(v_x_2359_, 2);
v_l_2362_ = lean_ctor_get(v_x_2359_, 3);
v_r_2363_ = lean_ctor_get(v_x_2359_, 4);
v___x_2364_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2358_, v_l_2362_);
lean_inc(v_v_2361_);
lean_inc(v_k_2360_);
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v_k_2360_);
lean_ctor_set(v___x_2365_, 1, v_v_2361_);
v___x_2366_ = lean_array_push(v___x_2364_, v___x_2365_);
v_init_2358_ = v___x_2366_;
v_x_2359_ = v_r_2363_;
goto _start;
}
else
{
return v_init_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_2368_, lean_object* v_x_2369_){
_start:
{
lean_object* v_res_2370_; 
v_res_2370_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2368_, v_x_2369_);
lean_dec(v_x_2369_);
return v_res_2370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_s_2373_){
_start:
{
lean_object* v_current_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
v_current_2374_ = lean_ctor_get(v_s_2373_, 1);
v___x_2375_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
v___x_2376_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v___x_2375_, v_current_2374_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_s_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_s_2377_);
lean_dec_ref(v_s_2377_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_x_2379_){
_start:
{
lean_object* v___x_2380_; 
v___x_2380_ = lean_box(0);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_x_2381_){
_start:
{
lean_object* v_res_2382_; 
v_res_2382_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_x_2381_);
lean_dec_ref(v_x_2381_);
return v_res_2382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_x_2383_, lean_object* v_s_2384_){
_start:
{
lean_object* v_current_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; 
v_current_2385_ = lean_ctor_get(v_s_2384_, 1);
v___x_2386_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0___closed__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
v___x_2387_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v___x_2386_, v_current_2385_);
lean_inc_ref_n(v___x_2387_, 2);
v___x_2388_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2387_);
lean_ctor_set(v___x_2388_, 1, v___x_2387_);
lean_ctor_set(v___x_2388_, 2, v___x_2387_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_x_2389_, lean_object* v_s_2390_){
_start:
{
lean_object* v_res_2391_; 
v_res_2391_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v_x_2389_, v_s_2390_);
lean_dec_ref(v_s_2390_);
lean_dec_ref(v_x_2389_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v_s_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v_fst_2394_; lean_object* v_snd_2395_; lean_object* v_imported_2396_; lean_object* v_current_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2405_; 
v_fst_2394_ = lean_ctor_get(v_x_2393_, 0);
lean_inc(v_fst_2394_);
v_snd_2395_ = lean_ctor_get(v_x_2393_, 1);
lean_inc(v_snd_2395_);
lean_dec_ref(v_x_2393_);
v_imported_2396_ = lean_ctor_get(v_s_2392_, 0);
v_current_2397_ = lean_ctor_get(v_s_2392_, 1);
v_isSharedCheck_2405_ = !lean_is_exclusive(v_s_2392_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2399_ = v_s_2392_;
v_isShared_2400_ = v_isSharedCheck_2405_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_current_2397_);
lean_inc(v_imported_2396_);
lean_dec(v_s_2392_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2405_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
lean_object* v___x_2401_; lean_object* v___x_2403_; 
v___x_2401_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2394_, v_snd_2395_, v_current_2397_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 1, v___x_2401_);
v___x_2403_ = v___x_2399_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v_imported_2396_);
lean_ctor_set(v_reuseFailAlloc_2404_, 1, v___x_2401_);
v___x_2403_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
return v___x_2403_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v___x_2406_, lean_object* v_es_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_inc(v___x_2406_);
v___x_2410_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_foldEntries(v___x_2406_, v_es_2407_);
v___x_2411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
lean_ctor_set(v___x_2411_, 1, v___x_2406_);
v___x_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v___x_2413_, lean_object* v_es_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v___x_2413_, v_es_2414_, v___y_2415_);
lean_dec_ref(v___y_2415_);
lean_dec_ref(v_es_2414_);
return v_res_2417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(lean_object* v___x_2418_){
_start:
{
lean_object* v___x_2420_; 
v___x_2420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2418_);
return v___x_2420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v___x_2421_, lean_object* v___y_2422_){
_start:
{
lean_object* v_res_2423_; 
v_res_2423_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(v___x_2421_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2453_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__11_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_));
v___x_2454_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2453_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed(lean_object* v_a_2455_){
_start:
{
lean_object* v_res_2456_; 
v_res_2456_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_();
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0(lean_object* v_init_2457_, lean_object* v_t_2458_){
_start:
{
lean_object* v___x_2459_; 
v___x_2459_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0_spec__0(v_init_2457_, v_t_2458_);
return v___x_2459_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_2460_, lean_object* v_t_2461_){
_start:
{
lean_object* v_res_2462_; 
v_res_2462_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2__spec__0(v_init_2460_, v_t_2461_);
lean_dec(v_t_2461_);
return v_res_2462_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___closed__3_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_));
v___x_2483_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2____boxed(lean_object* v_a_2484_){
_start:
{
lean_object* v_res_2485_; 
v_res_2485_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_();
return v_res_2485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2487_ = lean_box(1);
v___x_2488_ = lean_st_mk_ref(v___x_2487_);
v___x_2489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2____boxed(lean_object* v_a_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_();
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2493_ = lean_box(1);
v___x_2494_ = lean_st_mk_ref(v___x_2493_);
v___x_2495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2494_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2____boxed(lean_object* v_a_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_();
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer(lean_object* v_type_2498_, lean_object* v_r_2499_){
_start:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2501_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
v___x_2502_ = lean_st_ref_take(v___x_2501_);
v___x_2503_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_type_2498_, v_r_2499_, v___x_2502_);
v___x_2504_ = lean_st_ref_put(v___x_2501_, v___x_2503_);
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
return v___x_2505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinInlineMdRenderer___boxed(lean_object* v_type_2506_, lean_object* v_r_2507_, lean_object* v_a_2508_){
_start:
{
lean_object* v_res_2509_; 
v_res_2509_ = l_Lean_Doc_addBuiltinInlineMdRenderer(v_type_2506_, v_r_2507_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinBlockMdRenderer(lean_object* v_type_2510_, lean_object* v_r_2511_){
_start:
{
lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; 
v___x_2513_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
v___x_2514_ = lean_st_ref_take(v___x_2513_);
v___x_2515_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_type_2510_, v_r_2511_, v___x_2514_);
v___x_2516_ = lean_st_ref_put(v___x_2513_, v___x_2515_);
v___x_2517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2516_);
return v___x_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_addBuiltinBlockMdRenderer___boxed(lean_object* v_type_2518_, lean_object* v_r_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Lean_Doc_addBuiltinBlockMdRenderer(v_type_2518_, v_r_2519_);
return v_res_2521_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2522_; 
v___x_2522_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2522_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_2524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
return v___x_2524_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2525_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_2526_ = lean_unsigned_to_nat(0u);
v___x_2527_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2526_);
lean_ctor_set(v___x_2527_, 1, v___x_2526_);
lean_ctor_set(v___x_2527_, 2, v___x_2526_);
lean_ctor_set(v___x_2527_, 3, v___x_2526_);
lean_ctor_set(v___x_2527_, 4, v___x_2525_);
lean_ctor_set(v___x_2527_, 5, v___x_2525_);
lean_ctor_set(v___x_2527_, 6, v___x_2525_);
lean_ctor_set(v___x_2527_, 7, v___x_2525_);
lean_ctor_set(v___x_2527_, 8, v___x_2525_);
lean_ctor_set(v___x_2527_, 9, v___x_2525_);
lean_ctor_set(v___x_2527_, 10, v___x_2525_);
return v___x_2527_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2528_ = lean_unsigned_to_nat(32u);
v___x_2529_ = lean_mk_empty_array_with_capacity(v___x_2528_);
v___x_2530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
return v___x_2530_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2531_ = ((size_t)5ULL);
v___x_2532_ = lean_unsigned_to_nat(0u);
v___x_2533_ = lean_unsigned_to_nat(32u);
v___x_2534_ = lean_mk_empty_array_with_capacity(v___x_2533_);
v___x_2535_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_2536_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
lean_ctor_set(v___x_2536_, 1, v___x_2534_);
lean_ctor_set(v___x_2536_, 2, v___x_2532_);
lean_ctor_set(v___x_2536_, 3, v___x_2532_);
lean_ctor_set_usize(v___x_2536_, 4, v___x_2531_);
return v___x_2536_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2537_ = lean_box(1);
v___x_2538_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_2539_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_2540_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2539_);
lean_ctor_set(v___x_2540_, 1, v___x_2538_);
lean_ctor_set(v___x_2540_, 2, v___x_2537_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_){
_start:
{
lean_object* v___x_2545_; lean_object* v_toCold_2546_; lean_object* v_env_2547_; lean_object* v_options_2548_; uint8_t v___x_2549_; lean_object* v_env_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2545_ = lean_st_ref_get(v___y_2543_);
v_toCold_2546_ = lean_ctor_get(v___y_2542_, 0);
v_env_2547_ = lean_ctor_get(v___x_2545_, 0);
lean_inc_ref(v_env_2547_);
lean_dec(v___x_2545_);
v_options_2548_ = lean_ctor_get(v_toCold_2546_, 2);
v___x_2549_ = 0;
v_env_2550_ = l_Lean_Environment_setRecordingDeps(v_env_2547_, v___x_2549_);
v___x_2551_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_2552_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_2548_);
v___x_2553_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2553_, 0, v_env_2550_);
lean_ctor_set(v___x_2553_, 1, v___x_2551_);
lean_ctor_set(v___x_2553_, 2, v___x_2552_);
lean_ctor_set(v___x_2553_, 3, v_options_2548_);
v___x_2554_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2553_);
lean_ctor_set(v___x_2554_, 1, v_msgData_2541_);
v___x_2555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2554_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v_res_2560_; 
v_res_2560_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(v_msgData_2556_, v___y_2557_, v___y_2558_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
return v_res_2560_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
lean_object* v_ref_2565_; lean_object* v___x_2566_; lean_object* v_a_2567_; lean_object* v___x_2569_; uint8_t v_isShared_2570_; uint8_t v_isSharedCheck_2575_; 
v_ref_2565_ = lean_ctor_get(v___y_2562_, 2);
v___x_2566_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_2561_, v___y_2562_, v___y_2563_);
v_a_2567_ = lean_ctor_get(v___x_2566_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2566_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2569_ = v___x_2566_;
v_isShared_2570_ = v_isSharedCheck_2575_;
goto v_resetjp_2568_;
}
else
{
lean_inc(v_a_2567_);
lean_dec(v___x_2566_);
v___x_2569_ = lean_box(0);
v_isShared_2570_ = v_isSharedCheck_2575_;
goto v_resetjp_2568_;
}
v_resetjp_2568_:
{
lean_object* v___x_2571_; lean_object* v___x_2573_; 
lean_inc(v_ref_2565_);
v___x_2571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2571_, 0, v_ref_2565_);
lean_ctor_set(v___x_2571_, 1, v_a_2567_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set_tag(v___x_2569_, 1);
lean_ctor_set(v___x_2569_, 0, v___x_2571_);
v___x_2573_ = v___x_2569_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v___x_2571_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
return v___x_2573_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v_res_2580_; 
v_res_2580_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_2576_, v___y_2577_, v___y_2578_);
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
return v_res_2580_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(lean_object* v_x_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_){
_start:
{
if (lean_ptr_tag(v_x_2581_) == 0)
{
lean_object* v_a_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v_a_2585_ = lean_ctor_get(v_x_2581_, 0);
lean_inc(v_a_2585_);
lean_dec_ref_known(v_x_2581_, 1);
v___x_2586_ = l_Lean_stringToMessageData(v_a_2585_);
v___x_2587_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v___x_2586_, v___y_2582_, v___y_2583_);
return v___x_2587_;
}
else
{
lean_object* v_a_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2595_; 
v_a_2588_ = lean_ctor_get(v_x_2581_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v_x_2581_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2590_ = v_x_2581_;
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_a_2588_);
lean_dec(v_x_2581_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2593_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 0);
v___x_2593_ = v___x_2590_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v_a_2588_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg___boxed(lean_object* v_x_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v_x_2596_, v___y_2597_, v___y_2598_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
return v_res_2600_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2601_ = lean_box(0);
v___x_2602_ = l_Lean_Elab_abortCommandExceptionId;
v___x_2603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2602_);
lean_ctor_set(v___x_2603_, 1, v___x_2601_);
return v___x_2603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___closed__0);
v___x_2606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
return v_res_2608_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(lean_object* v_opts_2609_, lean_object* v_opt_2610_){
_start:
{
lean_object* v_name_2611_; lean_object* v_defValue_2612_; lean_object* v_map_2613_; lean_object* v___x_2614_; 
v_name_2611_ = lean_ctor_get(v_opt_2610_, 0);
v_defValue_2612_ = lean_ctor_get(v_opt_2610_, 1);
v_map_2613_ = lean_ctor_get(v_opts_2609_, 0);
v___x_2614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2613_, v_name_2611_);
if (!lean_is_scalar(v___x_2614_))
{
lean_object* v_val_2616_; 
v_val_2616_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_val_2616_);
lean_dec_ref_known(v___x_2614_, 1);
if (lean_obj_tag(v_val_2616_) == 1)
{
uint8_t v_v_2617_; 
v_v_2617_ = lean_ctor_get_uint8(v_val_2616_, 0);
lean_dec_ref_known(v_val_2616_, 0);
return v_v_2617_;
}
else
{
uint8_t v___x_2618_; 
lean_dec(v_val_2616_);
v___x_2618_ = lean_unbox(v_defValue_2612_);
return v___x_2618_;
}
}
else
{
uint8_t v___x_2615_; 
v___x_2615_ = lean_unbox(v_defValue_2612_);
return v___x_2615_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_2619_, lean_object* v_opt_2620_){
_start:
{
uint8_t v_res_2621_; lean_object* v_r_2622_; 
v_res_2621_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(v_opts_2619_, v_opt_2620_);
lean_dec_ref(v_opt_2620_);
lean_dec_ref(v_opts_2619_);
v_r_2622_ = lean_box(v_res_2621_);
return v_r_2622_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2624_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__0));
v___x_2625_ = l_Lean_stringToMessageData(v___x_2624_);
return v___x_2625_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2627_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__2));
v___x_2628_ = l_Lean_stringToMessageData(v___x_2627_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(lean_object* v_constName_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; uint8_t v___x_2635_; 
v___x_2633_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2630_);
v___x_2634_ = l_Lean_meta_restrict;
v___x_2635_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__3(v___x_2633_, v___x_2634_);
lean_dec_ref(v___x_2633_);
if (v___x_2635_ == 0)
{
lean_object* v___x_2636_; 
lean_dec(v_constName_2629_);
v___x_2636_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_2636_;
}
else
{
lean_object* v___x_2637_; uint8_t v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v_a_2644_; lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2651_; 
v___x_2637_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__1);
v___x_2638_ = 0;
v___x_2639_ = l_Lean_MessageData_ofConstName(v_constName_2629_, v___x_2638_);
v___x_2640_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2637_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
v___x_2641_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___closed__3);
v___x_2642_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2640_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v___x_2642_, v___y_2630_, v___y_2631_);
v_a_2644_ = lean_ctor_get(v___x_2643_, 0);
v_isSharedCheck_2651_ = !lean_is_exclusive(v___x_2643_);
if (v_isSharedCheck_2651_ == 0)
{
v___x_2646_ = v___x_2643_;
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
else
{
lean_inc(v_a_2644_);
lean_dec(v___x_2643_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v___x_2649_; 
if (v_isShared_2647_ == 0)
{
v___x_2649_ = v___x_2646_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v_a_2644_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg___boxed(lean_object* v_constName_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
lean_object* v_res_2656_; 
v_res_2656_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2652_, v___y_2653_, v___y_2654_);
lean_dec(v___y_2654_);
lean_dec_ref(v___y_2653_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(lean_object* v_constName_2657_, uint8_t v_checkMeta_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_){
_start:
{
lean_object* v___x_2662_; lean_object* v_env_2663_; uint8_t v___x_2664_; 
v___x_2662_ = lean_st_ref_get(v___y_2660_);
v_env_2663_ = lean_ctor_get(v___x_2662_, 0);
lean_inc_ref(v_env_2663_);
lean_dec(v___x_2662_);
v___x_2664_ = lean_has_compile_error(v_env_2663_, v_constName_2657_);
lean_dec_ref(v_env_2663_);
if (v___x_2664_ == 0)
{
lean_object* v___x_2665_; lean_object* v_env_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2665_ = lean_st_ref_get(v___y_2660_);
v_env_2666_ = lean_ctor_get(v___x_2665_, 0);
lean_inc_ref(v_env_2666_);
lean_dec(v___x_2665_);
v___x_2667_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2659_);
v___x_2668_ = l_Lean_Environment_evalConst___redArg(v_env_2666_, v___x_2667_, v_constName_2657_, v_checkMeta_2658_);
lean_dec(v_constName_2657_);
lean_dec_ref(v___x_2667_);
lean_dec_ref(v_env_2666_);
v___x_2669_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v___x_2668_, v___y_2659_, v___y_2660_);
return v___x_2669_;
}
else
{
lean_object* v___x_2670_; 
lean_inc(v_constName_2657_);
v___x_2670_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2657_, v___y_2659_, v___y_2660_);
if (lean_ptr_tag(v___x_2670_) == 0)
{
lean_object* v___x_2671_; lean_object* v_env_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; 
lean_dec_ref_known(v___x_2670_, 1);
v___x_2671_ = lean_st_ref_get(v___y_2660_);
v_env_2672_ = lean_ctor_get(v___x_2671_, 0);
lean_inc_ref(v_env_2672_);
lean_dec(v___x_2671_);
v___x_2673_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2659_);
v___x_2674_ = l_Lean_Environment_evalConst___redArg(v_env_2672_, v___x_2673_, v_constName_2657_, v_checkMeta_2658_);
lean_dec(v_constName_2657_);
lean_dec_ref(v___x_2673_);
lean_dec_ref(v_env_2672_);
v___x_2675_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v___x_2674_, v___y_2659_, v___y_2660_);
return v___x_2675_;
}
else
{
lean_object* v_a_2676_; lean_object* v___x_2678_; uint8_t v_isShared_2679_; uint8_t v_isSharedCheck_2683_; 
lean_dec(v_constName_2657_);
v_a_2676_ = lean_ctor_get(v___x_2670_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2670_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2678_ = v___x_2670_;
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
else
{
lean_inc(v_a_2676_);
lean_dec(v___x_2670_);
v___x_2678_ = lean_box(0);
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
v_resetjp_2677_:
{
lean_object* v___x_2681_; 
if (v_isShared_2679_ == 0)
{
v___x_2681_ = v___x_2678_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_a_2676_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg___boxed(lean_object* v_constName_2684_, lean_object* v_checkMeta_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
uint8_t v_checkMeta_boxed_2689_; lean_object* v_res_2690_; 
v_checkMeta_boxed_2689_ = lean_unbox(v_checkMeta_2685_);
v_res_2690_ = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_constName_2684_, v_checkMeta_boxed_2689_, v___y_2686_, v___y_2687_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
return v_res_2690_;
}
}
static lean_object* _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0(void){
_start:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2691_ = ((lean_object*)(l_Lean_Doc_instInhabitedMdRendererState_default));
v___x_2692_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2691_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(lean_object* v_type_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_){
_start:
{
lean_object* v___x_2697_; lean_object* v_val_2699_; lean_object* v_env_2719_; lean_object* v___x_2720_; lean_object* v_toEnvExtension_2721_; lean_object* v_asyncMode_2722_; lean_object* v___x_2723_; uint8_t v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v_state_2727_; lean_object* v_imported_2728_; lean_object* v_current_2729_; lean_object* v___x_2730_; 
v___x_2697_ = lean_st_ref_get(v_a_2695_);
v_env_2719_ = lean_ctor_get(v___x_2697_, 0);
lean_inc_ref(v_env_2719_);
lean_dec(v___x_2697_);
v___x_2720_ = l_Lean_Doc_docInlineMdExt;
v_toEnvExtension_2721_ = lean_ctor_get(v___x_2720_, 0);
v_asyncMode_2722_ = lean_ctor_get(v_toEnvExtension_2721_, 2);
v___x_2723_ = lean_box(0);
v___x_2724_ = 0;
v___x_2725_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0);
v___x_2726_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2725_, v_toEnvExtension_2721_, v_env_2719_, v_asyncMode_2722_, v___x_2723_, v___x_2724_);
lean_dec_ref(v_env_2719_);
v_state_2727_ = lean_ctor_get(v___x_2726_, 1);
lean_inc(v_state_2727_);
lean_dec(v___x_2726_);
v_imported_2728_ = lean_ctor_get(v_state_2727_, 0);
lean_inc(v_imported_2728_);
v_current_2729_ = lean_ctor_get(v_state_2727_, 1);
lean_inc(v_current_2729_);
lean_dec(v_state_2727_);
v___x_2730_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_current_2729_, v_type_2693_);
lean_dec(v_current_2729_);
if (!lean_is_scalar(v___x_2730_))
{
lean_object* v_val_2737_; 
lean_dec(v_imported_2728_);
v_val_2737_ = lean_ctor_get(v___x_2730_, 0);
lean_inc(v_val_2737_);
lean_dec_ref_known(v___x_2730_, 1);
v_val_2699_ = v_val_2737_;
goto v___jp_2698_;
}
else
{
lean_object* v___x_2731_; 
v___x_2731_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_imported_2728_, v_type_2693_);
lean_dec(v_imported_2728_);
if (!lean_is_scalar(v___x_2731_))
{
lean_object* v_val_2736_; 
v_val_2736_ = lean_ctor_get(v___x_2731_, 0);
lean_inc(v_val_2736_);
lean_dec_ref_known(v___x_2731_, 1);
v_val_2699_ = v_val_2736_;
goto v___jp_2698_;
}
else
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2732_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers;
v___x_2733_ = lean_st_ref_get(v___x_2732_);
v___x_2734_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2733_, v_type_2693_);
lean_dec(v___x_2733_);
v___x_2735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
return v___x_2735_;
}
}
v___jp_2698_:
{
uint8_t v___x_2700_; lean_object* v___x_2701_; 
v___x_2700_ = 1;
v___x_2701_ = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_val_2699_, v___x_2700_, v_a_2694_, v_a_2695_);
if (lean_ptr_tag(v___x_2701_) == 0)
{
lean_object* v_a_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2710_; 
v_a_2702_ = lean_ctor_get(v___x_2701_, 0);
v_isSharedCheck_2710_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2710_ == 0)
{
v___x_2704_ = v___x_2701_;
v_isShared_2705_ = v_isSharedCheck_2710_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_a_2702_);
lean_dec(v___x_2701_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2710_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2706_, 0, v_a_2702_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 0, v___x_2706_);
v___x_2708_ = v___x_2704_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
}
}
}
else
{
lean_object* v_a_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2718_; 
v_a_2711_ = lean_ctor_get(v___x_2701_, 0);
v_isSharedCheck_2718_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2718_ == 0)
{
v___x_2713_ = v___x_2701_;
v_isShared_2714_ = v_isSharedCheck_2718_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_a_2711_);
lean_dec(v___x_2701_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2718_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
lean_object* v___x_2716_; 
if (v_isShared_2714_ == 0)
{
v___x_2716_ = v___x_2713_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_a_2711_);
v___x_2716_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
return v___x_2716_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___boxed(lean_object* v_type_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
lean_object* v_res_2742_; 
v_res_2742_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v_type_2738_, v_a_2739_, v_a_2740_);
lean_dec(v_a_2740_);
lean_dec_ref(v_a_2739_);
lean_dec(v_type_2738_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(lean_object* v_00_u03b1_2743_, lean_object* v_constName_2744_, uint8_t v_checkMeta_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_){
_start:
{
lean_object* v___x_2749_; 
v___x_2749_ = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_constName_2744_, v_checkMeta_2745_, v___y_2746_, v___y_2747_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___boxed(lean_object* v_00_u03b1_2750_, lean_object* v_constName_2751_, lean_object* v_checkMeta_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_){
_start:
{
uint8_t v_checkMeta_boxed_2756_; lean_object* v_res_2757_; 
v_checkMeta_boxed_2756_ = lean_unbox(v_checkMeta_2752_);
v_res_2757_ = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0(v_00_u03b1_2750_, v_constName_2751_, v_checkMeta_boxed_2756_, v___y_2753_, v___y_2754_);
lean_dec(v___y_2754_);
lean_dec_ref(v___y_2753_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(lean_object* v_00_u03b1_2758_, lean_object* v_x_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
lean_object* v___x_2763_; 
v___x_2763_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___redArg(v_x_2759_, v___y_2760_, v___y_2761_);
return v___x_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2764_, lean_object* v_x_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0(v_00_u03b1_2764_, v_x_2765_, v___y_2766_, v___y_2767_);
lean_dec(v___y_2767_);
lean_dec_ref(v___y_2766_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_){
_start:
{
lean_object* v___x_2774_; 
v___x_2774_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1_spec__4(v_00_u03b1_2775_, v___y_2776_, v___y_2777_);
lean_dec(v___y_2777_);
lean_dec_ref(v___y_2776_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(lean_object* v_00_u03b1_2780_, lean_object* v_constName_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___redArg(v_constName_2781_, v___y_2782_, v___y_2783_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2786_, lean_object* v_constName_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_){
_start:
{
lean_object* v_res_2791_; 
v_res_2791_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__1(v_00_u03b1_2786_, v_constName_2787_, v___y_2788_, v___y_2789_);
lean_dec(v___y_2789_);
lean_dec_ref(v___y_2788_);
return v_res_2791_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2792_, lean_object* v_msg_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
lean_object* v___x_2797_; 
v___x_2797_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_2793_, v___y_2794_, v___y_2795_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2798_, lean_object* v_msg_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_){
_start:
{
lean_object* v_res_2803_; 
v_res_2803_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1(v_00_u03b1_2798_, v_msg_2799_, v___y_2800_, v___y_2801_);
lean_dec(v___y_2801_);
lean_dec_ref(v___y_2800_);
return v_res_2803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(lean_object* v_typeName_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v___x_2808_; lean_object* v_val_2810_; lean_object* v_env_2830_; lean_object* v___x_2831_; lean_object* v_toEnvExtension_2832_; lean_object* v_asyncMode_2833_; lean_object* v___x_2834_; uint8_t v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v_state_2838_; lean_object* v_imported_2839_; lean_object* v_current_2840_; lean_object* v___x_2841_; 
v___x_2808_ = lean_st_ref_get(v_a_2806_);
v_env_2830_ = lean_ctor_get(v___x_2808_, 0);
lean_inc_ref(v_env_2830_);
lean_dec(v___x_2808_);
v___x_2831_ = l_Lean_Doc_docBlockMdExt;
v_toEnvExtension_2832_ = lean_ctor_get(v___x_2831_, 0);
v_asyncMode_2833_ = lean_ctor_get(v_toEnvExtension_2832_, 2);
v___x_2834_ = lean_box(0);
v___x_2835_ = 0;
v___x_2836_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe___closed__0);
v___x_2837_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2836_, v_toEnvExtension_2832_, v_env_2830_, v_asyncMode_2833_, v___x_2834_, v___x_2835_);
lean_dec_ref(v_env_2830_);
v_state_2838_ = lean_ctor_get(v___x_2837_, 1);
lean_inc(v_state_2838_);
lean_dec(v___x_2837_);
v_imported_2839_ = lean_ctor_get(v_state_2838_, 0);
lean_inc(v_imported_2839_);
v_current_2840_ = lean_ctor_get(v_state_2838_, 1);
lean_inc(v_current_2840_);
lean_dec(v_state_2838_);
v___x_2841_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_current_2840_, v_typeName_2804_);
lean_dec(v_current_2840_);
if (!lean_is_scalar(v___x_2841_))
{
lean_object* v_val_2848_; 
lean_dec(v_imported_2839_);
v_val_2848_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_val_2848_);
lean_dec_ref_known(v___x_2841_, 1);
v_val_2810_ = v_val_2848_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2842_; 
v___x_2842_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_imported_2839_, v_typeName_2804_);
lean_dec(v_imported_2839_);
if (!lean_is_scalar(v___x_2842_))
{
lean_object* v_val_2847_; 
v_val_2847_ = lean_ctor_get(v___x_2842_, 0);
lean_inc(v_val_2847_);
lean_dec_ref_known(v___x_2842_, 1);
v_val_2810_ = v_val_2847_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2843_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers;
v___x_2844_ = lean_st_ref_get(v___x_2843_);
v___x_2845_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2844_, v_typeName_2804_);
lean_dec(v___x_2844_);
v___x_2846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2845_);
return v___x_2846_;
}
}
v___jp_2809_:
{
uint8_t v___x_2811_; lean_object* v___x_2812_; 
v___x_2811_ = 1;
v___x_2812_ = l_Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0___redArg(v_val_2810_, v___x_2811_, v_a_2805_, v_a_2806_);
if (lean_ptr_tag(v___x_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2821_; 
v_a_2813_ = lean_ctor_get(v___x_2812_, 0);
v_isSharedCheck_2821_ = !lean_is_exclusive(v___x_2812_);
if (v_isSharedCheck_2821_ == 0)
{
v___x_2815_ = v___x_2812_;
v_isShared_2816_ = v_isSharedCheck_2821_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_a_2813_);
lean_dec(v___x_2812_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2821_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v___x_2817_; lean_object* v___x_2819_; 
v___x_2817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2817_, 0, v_a_2813_);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 0, v___x_2817_);
v___x_2819_ = v___x_2815_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2817_);
v___x_2819_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
return v___x_2819_;
}
}
}
else
{
lean_object* v_a_2822_; lean_object* v___x_2824_; uint8_t v_isShared_2825_; uint8_t v_isSharedCheck_2829_; 
v_a_2822_ = lean_ctor_get(v___x_2812_, 0);
v_isSharedCheck_2829_ = !lean_is_exclusive(v___x_2812_);
if (v_isSharedCheck_2829_ == 0)
{
v___x_2824_ = v___x_2812_;
v_isShared_2825_ = v_isSharedCheck_2829_;
goto v_resetjp_2823_;
}
else
{
lean_inc(v_a_2822_);
lean_dec(v___x_2812_);
v___x_2824_ = lean_box(0);
v_isShared_2825_ = v_isSharedCheck_2829_;
goto v_resetjp_2823_;
}
v_resetjp_2823_:
{
lean_object* v___x_2827_; 
if (v_isShared_2825_ == 0)
{
v___x_2827_ = v___x_2824_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v_a_2822_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe___boxed(lean_object* v_typeName_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_){
_start:
{
lean_object* v_res_2853_; 
v_res_2853_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v_typeName_2849_, v_a_2850_, v_a_2851_);
lean_dec(v_a_2851_);
lean_dec_ref(v_a_2850_);
lean_dec(v_typeName_2849_);
return v_res_2853_;
}
}
static lean_object* _init_l_Lean_Doc_mdRendererHeartbeats(void){
_start:
{
lean_object* v___x_2854_; 
v___x_2854_ = lean_unsigned_to_nat(200000u);
return v___x_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg(lean_object* v_x_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_){
_start:
{
lean_object* v___x_2860_; lean_object* v_toCold_2861_; lean_object* v_currRecDepth_2862_; lean_object* v_ref_2863_; uint16_t v_optionFlags_2864_; uint8_t v_suppressElabErrors_2865_; uint8_t v_checkDeprecated_2866_; uint8_t v_isRecordingDeps_2867_; lean_object* v_fileName_2868_; lean_object* v_fileMap_2869_; lean_object* v_options_2870_; lean_object* v_maxRecDepth_2871_; lean_object* v_currNamespace_2872_; lean_object* v_openDecls_2873_; lean_object* v_quotContext_2874_; lean_object* v_currMacroScope_2875_; lean_object* v_cancelTk_x3f_2876_; lean_object* v_inheritedTraceOptions_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2860_ = lean_io_get_num_heartbeats();
v_toCold_2861_ = lean_ctor_get(v_a_2857_, 0);
v_currRecDepth_2862_ = lean_ctor_get(v_a_2857_, 1);
v_ref_2863_ = lean_ctor_get(v_a_2857_, 2);
v_optionFlags_2864_ = lean_ctor_get_uint16(v_a_2857_, sizeof(void*)*3);
v_suppressElabErrors_2865_ = lean_ctor_get_uint8(v_a_2857_, sizeof(void*)*3 + 2);
v_checkDeprecated_2866_ = lean_ctor_get_uint8(v_a_2857_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2867_ = lean_ctor_get_uint8(v_a_2857_, sizeof(void*)*3 + 4);
v_fileName_2868_ = lean_ctor_get(v_toCold_2861_, 0);
v_fileMap_2869_ = lean_ctor_get(v_toCold_2861_, 1);
v_options_2870_ = lean_ctor_get(v_toCold_2861_, 2);
v_maxRecDepth_2871_ = lean_ctor_get(v_toCold_2861_, 3);
v_currNamespace_2872_ = lean_ctor_get(v_toCold_2861_, 4);
v_openDecls_2873_ = lean_ctor_get(v_toCold_2861_, 5);
v_quotContext_2874_ = lean_ctor_get(v_toCold_2861_, 8);
v_currMacroScope_2875_ = lean_ctor_get(v_toCold_2861_, 9);
v_cancelTk_x3f_2876_ = lean_ctor_get(v_toCold_2861_, 10);
v_inheritedTraceOptions_2877_ = lean_ctor_get(v_toCold_2861_, 11);
v___x_2878_ = lean_unsigned_to_nat(200000u);
lean_inc_ref(v_inheritedTraceOptions_2877_);
lean_inc(v_cancelTk_x3f_2876_);
lean_inc(v_currMacroScope_2875_);
lean_inc(v_quotContext_2874_);
lean_inc(v_openDecls_2873_);
lean_inc(v_currNamespace_2872_);
lean_inc(v_maxRecDepth_2871_);
lean_inc_ref(v_options_2870_);
lean_inc_ref(v_fileMap_2869_);
lean_inc_ref(v_fileName_2868_);
v___x_2879_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2879_, 0, v_fileName_2868_);
lean_ctor_set(v___x_2879_, 1, v_fileMap_2869_);
lean_ctor_set(v___x_2879_, 2, v_options_2870_);
lean_ctor_set(v___x_2879_, 3, v_maxRecDepth_2871_);
lean_ctor_set(v___x_2879_, 4, v_currNamespace_2872_);
lean_ctor_set(v___x_2879_, 5, v_openDecls_2873_);
lean_ctor_set(v___x_2879_, 6, v___x_2860_);
lean_ctor_set(v___x_2879_, 7, v___x_2878_);
lean_ctor_set(v___x_2879_, 8, v_quotContext_2874_);
lean_ctor_set(v___x_2879_, 9, v_currMacroScope_2875_);
lean_ctor_set(v___x_2879_, 10, v_cancelTk_x3f_2876_);
lean_ctor_set(v___x_2879_, 11, v_inheritedTraceOptions_2877_);
lean_inc(v_ref_2863_);
lean_inc(v_currRecDepth_2862_);
v___x_2880_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2880_, 0, v___x_2879_);
lean_ctor_set(v___x_2880_, 1, v_currRecDepth_2862_);
lean_ctor_set(v___x_2880_, 2, v_ref_2863_);
lean_ctor_set_uint16(v___x_2880_, sizeof(void*)*3, v_optionFlags_2864_);
lean_ctor_set_uint8(v___x_2880_, sizeof(void*)*3 + 2, v_suppressElabErrors_2865_);
lean_ctor_set_uint8(v___x_2880_, sizeof(void*)*3 + 3, v_checkDeprecated_2866_);
lean_ctor_set_uint8(v___x_2880_, sizeof(void*)*3 + 4, v_isRecordingDeps_2867_);
lean_inc(v_a_2858_);
lean_inc(v_a_2856_);
v___x_2881_ = lean_apply_4(v_x_2855_, v_a_2856_, v___x_2880_, v_a_2858_, lean_box(0));
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___redArg___boxed(lean_object* v_x_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l_Lean_Doc_withMdRendererBudget___redArg(v_x_2882_, v_a_2883_, v_a_2884_, v_a_2885_);
lean_dec(v_a_2885_);
lean_dec_ref(v_a_2884_);
lean_dec(v_a_2883_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget(lean_object* v_00_u03b1_2888_, lean_object* v_x_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v___x_2894_; 
v___x_2894_ = l_Lean_Doc_withMdRendererBudget___redArg(v_x_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withMdRendererBudget___boxed(lean_object* v_00_u03b1_2895_, lean_object* v_x_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l_Lean_Doc_withMdRendererBudget(v_00_u03b1_2895_, v_x_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
lean_dec(v_a_2899_);
lean_dec_ref(v_a_2898_);
lean_dec(v_a_2897_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback(lean_object* v_fallback_2902_, lean_object* v_act_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_){
_start:
{
lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2908_ = lean_st_ref_get(v_a_2904_);
v___x_2909_ = l_Lean_Doc_withMdRendererBudget___redArg(v_act_2903_, v_a_2904_, v_a_2905_, v_a_2906_);
if (lean_ptr_tag(v___x_2909_) == 0)
{
lean_dec(v___x_2908_);
lean_dec_ref(v_fallback_2902_);
return v___x_2909_;
}
else
{
lean_object* v_a_2910_; uint8_t v___x_2911_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
v___x_2911_ = l_Lean_Exception_isInterrupt(v_a_2910_);
if (v___x_2911_ == 0)
{
lean_object* v___x_2912_; lean_object* v___x_2913_; 
lean_dec_ref_known(v___x_2909_, 1);
v___x_2912_ = lean_st_ref_swap(v_a_2904_, v___x_2908_);
lean_dec(v___x_2912_);
lean_inc(v_a_2906_);
lean_inc_ref(v_a_2905_);
lean_inc(v_a_2904_);
v___x_2913_ = lean_apply_4(v_fallback_2902_, v_a_2904_, v_a_2905_, v_a_2906_, lean_box(0));
return v___x_2913_;
}
else
{
lean_dec(v___x_2908_);
lean_dec_ref(v_fallback_2902_);
return v___x_2909_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_withRendererFallback___boxed(lean_object* v_fallback_2914_, lean_object* v_act_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_){
_start:
{
lean_object* v_res_2920_; 
v_res_2920_ = l_Lean_Doc_withRendererFallback(v_fallback_2914_, v_act_2915_, v_a_2916_, v_a_2917_, v_a_2918_);
lean_dec(v_a_2918_);
lean_dec_ref(v_a_2917_);
lean_dec(v_a_2916_);
return v_res_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0(lean_object* v_____do__lift_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_){
_start:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2926_ = l_Lean_Doc_joinInlines(v_____do__lift_2921_);
v___x_2927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed(lean_object* v_____do__lift_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
lean_object* v_res_2933_; 
v_res_2933_ = l_Lean_Doc_instMarkdownInlineElabInline___lam__0(v_____do__lift_2928_, v___y_2929_, v___y_2930_, v___y_2931_);
lean_dec(v___y_2931_);
lean_dec_ref(v___y_2930_);
lean_dec(v___y_2929_);
lean_dec_ref(v_____do__lift_2928_);
return v_res_2933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1(lean_object* v___x_2934_, lean_object* v___x_2935_, lean_object* v___f_2936_, lean_object* v_go_2937_, lean_object* v_container_2938_, lean_object* v_content_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_){
_start:
{
if (lean_ptr_tag(v_container_2938_) == 0)
{
lean_object* v_val_2944_; size_t v_sz_2945_; size_t v___x_2946_; lean_object* v___x_2947_; lean_object* v_fallback_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; 
v_val_2944_ = lean_ctor_get(v_container_2938_, 0);
lean_inc(v_val_2944_);
lean_dec_ref_known(v_container_2938_, 1);
v_sz_2945_ = lean_array_size(v_content_2939_);
v___x_2946_ = ((size_t)0ULL);
lean_inc_ref(v_content_2939_);
lean_inc_ref(v_go_2937_);
lean_inc_ref(v___x_2934_);
v___x_2947_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2934_, v_go_2937_, v_sz_2945_, v___x_2946_, v_content_2939_);
lean_inc_ref(v___f_2936_);
v_fallback_2948_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v_fallback_2948_, 0, lean_box(0));
lean_closure_set(v_fallback_2948_, 1, lean_box(0));
lean_closure_set(v_fallback_2948_, 2, v___x_2935_);
lean_closure_set(v_fallback_2948_, 3, lean_box(0));
lean_closure_set(v_fallback_2948_, 4, lean_box(0));
lean_closure_set(v_fallback_2948_, 5, v___x_2947_);
lean_closure_set(v_fallback_2948_, 6, v___f_2936_);
v___x_2949_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_2944_);
v___x_2950_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v___x_2949_, v___y_2941_, v___y_2942_);
lean_dec(v___x_2949_);
if (lean_ptr_tag(v___x_2950_) == 0)
{
lean_object* v_a_2951_; 
v_a_2951_ = lean_ctor_get(v___x_2950_, 0);
lean_inc(v_a_2951_);
lean_dec_ref_known(v___x_2950_, 1);
if (!lean_is_scalar(v_a_2951_))
{
lean_object* v_val_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; 
lean_dec_ref(v___f_2936_);
lean_dec_ref(v___x_2934_);
v_val_2964_ = lean_ctor_get(v_a_2951_, 0);
lean_inc(v_val_2964_);
lean_dec_ref_known(v_a_2951_, 1);
v___x_2965_ = lean_apply_3(v_val_2964_, v_go_2937_, v_val_2944_, v_content_2939_);
v___x_2966_ = l_Lean_Doc_withRendererFallback(v_fallback_2948_, v___x_2965_, v___y_2940_, v___y_2941_, v___y_2942_);
return v___x_2966_;
}
else
{
lean_object* v___x_449__overap_2952_; lean_object* v___x_2953_; 
lean_dec_ref(v_fallback_2948_);
lean_dec(v_val_2944_);
v___x_449__overap_2952_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2934_, v_go_2937_, v_sz_2945_, v___x_2946_, v_content_2939_);
lean_inc(v___y_2942_);
lean_inc_ref(v___y_2941_);
lean_inc(v___y_2940_);
v___x_2953_ = lean_apply_4(v___x_449__overap_2952_, v___y_2940_, v___y_2941_, v___y_2942_, lean_box(0));
if (lean_ptr_tag(v___x_2953_) == 0)
{
lean_object* v_a_2954_; lean_object* v___x_2955_; 
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_a_2954_);
lean_dec_ref_known(v___x_2953_, 1);
lean_inc(v___y_2942_);
lean_inc_ref(v___y_2941_);
lean_inc(v___y_2940_);
v___x_2955_ = lean_apply_5(v___f_2936_, v_a_2954_, v___y_2940_, v___y_2941_, v___y_2942_, lean_box(0));
return v___x_2955_;
}
else
{
lean_object* v_a_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_2963_; 
lean_dec_ref(v___f_2936_);
v_a_2956_ = lean_ctor_get(v___x_2953_, 0);
v_isSharedCheck_2963_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_2963_ == 0)
{
v___x_2958_ = v___x_2953_;
v_isShared_2959_ = v_isSharedCheck_2963_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_a_2956_);
lean_dec(v___x_2953_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_2963_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v___x_2961_; 
if (v_isShared_2959_ == 0)
{
v___x_2961_ = v___x_2958_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_2962_; 
v_reuseFailAlloc_2962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2962_, 0, v_a_2956_);
v___x_2961_ = v_reuseFailAlloc_2962_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
return v___x_2961_;
}
}
}
}
}
else
{
lean_object* v_a_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2974_; 
lean_dec_ref(v_fallback_2948_);
lean_dec(v_val_2944_);
lean_dec_ref(v_content_2939_);
lean_dec_ref(v_go_2937_);
lean_dec_ref(v___f_2936_);
lean_dec_ref(v___x_2934_);
v_a_2967_ = lean_ctor_get(v___x_2950_, 0);
v_isSharedCheck_2974_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_2974_ == 0)
{
v___x_2969_ = v___x_2950_;
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_a_2967_);
lean_dec(v___x_2950_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2972_; 
if (v_isShared_2970_ == 0)
{
v___x_2972_ = v___x_2969_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2973_; 
v_reuseFailAlloc_2973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2973_, 0, v_a_2967_);
v___x_2972_ = v_reuseFailAlloc_2973_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
return v___x_2972_;
}
}
}
}
else
{
size_t v_sz_2975_; size_t v___x_2976_; lean_object* v___x_464__overap_2977_; lean_object* v___x_2978_; 
lean_dec_ref_known(v_container_2938_, 1);
lean_dec_ref(v___f_2936_);
lean_dec_ref(v___x_2935_);
v_sz_2975_ = lean_array_size(v_content_2939_);
v___x_2976_ = ((size_t)0ULL);
v___x_464__overap_2977_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2934_, v_go_2937_, v_sz_2975_, v___x_2976_, v_content_2939_);
lean_inc(v___y_2942_);
lean_inc_ref(v___y_2941_);
lean_inc(v___y_2940_);
v___x_2978_ = lean_apply_4(v___x_464__overap_2977_, v___y_2940_, v___y_2941_, v___y_2942_, lean_box(0));
if (lean_ptr_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2987_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
v_isSharedCheck_2987_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2987_ == 0)
{
v___x_2981_ = v___x_2978_;
v_isShared_2982_ = v_isSharedCheck_2987_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_a_2979_);
lean_dec(v___x_2978_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2987_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v___x_2983_; lean_object* v___x_2985_; 
v___x_2983_ = l_Lean_Doc_joinInlines(v_a_2979_);
lean_dec(v_a_2979_);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v___x_2983_);
v___x_2985_ = v___x_2981_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2983_);
v___x_2985_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
return v___x_2985_;
}
}
}
else
{
lean_object* v_a_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_2995_; 
v_a_2988_ = lean_ctor_get(v___x_2978_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2990_ = v___x_2978_;
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_a_2988_);
lean_dec(v___x_2978_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2993_; 
if (v_isShared_2991_ == 0)
{
v___x_2993_ = v___x_2990_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_a_2988_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed(lean_object* v___x_2996_, lean_object* v___x_2997_, lean_object* v___f_2998_, lean_object* v_go_2999_, lean_object* v_container_3000_, lean_object* v_content_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_){
_start:
{
lean_object* v_res_3006_; 
v_res_3006_ = l_Lean_Doc_instMarkdownInlineElabInline___lam__1(v___x_2996_, v___x_2997_, v___f_2998_, v_go_2999_, v_container_3000_, v_content_3001_, v___y_3002_, v___y_3003_, v___y_3004_);
lean_dec(v___y_3004_);
lean_dec_ref(v___y_3003_);
lean_dec(v___y_3002_);
return v_res_3006_;
}
}
static lean_object* _init_l_Lean_Doc_instMarkdownInlineElabInline(void){
_start:
{
lean_object* v___x_3008_; lean_object* v_toApplicative_3009_; lean_object* v_toFunctor_3010_; lean_object* v_toSeq_3011_; lean_object* v_toSeqLeft_3012_; lean_object* v_toSeqRight_3013_; lean_object* v___f_3014_; lean_object* v___f_3015_; lean_object* v___f_3016_; lean_object* v___f_3017_; lean_object* v___f_3018_; lean_object* v___x_3019_; lean_object* v___f_3020_; lean_object* v___f_3021_; lean_object* v___f_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___f_3026_; 
v___x_3008_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_3009_ = lean_ctor_get(v___x_3008_, 0);
v_toFunctor_3010_ = lean_ctor_get(v_toApplicative_3009_, 0);
v_toSeq_3011_ = lean_ctor_get(v_toApplicative_3009_, 2);
v_toSeqLeft_3012_ = lean_ctor_get(v_toApplicative_3009_, 3);
v_toSeqRight_3013_ = lean_ctor_get(v_toApplicative_3009_, 4);
v___f_3014_ = ((lean_object*)(l_Lean_Doc_instMarkdownInlineElabInline___closed__0));
v___f_3015_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_3016_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3010_, 2);
v___f_3017_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3017_, 0, v_toFunctor_3010_);
v___f_3018_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3018_, 0, v_toFunctor_3010_);
v___x_3019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3019_, 0, v___f_3017_);
lean_ctor_set(v___x_3019_, 1, v___f_3018_);
lean_inc(v_toSeqRight_3013_);
v___f_3020_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3020_, 0, v_toSeqRight_3013_);
lean_inc(v_toSeqLeft_3012_);
v___f_3021_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3021_, 0, v_toSeqLeft_3012_);
lean_inc(v_toSeq_3011_);
v___f_3022_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3022_, 0, v_toSeq_3011_);
v___x_3023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3023_, 0, v___x_3019_);
lean_ctor_set(v___x_3023_, 1, v___f_3015_);
lean_ctor_set(v___x_3023_, 2, v___f_3022_);
lean_ctor_set(v___x_3023_, 3, v___f_3021_);
lean_ctor_set(v___x_3023_, 4, v___f_3020_);
v___x_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3024_, 0, v___x_3023_);
lean_ctor_set(v___x_3024_, 1, v___f_3016_);
lean_inc_ref(v___x_3024_);
v___x_3025_ = l_StateRefT_x27_instMonad___redArg(v___x_3024_);
v___f_3026_ = lean_alloc_closure((void*)(l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3026_, 0, v___x_3025_);
lean_closure_set(v___f_3026_, 1, v___x_3024_);
lean_closure_set(v___f_3026_, 2, v___f_3014_);
return v___f_3026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(lean_object* v_____do__lift_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_){
_start:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3032_ = l_Lean_Doc_joinBlocks(v_____do__lift_3027_);
v___x_3033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3033_, 0, v___x_3032_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed(lean_object* v_____do__lift_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_){
_start:
{
lean_object* v_res_3039_; 
v_res_3039_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0(v_____do__lift_3034_, v___y_3035_, v___y_3036_, v___y_3037_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec(v___y_3035_);
lean_dec_ref(v_____do__lift_3034_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(lean_object* v___x_3040_, lean_object* v___x_3041_, lean_object* v___f_3042_, lean_object* v_goI_3043_, lean_object* v_goB_3044_, lean_object* v_container_3045_, lean_object* v_content_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
if (lean_ptr_tag(v_container_3045_) == 0)
{
lean_object* v_val_3051_; size_t v_sz_3052_; size_t v___x_3053_; lean_object* v___x_3054_; lean_object* v_fallback_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_val_3051_ = lean_ctor_get(v_container_3045_, 0);
lean_inc(v_val_3051_);
lean_dec_ref_known(v_container_3045_, 1);
v_sz_3052_ = lean_array_size(v_content_3046_);
v___x_3053_ = ((size_t)0ULL);
lean_inc_ref(v_content_3046_);
lean_inc_ref(v_goB_3044_);
lean_inc_ref(v___x_3040_);
v___x_3054_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3040_, v_goB_3044_, v_sz_3052_, v___x_3053_, v_content_3046_);
lean_inc_ref(v___f_3042_);
v_fallback_3055_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v_fallback_3055_, 0, lean_box(0));
lean_closure_set(v_fallback_3055_, 1, lean_box(0));
lean_closure_set(v_fallback_3055_, 2, v___x_3041_);
lean_closure_set(v_fallback_3055_, 3, lean_box(0));
lean_closure_set(v_fallback_3055_, 4, lean_box(0));
lean_closure_set(v_fallback_3055_, 5, v___x_3054_);
lean_closure_set(v_fallback_3055_, 6, v___f_3042_);
v___x_3056_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_3051_);
v___x_3057_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v___x_3056_, v___y_3048_, v___y_3049_);
lean_dec(v___x_3056_);
if (lean_ptr_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
lean_inc(v_a_3058_);
lean_dec_ref_known(v___x_3057_, 1);
if (!lean_is_scalar(v_a_3058_))
{
lean_object* v_val_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
lean_dec_ref(v___f_3042_);
lean_dec_ref(v___x_3040_);
v_val_3071_ = lean_ctor_get(v_a_3058_, 0);
lean_inc(v_val_3071_);
lean_dec_ref_known(v_a_3058_, 1);
v___x_3072_ = lean_apply_4(v_val_3071_, v_goI_3043_, v_goB_3044_, v_val_3051_, v_content_3046_);
v___x_3073_ = l_Lean_Doc_withRendererFallback(v_fallback_3055_, v___x_3072_, v___y_3047_, v___y_3048_, v___y_3049_);
return v___x_3073_;
}
else
{
lean_object* v___x_449__overap_3059_; lean_object* v___x_3060_; 
lean_dec_ref(v_fallback_3055_);
lean_dec(v_val_3051_);
lean_dec_ref(v_goI_3043_);
v___x_449__overap_3059_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3040_, v_goB_3044_, v_sz_3052_, v___x_3053_, v_content_3046_);
lean_inc(v___y_3049_);
lean_inc_ref(v___y_3048_);
lean_inc(v___y_3047_);
v___x_3060_ = lean_apply_4(v___x_449__overap_3059_, v___y_3047_, v___y_3048_, v___y_3049_, lean_box(0));
if (lean_ptr_tag(v___x_3060_) == 0)
{
lean_object* v_a_3061_; lean_object* v___x_3062_; 
v_a_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3060_, 1);
lean_inc(v___y_3049_);
lean_inc_ref(v___y_3048_);
lean_inc(v___y_3047_);
v___x_3062_ = lean_apply_5(v___f_3042_, v_a_3061_, v___y_3047_, v___y_3048_, v___y_3049_, lean_box(0));
return v___x_3062_;
}
else
{
lean_object* v_a_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3070_; 
lean_dec_ref(v___f_3042_);
v_a_3063_ = lean_ctor_get(v___x_3060_, 0);
v_isSharedCheck_3070_ = !lean_is_exclusive(v___x_3060_);
if (v_isSharedCheck_3070_ == 0)
{
v___x_3065_ = v___x_3060_;
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_a_3063_);
lean_dec(v___x_3060_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3068_; 
if (v_isShared_3066_ == 0)
{
v___x_3068_ = v___x_3065_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_a_3063_);
v___x_3068_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
return v___x_3068_;
}
}
}
}
}
else
{
lean_object* v_a_3074_; lean_object* v___x_3076_; uint8_t v_isShared_3077_; uint8_t v_isSharedCheck_3081_; 
lean_dec_ref(v_fallback_3055_);
lean_dec(v_val_3051_);
lean_dec_ref(v_content_3046_);
lean_dec_ref(v_goB_3044_);
lean_dec_ref(v_goI_3043_);
lean_dec_ref(v___f_3042_);
lean_dec_ref(v___x_3040_);
v_a_3074_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3081_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3081_ == 0)
{
v___x_3076_ = v___x_3057_;
v_isShared_3077_ = v_isSharedCheck_3081_;
goto v_resetjp_3075_;
}
else
{
lean_inc(v_a_3074_);
lean_dec(v___x_3057_);
v___x_3076_ = lean_box(0);
v_isShared_3077_ = v_isSharedCheck_3081_;
goto v_resetjp_3075_;
}
v_resetjp_3075_:
{
lean_object* v___x_3079_; 
if (v_isShared_3077_ == 0)
{
v___x_3079_ = v___x_3076_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v_a_3074_);
v___x_3079_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
return v___x_3079_;
}
}
}
}
else
{
size_t v_sz_3082_; size_t v___x_3083_; lean_object* v___x_464__overap_3084_; lean_object* v___x_3085_; 
lean_dec_ref_known(v_container_3045_, 1);
lean_dec_ref(v_goI_3043_);
lean_dec_ref(v___f_3042_);
lean_dec_ref(v___x_3041_);
v_sz_3082_ = lean_array_size(v_content_3046_);
v___x_3083_ = ((size_t)0ULL);
v___x_464__overap_3084_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3040_, v_goB_3044_, v_sz_3082_, v___x_3083_, v_content_3046_);
lean_inc(v___y_3049_);
lean_inc_ref(v___y_3048_);
lean_inc(v___y_3047_);
v___x_3085_ = lean_apply_4(v___x_464__overap_3084_, v___y_3047_, v___y_3048_, v___y_3049_, lean_box(0));
if (lean_ptr_tag(v___x_3085_) == 0)
{
lean_object* v_a_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3094_; 
v_a_3086_ = lean_ctor_get(v___x_3085_, 0);
v_isSharedCheck_3094_ = !lean_is_exclusive(v___x_3085_);
if (v_isSharedCheck_3094_ == 0)
{
v___x_3088_ = v___x_3085_;
v_isShared_3089_ = v_isSharedCheck_3094_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_a_3086_);
lean_dec(v___x_3085_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3094_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v___x_3090_; lean_object* v___x_3092_; 
v___x_3090_ = l_Lean_Doc_joinBlocks(v_a_3086_);
lean_dec(v_a_3086_);
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 0, v___x_3090_);
v___x_3092_ = v___x_3088_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v___x_3090_);
v___x_3092_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
return v___x_3092_;
}
}
}
else
{
lean_object* v_a_3095_; lean_object* v___x_3097_; uint8_t v_isShared_3098_; uint8_t v_isSharedCheck_3102_; 
v_a_3095_ = lean_ctor_get(v___x_3085_, 0);
v_isSharedCheck_3102_ = !lean_is_exclusive(v___x_3085_);
if (v_isSharedCheck_3102_ == 0)
{
v___x_3097_ = v___x_3085_;
v_isShared_3098_ = v_isSharedCheck_3102_;
goto v_resetjp_3096_;
}
else
{
lean_inc(v_a_3095_);
lean_dec(v___x_3085_);
v___x_3097_ = lean_box(0);
v_isShared_3098_ = v_isSharedCheck_3102_;
goto v_resetjp_3096_;
}
v_resetjp_3096_:
{
lean_object* v___x_3100_; 
if (v_isShared_3098_ == 0)
{
v___x_3100_ = v___x_3097_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v_a_3095_);
v___x_3100_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
return v___x_3100_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed(lean_object* v___x_3103_, lean_object* v___x_3104_, lean_object* v___f_3105_, lean_object* v_goI_3106_, lean_object* v_goB_3107_, lean_object* v_container_3108_, lean_object* v_content_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1(v___x_3103_, v___x_3104_, v___f_3105_, v_goI_3106_, v_goB_3107_, v_container_3108_, v_content_3109_, v___y_3110_, v___y_3111_, v___y_3112_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec(v___y_3110_);
return v_res_3114_;
}
}
static lean_object* _init_l_Lean_Doc_instMarkdownBlockElabInlineElabBlock(void){
_start:
{
lean_object* v___x_3116_; lean_object* v_toApplicative_3117_; lean_object* v_toFunctor_3118_; lean_object* v_toSeq_3119_; lean_object* v_toSeqLeft_3120_; lean_object* v_toSeqRight_3121_; lean_object* v___f_3122_; lean_object* v___f_3123_; lean_object* v___f_3124_; lean_object* v___f_3125_; lean_object* v___f_3126_; lean_object* v___x_3127_; lean_object* v___f_3128_; lean_object* v___f_3129_; lean_object* v___f_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___f_3134_; 
v___x_3116_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_3117_ = lean_ctor_get(v___x_3116_, 0);
v_toFunctor_3118_ = lean_ctor_get(v_toApplicative_3117_, 0);
v_toSeq_3119_ = lean_ctor_get(v_toApplicative_3117_, 2);
v_toSeqLeft_3120_ = lean_ctor_get(v_toApplicative_3117_, 3);
v_toSeqRight_3121_ = lean_ctor_get(v_toApplicative_3117_, 4);
v___f_3122_ = ((lean_object*)(l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___closed__0));
v___f_3123_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_3124_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3118_, 2);
v___f_3125_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3125_, 0, v_toFunctor_3118_);
v___f_3126_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3126_, 0, v_toFunctor_3118_);
v___x_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3127_, 0, v___f_3125_);
lean_ctor_set(v___x_3127_, 1, v___f_3126_);
lean_inc(v_toSeqRight_3121_);
v___f_3128_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3128_, 0, v_toSeqRight_3121_);
lean_inc(v_toSeqLeft_3120_);
v___f_3129_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3129_, 0, v_toSeqLeft_3120_);
lean_inc(v_toSeq_3119_);
v___f_3130_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3130_, 0, v_toSeq_3119_);
v___x_3131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3127_);
lean_ctor_set(v___x_3131_, 1, v___f_3123_);
lean_ctor_set(v___x_3131_, 2, v___f_3130_);
lean_ctor_set(v___x_3131_, 3, v___f_3129_);
lean_ctor_set(v___x_3131_, 4, v___f_3128_);
v___x_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3132_, 0, v___x_3131_);
lean_ctor_set(v___x_3132_, 1, v___f_3124_);
lean_inc_ref(v___x_3132_);
v___x_3133_ = l_StateRefT_x27_instMonad___redArg(v___x_3132_);
v___f_3134_ = lean_alloc_closure((void*)(l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed), 11, 3);
lean_closure_set(v___f_3134_, 0, v___x_3133_);
lean_closure_set(v___f_3134_, 1, v___x_3132_);
lean_closure_set(v___f_3134_, 2, v___f_3122_);
return v___f_3134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0(lean_object* v___x_3135_, lean_object* v___x_3136_, lean_object* v_part_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_){
_start:
{
lean_object* v___x_3142_; lean_object* v___x_3143_; 
v___x_3142_ = lean_unsigned_to_nat(0u);
v___x_3143_ = l_Lean_Doc_partMarkdown___redArg(v___x_3135_, v___x_3136_, v___x_3142_, v_part_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
return v___x_3143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed(lean_object* v___x_3144_, lean_object* v___x_3145_, lean_object* v_part_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
lean_object* v_res_3151_; 
v_res_3151_ = l_Lean_Doc_instToMarkdownVersoDocString___lam__0(v___x_3144_, v___x_3145_, v_part_3146_, v___y_3147_, v___y_3148_, v___y_3149_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec(v___y_3147_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1(lean_object* v___x_3152_, lean_object* v___x_3153_, lean_object* v___x_3154_, lean_object* v___f_3155_, lean_object* v_x_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_){
_start:
{
lean_object* v_text_3161_; lean_object* v_subsections_3162_; lean_object* v___x_3163_; size_t v_sz_3164_; size_t v___x_3165_; lean_object* v___x_365__overap_3166_; lean_object* v___x_3167_; 
v_text_3161_ = lean_ctor_get(v_x_3156_, 0);
lean_inc_ref(v_text_3161_);
v_subsections_3162_ = lean_ctor_get(v_x_3156_, 1);
lean_inc_ref(v_subsections_3162_);
lean_dec_ref(v_x_3156_);
v___x_3163_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_3163_, 0, lean_box(0));
lean_closure_set(v___x_3163_, 1, lean_box(0));
lean_closure_set(v___x_3163_, 2, v___x_3152_);
lean_closure_set(v___x_3163_, 3, v___x_3153_);
v_sz_3164_ = lean_array_size(v_text_3161_);
v___x_3165_ = ((size_t)0ULL);
lean_inc_ref(v___x_3154_);
v___x_365__overap_3166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3154_, v___x_3163_, v_sz_3164_, v___x_3165_, v_text_3161_);
lean_inc(v___y_3159_);
lean_inc_ref(v___y_3158_);
lean_inc(v___y_3157_);
v___x_3167_ = lean_apply_4(v___x_365__overap_3166_, v___y_3157_, v___y_3158_, v___y_3159_, lean_box(0));
if (lean_ptr_tag(v___x_3167_) == 0)
{
lean_object* v_a_3168_; size_t v_sz_3169_; lean_object* v___x_368__overap_3170_; lean_object* v___x_3171_; 
v_a_3168_ = lean_ctor_get(v___x_3167_, 0);
lean_inc(v_a_3168_);
lean_dec_ref_known(v___x_3167_, 1);
v_sz_3169_ = lean_array_size(v_subsections_3162_);
v___x_368__overap_3170_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3154_, v___f_3155_, v_sz_3169_, v___x_3165_, v_subsections_3162_);
lean_inc(v___y_3159_);
lean_inc_ref(v___y_3158_);
lean_inc(v___y_3157_);
v___x_3171_ = lean_apply_4(v___x_368__overap_3170_, v___y_3157_, v___y_3158_, v___y_3159_, lean_box(0));
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v___x_3174_; uint8_t v_isShared_3175_; uint8_t v_isSharedCheck_3181_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3181_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3181_ == 0)
{
v___x_3174_ = v___x_3171_;
v_isShared_3175_ = v_isSharedCheck_3181_;
goto v_resetjp_3173_;
}
else
{
lean_inc(v_a_3172_);
lean_dec(v___x_3171_);
v___x_3174_ = lean_box(0);
v_isShared_3175_ = v_isSharedCheck_3181_;
goto v_resetjp_3173_;
}
v_resetjp_3173_:
{
lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3179_; 
v___x_3176_ = l_Array_append___redArg(v_a_3168_, v_a_3172_);
lean_dec(v_a_3172_);
v___x_3177_ = l_Lean_Doc_joinBlocks(v___x_3176_);
lean_dec_ref(v___x_3176_);
if (v_isShared_3175_ == 0)
{
lean_ctor_set(v___x_3174_, 0, v___x_3177_);
v___x_3179_ = v___x_3174_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
return v___x_3179_;
}
}
}
else
{
lean_object* v_a_3182_; lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3189_; 
lean_dec(v_a_3168_);
v_a_3182_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3189_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3189_ == 0)
{
v___x_3184_ = v___x_3171_;
v_isShared_3185_ = v_isSharedCheck_3189_;
goto v_resetjp_3183_;
}
else
{
lean_inc(v_a_3182_);
lean_dec(v___x_3171_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3189_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
lean_object* v___x_3187_; 
if (v_isShared_3185_ == 0)
{
v___x_3187_ = v___x_3184_;
goto v_reusejp_3186_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v_a_3182_);
v___x_3187_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3186_;
}
v_reusejp_3186_:
{
return v___x_3187_;
}
}
}
}
else
{
lean_object* v_a_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3197_; 
lean_dec_ref(v_subsections_3162_);
lean_dec_ref(v___f_3155_);
lean_dec_ref(v___x_3154_);
v_a_3190_ = lean_ctor_get(v___x_3167_, 0);
v_isSharedCheck_3197_ = !lean_is_exclusive(v___x_3167_);
if (v_isSharedCheck_3197_ == 0)
{
v___x_3192_ = v___x_3167_;
v_isShared_3193_ = v_isSharedCheck_3197_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_a_3190_);
lean_dec(v___x_3167_);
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
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed(lean_object* v___x_3198_, lean_object* v___x_3199_, lean_object* v___x_3200_, lean_object* v___f_3201_, lean_object* v_x_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_){
_start:
{
lean_object* v_res_3207_; 
v_res_3207_ = l_Lean_Doc_instToMarkdownVersoDocString___lam__1(v___x_3198_, v___x_3199_, v___x_3200_, v___f_3201_, v_x_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
lean_dec(v___y_3205_);
lean_dec_ref(v___y_3204_);
lean_dec(v___y_3203_);
return v_res_3207_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownVersoDocString___closed__0(void){
_start:
{
lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___f_3210_; 
v___x_3208_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___x_3209_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___f_3210_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3210_, 0, v___x_3209_);
lean_closure_set(v___f_3210_, 1, v___x_3208_);
return v___f_3210_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownVersoDocString(void){
_start:
{
lean_object* v___x_3211_; lean_object* v_toApplicative_3212_; lean_object* v_toFunctor_3213_; lean_object* v_toSeq_3214_; lean_object* v_toSeqLeft_3215_; lean_object* v_toSeqRight_3216_; lean_object* v___f_3217_; lean_object* v___f_3218_; lean_object* v___f_3219_; lean_object* v___f_3220_; lean_object* v___x_3221_; lean_object* v___f_3222_; lean_object* v___f_3223_; lean_object* v___f_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___f_3230_; lean_object* v___f_3231_; 
v___x_3211_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_3212_ = lean_ctor_get(v___x_3211_, 0);
v_toFunctor_3213_ = lean_ctor_get(v_toApplicative_3212_, 0);
v_toSeq_3214_ = lean_ctor_get(v_toApplicative_3212_, 2);
v_toSeqLeft_3215_ = lean_ctor_get(v_toApplicative_3212_, 3);
v_toSeqRight_3216_ = lean_ctor_get(v_toApplicative_3212_, 4);
v___f_3217_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_3218_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3213_, 2);
v___f_3219_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3219_, 0, v_toFunctor_3213_);
v___f_3220_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3220_, 0, v_toFunctor_3213_);
v___x_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3221_, 0, v___f_3219_);
lean_ctor_set(v___x_3221_, 1, v___f_3220_);
lean_inc(v_toSeqRight_3216_);
v___f_3222_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3222_, 0, v_toSeqRight_3216_);
lean_inc(v_toSeqLeft_3215_);
v___f_3223_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3223_, 0, v_toSeqLeft_3215_);
lean_inc(v_toSeq_3214_);
v___f_3224_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3224_, 0, v_toSeq_3214_);
v___x_3225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3221_);
lean_ctor_set(v___x_3225_, 1, v___f_3217_);
lean_ctor_set(v___x_3225_, 2, v___f_3224_);
lean_ctor_set(v___x_3225_, 3, v___f_3223_);
lean_ctor_set(v___x_3225_, 4, v___f_3222_);
v___x_3226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3225_);
lean_ctor_set(v___x_3226_, 1, v___f_3218_);
v___x_3227_ = l_StateRefT_x27_instMonad___redArg(v___x_3226_);
v___x_3228_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___x_3229_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___f_3230_ = lean_obj_once(&l_Lean_Doc_instToMarkdownVersoDocString___closed__0, &l_Lean_Doc_instToMarkdownVersoDocString___closed__0_once, _init_l_Lean_Doc_instToMarkdownVersoDocString___closed__0);
v___f_3231_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed), 9, 4);
lean_closure_set(v___f_3231_, 0, v___x_3228_);
lean_closure_set(v___f_3231_, 1, v___x_3229_);
lean_closure_set(v___f_3231_, 2, v___x_3227_);
lean_closure_set(v___f_3231_, 3, v___f_3230_);
return v___f_3231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0(lean_object* v___x_3232_, lean_object* v___x_3233_, lean_object* v_x_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v_snd_3239_; lean_object* v_fst_3240_; lean_object* v_snd_3241_; lean_object* v___x_3242_; 
v_snd_3239_ = lean_ctor_get(v_x_3234_, 1);
lean_inc(v_snd_3239_);
v_fst_3240_ = lean_ctor_get(v_x_3234_, 0);
lean_inc(v_fst_3240_);
lean_dec_ref(v_x_3234_);
v_snd_3241_ = lean_ctor_get(v_snd_3239_, 1);
lean_inc(v_snd_3241_);
lean_dec(v_snd_3239_);
v___x_3242_ = l_Lean_Doc_partMarkdown___redArg(v___x_3232_, v___x_3233_, v_fst_3240_, v_snd_3241_, v___y_3235_, v___y_3236_, v___y_3237_);
lean_dec(v_fst_3240_);
return v___x_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed(lean_object* v___x_3243_, lean_object* v___x_3244_, lean_object* v_x_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_){
_start:
{
lean_object* v_res_3250_; 
v_res_3250_ = l_Lean_Doc_instToMarkdownSnippet___lam__0(v___x_3243_, v___x_3244_, v_x_3245_, v___y_3246_, v___y_3247_, v___y_3248_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__1(lean_object* v___x_3251_, lean_object* v___x_3252_, lean_object* v___x_3253_, lean_object* v___f_3254_, lean_object* v_x_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v_text_3260_; lean_object* v_sections_3261_; lean_object* v___x_3262_; size_t v_sz_3263_; size_t v___x_3264_; lean_object* v___x_412__overap_3265_; lean_object* v___x_3266_; 
v_text_3260_ = lean_ctor_get(v_x_3255_, 0);
lean_inc_ref(v_text_3260_);
v_sections_3261_ = lean_ctor_get(v_x_3255_, 1);
lean_inc_ref(v_sections_3261_);
lean_dec_ref(v_x_3255_);
v___x_3262_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock___private__1___boxed), 9, 4);
lean_closure_set(v___x_3262_, 0, lean_box(0));
lean_closure_set(v___x_3262_, 1, lean_box(0));
lean_closure_set(v___x_3262_, 2, v___x_3251_);
lean_closure_set(v___x_3262_, 3, v___x_3252_);
v_sz_3263_ = lean_array_size(v_text_3260_);
v___x_3264_ = ((size_t)0ULL);
lean_inc_ref(v___x_3253_);
v___x_412__overap_3265_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3253_, v___x_3262_, v_sz_3263_, v___x_3264_, v_text_3260_);
lean_inc(v___y_3258_);
lean_inc_ref(v___y_3257_);
lean_inc(v___y_3256_);
v___x_3266_ = lean_apply_4(v___x_412__overap_3265_, v___y_3256_, v___y_3257_, v___y_3258_, lean_box(0));
if (lean_ptr_tag(v___x_3266_) == 0)
{
lean_object* v_a_3267_; size_t v_sz_3268_; lean_object* v___x_415__overap_3269_; lean_object* v___x_3270_; 
v_a_3267_ = lean_ctor_get(v___x_3266_, 0);
lean_inc(v_a_3267_);
lean_dec_ref_known(v___x_3266_, 1);
v_sz_3268_ = lean_array_size(v_sections_3261_);
v___x_415__overap_3269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3253_, v___f_3254_, v_sz_3268_, v___x_3264_, v_sections_3261_);
lean_inc(v___y_3258_);
lean_inc_ref(v___y_3257_);
lean_inc(v___y_3256_);
v___x_3270_ = lean_apply_4(v___x_415__overap_3269_, v___y_3256_, v___y_3257_, v___y_3258_, lean_box(0));
if (lean_ptr_tag(v___x_3270_) == 0)
{
lean_object* v_a_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3280_; 
v_a_3271_ = lean_ctor_get(v___x_3270_, 0);
v_isSharedCheck_3280_ = !lean_is_exclusive(v___x_3270_);
if (v_isSharedCheck_3280_ == 0)
{
v___x_3273_ = v___x_3270_;
v_isShared_3274_ = v_isSharedCheck_3280_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_a_3271_);
lean_dec(v___x_3270_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3280_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3278_; 
v___x_3275_ = l_Array_append___redArg(v_a_3267_, v_a_3271_);
lean_dec(v_a_3271_);
v___x_3276_ = l_Lean_Doc_joinBlocks(v___x_3275_);
lean_dec_ref(v___x_3275_);
if (v_isShared_3274_ == 0)
{
lean_ctor_set(v___x_3273_, 0, v___x_3276_);
v___x_3278_ = v___x_3273_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3279_; 
v_reuseFailAlloc_3279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3279_, 0, v___x_3276_);
v___x_3278_ = v_reuseFailAlloc_3279_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
return v___x_3278_;
}
}
}
else
{
lean_object* v_a_3281_; lean_object* v___x_3283_; uint8_t v_isShared_3284_; uint8_t v_isSharedCheck_3288_; 
lean_dec(v_a_3267_);
v_a_3281_ = lean_ctor_get(v___x_3270_, 0);
v_isSharedCheck_3288_ = !lean_is_exclusive(v___x_3270_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3283_ = v___x_3270_;
v_isShared_3284_ = v_isSharedCheck_3288_;
goto v_resetjp_3282_;
}
else
{
lean_inc(v_a_3281_);
lean_dec(v___x_3270_);
v___x_3283_ = lean_box(0);
v_isShared_3284_ = v_isSharedCheck_3288_;
goto v_resetjp_3282_;
}
v_resetjp_3282_:
{
lean_object* v___x_3286_; 
if (v_isShared_3284_ == 0)
{
v___x_3286_ = v___x_3283_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v_a_3281_);
v___x_3286_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
return v___x_3286_;
}
}
}
}
else
{
lean_object* v_a_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3296_; 
lean_dec_ref(v_sections_3261_);
lean_dec_ref(v___f_3254_);
lean_dec_ref(v___x_3253_);
v_a_3289_ = lean_ctor_get(v___x_3266_, 0);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___x_3266_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3291_ = v___x_3266_;
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_a_3289_);
lean_dec(v___x_3266_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3294_; 
if (v_isShared_3292_ == 0)
{
v___x_3294_ = v___x_3291_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_a_3289_);
v___x_3294_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
return v___x_3294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed(lean_object* v___x_3297_, lean_object* v___x_3298_, lean_object* v___x_3299_, lean_object* v___f_3300_, lean_object* v_x_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Lean_Doc_instToMarkdownSnippet___lam__1(v___x_3297_, v___x_3298_, v___x_3299_, v___f_3300_, v_x_3301_, v___y_3302_, v___y_3303_, v___y_3304_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
lean_dec(v___y_3302_);
return v_res_3306_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownSnippet___closed__0(void){
_start:
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___f_3309_; 
v___x_3307_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___x_3308_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___f_3309_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3309_, 0, v___x_3308_);
lean_closure_set(v___f_3309_, 1, v___x_3307_);
return v___f_3309_;
}
}
static lean_object* _init_l_Lean_Doc_instToMarkdownSnippet(void){
_start:
{
lean_object* v___x_3310_; lean_object* v_toApplicative_3311_; lean_object* v_toFunctor_3312_; lean_object* v_toSeq_3313_; lean_object* v_toSeqLeft_3314_; lean_object* v_toSeqRight_3315_; lean_object* v___f_3316_; lean_object* v___f_3317_; lean_object* v___f_3318_; lean_object* v___f_3319_; lean_object* v___x_3320_; lean_object* v___f_3321_; lean_object* v___f_3322_; lean_object* v___f_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___f_3329_; lean_object* v___f_3330_; 
v___x_3310_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__1);
v_toApplicative_3311_ = lean_ctor_get(v___x_3310_, 0);
v_toFunctor_3312_ = lean_ctor_get(v_toApplicative_3311_, 0);
v_toSeq_3313_ = lean_ctor_get(v_toApplicative_3311_, 2);
v_toSeqLeft_3314_ = lean_ctor_get(v_toApplicative_3311_, 3);
v_toSeqRight_3315_ = lean_ctor_get(v_toApplicative_3311_, 4);
v___f_3316_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__2));
v___f_3317_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3312_, 2);
v___f_3318_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3318_, 0, v_toFunctor_3312_);
v___f_3319_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3319_, 0, v_toFunctor_3312_);
v___x_3320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3320_, 0, v___f_3318_);
lean_ctor_set(v___x_3320_, 1, v___f_3319_);
lean_inc(v_toSeqRight_3315_);
v___f_3321_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3321_, 0, v_toSeqRight_3315_);
lean_inc(v_toSeqLeft_3314_);
v___f_3322_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3322_, 0, v_toSeqLeft_3314_);
lean_inc(v_toSeq_3313_);
v___f_3323_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3323_, 0, v_toSeq_3313_);
v___x_3324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3320_);
lean_ctor_set(v___x_3324_, 1, v___f_3316_);
lean_ctor_set(v___x_3324_, 2, v___f_3323_);
lean_ctor_set(v___x_3324_, 3, v___f_3322_);
lean_ctor_set(v___x_3324_, 4, v___f_3321_);
v___x_3325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3325_, 0, v___x_3324_);
lean_ctor_set(v___x_3325_, 1, v___f_3317_);
v___x_3326_ = l_StateRefT_x27_instMonad___redArg(v___x_3325_);
v___x_3327_ = l_Lean_Doc_instMarkdownInlineElabInline;
v___x_3328_ = l_Lean_Doc_instMarkdownBlockElabInlineElabBlock;
v___f_3329_ = lean_obj_once(&l_Lean_Doc_instToMarkdownSnippet___closed__0, &l_Lean_Doc_instToMarkdownSnippet___closed__0_once, _init_l_Lean_Doc_instToMarkdownSnippet___closed__0);
v___f_3330_ = lean_alloc_closure((void*)(l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed), 9, 4);
lean_closure_set(v___f_3330_, 0, v___x_3327_);
lean_closure_set(v___f_3330_, 1, v___x_3328_);
lean_closure_set(v___f_3330_, 2, v___x_3326_);
lean_closure_set(v___f_3330_, 3, v___f_3329_);
return v___f_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(lean_object* v_opts_3331_, lean_object* v_opt_3332_){
_start:
{
lean_object* v_name_3333_; lean_object* v_defValue_3334_; lean_object* v_map_3335_; lean_object* v___x_3336_; 
v_name_3333_ = lean_ctor_get(v_opt_3332_, 0);
v_defValue_3334_ = lean_ctor_get(v_opt_3332_, 1);
v_map_3335_ = lean_ctor_get(v_opts_3331_, 0);
v___x_3336_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3335_, v_name_3333_);
if (!lean_is_scalar(v___x_3336_))
{
lean_object* v_val_3337_; 
v_val_3337_ = lean_ctor_get(v___x_3336_, 0);
lean_inc(v_val_3337_);
lean_dec_ref_known(v___x_3336_, 1);
if (lean_obj_tag(v_val_3337_) == 3)
{
lean_object* v_v_3338_; 
v_v_3338_ = lean_ctor_get(v_val_3337_, 0);
lean_inc(v_v_3338_);
lean_dec_ref_known(v_val_3337_, 1);
return v_v_3338_;
}
else
{
lean_dec(v_val_3337_);
lean_inc(v_defValue_3334_);
return v_defValue_3334_;
}
}
else
{
lean_inc(v_defValue_3334_);
return v_defValue_3334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0___boxed(lean_object* v_opts_3339_, lean_object* v_opt_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(v_opts_3339_, v_opt_3340_);
lean_dec_ref(v_opt_3340_);
lean_dec_ref(v_opts_3339_);
return v_res_3341_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__1(void){
_start:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___x_3343_ = lean_unsigned_to_nat(1u);
v___x_3344_ = l_Lean_firstFrontendMacroScope;
v___x_3345_ = lean_nat_add(v___x_3344_, v___x_3343_);
return v___x_3345_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__6(void){
_start:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3356_ = lean_unsigned_to_nat(32u);
v___x_3357_ = lean_mk_empty_array_with_capacity(v___x_3356_);
v___x_3358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
return v___x_3358_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__7(void){
_start:
{
size_t v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3359_ = ((size_t)5ULL);
v___x_3360_ = lean_unsigned_to_nat(0u);
v___x_3361_ = lean_unsigned_to_nat(32u);
v___x_3362_ = lean_mk_empty_array_with_capacity(v___x_3361_);
v___x_3363_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__6, &l_Lean_Doc_runMarkdown___redArg___closed__6_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__6);
v___x_3364_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3364_, 0, v___x_3363_);
lean_ctor_set(v___x_3364_, 1, v___x_3362_);
lean_ctor_set(v___x_3364_, 2, v___x_3360_);
lean_ctor_set(v___x_3364_, 3, v___x_3360_);
lean_ctor_set_usize(v___x_3364_, 4, v___x_3359_);
return v___x_3364_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__8(void){
_start:
{
lean_object* v___x_3365_; uint64_t v___x_3366_; lean_object* v___x_3367_; 
v___x_3365_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3366_ = 0ULL;
v___x_3367_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3367_, 0, v___x_3365_);
lean_ctor_set_uint64(v___x_3367_, sizeof(void*)*1, v___x_3366_);
return v___x_3367_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__9(void){
_start:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3368_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConst___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_3369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
return v___x_3369_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__10(void){
_start:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3370_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__9, &l_Lean_Doc_runMarkdown___redArg___closed__9_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__9);
v___x_3371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3371_, 0, v___x_3370_);
lean_ctor_set(v___x_3371_, 1, v___x_3370_);
return v___x_3371_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__12(void){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3374_ = lean_unsigned_to_nat(0u);
v___x_3375_ = l_Lean_Options_empty;
v___x_3376_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__11));
v___x_3377_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3376_);
lean_ctor_set(v___x_3377_, 1, v___x_3375_);
lean_ctor_set(v___x_3377_, 2, v___x_3376_);
lean_ctor_set(v___x_3377_, 3, v___x_3374_);
lean_ctor_set(v___x_3377_, 4, v___x_3374_);
lean_ctor_set(v___x_3377_, 5, v___x_3374_);
lean_ctor_set(v___x_3377_, 6, v___x_3376_);
lean_ctor_set(v___x_3377_, 7, v___x_3376_);
return v___x_3377_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__13(void){
_start:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3378_ = l_Lean_NameSet_empty;
v___x_3379_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3380_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
lean_ctor_set(v___x_3380_, 1, v___x_3379_);
lean_ctor_set(v___x_3380_, 2, v___x_3378_);
return v___x_3380_;
}
}
static lean_object* _init_l_Lean_Doc_runMarkdown___redArg___closed__14(void){
_start:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; uint8_t v___x_3383_; lean_object* v___x_3384_; 
v___x_3381_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__7, &l_Lean_Doc_runMarkdown___redArg___closed__7_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__7);
v___x_3382_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__9, &l_Lean_Doc_runMarkdown___redArg___closed__9_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__9);
v___x_3383_ = 1;
v___x_3384_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3384_, 0, v___x_3382_);
lean_ctor_set(v___x_3384_, 1, v___x_3382_);
lean_ctor_set(v___x_3384_, 2, v___x_3381_);
lean_ctor_set_uint8(v___x_3384_, sizeof(void*)*3, v___x_3383_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg(lean_object* v_env_3388_, lean_object* v_act_3389_, lean_object* v_options_3390_, lean_object* v_currNamespace_3391_, lean_object* v_openDecls_3392_, lean_object* v_cancelTk_x3f_3393_){
_start:
{
lean_object* v_a_3396_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; uint16_t v___x_3406_; uint8_t v___x_3407_; uint8_t v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; uint8_t v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v_fileName_3423_; lean_object* v_fileMap_3424_; lean_object* v_currNamespace_3425_; lean_object* v_openDecls_3426_; lean_object* v_initHeartbeats_3427_; lean_object* v_maxHeartbeats_3428_; lean_object* v_quotContext_3429_; lean_object* v_currMacroScope_3430_; lean_object* v_cancelTk_x3f_3431_; lean_object* v_inheritedTraceOptions_3432_; lean_object* v_currRecDepth_3433_; lean_object* v_ref_3434_; uint8_t v_suppressElabErrors_3435_; uint8_t v_checkDeprecated_3436_; uint8_t v_isRecordingDeps_3437_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; uint8_t v___y_3478_; lean_object* v_env_3499_; uint8_t v___x_3500_; uint16_t v___x_3501_; uint16_t v___x_3502_; uint16_t v___x_3503_; uint8_t v___x_3504_; 
v___x_3399_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__0));
v___x_3400_ = l_Lean_instInhabitedFileMap_default;
v___x_3401_ = lean_unsigned_to_nat(0u);
v___x_3402_ = l_Lean_Core_getMaxHeartbeats(v_options_3390_);
v___x_3403_ = lean_box(0);
v___x_3404_ = l_Lean_firstFrontendMacroScope;
v___x_3405_ = lean_box(0);
v___x_3406_ = l_Lean_OptionFlags_ofOptions(v_options_3390_);
v___x_3407_ = 0;
v___x_3408_ = 0;
v___x_3409_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__1, &l_Lean_Doc_runMarkdown___redArg___closed__1_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__1);
v___x_3410_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__4));
v___x_3411_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__5));
v___x_3412_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__8, &l_Lean_Doc_runMarkdown___redArg___closed__8_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__8);
v___x_3413_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__10, &l_Lean_Doc_runMarkdown___redArg___closed__10_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__10);
v___x_3414_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__11));
v___x_3415_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__12, &l_Lean_Doc_runMarkdown___redArg___closed__12_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__12);
v___x_3416_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__13, &l_Lean_Doc_runMarkdown___redArg___closed__13_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__13);
v___x_3417_ = 1;
v___x_3418_ = lean_obj_once(&l_Lean_Doc_runMarkdown___redArg___closed__14, &l_Lean_Doc_runMarkdown___redArg___closed__14_once, _init_l_Lean_Doc_runMarkdown___redArg___closed__14);
v___x_3419_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3419_, 0, v_env_3388_);
lean_ctor_set(v___x_3419_, 1, v___x_3409_);
lean_ctor_set(v___x_3419_, 2, v___x_3410_);
lean_ctor_set(v___x_3419_, 3, v___x_3411_);
lean_ctor_set(v___x_3419_, 4, v___x_3412_);
lean_ctor_set(v___x_3419_, 5, v___x_3413_);
lean_ctor_set(v___x_3419_, 6, v___x_3415_);
lean_ctor_set(v___x_3419_, 7, v___x_3416_);
lean_ctor_set(v___x_3419_, 8, v___x_3418_);
lean_ctor_set(v___x_3419_, 9, v___x_3414_);
v___x_3420_ = lean_io_get_num_heartbeats();
v___x_3421_ = lean_st_mk_ref(v___x_3419_);
v___x_3474_ = l_Lean_inheritedTraceOptions;
v___x_3475_ = lean_st_ref_get(v___x_3474_);
v___x_3476_ = lean_st_ref_get(v___x_3421_);
v_env_3499_ = lean_ctor_get(v___x_3476_, 0);
lean_inc_ref(v_env_3499_);
lean_dec(v___x_3476_);
v___x_3500_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3499_);
lean_dec_ref(v_env_3499_);
v___x_3501_ = 512;
v___x_3502_ = lean_uint16_land(v___x_3406_, v___x_3501_);
v___x_3503_ = 0;
v___x_3504_ = lean_uint16_dec_eq(v___x_3502_, v___x_3503_);
if (v___x_3504_ == 0)
{
if (v___x_3500_ == 0)
{
v___y_3478_ = v___x_3417_;
goto v___jp_3477_;
}
else
{
v_fileName_3423_ = v___x_3399_;
v_fileMap_3424_ = v___x_3400_;
v_currNamespace_3425_ = v_currNamespace_3391_;
v_openDecls_3426_ = v_openDecls_3392_;
v_initHeartbeats_3427_ = v___x_3420_;
v_maxHeartbeats_3428_ = v___x_3402_;
v_quotContext_3429_ = v___x_3403_;
v_currMacroScope_3430_ = v___x_3404_;
v_cancelTk_x3f_3431_ = v_cancelTk_x3f_3393_;
v_inheritedTraceOptions_3432_ = v___x_3475_;
v_currRecDepth_3433_ = v___x_3401_;
v_ref_3434_ = v___x_3405_;
v_suppressElabErrors_3435_ = v___x_3407_;
v_checkDeprecated_3436_ = v___x_3408_;
v_isRecordingDeps_3437_ = v___x_3407_;
goto v___jp_3422_;
}
}
else
{
if (v___x_3500_ == 0)
{
v_fileName_3423_ = v___x_3399_;
v_fileMap_3424_ = v___x_3400_;
v_currNamespace_3425_ = v_currNamespace_3391_;
v_openDecls_3426_ = v_openDecls_3392_;
v_initHeartbeats_3427_ = v___x_3420_;
v_maxHeartbeats_3428_ = v___x_3402_;
v_quotContext_3429_ = v___x_3403_;
v_currMacroScope_3430_ = v___x_3404_;
v_cancelTk_x3f_3431_ = v_cancelTk_x3f_3393_;
v_inheritedTraceOptions_3432_ = v___x_3475_;
v_currRecDepth_3433_ = v___x_3401_;
v_ref_3434_ = v___x_3405_;
v_suppressElabErrors_3435_ = v___x_3407_;
v_checkDeprecated_3436_ = v___x_3408_;
v_isRecordingDeps_3437_ = v___x_3407_;
goto v___jp_3422_;
}
else
{
v___y_3478_ = v___x_3407_;
goto v___jp_3477_;
}
}
v___jp_3395_:
{
lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3397_ = lean_mk_io_user_error(v_a_3396_);
v___x_3398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
return v___x_3398_;
}
v___jp_3422_:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3438_ = l_Lean_maxRecDepth;
v___x_3439_ = l_Lean_Option_get___at___00Lean_Doc_runMarkdown_spec__0(v_options_3390_, v___x_3438_);
lean_inc(v_currMacroScope_3430_);
lean_inc(v_quotContext_3429_);
lean_inc_ref(v_fileMap_3424_);
lean_inc_ref(v_fileName_3423_);
v___x_3440_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3440_, 0, v_fileName_3423_);
lean_ctor_set(v___x_3440_, 1, v_fileMap_3424_);
lean_ctor_set(v___x_3440_, 2, v_options_3390_);
lean_ctor_set(v___x_3440_, 3, v___x_3439_);
lean_ctor_set(v___x_3440_, 4, v_currNamespace_3425_);
lean_ctor_set(v___x_3440_, 5, v_openDecls_3426_);
lean_ctor_set(v___x_3440_, 6, v_initHeartbeats_3427_);
lean_ctor_set(v___x_3440_, 7, v_maxHeartbeats_3428_);
lean_ctor_set(v___x_3440_, 8, v_quotContext_3429_);
lean_ctor_set(v___x_3440_, 9, v_currMacroScope_3430_);
lean_ctor_set(v___x_3440_, 10, v_cancelTk_x3f_3431_);
lean_ctor_set(v___x_3440_, 11, v_inheritedTraceOptions_3432_);
lean_inc(v_ref_3434_);
v___x_3441_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3441_, 0, v___x_3440_);
lean_ctor_set(v___x_3441_, 1, v_currRecDepth_3433_);
lean_ctor_set(v___x_3441_, 2, v_ref_3434_);
lean_ctor_set_uint16(v___x_3441_, sizeof(void*)*3, v___x_3406_);
lean_ctor_set_uint8(v___x_3441_, sizeof(void*)*3 + 2, v_suppressElabErrors_3435_);
lean_ctor_set_uint8(v___x_3441_, sizeof(void*)*3 + 3, v_checkDeprecated_3436_);
lean_ctor_set_uint8(v___x_3441_, sizeof(void*)*3 + 4, v_isRecordingDeps_3437_);
lean_inc(v___x_3421_);
v___x_3442_ = lean_apply_3(v_act_3389_, v___x_3441_, v___x_3421_, lean_box(0));
if (lean_ptr_tag(v___x_3442_) == 0)
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3451_; 
v_a_3443_ = lean_ctor_get(v___x_3442_, 0);
v_isSharedCheck_3451_ = !lean_is_exclusive(v___x_3442_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3445_ = v___x_3442_;
v_isShared_3446_ = v_isSharedCheck_3451_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v___x_3442_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3451_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3447_; lean_object* v___x_3449_; 
v___x_3447_ = lean_st_ref_get(v___x_3421_);
lean_dec(v___x_3421_);
lean_dec(v___x_3447_);
if (v_isShared_3446_ == 0)
{
v___x_3449_ = v___x_3445_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_a_3443_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
}
else
{
lean_object* v_a_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3473_; 
lean_dec(v___x_3421_);
v_a_3452_ = lean_ctor_get(v___x_3442_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3442_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3454_ = v___x_3442_;
v_isShared_3455_ = v_isSharedCheck_3473_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_a_3452_);
lean_dec(v___x_3442_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3473_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
if (lean_obj_tag(v_a_3452_) == 0)
{
lean_object* v_msg_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3460_; 
v_msg_3456_ = lean_ctor_get(v_a_3452_, 1);
lean_inc_ref(v_msg_3456_);
lean_dec_ref_known(v_a_3452_, 2);
v___x_3457_ = l_Lean_MessageData_toString(v_msg_3456_);
v___x_3458_ = lean_mk_io_user_error(v___x_3457_);
if (v_isShared_3455_ == 0)
{
lean_ctor_set(v___x_3454_, 0, v___x_3458_);
v___x_3460_ = v___x_3454_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v___x_3458_);
v___x_3460_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
return v___x_3460_;
}
}
else
{
lean_object* v_id_3462_; lean_object* v___x_3463_; 
lean_del_object(v___x_3454_);
v_id_3462_ = lean_ctor_get(v_a_3452_, 0);
lean_inc(v_id_3462_);
lean_dec_ref_known(v_a_3452_, 2);
v___x_3463_ = l_Lean_InternalExceptionId_getName(v_id_3462_);
if (lean_ptr_tag(v___x_3463_) == 0)
{
lean_object* v_a_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; 
lean_dec(v_id_3462_);
v_a_3464_ = lean_ctor_get(v___x_3463_, 0);
lean_inc(v_a_3464_);
lean_dec_ref_known(v___x_3463_, 1);
v___x_3465_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__15));
v___x_3466_ = l_Lean_Name_toString(v_a_3464_, v___x_3417_);
v___x_3467_ = lean_string_append(v___x_3465_, v___x_3466_);
lean_dec_ref(v___x_3466_);
v_a_3396_ = v___x_3467_;
goto v___jp_3395_;
}
else
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; 
lean_dec_ref_known(v___x_3463_, 1);
v___x_3468_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__16));
v___x_3469_ = l_Nat_reprFast(v_id_3462_);
lean_dec(v_id_3462_);
v___x_3470_ = lean_string_append(v___x_3468_, v___x_3469_);
lean_dec_ref(v___x_3469_);
v___x_3471_ = ((lean_object*)(l_Lean_Doc_runMarkdown___redArg___closed__17));
v___x_3472_ = lean_string_append(v___x_3470_, v___x_3471_);
v_a_3396_ = v___x_3472_;
goto v___jp_3395_;
}
}
}
}
}
v___jp_3477_:
{
lean_object* v___x_3479_; lean_object* v_env_3480_; lean_object* v_nextMacroScope_3481_; lean_object* v_ngen_3482_; lean_object* v_auxDeclNGen_3483_; lean_object* v_traceState_3484_; lean_object* v_recordedDeps_3485_; lean_object* v_messages_3486_; lean_object* v_infoState_3487_; lean_object* v_snapshotTasks_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3497_; 
v___x_3479_ = lean_st_ref_take(v___x_3421_);
v_env_3480_ = lean_ctor_get(v___x_3479_, 0);
v_nextMacroScope_3481_ = lean_ctor_get(v___x_3479_, 1);
v_ngen_3482_ = lean_ctor_get(v___x_3479_, 2);
v_auxDeclNGen_3483_ = lean_ctor_get(v___x_3479_, 3);
v_traceState_3484_ = lean_ctor_get(v___x_3479_, 4);
v_recordedDeps_3485_ = lean_ctor_get(v___x_3479_, 6);
v_messages_3486_ = lean_ctor_get(v___x_3479_, 7);
v_infoState_3487_ = lean_ctor_get(v___x_3479_, 8);
v_snapshotTasks_3488_ = lean_ctor_get(v___x_3479_, 9);
v_isSharedCheck_3497_ = !lean_is_exclusive(v___x_3479_);
if (v_isSharedCheck_3497_ == 0)
{
lean_object* v_unused_3498_; 
v_unused_3498_ = lean_ctor_get(v___x_3479_, 5);
lean_dec(v_unused_3498_);
v___x_3490_ = v___x_3479_;
v_isShared_3491_ = v_isSharedCheck_3497_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_snapshotTasks_3488_);
lean_inc(v_infoState_3487_);
lean_inc(v_messages_3486_);
lean_inc(v_recordedDeps_3485_);
lean_inc(v_traceState_3484_);
lean_inc(v_auxDeclNGen_3483_);
lean_inc(v_ngen_3482_);
lean_inc(v_nextMacroScope_3481_);
lean_inc(v_env_3480_);
lean_dec(v___x_3479_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3497_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3492_; lean_object* v___x_3494_; 
v___x_3492_ = l_Lean_Kernel_enableDiag(v_env_3480_, v___y_3478_);
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 5, v___x_3413_);
lean_ctor_set(v___x_3490_, 0, v___x_3492_);
v___x_3494_ = v___x_3490_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v___x_3492_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v_nextMacroScope_3481_);
lean_ctor_set(v_reuseFailAlloc_3496_, 2, v_ngen_3482_);
lean_ctor_set(v_reuseFailAlloc_3496_, 3, v_auxDeclNGen_3483_);
lean_ctor_set(v_reuseFailAlloc_3496_, 4, v_traceState_3484_);
lean_ctor_set(v_reuseFailAlloc_3496_, 5, v___x_3413_);
lean_ctor_set(v_reuseFailAlloc_3496_, 6, v_recordedDeps_3485_);
lean_ctor_set(v_reuseFailAlloc_3496_, 7, v_messages_3486_);
lean_ctor_set(v_reuseFailAlloc_3496_, 8, v_infoState_3487_);
lean_ctor_set(v_reuseFailAlloc_3496_, 9, v_snapshotTasks_3488_);
v___x_3494_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
lean_object* v___x_3495_; 
v___x_3495_ = lean_st_ref_put(v___x_3421_, v___x_3494_);
v_fileName_3423_ = v___x_3399_;
v_fileMap_3424_ = v___x_3400_;
v_currNamespace_3425_ = v_currNamespace_3391_;
v_openDecls_3426_ = v_openDecls_3392_;
v_initHeartbeats_3427_ = v___x_3420_;
v_maxHeartbeats_3428_ = v___x_3402_;
v_quotContext_3429_ = v___x_3403_;
v_currMacroScope_3430_ = v___x_3404_;
v_cancelTk_x3f_3431_ = v_cancelTk_x3f_3393_;
v_inheritedTraceOptions_3432_ = v___x_3475_;
v_currRecDepth_3433_ = v___x_3401_;
v_ref_3434_ = v___x_3405_;
v_suppressElabErrors_3435_ = v___x_3407_;
v_checkDeprecated_3436_ = v___x_3408_;
v_isRecordingDeps_3437_ = v___x_3407_;
goto v___jp_3422_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___redArg___boxed(lean_object* v_env_3505_, lean_object* v_act_3506_, lean_object* v_options_3507_, lean_object* v_currNamespace_3508_, lean_object* v_openDecls_3509_, lean_object* v_cancelTk_x3f_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Doc_runMarkdown___redArg(v_env_3505_, v_act_3506_, v_options_3507_, v_currNamespace_3508_, v_openDecls_3509_, v_cancelTk_x3f_3510_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown(lean_object* v_00_u03b1_3513_, lean_object* v_env_3514_, lean_object* v_act_3515_, lean_object* v_options_3516_, lean_object* v_currNamespace_3517_, lean_object* v_openDecls_3518_, lean_object* v_cancelTk_x3f_3519_){
_start:
{
lean_object* v___x_3521_; 
v___x_3521_ = l_Lean_Doc_runMarkdown___redArg(v_env_3514_, v_act_3515_, v_options_3516_, v_currNamespace_3517_, v_openDecls_3518_, v_cancelTk_x3f_3519_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_runMarkdown___boxed(lean_object* v_00_u03b1_3522_, lean_object* v_env_3523_, lean_object* v_act_3524_, lean_object* v_options_3525_, lean_object* v_currNamespace_3526_, lean_object* v_openDecls_3527_, lean_object* v_cancelTk_x3f_3528_, lean_object* v_a_3529_){
_start:
{
lean_object* v_res_3530_; 
v_res_3530_ = l_Lean_Doc_runMarkdown(v_00_u03b1_3522_, v_env_3523_, v_act_3524_, v_options_3525_, v_currNamespace_3526_, v_openDecls_3527_, v_cancelTk_x3f_3528_);
return v_res_3530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(lean_object* v_x_3531_, size_t v_sz_3532_, size_t v_i_3533_, lean_object* v_bs_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
uint8_t v___x_3539_; 
v___x_3539_ = lean_usize_dec_lt(v_i_3533_, v_sz_3532_);
if (v___x_3539_ == 0)
{
lean_object* v___x_3540_; 
lean_dec_ref(v_x_3531_);
v___x_3540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3540_, 0, v_bs_3534_);
return v___x_3540_;
}
else
{
lean_object* v_v_3541_; lean_object* v___x_3542_; lean_object* v_bs_x27_3543_; lean_object* v___x_3544_; 
v_v_3541_ = lean_array_uget(v_bs_3534_, v_i_3533_);
v___x_3542_ = lean_unsigned_to_nat(0u);
v_bs_x27_3543_ = lean_array_uset(v_bs_3534_, v_i_3533_, v___x_3542_);
lean_inc_ref(v_x_3531_);
v___x_3544_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3531_, v_v_3541_, v___y_3535_, v___y_3536_, v___y_3537_);
if (lean_ptr_tag(v___x_3544_) == 0)
{
lean_object* v_a_3545_; size_t v___x_3546_; size_t v___x_3547_; lean_object* v___x_3548_; 
v_a_3545_ = lean_ctor_get(v___x_3544_, 0);
lean_inc(v_a_3545_);
lean_dec_ref_known(v___x_3544_, 1);
v___x_3546_ = ((size_t)1ULL);
v___x_3547_ = lean_usize_add(v_i_3533_, v___x_3546_);
v___x_3548_ = lean_array_uset(v_bs_x27_3543_, v_i_3533_, v_a_3545_);
v_i_3533_ = v___x_3547_;
v_bs_3534_ = v___x_3548_;
goto _start;
}
else
{
lean_object* v_a_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3557_; 
lean_dec_ref(v_bs_x27_3543_);
lean_dec_ref(v_x_3531_);
v_a_3550_ = lean_ctor_get(v___x_3544_, 0);
v_isSharedCheck_3557_ = !lean_is_exclusive(v___x_3544_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3552_ = v___x_3544_;
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_a_3550_);
lean_dec(v___x_3544_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v___x_3555_; 
if (v_isShared_3553_ == 0)
{
v___x_3555_ = v___x_3552_;
goto v_reusejp_3554_;
}
else
{
lean_object* v_reuseFailAlloc_3556_; 
v_reuseFailAlloc_3556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3556_, 0, v_a_3550_);
v___x_3555_ = v_reuseFailAlloc_3556_;
goto v_reusejp_3554_;
}
v_reusejp_3554_:
{
return v___x_3555_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed(lean_object* v_x_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
lean_object* v_res_3564_; 
v_res_3564_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(v_x_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_);
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec(v___y_3560_);
return v_res_3564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(lean_object* v_x_3567_, size_t v_sz_3568_, size_t v___x_3569_, lean_object* v_content_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
lean_object* v___x_3575_; 
v___x_3575_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3567_, v_sz_3568_, v___x_3569_, v_content_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
if (lean_ptr_tag(v___x_3575_) == 0)
{
lean_object* v_a_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3584_; 
v_a_3576_ = lean_ctor_get(v___x_3575_, 0);
v_isSharedCheck_3584_ = !lean_is_exclusive(v___x_3575_);
if (v_isSharedCheck_3584_ == 0)
{
v___x_3578_ = v___x_3575_;
v_isShared_3579_ = v_isSharedCheck_3584_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_a_3576_);
lean_dec(v___x_3575_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3584_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v___x_3580_; lean_object* v___x_3582_; 
v___x_3580_ = l_Lean_Doc_joinInlines(v_a_3576_);
lean_dec(v_a_3576_);
if (v_isShared_3579_ == 0)
{
lean_ctor_set(v___x_3578_, 0, v___x_3580_);
v___x_3582_ = v___x_3578_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v___x_3580_);
v___x_3582_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
return v___x_3582_;
}
}
}
else
{
lean_object* v_a_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3592_; 
v_a_3585_ = lean_ctor_get(v___x_3575_, 0);
v_isSharedCheck_3592_ = !lean_is_exclusive(v___x_3575_);
if (v_isSharedCheck_3592_ == 0)
{
v___x_3587_ = v___x_3575_;
v_isShared_3588_ = v_isSharedCheck_3592_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_a_3585_);
lean_dec(v___x_3575_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3592_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
lean_object* v___x_3590_; 
if (v_isShared_3588_ == 0)
{
v___x_3590_ = v___x_3587_;
goto v_reusejp_3589_;
}
else
{
lean_object* v_reuseFailAlloc_3591_; 
v_reuseFailAlloc_3591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3591_, 0, v_a_3585_);
v___x_3590_ = v_reuseFailAlloc_3591_;
goto v_reusejp_3589_;
}
v_reusejp_3589_:
{
return v___x_3590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed(lean_object* v_x_3593_, lean_object* v_sz_3594_, lean_object* v___x_3595_, lean_object* v_content_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
size_t v_sz_boxed_3601_; size_t v___x_3380__boxed_3602_; lean_object* v_res_3603_; 
v_sz_boxed_3601_ = lean_unbox_usize(v_sz_3594_);
lean_dec(v_sz_3594_);
v___x_3380__boxed_3602_ = lean_unbox_usize(v___x_3595_);
lean_dec(v___x_3595_);
v_res_3603_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1(v_x_3593_, v_sz_boxed_3601_, v___x_3380__boxed_3602_, v_content_3596_, v___y_3597_, v___y_3598_, v___y_3599_);
lean_dec(v___y_3599_);
lean_dec_ref(v___y_3598_);
lean_dec(v___y_3597_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(lean_object* v_x_3604_, lean_object* v_x_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_){
_start:
{
lean_object* v_pieces_3611_; lean_object* v_pieces_3615_; 
switch(lean_ptr_tag(v_x_3605_))
{
case 0:
{
lean_object* v_string_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
lean_dec_ref(v_x_3604_);
v_string_3618_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_string_3618_);
lean_dec_ref_known(v_x_3605_, 1);
v___x_3619_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_string_3618_);
lean_dec_ref(v_string_3618_);
v___x_3620_ = lean_unsigned_to_nat(1u);
v___x_3621_ = lean_mk_empty_array_with_capacity(v___x_3620_);
v___x_3622_ = lean_array_push(v___x_3621_, v___x_3619_);
v___x_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3623_, 0, v___x_3622_);
return v___x_3623_;
}
case 1:
{
lean_object* v_content_3624_; lean_object* v___x_3626_; uint8_t v_isShared_3627_; uint8_t v_isSharedCheck_3679_; 
v_content_3624_ = lean_ctor_get(v_x_3605_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v_x_3605_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3626_ = v_x_3605_;
v_isShared_3627_ = v_isSharedCheck_3679_;
goto v_resetjp_3625_;
}
else
{
lean_inc(v_content_3624_);
lean_dec(v_x_3605_);
v___x_3626_ = lean_box(0);
v_isShared_3627_ = v_isSharedCheck_3679_;
goto v_resetjp_3625_;
}
v_resetjp_3625_:
{
lean_object* v___x_3629_; 
if (v_isShared_3627_ == 0)
{
lean_ctor_set_tag(v___x_3626_, 9);
v___x_3629_ = v___x_3626_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v_content_3624_);
v___x_3629_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
lean_object* v___x_3630_; lean_object* v_snd_3631_; lean_object* v_fst_3632_; lean_object* v_fst_3633_; lean_object* v_snd_3634_; lean_object* v_pieces_3636_; uint8_t v_inEmph_3644_; uint8_t v_inBold_3645_; uint8_t v_inLink_3646_; lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3677_; 
v___x_3630_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_3629_);
v_snd_3631_ = lean_ctor_get(v___x_3630_, 1);
lean_inc(v_snd_3631_);
v_fst_3632_ = lean_ctor_get(v___x_3630_, 0);
lean_inc(v_fst_3632_);
lean_dec_ref(v___x_3630_);
v_fst_3633_ = lean_ctor_get(v_snd_3631_, 0);
lean_inc(v_fst_3633_);
v_snd_3634_ = lean_ctor_get(v_snd_3631_, 1);
lean_inc(v_snd_3634_);
lean_dec(v_snd_3631_);
v_inEmph_3644_ = lean_ctor_get_uint8(v_x_3604_, 0);
v_inBold_3645_ = lean_ctor_get_uint8(v_x_3604_, 1);
v_inLink_3646_ = lean_ctor_get_uint8(v_x_3604_, 2);
v_isSharedCheck_3677_ = !lean_is_exclusive(v_x_3604_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3648_ = v_x_3604_;
v_isShared_3649_ = v_isSharedCheck_3677_;
goto v_resetjp_3647_;
}
else
{
lean_dec(v_x_3604_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3677_;
goto v_resetjp_3647_;
}
v___jp_3635_:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; uint8_t v___x_3639_; 
v___x_3637_ = lean_string_utf8_byte_size(v_snd_3634_);
v___x_3638_ = lean_unsigned_to_nat(0u);
v___x_3639_ = lean_nat_dec_eq(v___x_3637_, v___x_3638_);
if (v___x_3639_ == 0)
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
v___x_3640_ = lean_unsigned_to_nat(1u);
v___x_3641_ = lean_mk_empty_array_with_capacity(v___x_3640_);
v___x_3642_ = lean_array_push(v___x_3641_, v_snd_3634_);
v___x_3643_ = lean_array_push(v_pieces_3636_, v___x_3642_);
v_pieces_3615_ = v___x_3643_;
goto v___jp_3614_;
}
else
{
lean_dec(v_snd_3634_);
v_pieces_3615_ = v_pieces_3636_;
goto v___jp_3614_;
}
}
v_resetjp_3647_:
{
uint8_t v___x_3650_; lean_object* v___x_3652_; 
v___x_3650_ = 1;
if (v_isShared_3649_ == 0)
{
v___x_3652_ = v___x_3648_;
goto v_reusejp_3651_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3676_, 1, v_inBold_3645_);
lean_ctor_set_uint8(v_reuseFailAlloc_3676_, 2, v_inLink_3646_);
v___x_3652_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3651_;
}
v_reusejp_3651_:
{
lean_object* v___x_3653_; 
lean_ctor_set_uint8(v___x_3652_, 0, v___x_3650_);
v___x_3653_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3652_, v_fst_3633_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3653_) == 0)
{
lean_object* v_a_3654_; lean_object* v_pieces_3656_; lean_object* v_pieces_3663_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v_a_3654_ = lean_ctor_get(v___x_3653_, 0);
lean_inc(v_a_3654_);
lean_dec_ref_known(v___x_3653_, 1);
v___x_3668_ = lean_unsigned_to_nat(0u);
v___x_3669_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_3670_ = lean_string_utf8_byte_size(v_fst_3632_);
v___x_3671_ = lean_nat_dec_eq(v___x_3670_, v___x_3668_);
if (v___x_3671_ == 0)
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___x_3672_ = lean_unsigned_to_nat(1u);
v___x_3673_ = lean_mk_empty_array_with_capacity(v___x_3672_);
v___x_3674_ = lean_array_push(v___x_3673_, v_fst_3632_);
v___x_3675_ = lean_array_push(v___x_3669_, v___x_3674_);
v_pieces_3663_ = v___x_3675_;
goto v___jp_3662_;
}
else
{
lean_dec(v_fst_3632_);
v_pieces_3663_ = v___x_3669_;
goto v___jp_3662_;
}
v___jp_3655_:
{
lean_object* v___x_3657_; 
v___x_3657_ = lean_array_push(v_pieces_3656_, v_a_3654_);
if (v_inEmph_3644_ == 0)
{
lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; 
v___x_3658_ = lean_unsigned_to_nat(1u);
v___x_3659_ = lean_mk_empty_array_with_capacity(v___x_3658_);
lean_dec_ref(v___x_3659_);
v___x_3660_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_3661_ = lean_array_push(v___x_3657_, v___x_3660_);
v_pieces_3636_ = v___x_3661_;
goto v___jp_3635_;
}
else
{
v_pieces_3636_ = v___x_3657_;
goto v___jp_3635_;
}
}
v___jp_3662_:
{
if (v_inEmph_3644_ == 0)
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3664_ = lean_unsigned_to_nat(1u);
v___x_3665_ = lean_mk_empty_array_with_capacity(v___x_3664_);
lean_dec_ref(v___x_3665_);
v___x_3666_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__5));
v___x_3667_ = lean_array_push(v_pieces_3663_, v___x_3666_);
v_pieces_3656_ = v___x_3667_;
goto v___jp_3655_;
}
else
{
v_pieces_3656_ = v_pieces_3663_;
goto v___jp_3655_;
}
}
}
else
{
lean_dec(v_snd_3634_);
lean_dec(v_fst_3632_);
return v___x_3653_;
}
}
}
}
}
}
case 2:
{
lean_object* v_content_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3735_; 
v_content_3680_ = lean_ctor_get(v_x_3605_, 0);
v_isSharedCheck_3735_ = !lean_is_exclusive(v_x_3605_);
if (v_isSharedCheck_3735_ == 0)
{
v___x_3682_ = v_x_3605_;
v_isShared_3683_ = v_isSharedCheck_3735_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_content_3680_);
lean_dec(v_x_3605_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3735_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
lean_ctor_set_tag(v___x_3682_, 9);
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v_content_3680_);
v___x_3685_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
lean_object* v___x_3686_; lean_object* v_snd_3687_; lean_object* v_fst_3688_; lean_object* v_fst_3689_; lean_object* v_snd_3690_; lean_object* v_pieces_3692_; uint8_t v_inEmph_3700_; uint8_t v_inBold_3701_; uint8_t v_inLink_3702_; lean_object* v___x_3704_; uint8_t v_isShared_3705_; uint8_t v_isSharedCheck_3733_; 
v___x_3686_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_trim___redArg(v___x_3685_);
v_snd_3687_ = lean_ctor_get(v___x_3686_, 1);
lean_inc(v_snd_3687_);
v_fst_3688_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_fst_3688_);
lean_dec_ref(v___x_3686_);
v_fst_3689_ = lean_ctor_get(v_snd_3687_, 0);
lean_inc(v_fst_3689_);
v_snd_3690_ = lean_ctor_get(v_snd_3687_, 1);
lean_inc(v_snd_3690_);
lean_dec(v_snd_3687_);
v_inEmph_3700_ = lean_ctor_get_uint8(v_x_3604_, 0);
v_inBold_3701_ = lean_ctor_get_uint8(v_x_3604_, 1);
v_inLink_3702_ = lean_ctor_get_uint8(v_x_3604_, 2);
v_isSharedCheck_3733_ = !lean_is_exclusive(v_x_3604_);
if (v_isSharedCheck_3733_ == 0)
{
v___x_3704_ = v_x_3604_;
v_isShared_3705_ = v_isSharedCheck_3733_;
goto v_resetjp_3703_;
}
else
{
lean_dec(v_x_3604_);
v___x_3704_ = lean_box(0);
v_isShared_3705_ = v_isSharedCheck_3733_;
goto v_resetjp_3703_;
}
v___jp_3691_:
{
lean_object* v___x_3693_; lean_object* v___x_3694_; uint8_t v___x_3695_; 
v___x_3693_ = lean_string_utf8_byte_size(v_snd_3690_);
v___x_3694_ = lean_unsigned_to_nat(0u);
v___x_3695_ = lean_nat_dec_eq(v___x_3693_, v___x_3694_);
if (v___x_3695_ == 0)
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; 
v___x_3696_ = lean_unsigned_to_nat(1u);
v___x_3697_ = lean_mk_empty_array_with_capacity(v___x_3696_);
v___x_3698_ = lean_array_push(v___x_3697_, v_snd_3690_);
v___x_3699_ = lean_array_push(v_pieces_3692_, v___x_3698_);
v_pieces_3611_ = v___x_3699_;
goto v___jp_3610_;
}
else
{
lean_dec(v_snd_3690_);
v_pieces_3611_ = v_pieces_3692_;
goto v___jp_3610_;
}
}
v_resetjp_3703_:
{
uint8_t v___x_3706_; lean_object* v___x_3708_; 
v___x_3706_ = 1;
if (v_isShared_3705_ == 0)
{
v___x_3708_ = v___x_3704_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3732_, 0, v_inEmph_3700_);
lean_ctor_set_uint8(v_reuseFailAlloc_3732_, 2, v_inLink_3702_);
v___x_3708_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
lean_object* v___x_3709_; 
lean_ctor_set_uint8(v___x_3708_, 1, v___x_3706_);
v___x_3709_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3708_, v_fst_3689_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3709_) == 0)
{
lean_object* v_a_3710_; lean_object* v_pieces_3712_; lean_object* v_pieces_3719_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; uint8_t v___x_3727_; 
v_a_3710_ = lean_ctor_get(v___x_3709_, 0);
lean_inc(v_a_3710_);
lean_dec_ref_known(v___x_3709_, 1);
v___x_3724_ = lean_unsigned_to_nat(0u);
v___x_3725_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_3726_ = lean_string_utf8_byte_size(v_fst_3688_);
v___x_3727_ = lean_nat_dec_eq(v___x_3726_, v___x_3724_);
if (v___x_3727_ == 0)
{
lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; 
v___x_3728_ = lean_unsigned_to_nat(1u);
v___x_3729_ = lean_mk_empty_array_with_capacity(v___x_3728_);
v___x_3730_ = lean_array_push(v___x_3729_, v_fst_3688_);
v___x_3731_ = lean_array_push(v___x_3725_, v___x_3730_);
v_pieces_3719_ = v___x_3731_;
goto v___jp_3718_;
}
else
{
lean_dec(v_fst_3688_);
v_pieces_3719_ = v___x_3725_;
goto v___jp_3718_;
}
v___jp_3711_:
{
lean_object* v___x_3713_; 
v___x_3713_ = lean_array_push(v_pieces_3712_, v_a_3710_);
if (v_inBold_3701_ == 0)
{
lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; 
v___x_3714_ = lean_unsigned_to_nat(1u);
v___x_3715_ = lean_mk_empty_array_with_capacity(v___x_3714_);
lean_dec_ref(v___x_3715_);
v___x_3716_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_3717_ = lean_array_push(v___x_3713_, v___x_3716_);
v_pieces_3692_ = v___x_3717_;
goto v___jp_3691_;
}
else
{
v_pieces_3692_ = v___x_3713_;
goto v___jp_3691_;
}
}
v___jp_3718_:
{
if (v_inBold_3701_ == 0)
{
lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3720_ = lean_unsigned_to_nat(1u);
v___x_3721_ = lean_mk_empty_array_with_capacity(v___x_3720_);
lean_dec_ref(v___x_3721_);
v___x_3722_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__8));
v___x_3723_ = lean_array_push(v_pieces_3719_, v___x_3722_);
v_pieces_3712_ = v___x_3723_;
goto v___jp_3711_;
}
else
{
v_pieces_3712_ = v_pieces_3719_;
goto v___jp_3711_;
}
}
}
else
{
lean_dec(v_snd_3690_);
lean_dec(v_fst_3688_);
return v___x_3709_;
}
}
}
}
}
}
case 3:
{
lean_object* v_string_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
lean_dec_ref(v_x_3604_);
v_string_3736_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_string_3736_);
lean_dec_ref_known(v_x_3605_, 1);
v___x_3737_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode(v_string_3736_);
v___x_3738_ = lean_unsigned_to_nat(1u);
v___x_3739_ = lean_mk_empty_array_with_capacity(v___x_3738_);
v___x_3740_ = lean_array_push(v___x_3739_, v___x_3737_);
v___x_3741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3741_, 0, v___x_3740_);
return v___x_3741_;
}
case 4:
{
uint8_t v_mode_3742_; 
lean_dec_ref(v_x_3604_);
v_mode_3742_ = lean_ctor_get_uint8(v_x_3605_, sizeof(void*)*1);
if (v_mode_3742_ == 0)
{
lean_object* v_string_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; 
v_string_3743_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_string_3743_);
lean_dec_ref_known(v_x_3605_, 1);
v___x_3744_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__9));
v___x_3745_ = lean_string_append(v___x_3744_, v_string_3743_);
lean_dec_ref(v_string_3743_);
v___x_3746_ = lean_string_append(v___x_3745_, v___x_3744_);
v___x_3747_ = lean_unsigned_to_nat(1u);
v___x_3748_ = lean_mk_empty_array_with_capacity(v___x_3747_);
v___x_3749_ = lean_array_push(v___x_3748_, v___x_3746_);
v___x_3750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3750_, 0, v___x_3749_);
return v___x_3750_;
}
else
{
lean_object* v_string_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; 
v_string_3751_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_string_3751_);
lean_dec_ref_known(v_x_3605_, 1);
v___x_3752_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__10));
v___x_3753_ = lean_string_append(v___x_3752_, v_string_3751_);
lean_dec_ref(v_string_3751_);
v___x_3754_ = lean_string_append(v___x_3753_, v___x_3752_);
v___x_3755_ = lean_unsigned_to_nat(1u);
v___x_3756_ = lean_mk_empty_array_with_capacity(v___x_3755_);
v___x_3757_ = lean_array_push(v___x_3756_, v___x_3754_);
v___x_3758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3758_, 0, v___x_3757_);
return v___x_3758_;
}
}
case 5:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
lean_dec_ref_known(v_x_3605_, 1);
lean_dec_ref(v_x_3604_);
v___x_3759_ = lean_unsigned_to_nat(2u);
v___x_3760_ = lean_mk_empty_array_with_capacity(v___x_3759_);
lean_dec_ref(v___x_3760_);
v___x_3761_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__11));
v___x_3762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
return v___x_3762_;
}
case 6:
{
uint8_t v_inLink_3763_; 
v_inLink_3763_ = lean_ctor_get_uint8(v_x_3604_, 2);
if (v_inLink_3763_ == 0)
{
lean_object* v_content_3764_; lean_object* v_url_3765_; uint8_t v_inEmph_3766_; uint8_t v_inBold_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3798_; 
v_content_3764_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_content_3764_);
v_url_3765_ = lean_ctor_get(v_x_3605_, 1);
lean_inc_ref(v_url_3765_);
lean_dec_ref_known(v_x_3605_, 2);
v_inEmph_3766_ = lean_ctor_get_uint8(v_x_3604_, 0);
v_inBold_3767_ = lean_ctor_get_uint8(v_x_3604_, 1);
v_isSharedCheck_3798_ = !lean_is_exclusive(v_x_3604_);
if (v_isSharedCheck_3798_ == 0)
{
v___x_3769_ = v_x_3604_;
v_isShared_3770_ = v_isSharedCheck_3798_;
goto v_resetjp_3768_;
}
else
{
lean_dec(v_x_3604_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3798_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
uint8_t v___x_3771_; lean_object* v___x_3773_; 
v___x_3771_ = 1;
if (v_isShared_3770_ == 0)
{
v___x_3773_ = v___x_3769_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3797_; 
v_reuseFailAlloc_3797_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_3797_, 0, v_inEmph_3766_);
lean_ctor_set_uint8(v_reuseFailAlloc_3797_, 1, v_inBold_3767_);
v___x_3773_ = v_reuseFailAlloc_3797_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
lean_ctor_set_uint8(v___x_3773_, 2, v___x_3771_);
v___x_3774_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_3774_, 0, v_content_3764_);
v___x_3775_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3773_, v___x_3774_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3775_) == 0)
{
lean_object* v_a_3776_; lean_object* v___x_3778_; uint8_t v_isShared_3779_; uint8_t v_isSharedCheck_3796_; 
v_a_3776_ = lean_ctor_get(v___x_3775_, 0);
v_isSharedCheck_3796_ = !lean_is_exclusive(v___x_3775_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3778_ = v___x_3775_;
v_isShared_3779_ = v_isSharedCheck_3796_;
goto v_resetjp_3777_;
}
else
{
lean_inc(v_a_3776_);
lean_dec(v___x_3775_);
v___x_3778_ = lean_box(0);
v_isShared_3779_ = v_isSharedCheck_3796_;
goto v_resetjp_3777_;
}
v_resetjp_3777_:
{
lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3794_; 
v___x_3780_ = lean_unsigned_to_nat(1u);
v___x_3781_ = lean_mk_empty_array_with_capacity(v___x_3780_);
v___x_3782_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_3783_ = lean_string_append(v___x_3782_, v_url_3765_);
lean_dec_ref(v_url_3765_);
v___x_3784_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_3785_ = lean_string_append(v___x_3783_, v___x_3784_);
v___x_3786_ = lean_array_push(v___x_3781_, v___x_3785_);
v___x_3787_ = lean_unsigned_to_nat(3u);
v___x_3788_ = lean_mk_empty_array_with_capacity(v___x_3787_);
lean_dec_ref(v___x_3788_);
v___x_3789_ = lean_obj_once(&l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16, &l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16_once, _init_l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__16);
v___x_3790_ = lean_array_push(v___x_3789_, v_a_3776_);
v___x_3791_ = lean_array_push(v___x_3790_, v___x_3786_);
v___x_3792_ = l_Lean_Doc_joinInlines(v___x_3791_);
lean_dec_ref(v___x_3791_);
if (v_isShared_3779_ == 0)
{
lean_ctor_set(v___x_3778_, 0, v___x_3792_);
v___x_3794_ = v___x_3778_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v___x_3792_);
v___x_3794_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
return v___x_3794_;
}
}
}
else
{
lean_dec_ref(v_url_3765_);
return v___x_3775_;
}
}
}
}
else
{
lean_object* v_content_3799_; size_t v_sz_3800_; size_t v___x_3801_; lean_object* v___x_3802_; 
v_content_3799_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_content_3799_);
lean_dec_ref_known(v_x_3605_, 2);
v_sz_3800_ = lean_array_size(v_content_3799_);
v___x_3801_ = ((size_t)0ULL);
v___x_3802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3604_, v_sz_3800_, v___x_3801_, v_content_3799_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3802_) == 0)
{
lean_object* v_a_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3811_; 
v_a_3803_ = lean_ctor_get(v___x_3802_, 0);
v_isSharedCheck_3811_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3805_ = v___x_3802_;
v_isShared_3806_ = v_isSharedCheck_3811_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_a_3803_);
lean_dec(v___x_3802_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3811_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3807_; lean_object* v___x_3809_; 
v___x_3807_ = l_Lean_Doc_joinInlines(v_a_3803_);
lean_dec(v_a_3803_);
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 0, v___x_3807_);
v___x_3809_ = v___x_3805_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v___x_3807_);
v___x_3809_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
return v___x_3809_;
}
}
}
else
{
lean_object* v_a_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3819_; 
v_a_3812_ = lean_ctor_get(v___x_3802_, 0);
v_isSharedCheck_3819_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3819_ == 0)
{
v___x_3814_ = v___x_3802_;
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_a_3812_);
lean_dec(v___x_3802_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3817_; 
if (v_isShared_3815_ == 0)
{
v___x_3817_ = v___x_3814_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3818_; 
v_reuseFailAlloc_3818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3818_, 0, v_a_3812_);
v___x_3817_ = v_reuseFailAlloc_3818_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
return v___x_3817_;
}
}
}
}
}
case 7:
{
lean_object* v_name_3820_; lean_object* v_content_3821_; size_t v_sz_3822_; size_t v___x_3823_; lean_object* v___x_3824_; 
v_name_3820_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_name_3820_);
v_content_3821_ = lean_ctor_get(v_x_3605_, 1);
lean_inc_ref(v_content_3821_);
lean_dec_ref_known(v_x_3605_, 2);
v_sz_3822_ = lean_array_size(v_content_3821_);
v___x_3823_ = ((size_t)0ULL);
v___x_3824_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3604_, v_sz_3822_, v___x_3823_, v_content_3821_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3824_) == 0)
{
lean_object* v_a_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; 
v_a_3825_ = lean_ctor_get(v___x_3824_, 0);
lean_inc(v_a_3825_);
lean_dec_ref_known(v___x_3824_, 1);
v___x_3826_ = ((lean_object*)(l_Lean_Doc_MarkdownM_run_x27___closed__1));
v___x_3827_ = l_Lean_Doc_joinInlines(v_a_3825_);
lean_dec(v_a_3825_);
v___x_3828_ = lean_array_to_list(v___x_3827_);
v___x_3829_ = l_String_intercalate(v___x_3826_, v___x_3828_);
lean_inc_ref(v_name_3820_);
v___x_3830_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_MarkdownM_addFootnote___redArg(v_name_3820_, v___x_3829_, v_a_3606_);
if (lean_ptr_tag(v___x_3830_) == 0)
{
lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3844_; 
v_isSharedCheck_3844_ = !lean_is_exclusive(v___x_3830_);
if (v_isSharedCheck_3844_ == 0)
{
lean_object* v_unused_3845_; 
v_unused_3845_ = lean_ctor_get(v___x_3830_, 0);
lean_dec(v_unused_3845_);
v___x_3832_ = v___x_3830_;
v_isShared_3833_ = v_isSharedCheck_3844_;
goto v_resetjp_3831_;
}
else
{
lean_dec(v___x_3830_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3844_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3842_; 
v___x_3834_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Doc_MarkdownM_run_x27_spec__0___closed__0));
v___x_3835_ = lean_string_append(v___x_3834_, v_name_3820_);
lean_dec_ref(v_name_3820_);
v___x_3836_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__17));
v___x_3837_ = lean_string_append(v___x_3835_, v___x_3836_);
v___x_3838_ = lean_unsigned_to_nat(1u);
v___x_3839_ = lean_mk_empty_array_with_capacity(v___x_3838_);
v___x_3840_ = lean_array_push(v___x_3839_, v___x_3837_);
if (v_isShared_3833_ == 0)
{
lean_ctor_set(v___x_3832_, 0, v___x_3840_);
v___x_3842_ = v___x_3832_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3840_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
else
{
lean_object* v_a_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3853_; 
lean_dec_ref(v_name_3820_);
v_a_3846_ = lean_ctor_get(v___x_3830_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___x_3830_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3848_ = v___x_3830_;
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_a_3846_);
lean_dec(v___x_3830_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v___x_3851_; 
if (v_isShared_3849_ == 0)
{
v___x_3851_ = v___x_3848_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v_a_3846_);
v___x_3851_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
return v___x_3851_;
}
}
}
}
else
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3861_; 
lean_dec_ref(v_name_3820_);
v_a_3854_ = lean_ctor_get(v___x_3824_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v___x_3824_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3856_ = v___x_3824_;
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3824_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3859_; 
if (v_isShared_3857_ == 0)
{
v___x_3859_ = v___x_3856_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3854_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
case 8:
{
lean_object* v_alt_3862_; lean_object* v_url_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; 
lean_dec_ref(v_x_3604_);
v_alt_3862_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_alt_3862_);
v_url_3863_ = lean_ctor_get(v_x_3605_, 1);
lean_inc_ref(v_url_3863_);
lean_dec_ref_known(v_x_3605_, 2);
v___x_3864_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__18));
v___x_3865_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_escape(v_alt_3862_);
lean_dec_ref(v_alt_3862_);
v___x_3866_ = lean_string_append(v___x_3864_, v___x_3865_);
lean_dec_ref(v___x_3865_);
v___x_3867_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__14));
v___x_3868_ = lean_string_append(v___x_3866_, v___x_3867_);
v___x_3869_ = lean_string_append(v___x_3868_, v_url_3863_);
lean_dec_ref(v_url_3863_);
v___x_3870_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__15));
v___x_3871_ = lean_string_append(v___x_3869_, v___x_3870_);
v___x_3872_ = lean_unsigned_to_nat(1u);
v___x_3873_ = lean_mk_empty_array_with_capacity(v___x_3872_);
v___x_3874_ = lean_array_push(v___x_3873_, v___x_3871_);
v___x_3875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3875_, 0, v___x_3874_);
return v___x_3875_;
}
case 9:
{
lean_object* v_content_3876_; size_t v_sz_3877_; size_t v___x_3878_; lean_object* v___x_3879_; 
v_content_3876_ = lean_ctor_get(v_x_3605_, 0);
lean_inc_ref(v_content_3876_);
lean_dec_ref_known(v_x_3605_, 1);
v_sz_3877_ = lean_array_size(v_content_3876_);
v___x_3878_ = ((size_t)0ULL);
v___x_3879_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3604_, v_sz_3877_, v___x_3878_, v_content_3876_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3879_) == 0)
{
lean_object* v_a_3880_; lean_object* v___x_3882_; uint8_t v_isShared_3883_; uint8_t v_isSharedCheck_3888_; 
v_a_3880_ = lean_ctor_get(v___x_3879_, 0);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3879_);
if (v_isSharedCheck_3888_ == 0)
{
v___x_3882_ = v___x_3879_;
v_isShared_3883_ = v_isSharedCheck_3888_;
goto v_resetjp_3881_;
}
else
{
lean_inc(v_a_3880_);
lean_dec(v___x_3879_);
v___x_3882_ = lean_box(0);
v_isShared_3883_ = v_isSharedCheck_3888_;
goto v_resetjp_3881_;
}
v_resetjp_3881_:
{
lean_object* v___x_3884_; lean_object* v___x_3886_; 
v___x_3884_ = l_Lean_Doc_joinInlines(v_a_3880_);
lean_dec(v_a_3880_);
if (v_isShared_3883_ == 0)
{
lean_ctor_set(v___x_3882_, 0, v___x_3884_);
v___x_3886_ = v___x_3882_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v___x_3884_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
}
else
{
lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3896_; 
v_a_3889_ = lean_ctor_get(v___x_3879_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v___x_3879_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3891_ = v___x_3879_;
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_dec(v___x_3879_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3894_; 
if (v_isShared_3892_ == 0)
{
v___x_3894_ = v___x_3891_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3895_; 
v_reuseFailAlloc_3895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3895_, 0, v_a_3889_);
v___x_3894_ = v_reuseFailAlloc_3895_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
return v___x_3894_;
}
}
}
}
case 10:
{
lean_object* v_container_3897_; 
v_container_3897_ = lean_ctor_get(v_x_3605_, 0);
if (lean_obj_tag(v_container_3897_) == 0)
{
lean_object* v_content_3898_; lean_object* v_val_3899_; lean_object* v___f_3900_; size_t v_sz_3901_; size_t v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v_fallback_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; 
lean_inc_ref(v_container_3897_);
v_content_3898_ = lean_ctor_get(v_x_3605_, 1);
lean_inc_ref_n(v_content_3898_, 2);
lean_dec_ref_known(v_x_3605_, 2);
v_val_3899_ = lean_ctor_get(v_container_3897_, 0);
lean_inc(v_val_3899_);
lean_dec_ref_known(v_container_3897_, 1);
lean_inc_ref_n(v_x_3604_, 2);
v___f_3900_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3900_, 0, v_x_3604_);
v_sz_3901_ = lean_array_size(v_content_3898_);
v___x_3902_ = ((size_t)0ULL);
v___x_3903_ = lean_box_usize(v_sz_3901_);
v___x_3904_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1));
v_fallback_3905_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v_fallback_3905_, 0, v_x_3604_);
lean_closure_set(v_fallback_3905_, 1, v___x_3903_);
lean_closure_set(v_fallback_3905_, 2, v___x_3904_);
lean_closure_set(v_fallback_3905_, 3, v_content_3898_);
v___x_3906_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_3899_);
v___x_3907_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineRendererForUnsafe(v___x_3906_, v_a_3607_, v_a_3608_);
lean_dec(v___x_3906_);
if (lean_ptr_tag(v___x_3907_) == 0)
{
lean_object* v_a_3908_; 
v_a_3908_ = lean_ctor_get(v___x_3907_, 0);
lean_inc(v_a_3908_);
lean_dec_ref_known(v___x_3907_, 1);
if (!lean_is_scalar(v_a_3908_))
{
lean_object* v_val_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; 
lean_dec_ref(v_x_3604_);
v_val_3927_ = lean_ctor_get(v_a_3908_, 0);
lean_inc(v_val_3927_);
lean_dec_ref_known(v_a_3908_, 1);
v___x_3928_ = lean_apply_3(v_val_3927_, v___f_3900_, v_val_3899_, v_content_3898_);
v___x_3929_ = l_Lean_Doc_withRendererFallback(v_fallback_3905_, v___x_3928_, v_a_3606_, v_a_3607_, v_a_3608_);
return v___x_3929_;
}
else
{
lean_object* v___x_3909_; 
lean_dec_ref(v_fallback_3905_);
lean_dec_ref(v___f_3900_);
lean_dec(v_val_3899_);
v___x_3909_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3604_, v_sz_3901_, v___x_3902_, v_content_3898_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3909_) == 0)
{
lean_object* v_a_3910_; lean_object* v___x_3912_; uint8_t v_isShared_3913_; uint8_t v_isSharedCheck_3918_; 
v_a_3910_ = lean_ctor_get(v___x_3909_, 0);
v_isSharedCheck_3918_ = !lean_is_exclusive(v___x_3909_);
if (v_isSharedCheck_3918_ == 0)
{
v___x_3912_ = v___x_3909_;
v_isShared_3913_ = v_isSharedCheck_3918_;
goto v_resetjp_3911_;
}
else
{
lean_inc(v_a_3910_);
lean_dec(v___x_3909_);
v___x_3912_ = lean_box(0);
v_isShared_3913_ = v_isSharedCheck_3918_;
goto v_resetjp_3911_;
}
v_resetjp_3911_:
{
lean_object* v___x_3914_; lean_object* v___x_3916_; 
v___x_3914_ = l_Lean_Doc_joinInlines(v_a_3910_);
lean_dec(v_a_3910_);
if (v_isShared_3913_ == 0)
{
lean_ctor_set(v___x_3912_, 0, v___x_3914_);
v___x_3916_ = v___x_3912_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v___x_3914_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
else
{
lean_object* v_a_3919_; lean_object* v___x_3921_; uint8_t v_isShared_3922_; uint8_t v_isSharedCheck_3926_; 
v_a_3919_ = lean_ctor_get(v___x_3909_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v___x_3909_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3921_ = v___x_3909_;
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
else
{
lean_inc(v_a_3919_);
lean_dec(v___x_3909_);
v___x_3921_ = lean_box(0);
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
v_resetjp_3920_:
{
lean_object* v___x_3924_; 
if (v_isShared_3922_ == 0)
{
v___x_3924_ = v___x_3921_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v_a_3919_);
v___x_3924_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
return v___x_3924_;
}
}
}
}
}
else
{
lean_object* v_a_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3937_; 
lean_dec_ref(v_fallback_3905_);
lean_dec_ref(v___f_3900_);
lean_dec(v_val_3899_);
lean_dec_ref(v_content_3898_);
lean_dec_ref(v_x_3604_);
v_a_3930_ = lean_ctor_get(v___x_3907_, 0);
v_isSharedCheck_3937_ = !lean_is_exclusive(v___x_3907_);
if (v_isSharedCheck_3937_ == 0)
{
v___x_3932_ = v___x_3907_;
v_isShared_3933_ = v_isSharedCheck_3937_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_a_3930_);
lean_dec(v___x_3907_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3937_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v___x_3935_; 
if (v_isShared_3933_ == 0)
{
v___x_3935_ = v___x_3932_;
goto v_reusejp_3934_;
}
else
{
lean_object* v_reuseFailAlloc_3936_; 
v_reuseFailAlloc_3936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3936_, 0, v_a_3930_);
v___x_3935_ = v_reuseFailAlloc_3936_;
goto v_reusejp_3934_;
}
v_reusejp_3934_:
{
return v___x_3935_;
}
}
}
}
else
{
lean_object* v_content_3938_; size_t v_sz_3939_; size_t v___x_3940_; lean_object* v___x_3941_; 
v_content_3938_ = lean_ctor_get(v_x_3605_, 1);
lean_inc_ref(v_content_3938_);
lean_dec_ref_known(v_x_3605_, 2);
v_sz_3939_ = lean_array_size(v_content_3938_);
v___x_3940_ = ((size_t)0ULL);
v___x_3941_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3604_, v_sz_3939_, v___x_3940_, v_content_3938_, v_a_3606_, v_a_3607_, v_a_3608_);
if (lean_ptr_tag(v___x_3941_) == 0)
{
lean_object* v_a_3942_; lean_object* v___x_3944_; uint8_t v_isShared_3945_; uint8_t v_isSharedCheck_3950_; 
v_a_3942_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_3950_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_3950_ == 0)
{
v___x_3944_ = v___x_3941_;
v_isShared_3945_ = v_isSharedCheck_3950_;
goto v_resetjp_3943_;
}
else
{
lean_inc(v_a_3942_);
lean_dec(v___x_3941_);
v___x_3944_ = lean_box(0);
v_isShared_3945_ = v_isSharedCheck_3950_;
goto v_resetjp_3943_;
}
v_resetjp_3943_:
{
lean_object* v___x_3946_; lean_object* v___x_3948_; 
v___x_3946_ = l_Lean_Doc_joinInlines(v_a_3942_);
lean_dec(v_a_3942_);
if (v_isShared_3945_ == 0)
{
lean_ctor_set(v___x_3944_, 0, v___x_3946_);
v___x_3948_ = v___x_3944_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3949_; 
v_reuseFailAlloc_3949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3949_, 0, v___x_3946_);
v___x_3948_ = v_reuseFailAlloc_3949_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
return v___x_3948_;
}
}
}
else
{
lean_object* v_a_3951_; lean_object* v___x_3953_; uint8_t v_isShared_3954_; uint8_t v_isSharedCheck_3958_; 
v_a_3951_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_3958_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_3958_ == 0)
{
v___x_3953_ = v___x_3941_;
v_isShared_3954_ = v_isSharedCheck_3958_;
goto v_resetjp_3952_;
}
else
{
lean_inc(v_a_3951_);
lean_dec(v___x_3941_);
v___x_3953_ = lean_box(0);
v_isShared_3954_ = v_isSharedCheck_3958_;
goto v_resetjp_3952_;
}
v_resetjp_3952_:
{
lean_object* v___x_3956_; 
if (v_isShared_3954_ == 0)
{
v___x_3956_ = v___x_3953_;
goto v_reusejp_3955_;
}
else
{
lean_object* v_reuseFailAlloc_3957_; 
v_reuseFailAlloc_3957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3957_, 0, v_a_3951_);
v___x_3956_ = v_reuseFailAlloc_3957_;
goto v_reusejp_3955_;
}
v_reusejp_3955_:
{
return v___x_3956_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3610_:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3612_ = l_Lean_Doc_joinInlines(v_pieces_3611_);
lean_dec_ref(v_pieces_3611_);
v___x_3613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3612_);
return v___x_3613_;
}
v___jp_3614_:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3616_ = l_Lean_Doc_joinInlines(v_pieces_3615_);
lean_dec_ref(v_pieces_3615_);
v___x_3617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3616_);
return v___x_3617_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___lam__0(lean_object* v_x_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_){
_start:
{
lean_object* v___x_3965_; 
v___x_3965_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3959_, v___y_3960_, v___y_3961_, v___y_3962_, v___y_3963_);
return v___x_3965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3966_, lean_object* v_sz_3967_, lean_object* v_i_3968_, lean_object* v_bs_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
size_t v_sz_boxed_3974_; size_t v_i_boxed_3975_; lean_object* v_res_3976_; 
v_sz_boxed_3974_ = lean_unbox_usize(v_sz_3967_);
lean_dec(v_sz_3967_);
v_i_boxed_3975_ = lean_unbox_usize(v_i_3968_);
lean_dec(v_i_3968_);
v_res_3976_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0_spec__1(v_x_3966_, v_sz_boxed_3974_, v_i_boxed_3975_, v_bs_3969_, v___y_3970_, v___y_3971_, v___y_3972_);
lean_dec(v___y_3972_);
lean_dec_ref(v___y_3971_);
lean_dec(v___y_3970_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed(lean_object* v_x_3977_, lean_object* v_x_3978_, lean_object* v_a_3979_, lean_object* v_a_3980_, lean_object* v_a_3981_, lean_object* v_a_3982_){
_start:
{
lean_object* v_res_3983_; 
v_res_3983_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v_x_3977_, v_x_3978_, v_a_3979_, v_a_3980_, v_a_3981_);
lean_dec(v_a_3981_);
lean_dec_ref(v_a_3980_);
lean_dec(v_a_3979_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(lean_object* v___x_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_){
_start:
{
lean_object* v___x_3990_; 
v___x_3990_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0___boxed(lean_object* v___x_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_){
_start:
{
lean_object* v_res_3997_; 
v_res_3997_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__0(v___x_3991_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_);
lean_dec(v___y_3995_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3993_);
return v_res_3997_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(lean_object* v_x_3998_, lean_object* v_x_3999_){
_start:
{
lean_object* v_zero_4000_; uint8_t v_isZero_4001_; 
v_zero_4000_ = lean_unsigned_to_nat(0u);
v_isZero_4001_ = lean_nat_dec_eq(v_x_3998_, v_zero_4000_);
if (v_isZero_4001_ == 1)
{
lean_dec(v_x_3998_);
return v_x_3999_;
}
else
{
uint32_t v___x_4002_; lean_object* v_one_4003_; lean_object* v_n_4004_; lean_object* v___x_4005_; 
v___x_4002_ = 32;
v_one_4003_ = lean_unsigned_to_nat(1u);
v_n_4004_ = lean_nat_sub(v_x_3998_, v_one_4003_);
lean_dec(v_x_3998_);
v___x_4005_ = lean_string_push(v_x_3999_, v___x_4002_);
v_x_3998_ = v_n_4004_;
v_x_3999_ = v___x_4005_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(size_t v_sz_4007_, size_t v_i_4008_, lean_object* v_bs_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_){
_start:
{
uint8_t v___x_4014_; 
v___x_4014_ = lean_usize_dec_lt(v_i_4008_, v_sz_4007_);
if (v___x_4014_ == 0)
{
lean_object* v___x_4015_; 
v___x_4015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4015_, 0, v_bs_4009_);
return v___x_4015_;
}
else
{
lean_object* v_v_4016_; lean_object* v___x_4017_; lean_object* v_bs_x27_4018_; size_t v_sz_4019_; size_t v___x_4020_; lean_object* v___x_4021_; 
v_v_4016_ = lean_array_uget(v_bs_4009_, v_i_4008_);
v___x_4017_ = lean_unsigned_to_nat(0u);
v_bs_x27_4018_ = lean_array_uset(v_bs_4009_, v_i_4008_, v___x_4017_);
v_sz_4019_ = lean_array_size(v_v_4016_);
v___x_4020_ = ((size_t)0ULL);
v___x_4021_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4019_, v___x_4020_, v_v_4016_, v___y_4010_, v___y_4011_, v___y_4012_);
if (lean_ptr_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; size_t v___x_4027_; size_t v___x_4028_; lean_object* v___x_4029_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
lean_inc(v_a_4022_);
lean_dec_ref_known(v___x_4021_, 1);
v___x_4023_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_4024_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_4025_ = l_Lean_Doc_joinBlocks(v_a_4022_);
lean_dec(v_a_4022_);
v___x_4026_ = l_Lean_Doc_prefixListLines(v___x_4023_, v___x_4024_, v___x_4025_);
v___x_4027_ = ((size_t)1ULL);
v___x_4028_ = lean_usize_add(v_i_4008_, v___x_4027_);
v___x_4029_ = lean_array_uset(v_bs_x27_4018_, v_i_4008_, v___x_4026_);
v_i_4008_ = v___x_4028_;
v_bs_4009_ = v___x_4029_;
goto _start;
}
else
{
lean_dec_ref(v_bs_x27_4018_);
return v___x_4021_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(lean_object* v_as_4031_, size_t v_sz_4032_, size_t v_i_4033_, lean_object* v_b_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_){
_start:
{
uint8_t v___x_4039_; 
v___x_4039_ = lean_usize_dec_lt(v_i_4033_, v_sz_4032_);
if (v___x_4039_ == 0)
{
lean_object* v___x_4040_; 
v___x_4040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4040_, 0, v_b_4034_);
return v___x_4040_;
}
else
{
lean_object* v_fst_4041_; lean_object* v_snd_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4076_; 
v_fst_4041_ = lean_ctor_get(v_b_4034_, 0);
v_snd_4042_ = lean_ctor_get(v_b_4034_, 1);
v_isSharedCheck_4076_ = !lean_is_exclusive(v_b_4034_);
if (v_isSharedCheck_4076_ == 0)
{
v___x_4044_ = v_b_4034_;
v_isShared_4045_ = v_isSharedCheck_4076_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_snd_4042_);
lean_inc(v_fst_4041_);
lean_dec(v_b_4034_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4076_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
lean_object* v___x_4046_; lean_object* v_a_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; size_t v_sz_4054_; size_t v___x_4055_; lean_object* v___x_4056_; 
v___x_4046_ = lean_unsigned_to_nat(1u);
v_a_4047_ = lean_array_uget_borrowed(v_as_4031_, v_i_4033_);
v___x_4048_ = l_Nat_reprFast(v_snd_4042_);
v___x_4049_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__2___closed__0));
v___x_4050_ = lean_string_append(v___x_4048_, v___x_4049_);
v___x_4051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_4052_ = lean_string_utf8_byte_size(v___x_4050_);
v___x_4053_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__6(v___x_4052_, v___x_4051_);
v_sz_4054_ = lean_array_size(v_a_4047_);
v___x_4055_ = ((size_t)0ULL);
lean_inc(v_a_4047_);
v___x_4056_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4054_, v___x_4055_, v_a_4047_, v___y_4035_, v___y_4036_, v___y_4037_);
if (lean_ptr_tag(v___x_4056_) == 0)
{
lean_object* v_a_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4063_; 
v_a_4057_ = lean_ctor_get(v___x_4056_, 0);
lean_inc(v_a_4057_);
lean_dec_ref_known(v___x_4056_, 1);
v___x_4058_ = l_Lean_Doc_joinBlocks(v_a_4057_);
lean_dec(v_a_4057_);
v___x_4059_ = l_Lean_Doc_prefixListLines(v___x_4050_, v___x_4053_, v___x_4058_);
v___x_4060_ = lean_array_push(v_fst_4041_, v___x_4059_);
v___x_4061_ = lean_nat_add(v_snd_4042_, v___x_4046_);
lean_dec(v_snd_4042_);
if (v_isShared_4045_ == 0)
{
lean_ctor_set(v___x_4044_, 1, v___x_4061_);
lean_ctor_set(v___x_4044_, 0, v___x_4060_);
v___x_4063_ = v___x_4044_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v___x_4060_);
lean_ctor_set(v_reuseFailAlloc_4067_, 1, v___x_4061_);
v___x_4063_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
size_t v___x_4064_; size_t v___x_4065_; 
v___x_4064_ = ((size_t)1ULL);
v___x_4065_ = lean_usize_add(v_i_4033_, v___x_4064_);
v_i_4033_ = v___x_4065_;
v_b_4034_ = v___x_4063_;
goto _start;
}
}
else
{
lean_object* v_a_4068_; lean_object* v___x_4070_; uint8_t v_isShared_4071_; uint8_t v_isSharedCheck_4075_; 
lean_dec_ref(v___x_4053_);
lean_dec_ref(v___x_4050_);
lean_del_object(v___x_4044_);
lean_dec(v_snd_4042_);
lean_dec(v_fst_4041_);
v_a_4068_ = lean_ctor_get(v___x_4056_, 0);
v_isSharedCheck_4075_ = !lean_is_exclusive(v___x_4056_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4070_ = v___x_4056_;
v_isShared_4071_ = v_isSharedCheck_4075_;
goto v_resetjp_4069_;
}
else
{
lean_inc(v_a_4068_);
lean_dec(v___x_4056_);
v___x_4070_ = lean_box(0);
v_isShared_4071_ = v_isSharedCheck_4075_;
goto v_resetjp_4069_;
}
v_resetjp_4069_:
{
lean_object* v___x_4073_; 
if (v_isShared_4071_ == 0)
{
v___x_4073_ = v___x_4070_;
goto v_reusejp_4072_;
}
else
{
lean_object* v_reuseFailAlloc_4074_; 
v_reuseFailAlloc_4074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4074_, 0, v_a_4068_);
v___x_4073_ = v_reuseFailAlloc_4074_;
goto v_reusejp_4072_;
}
v_reusejp_4072_:
{
return v___x_4073_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(size_t v_sz_4077_, size_t v_i_4078_, lean_object* v_bs_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_){
_start:
{
uint8_t v___x_4084_; 
v___x_4084_ = lean_usize_dec_lt(v_i_4078_, v_sz_4077_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; 
v___x_4085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4085_, 0, v_bs_4079_);
return v___x_4085_;
}
else
{
lean_object* v_v_4086_; lean_object* v___x_4087_; lean_object* v_term_4088_; lean_object* v_desc_4089_; lean_object* v___x_4090_; lean_object* v_bs_x27_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v_v_4086_ = lean_array_uget_borrowed(v_bs_4079_, v_i_4078_);
v___x_4087_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v_term_4088_ = lean_ctor_get(v_v_4086_, 0);
lean_inc_ref(v_term_4088_);
v_desc_4089_ = lean_ctor_get(v_v_4086_, 1);
lean_inc_ref(v_desc_4089_);
v___x_4090_ = lean_unsigned_to_nat(0u);
v_bs_x27_4091_ = lean_array_uset(v_bs_4079_, v_i_4078_, v___x_4090_);
v___x_4092_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_term_4088_);
v___x_4093_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_4087_, v___x_4092_, v___y_4080_, v___y_4081_, v___y_4082_);
if (lean_ptr_tag(v___x_4093_) == 0)
{
lean_object* v_a_4094_; size_t v_sz_4095_; size_t v___x_4096_; lean_object* v___x_4097_; 
v_a_4094_ = lean_ctor_get(v___x_4093_, 0);
lean_inc(v_a_4094_);
lean_dec_ref_known(v___x_4093_, 1);
v_sz_4095_ = lean_array_size(v_desc_4089_);
v___x_4096_ = ((size_t)0ULL);
lean_inc_ref(v_desc_4089_);
v___x_4097_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4095_, v___x_4096_, v_desc_4089_, v___y_4080_, v___y_4081_, v___y_4082_);
if (lean_ptr_tag(v___x_4097_) == 0)
{
lean_object* v_a_4098_; lean_object* v___y_4100_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; uint8_t v___x_4117_; 
v_a_4098_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4098_);
lean_dec_ref_known(v___x_4097_, 1);
v___x_4108_ = lean_unsigned_to_nat(1u);
v___x_4109_ = lean_mk_empty_array_with_capacity(v___x_4108_);
v___x_4110_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__3___closed__1));
v___x_4111_ = lean_unsigned_to_nat(2u);
v___x_4112_ = lean_mk_empty_array_with_capacity(v___x_4111_);
v___x_4113_ = lean_array_push(v___x_4112_, v_a_4094_);
v___x_4114_ = lean_array_push(v___x_4113_, v___x_4110_);
v___x_4115_ = l_Lean_Doc_joinInlines(v___x_4114_);
lean_dec_ref(v___x_4114_);
v___x_4116_ = lean_array_get_size(v_desc_4089_);
lean_dec_ref(v_desc_4089_);
v___x_4117_ = lean_nat_dec_le(v___x_4116_, v___x_4108_);
if (v___x_4117_ == 0)
{
lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; 
v___x_4118_ = lean_array_push(v___x_4109_, v___x_4115_);
v___x_4119_ = l_Array_append___redArg(v___x_4118_, v_a_4098_);
lean_dec(v_a_4098_);
v___x_4120_ = l_Lean_Doc_joinBlocks(v___x_4119_);
lean_dec_ref(v___x_4119_);
v___y_4100_ = v___x_4120_;
goto v___jp_4099_;
}
else
{
lean_object* v___x_4121_; lean_object* v___x_4122_; 
lean_dec_ref(v___x_4109_);
v___x_4121_ = l_Lean_Doc_joinBlocks(v_a_4098_);
lean_dec(v_a_4098_);
v___x_4122_ = l_Array_append___redArg(v___x_4115_, v___x_4121_);
lean_dec_ref(v___x_4121_);
v___y_4100_ = v___x_4122_;
goto v___jp_4099_;
}
v___jp_4099_:
{
lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; size_t v___x_4104_; size_t v___x_4105_; lean_object* v___x_4106_; 
v___x_4101_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__0));
v___x_4102_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___lam__0___closed__1));
v___x_4103_ = l_Lean_Doc_prefixListLines(v___x_4101_, v___x_4102_, v___y_4100_);
v___x_4104_ = ((size_t)1ULL);
v___x_4105_ = lean_usize_add(v_i_4078_, v___x_4104_);
v___x_4106_ = lean_array_uset(v_bs_x27_4091_, v_i_4078_, v___x_4103_);
v_i_4078_ = v___x_4105_;
v_bs_4079_ = v___x_4106_;
goto _start;
}
}
else
{
lean_dec(v_a_4094_);
lean_dec_ref(v_bs_x27_4091_);
lean_dec_ref(v_desc_4089_);
return v___x_4097_;
}
}
else
{
lean_object* v_a_4123_; lean_object* v___x_4125_; uint8_t v_isShared_4126_; uint8_t v_isSharedCheck_4130_; 
lean_dec_ref(v_bs_x27_4091_);
lean_dec_ref(v_desc_4089_);
v_a_4123_ = lean_ctor_get(v___x_4093_, 0);
v_isSharedCheck_4130_ = !lean_is_exclusive(v___x_4093_);
if (v_isSharedCheck_4130_ == 0)
{
v___x_4125_ = v___x_4093_;
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
else
{
lean_inc(v_a_4123_);
lean_dec(v___x_4093_);
v___x_4125_ = lean_box(0);
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
v_resetjp_4124_:
{
lean_object* v___x_4128_; 
if (v_isShared_4126_ == 0)
{
v___x_4128_ = v___x_4125_;
goto v_reusejp_4127_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v_a_4123_);
v___x_4128_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4127_;
}
v_reusejp_4127_:
{
return v___x_4128_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed(lean_object* v_x_4131_, lean_object* v_a_4132_, lean_object* v_a_4133_, lean_object* v_a_4134_, lean_object* v_a_4135_){
_start:
{
lean_object* v_res_4136_; 
v_res_4136_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(v_x_4131_, v_a_4132_, v_a_4133_, v_a_4134_);
lean_dec(v_a_4134_);
lean_dec_ref(v_a_4133_);
lean_dec(v_a_4132_);
return v_res_4136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed(lean_object* v_sz_4139_, lean_object* v___x_4140_, lean_object* v_content_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
size_t v_sz_boxed_4146_; size_t v___x_4236__boxed_4147_; lean_object* v_res_4148_; 
v_sz_boxed_4146_ = lean_unbox_usize(v_sz_4139_);
lean_dec(v_sz_4139_);
v___x_4236__boxed_4147_ = lean_unbox_usize(v___x_4140_);
lean_dec(v___x_4140_);
v_res_4148_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(v_sz_boxed_4146_, v___x_4236__boxed_4147_, v_content_4141_, v___y_4142_, v___y_4143_, v___y_4144_);
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
lean_dec(v___y_4142_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(lean_object* v_x_4149_, lean_object* v_a_4150_, lean_object* v_a_4151_, lean_object* v_a_4152_){
_start:
{
switch(lean_ptr_tag(v_x_4149_))
{
case 0:
{
lean_object* v_contents_4154_; lean_object* v___x_4156_; uint8_t v_isShared_4157_; uint8_t v_isSharedCheck_4163_; 
v_contents_4154_ = lean_ctor_get(v_x_4149_, 0);
v_isSharedCheck_4163_ = !lean_is_exclusive(v_x_4149_);
if (v_isSharedCheck_4163_ == 0)
{
v___x_4156_ = v_x_4149_;
v_isShared_4157_ = v_isSharedCheck_4163_;
goto v_resetjp_4155_;
}
else
{
lean_inc(v_contents_4154_);
lean_dec(v_x_4149_);
v___x_4156_ = lean_box(0);
v_isShared_4157_ = v_isSharedCheck_4163_;
goto v_resetjp_4155_;
}
v_resetjp_4155_:
{
lean_object* v___x_4158_; lean_object* v___x_4160_; 
v___x_4158_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
if (v_isShared_4157_ == 0)
{
lean_ctor_set_tag(v___x_4156_, 9);
v___x_4160_ = v___x_4156_;
goto v_reusejp_4159_;
}
else
{
lean_object* v_reuseFailAlloc_4162_; 
v_reuseFailAlloc_4162_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4162_, 0, v_contents_4154_);
v___x_4160_ = v_reuseFailAlloc_4162_;
goto v_reusejp_4159_;
}
v_reusejp_4159_:
{
lean_object* v___x_4161_; 
v___x_4161_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_4158_, v___x_4160_, v_a_4150_, v_a_4151_, v_a_4152_);
return v___x_4161_;
}
}
}
case 1:
{
lean_object* v_content_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4173_; 
v_content_4164_ = lean_ctor_get(v_x_4149_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v_x_4149_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4166_ = v_x_4149_;
v_isShared_4167_ = v_isSharedCheck_4173_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_content_4164_);
lean_dec(v_x_4149_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4173_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4171_; 
v___x_4168_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_4169_ = l_Lean_Doc_codeBlockLines(v_content_4164_, v___x_4168_);
if (v_isShared_4167_ == 0)
{
lean_ctor_set_tag(v___x_4166_, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4169_);
v___x_4171_ = v___x_4166_;
goto v_reusejp_4170_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v___x_4169_);
v___x_4171_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4170_;
}
v_reusejp_4170_:
{
return v___x_4171_;
}
}
}
case 2:
{
lean_object* v_items_4174_; size_t v_sz_4175_; size_t v___x_4176_; lean_object* v___x_4177_; 
v_items_4174_ = lean_ctor_get(v_x_4149_, 0);
lean_inc_ref(v_items_4174_);
lean_dec_ref_known(v_x_4149_, 1);
v_sz_4175_ = lean_array_size(v_items_4174_);
v___x_4176_ = ((size_t)0ULL);
v___x_4177_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(v_sz_4175_, v___x_4176_, v_items_4174_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4177_) == 0)
{
lean_object* v_a_4178_; lean_object* v___x_4180_; uint8_t v_isShared_4181_; uint8_t v_isSharedCheck_4186_; 
v_a_4178_ = lean_ctor_get(v___x_4177_, 0);
v_isSharedCheck_4186_ = !lean_is_exclusive(v___x_4177_);
if (v_isSharedCheck_4186_ == 0)
{
v___x_4180_ = v___x_4177_;
v_isShared_4181_ = v_isSharedCheck_4186_;
goto v_resetjp_4179_;
}
else
{
lean_inc(v_a_4178_);
lean_dec(v___x_4177_);
v___x_4180_ = lean_box(0);
v_isShared_4181_ = v_isSharedCheck_4186_;
goto v_resetjp_4179_;
}
v_resetjp_4179_:
{
lean_object* v___x_4182_; lean_object* v___x_4184_; 
v___x_4182_ = l_Lean_Doc_joinBlocks(v_a_4178_);
lean_dec(v_a_4178_);
if (v_isShared_4181_ == 0)
{
lean_ctor_set(v___x_4180_, 0, v___x_4182_);
v___x_4184_ = v___x_4180_;
goto v_reusejp_4183_;
}
else
{
lean_object* v_reuseFailAlloc_4185_; 
v_reuseFailAlloc_4185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4185_, 0, v___x_4182_);
v___x_4184_ = v_reuseFailAlloc_4185_;
goto v_reusejp_4183_;
}
v_reusejp_4183_:
{
return v___x_4184_;
}
}
}
else
{
lean_object* v_a_4187_; lean_object* v___x_4189_; uint8_t v_isShared_4190_; uint8_t v_isSharedCheck_4194_; 
v_a_4187_ = lean_ctor_get(v___x_4177_, 0);
v_isSharedCheck_4194_ = !lean_is_exclusive(v___x_4177_);
if (v_isSharedCheck_4194_ == 0)
{
v___x_4189_ = v___x_4177_;
v_isShared_4190_ = v_isSharedCheck_4194_;
goto v_resetjp_4188_;
}
else
{
lean_inc(v_a_4187_);
lean_dec(v___x_4177_);
v___x_4189_ = lean_box(0);
v_isShared_4190_ = v_isSharedCheck_4194_;
goto v_resetjp_4188_;
}
v_resetjp_4188_:
{
lean_object* v___x_4192_; 
if (v_isShared_4190_ == 0)
{
v___x_4192_ = v___x_4189_;
goto v_reusejp_4191_;
}
else
{
lean_object* v_reuseFailAlloc_4193_; 
v_reuseFailAlloc_4193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4193_, 0, v_a_4187_);
v___x_4192_ = v_reuseFailAlloc_4193_;
goto v_reusejp_4191_;
}
v_reusejp_4191_:
{
return v___x_4192_;
}
}
}
}
case 3:
{
lean_object* v_start_4195_; lean_object* v_items_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4230_; 
v_start_4195_ = lean_ctor_get(v_x_4149_, 0);
v_items_4196_ = lean_ctor_get(v_x_4149_, 1);
v_isSharedCheck_4230_ = !lean_is_exclusive(v_x_4149_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4198_ = v_x_4149_;
v_isShared_4199_ = v_isSharedCheck_4230_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_items_4196_);
lean_inc(v_start_4195_);
lean_dec(v_x_4149_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4230_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v_out_4200_; lean_object* v___y_4202_; lean_object* v___x_4227_; lean_object* v___x_4228_; uint8_t v___x_4229_; 
v_out_4200_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___redArg___closed__6));
v___x_4227_ = lean_unsigned_to_nat(1u);
v___x_4228_ = l_Int_toNat(v_start_4195_);
lean_dec(v_start_4195_);
v___x_4229_ = lean_nat_dec_le(v___x_4227_, v___x_4228_);
if (v___x_4229_ == 0)
{
lean_dec(v___x_4228_);
v___y_4202_ = v___x_4227_;
goto v___jp_4201_;
}
else
{
v___y_4202_ = v___x_4228_;
goto v___jp_4201_;
}
v___jp_4201_:
{
lean_object* v___x_4204_; 
if (v_isShared_4199_ == 0)
{
lean_ctor_set_tag(v___x_4198_, 0);
lean_ctor_set(v___x_4198_, 1, v___y_4202_);
lean_ctor_set(v___x_4198_, 0, v_out_4200_);
v___x_4204_ = v___x_4198_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_out_4200_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v___y_4202_);
v___x_4204_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
size_t v_sz_4205_; size_t v___x_4206_; lean_object* v___x_4207_; 
v_sz_4205_ = lean_array_size(v_items_4196_);
v___x_4206_ = ((size_t)0ULL);
v___x_4207_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(v_items_4196_, v_sz_4205_, v___x_4206_, v___x_4204_, v_a_4150_, v_a_4151_, v_a_4152_);
lean_dec_ref(v_items_4196_);
if (lean_ptr_tag(v___x_4207_) == 0)
{
lean_object* v_a_4208_; lean_object* v___x_4210_; uint8_t v_isShared_4211_; uint8_t v_isSharedCheck_4217_; 
v_a_4208_ = lean_ctor_get(v___x_4207_, 0);
v_isSharedCheck_4217_ = !lean_is_exclusive(v___x_4207_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4210_ = v___x_4207_;
v_isShared_4211_ = v_isSharedCheck_4217_;
goto v_resetjp_4209_;
}
else
{
lean_inc(v_a_4208_);
lean_dec(v___x_4207_);
v___x_4210_ = lean_box(0);
v_isShared_4211_ = v_isSharedCheck_4217_;
goto v_resetjp_4209_;
}
v_resetjp_4209_:
{
lean_object* v_fst_4212_; lean_object* v___x_4213_; lean_object* v___x_4215_; 
v_fst_4212_ = lean_ctor_get(v_a_4208_, 0);
lean_inc(v_fst_4212_);
lean_dec(v_a_4208_);
v___x_4213_ = l_Lean_Doc_joinBlocks(v_fst_4212_);
lean_dec(v_fst_4212_);
if (v_isShared_4211_ == 0)
{
lean_ctor_set(v___x_4210_, 0, v___x_4213_);
v___x_4215_ = v___x_4210_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v___x_4213_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
return v___x_4215_;
}
}
}
else
{
lean_object* v_a_4218_; lean_object* v___x_4220_; uint8_t v_isShared_4221_; uint8_t v_isSharedCheck_4225_; 
v_a_4218_ = lean_ctor_get(v___x_4207_, 0);
v_isSharedCheck_4225_ = !lean_is_exclusive(v___x_4207_);
if (v_isSharedCheck_4225_ == 0)
{
v___x_4220_ = v___x_4207_;
v_isShared_4221_ = v_isSharedCheck_4225_;
goto v_resetjp_4219_;
}
else
{
lean_inc(v_a_4218_);
lean_dec(v___x_4207_);
v___x_4220_ = lean_box(0);
v_isShared_4221_ = v_isSharedCheck_4225_;
goto v_resetjp_4219_;
}
v_resetjp_4219_:
{
lean_object* v___x_4223_; 
if (v_isShared_4221_ == 0)
{
v___x_4223_ = v___x_4220_;
goto v_reusejp_4222_;
}
else
{
lean_object* v_reuseFailAlloc_4224_; 
v_reuseFailAlloc_4224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4224_, 0, v_a_4218_);
v___x_4223_ = v_reuseFailAlloc_4224_;
goto v_reusejp_4222_;
}
v_reusejp_4222_:
{
return v___x_4223_;
}
}
}
}
}
}
}
case 4:
{
lean_object* v_items_4231_; size_t v_sz_4232_; size_t v___x_4233_; lean_object* v___x_4234_; 
v_items_4231_ = lean_ctor_get(v_x_4149_, 0);
lean_inc_ref(v_items_4231_);
lean_dec_ref_known(v_x_4149_, 1);
v_sz_4232_ = lean_array_size(v_items_4231_);
v___x_4233_ = ((size_t)0ULL);
v___x_4234_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(v_sz_4232_, v___x_4233_, v_items_4231_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4234_) == 0)
{
lean_object* v_a_4235_; lean_object* v___x_4237_; uint8_t v_isShared_4238_; uint8_t v_isSharedCheck_4243_; 
v_a_4235_ = lean_ctor_get(v___x_4234_, 0);
v_isSharedCheck_4243_ = !lean_is_exclusive(v___x_4234_);
if (v_isSharedCheck_4243_ == 0)
{
v___x_4237_ = v___x_4234_;
v_isShared_4238_ = v_isSharedCheck_4243_;
goto v_resetjp_4236_;
}
else
{
lean_inc(v_a_4235_);
lean_dec(v___x_4234_);
v___x_4237_ = lean_box(0);
v_isShared_4238_ = v_isSharedCheck_4243_;
goto v_resetjp_4236_;
}
v_resetjp_4236_:
{
lean_object* v___x_4239_; lean_object* v___x_4241_; 
v___x_4239_ = l_Lean_Doc_joinBlocks(v_a_4235_);
lean_dec(v_a_4235_);
if (v_isShared_4238_ == 0)
{
lean_ctor_set(v___x_4237_, 0, v___x_4239_);
v___x_4241_ = v___x_4237_;
goto v_reusejp_4240_;
}
else
{
lean_object* v_reuseFailAlloc_4242_; 
v_reuseFailAlloc_4242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4242_, 0, v___x_4239_);
v___x_4241_ = v_reuseFailAlloc_4242_;
goto v_reusejp_4240_;
}
v_reusejp_4240_:
{
return v___x_4241_;
}
}
}
else
{
lean_object* v_a_4244_; lean_object* v___x_4246_; uint8_t v_isShared_4247_; uint8_t v_isSharedCheck_4251_; 
v_a_4244_ = lean_ctor_get(v___x_4234_, 0);
v_isSharedCheck_4251_ = !lean_is_exclusive(v___x_4234_);
if (v_isSharedCheck_4251_ == 0)
{
v___x_4246_ = v___x_4234_;
v_isShared_4247_ = v_isSharedCheck_4251_;
goto v_resetjp_4245_;
}
else
{
lean_inc(v_a_4244_);
lean_dec(v___x_4234_);
v___x_4246_ = lean_box(0);
v_isShared_4247_ = v_isSharedCheck_4251_;
goto v_resetjp_4245_;
}
v_resetjp_4245_:
{
lean_object* v___x_4249_; 
if (v_isShared_4247_ == 0)
{
v___x_4249_ = v___x_4246_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4250_; 
v_reuseFailAlloc_4250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4250_, 0, v_a_4244_);
v___x_4249_ = v_reuseFailAlloc_4250_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
return v___x_4249_;
}
}
}
}
case 5:
{
lean_object* v_items_4252_; size_t v_sz_4253_; size_t v___x_4254_; lean_object* v___x_4255_; 
v_items_4252_ = lean_ctor_get(v_x_4149_, 0);
lean_inc_ref(v_items_4252_);
lean_dec_ref_known(v_x_4149_, 1);
v_sz_4253_ = lean_array_size(v_items_4252_);
v___x_4254_ = ((size_t)0ULL);
v___x_4255_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4253_, v___x_4254_, v_items_4252_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4255_) == 0)
{
lean_object* v_a_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4266_; 
v_a_4256_ = lean_ctor_get(v___x_4255_, 0);
v_isSharedCheck_4266_ = !lean_is_exclusive(v___x_4255_);
if (v_isSharedCheck_4266_ == 0)
{
v___x_4258_ = v___x_4255_;
v_isShared_4259_ = v_isSharedCheck_4266_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_a_4256_);
lean_dec(v___x_4255_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4266_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4264_; 
v___x_4260_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___redArg___closed__0));
v___x_4261_ = l_Lean_Doc_joinBlocks(v_a_4256_);
lean_dec(v_a_4256_);
v___x_4262_ = l_Lean_Doc_prefixLines(v___x_4260_, v___x_4261_);
if (v_isShared_4259_ == 0)
{
lean_ctor_set(v___x_4258_, 0, v___x_4262_);
v___x_4264_ = v___x_4258_;
goto v_reusejp_4263_;
}
else
{
lean_object* v_reuseFailAlloc_4265_; 
v_reuseFailAlloc_4265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4265_, 0, v___x_4262_);
v___x_4264_ = v_reuseFailAlloc_4265_;
goto v_reusejp_4263_;
}
v_reusejp_4263_:
{
return v___x_4264_;
}
}
}
else
{
lean_object* v_a_4267_; lean_object* v___x_4269_; uint8_t v_isShared_4270_; uint8_t v_isSharedCheck_4274_; 
v_a_4267_ = lean_ctor_get(v___x_4255_, 0);
v_isSharedCheck_4274_ = !lean_is_exclusive(v___x_4255_);
if (v_isSharedCheck_4274_ == 0)
{
v___x_4269_ = v___x_4255_;
v_isShared_4270_ = v_isSharedCheck_4274_;
goto v_resetjp_4268_;
}
else
{
lean_inc(v_a_4267_);
lean_dec(v___x_4255_);
v___x_4269_ = lean_box(0);
v_isShared_4270_ = v_isSharedCheck_4274_;
goto v_resetjp_4268_;
}
v_resetjp_4268_:
{
lean_object* v___x_4272_; 
if (v_isShared_4270_ == 0)
{
v___x_4272_ = v___x_4269_;
goto v_reusejp_4271_;
}
else
{
lean_object* v_reuseFailAlloc_4273_; 
v_reuseFailAlloc_4273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4273_, 0, v_a_4267_);
v___x_4272_ = v_reuseFailAlloc_4273_;
goto v_reusejp_4271_;
}
v_reusejp_4271_:
{
return v___x_4272_;
}
}
}
}
case 6:
{
lean_object* v_content_4275_; size_t v_sz_4276_; size_t v___x_4277_; lean_object* v___x_4278_; 
v_content_4275_ = lean_ctor_get(v_x_4149_, 0);
lean_inc_ref(v_content_4275_);
lean_dec_ref_known(v_x_4149_, 1);
v_sz_4276_ = lean_array_size(v_content_4275_);
v___x_4277_ = ((size_t)0ULL);
v___x_4278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4276_, v___x_4277_, v_content_4275_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4278_) == 0)
{
lean_object* v_a_4279_; lean_object* v___x_4281_; uint8_t v_isShared_4282_; uint8_t v_isSharedCheck_4287_; 
v_a_4279_ = lean_ctor_get(v___x_4278_, 0);
v_isSharedCheck_4287_ = !lean_is_exclusive(v___x_4278_);
if (v_isSharedCheck_4287_ == 0)
{
v___x_4281_ = v___x_4278_;
v_isShared_4282_ = v_isSharedCheck_4287_;
goto v_resetjp_4280_;
}
else
{
lean_inc(v_a_4279_);
lean_dec(v___x_4278_);
v___x_4281_ = lean_box(0);
v_isShared_4282_ = v_isSharedCheck_4287_;
goto v_resetjp_4280_;
}
v_resetjp_4280_:
{
lean_object* v___x_4283_; lean_object* v___x_4285_; 
v___x_4283_ = l_Lean_Doc_joinBlocks(v_a_4279_);
lean_dec(v_a_4279_);
if (v_isShared_4282_ == 0)
{
lean_ctor_set(v___x_4281_, 0, v___x_4283_);
v___x_4285_ = v___x_4281_;
goto v_reusejp_4284_;
}
else
{
lean_object* v_reuseFailAlloc_4286_; 
v_reuseFailAlloc_4286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4286_, 0, v___x_4283_);
v___x_4285_ = v_reuseFailAlloc_4286_;
goto v_reusejp_4284_;
}
v_reusejp_4284_:
{
return v___x_4285_;
}
}
}
else
{
lean_object* v_a_4288_; lean_object* v___x_4290_; uint8_t v_isShared_4291_; uint8_t v_isSharedCheck_4295_; 
v_a_4288_ = lean_ctor_get(v___x_4278_, 0);
v_isSharedCheck_4295_ = !lean_is_exclusive(v___x_4278_);
if (v_isSharedCheck_4295_ == 0)
{
v___x_4290_ = v___x_4278_;
v_isShared_4291_ = v_isSharedCheck_4295_;
goto v_resetjp_4289_;
}
else
{
lean_inc(v_a_4288_);
lean_dec(v___x_4278_);
v___x_4290_ = lean_box(0);
v_isShared_4291_ = v_isSharedCheck_4295_;
goto v_resetjp_4289_;
}
v_resetjp_4289_:
{
lean_object* v___x_4293_; 
if (v_isShared_4291_ == 0)
{
v___x_4293_ = v___x_4290_;
goto v_reusejp_4292_;
}
else
{
lean_object* v_reuseFailAlloc_4294_; 
v_reuseFailAlloc_4294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4294_, 0, v_a_4288_);
v___x_4293_ = v_reuseFailAlloc_4294_;
goto v_reusejp_4292_;
}
v_reusejp_4292_:
{
return v___x_4293_;
}
}
}
}
case 7:
{
lean_object* v_container_4296_; 
v_container_4296_ = lean_ctor_get(v_x_4149_, 0);
if (lean_obj_tag(v_container_4296_) == 0)
{
lean_object* v_content_4297_; lean_object* v_val_4298_; lean_object* v___f_4299_; lean_object* v___f_4300_; size_t v_sz_4301_; size_t v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v_fallback_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; 
lean_inc_ref(v_container_4296_);
v_content_4297_ = lean_ctor_get(v_x_4149_, 1);
lean_inc_ref_n(v_content_4297_, 2);
lean_dec_ref_known(v_x_4149_, 2);
v_val_4298_ = lean_ctor_get(v_container_4296_, 0);
lean_inc(v_val_4298_);
lean_dec_ref_known(v_container_4296_, 1);
v___f_4299_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___boxed), 5, 0);
v___f_4300_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___closed__0));
v_sz_4301_ = lean_array_size(v_content_4297_);
v___x_4302_ = ((size_t)0ULL);
v___x_4303_ = lean_box_usize(v_sz_4301_);
v___x_4304_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0___boxed__const__1));
v_fallback_4305_ = lean_alloc_closure((void*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1___boxed), 7, 3);
lean_closure_set(v_fallback_4305_, 0, v___x_4303_);
lean_closure_set(v_fallback_4305_, 1, v___x_4304_);
lean_closure_set(v_fallback_4305_, 2, v_content_4297_);
v___x_4306_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_4298_);
v___x_4307_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockRendererForUnsafe(v___x_4306_, v_a_4151_, v_a_4152_);
lean_dec(v___x_4306_);
if (lean_ptr_tag(v___x_4307_) == 0)
{
lean_object* v_a_4308_; 
v_a_4308_ = lean_ctor_get(v___x_4307_, 0);
lean_inc(v_a_4308_);
lean_dec_ref_known(v___x_4307_, 1);
if (!lean_is_scalar(v_a_4308_))
{
lean_object* v_val_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; 
v_val_4327_ = lean_ctor_get(v_a_4308_, 0);
lean_inc(v_val_4327_);
lean_dec_ref_known(v_a_4308_, 1);
v___x_4328_ = lean_apply_4(v_val_4327_, v___f_4300_, v___f_4299_, v_val_4298_, v_content_4297_);
v___x_4329_ = l_Lean_Doc_withRendererFallback(v_fallback_4305_, v___x_4328_, v_a_4150_, v_a_4151_, v_a_4152_);
return v___x_4329_;
}
else
{
lean_object* v___x_4309_; 
lean_dec_ref(v_fallback_4305_);
lean_dec_ref(v___f_4299_);
lean_dec(v_val_4298_);
v___x_4309_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4301_, v___x_4302_, v_content_4297_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4309_) == 0)
{
lean_object* v_a_4310_; lean_object* v___x_4312_; uint8_t v_isShared_4313_; uint8_t v_isSharedCheck_4318_; 
v_a_4310_ = lean_ctor_get(v___x_4309_, 0);
v_isSharedCheck_4318_ = !lean_is_exclusive(v___x_4309_);
if (v_isSharedCheck_4318_ == 0)
{
v___x_4312_ = v___x_4309_;
v_isShared_4313_ = v_isSharedCheck_4318_;
goto v_resetjp_4311_;
}
else
{
lean_inc(v_a_4310_);
lean_dec(v___x_4309_);
v___x_4312_ = lean_box(0);
v_isShared_4313_ = v_isSharedCheck_4318_;
goto v_resetjp_4311_;
}
v_resetjp_4311_:
{
lean_object* v___x_4314_; lean_object* v___x_4316_; 
v___x_4314_ = l_Lean_Doc_joinBlocks(v_a_4310_);
lean_dec(v_a_4310_);
if (v_isShared_4313_ == 0)
{
lean_ctor_set(v___x_4312_, 0, v___x_4314_);
v___x_4316_ = v___x_4312_;
goto v_reusejp_4315_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4317_, 0, v___x_4314_);
v___x_4316_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4315_;
}
v_reusejp_4315_:
{
return v___x_4316_;
}
}
}
else
{
lean_object* v_a_4319_; lean_object* v___x_4321_; uint8_t v_isShared_4322_; uint8_t v_isSharedCheck_4326_; 
v_a_4319_ = lean_ctor_get(v___x_4309_, 0);
v_isSharedCheck_4326_ = !lean_is_exclusive(v___x_4309_);
if (v_isSharedCheck_4326_ == 0)
{
v___x_4321_ = v___x_4309_;
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
else
{
lean_inc(v_a_4319_);
lean_dec(v___x_4309_);
v___x_4321_ = lean_box(0);
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
v_resetjp_4320_:
{
lean_object* v___x_4324_; 
if (v_isShared_4322_ == 0)
{
v___x_4324_ = v___x_4321_;
goto v_reusejp_4323_;
}
else
{
lean_object* v_reuseFailAlloc_4325_; 
v_reuseFailAlloc_4325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4325_, 0, v_a_4319_);
v___x_4324_ = v_reuseFailAlloc_4325_;
goto v_reusejp_4323_;
}
v_reusejp_4323_:
{
return v___x_4324_;
}
}
}
}
}
else
{
lean_object* v_a_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4337_; 
lean_dec_ref(v_fallback_4305_);
lean_dec_ref(v___f_4299_);
lean_dec(v_val_4298_);
lean_dec_ref(v_content_4297_);
v_a_4330_ = lean_ctor_get(v___x_4307_, 0);
v_isSharedCheck_4337_ = !lean_is_exclusive(v___x_4307_);
if (v_isSharedCheck_4337_ == 0)
{
v___x_4332_ = v___x_4307_;
v_isShared_4333_ = v_isSharedCheck_4337_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_a_4330_);
lean_dec(v___x_4307_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4337_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v___x_4335_; 
if (v_isShared_4333_ == 0)
{
v___x_4335_ = v___x_4332_;
goto v_reusejp_4334_;
}
else
{
lean_object* v_reuseFailAlloc_4336_; 
v_reuseFailAlloc_4336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4336_, 0, v_a_4330_);
v___x_4335_ = v_reuseFailAlloc_4336_;
goto v_reusejp_4334_;
}
v_reusejp_4334_:
{
return v___x_4335_;
}
}
}
}
else
{
lean_object* v_content_4338_; size_t v_sz_4339_; size_t v___x_4340_; lean_object* v___x_4341_; 
v_content_4338_ = lean_ctor_get(v_x_4149_, 1);
lean_inc_ref(v_content_4338_);
lean_dec_ref_known(v_x_4149_, 2);
v_sz_4339_ = lean_array_size(v_content_4338_);
v___x_4340_ = ((size_t)0ULL);
v___x_4341_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4339_, v___x_4340_, v_content_4338_, v_a_4150_, v_a_4151_, v_a_4152_);
if (lean_ptr_tag(v___x_4341_) == 0)
{
lean_object* v_a_4342_; lean_object* v___x_4344_; uint8_t v_isShared_4345_; uint8_t v_isSharedCheck_4350_; 
v_a_4342_ = lean_ctor_get(v___x_4341_, 0);
v_isSharedCheck_4350_ = !lean_is_exclusive(v___x_4341_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4344_ = v___x_4341_;
v_isShared_4345_ = v_isSharedCheck_4350_;
goto v_resetjp_4343_;
}
else
{
lean_inc(v_a_4342_);
lean_dec(v___x_4341_);
v___x_4344_ = lean_box(0);
v_isShared_4345_ = v_isSharedCheck_4350_;
goto v_resetjp_4343_;
}
v_resetjp_4343_:
{
lean_object* v___x_4346_; lean_object* v___x_4348_; 
v___x_4346_ = l_Lean_Doc_joinBlocks(v_a_4342_);
lean_dec(v_a_4342_);
if (v_isShared_4345_ == 0)
{
lean_ctor_set(v___x_4344_, 0, v___x_4346_);
v___x_4348_ = v___x_4344_;
goto v_reusejp_4347_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4346_);
v___x_4348_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4347_;
}
v_reusejp_4347_:
{
return v___x_4348_;
}
}
}
else
{
lean_object* v_a_4351_; lean_object* v___x_4353_; uint8_t v_isShared_4354_; uint8_t v_isSharedCheck_4358_; 
v_a_4351_ = lean_ctor_get(v___x_4341_, 0);
v_isSharedCheck_4358_ = !lean_is_exclusive(v___x_4341_);
if (v_isSharedCheck_4358_ == 0)
{
v___x_4353_ = v___x_4341_;
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
else
{
lean_inc(v_a_4351_);
lean_dec(v___x_4341_);
v___x_4353_ = lean_box(0);
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
v_resetjp_4352_:
{
lean_object* v___x_4356_; 
if (v_isShared_4354_ == 0)
{
v___x_4356_ = v___x_4353_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4357_; 
v_reuseFailAlloc_4357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4357_, 0, v_a_4351_);
v___x_4356_ = v_reuseFailAlloc_4357_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
return v___x_4356_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(size_t v_sz_4359_, size_t v_i_4360_, lean_object* v_bs_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_){
_start:
{
uint8_t v___x_4366_; 
v___x_4366_ = lean_usize_dec_lt(v_i_4360_, v_sz_4359_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4367_; 
v___x_4367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4367_, 0, v_bs_4361_);
return v___x_4367_;
}
else
{
lean_object* v_v_4368_; lean_object* v___x_4369_; lean_object* v_bs_x27_4370_; lean_object* v___x_4371_; 
v_v_4368_ = lean_array_uget(v_bs_4361_, v_i_4360_);
v___x_4369_ = lean_unsigned_to_nat(0u);
v_bs_x27_4370_ = lean_array_uset(v_bs_4361_, v_i_4360_, v___x_4369_);
v___x_4371_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1(v_v_4368_, v___y_4362_, v___y_4363_, v___y_4364_);
if (lean_ptr_tag(v___x_4371_) == 0)
{
lean_object* v_a_4372_; size_t v___x_4373_; size_t v___x_4374_; lean_object* v___x_4375_; 
v_a_4372_ = lean_ctor_get(v___x_4371_, 0);
lean_inc(v_a_4372_);
lean_dec_ref_known(v___x_4371_, 1);
v___x_4373_ = ((size_t)1ULL);
v___x_4374_ = lean_usize_add(v_i_4360_, v___x_4373_);
v___x_4375_ = lean_array_uset(v_bs_x27_4370_, v_i_4360_, v_a_4372_);
v_i_4360_ = v___x_4374_;
v_bs_4361_ = v___x_4375_;
goto _start;
}
else
{
lean_object* v_a_4377_; lean_object* v___x_4379_; uint8_t v_isShared_4380_; uint8_t v_isSharedCheck_4384_; 
lean_dec_ref(v_bs_x27_4370_);
v_a_4377_ = lean_ctor_get(v___x_4371_, 0);
v_isSharedCheck_4384_ = !lean_is_exclusive(v___x_4371_);
if (v_isSharedCheck_4384_ == 0)
{
v___x_4379_ = v___x_4371_;
v_isShared_4380_ = v_isSharedCheck_4384_;
goto v_resetjp_4378_;
}
else
{
lean_inc(v_a_4377_);
lean_dec(v___x_4371_);
v___x_4379_ = lean_box(0);
v_isShared_4380_ = v_isSharedCheck_4384_;
goto v_resetjp_4378_;
}
v_resetjp_4378_:
{
lean_object* v___x_4382_; 
if (v_isShared_4380_ == 0)
{
v___x_4382_ = v___x_4379_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4383_; 
v_reuseFailAlloc_4383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4383_, 0, v_a_4377_);
v___x_4382_ = v_reuseFailAlloc_4383_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
return v___x_4382_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1___lam__1(size_t v_sz_4385_, size_t v___x_4386_, lean_object* v_content_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_){
_start:
{
lean_object* v___x_4392_; 
v___x_4392_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4385_, v___x_4386_, v_content_4387_, v___y_4388_, v___y_4389_, v___y_4390_);
if (lean_ptr_tag(v___x_4392_) == 0)
{
lean_object* v_a_4393_; lean_object* v___x_4395_; uint8_t v_isShared_4396_; uint8_t v_isSharedCheck_4401_; 
v_a_4393_ = lean_ctor_get(v___x_4392_, 0);
v_isSharedCheck_4401_ = !lean_is_exclusive(v___x_4392_);
if (v_isSharedCheck_4401_ == 0)
{
v___x_4395_ = v___x_4392_;
v_isShared_4396_ = v_isSharedCheck_4401_;
goto v_resetjp_4394_;
}
else
{
lean_inc(v_a_4393_);
lean_dec(v___x_4392_);
v___x_4395_ = lean_box(0);
v_isShared_4396_ = v_isSharedCheck_4401_;
goto v_resetjp_4394_;
}
v_resetjp_4394_:
{
lean_object* v___x_4397_; lean_object* v___x_4399_; 
v___x_4397_ = l_Lean_Doc_joinBlocks(v_a_4393_);
lean_dec(v_a_4393_);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 0, v___x_4397_);
v___x_4399_ = v___x_4395_;
goto v_reusejp_4398_;
}
else
{
lean_object* v_reuseFailAlloc_4400_; 
v_reuseFailAlloc_4400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4400_, 0, v___x_4397_);
v___x_4399_ = v_reuseFailAlloc_4400_;
goto v_reusejp_4398_;
}
v_reusejp_4398_:
{
return v___x_4399_;
}
}
}
else
{
lean_object* v_a_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4409_; 
v_a_4402_ = lean_ctor_get(v___x_4392_, 0);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___x_4392_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4404_ = v___x_4392_;
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_a_4402_);
lean_dec(v___x_4392_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2___boxed(lean_object* v_sz_4410_, lean_object* v_i_4411_, lean_object* v_bs_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_){
_start:
{
size_t v_sz_boxed_4417_; size_t v_i_boxed_4418_; lean_object* v_res_4419_; 
v_sz_boxed_4417_ = lean_unbox_usize(v_sz_4410_);
lean_dec(v_sz_4410_);
v_i_boxed_4418_ = lean_unbox_usize(v_i_4411_);
lean_dec(v_i_4411_);
v_res_4419_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_boxed_4417_, v_i_boxed_4418_, v_bs_4412_, v___y_4413_, v___y_4414_, v___y_4415_);
lean_dec(v___y_4415_);
lean_dec_ref(v___y_4414_);
lean_dec(v___y_4413_);
return v_res_4419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5___boxed(lean_object* v_sz_4420_, lean_object* v_i_4421_, lean_object* v_bs_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_){
_start:
{
size_t v_sz_boxed_4427_; size_t v_i_boxed_4428_; lean_object* v_res_4429_; 
v_sz_boxed_4427_ = lean_unbox_usize(v_sz_4420_);
lean_dec(v_sz_4420_);
v_i_boxed_4428_ = lean_unbox_usize(v_i_4421_);
lean_dec(v_i_4421_);
v_res_4429_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__5(v_sz_boxed_4427_, v_i_boxed_4428_, v_bs_4422_, v___y_4423_, v___y_4424_, v___y_4425_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4423_);
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7___boxed(lean_object* v_as_4430_, lean_object* v_sz_4431_, lean_object* v_i_4432_, lean_object* v_b_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
size_t v_sz_boxed_4438_; size_t v_i_boxed_4439_; lean_object* v_res_4440_; 
v_sz_boxed_4438_ = lean_unbox_usize(v_sz_4431_);
lean_dec(v_sz_4431_);
v_i_boxed_4439_ = lean_unbox_usize(v_i_4432_);
lean_dec(v_i_4432_);
v_res_4440_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__7(v_as_4430_, v_sz_boxed_4438_, v_i_boxed_4439_, v_b_4433_, v___y_4434_, v___y_4435_, v___y_4436_);
lean_dec(v___y_4436_);
lean_dec_ref(v___y_4435_);
lean_dec(v___y_4434_);
lean_dec_ref(v_as_4430_);
return v_res_4440_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8___boxed(lean_object* v_sz_4441_, lean_object* v_i_4442_, lean_object* v_bs_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
size_t v_sz_boxed_4448_; size_t v_i_boxed_4449_; lean_object* v_res_4450_; 
v_sz_boxed_4448_ = lean_unbox_usize(v_sz_4441_);
lean_dec(v_sz_4441_);
v_i_boxed_4449_ = lean_unbox_usize(v_i_4442_);
lean_dec(v_i_4442_);
v_res_4450_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Markdown_0__Lean_Doc_blockMarkdown___at___00Lean_findSimpleDocString_x3f_spec__1_spec__8(v_sz_boxed_4448_, v_i_boxed_4449_, v_bs_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
return v_res_4450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(lean_object* v_x_4451_, lean_object* v_x_4452_){
_start:
{
lean_object* v_zero_4453_; uint8_t v_isZero_4454_; 
v_zero_4453_ = lean_unsigned_to_nat(0u);
v_isZero_4454_ = lean_nat_dec_eq(v_x_4451_, v_zero_4453_);
if (v_isZero_4454_ == 1)
{
lean_dec(v_x_4451_);
return v_x_4452_;
}
else
{
uint32_t v___x_4455_; lean_object* v_one_4456_; lean_object* v_n_4457_; lean_object* v___x_4458_; 
v___x_4455_ = 35;
v_one_4456_ = lean_unsigned_to_nat(1u);
v_n_4457_ = lean_nat_sub(v_x_4451_, v_one_4456_);
lean_dec(v_x_4451_);
v___x_4458_ = lean_string_push(v_x_4452_, v___x_4455_);
v_x_4451_ = v_n_4457_;
v_x_4452_ = v___x_4458_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(size_t v_sz_4460_, size_t v_i_4461_, lean_object* v_bs_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
uint8_t v___x_4467_; 
v___x_4467_ = lean_usize_dec_lt(v_i_4461_, v_sz_4460_);
if (v___x_4467_ == 0)
{
lean_object* v___x_4468_; 
v___x_4468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4468_, 0, v_bs_4462_);
return v___x_4468_;
}
else
{
lean_object* v_v_4469_; lean_object* v___x_4470_; lean_object* v_bs_x27_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; 
v_v_4469_ = lean_array_uget(v_bs_4462_, v_i_4461_);
v___x_4470_ = lean_unsigned_to_nat(0u);
v_bs_x27_4471_ = lean_array_uset(v_bs_4462_, v_i_4461_, v___x_4470_);
v___x_4472_ = ((lean_object*)(l_Lean_Doc_MarkdownM_instInhabitedInlineCtx_default___closed__0));
v___x_4473_ = l___private_Lean_DocString_Markdown_0__Lean_Doc_inlineMarkdown___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__0(v___x_4472_, v_v_4469_, v___y_4463_, v___y_4464_, v___y_4465_);
if (lean_ptr_tag(v___x_4473_) == 0)
{
lean_object* v_a_4474_; size_t v___x_4475_; size_t v___x_4476_; lean_object* v___x_4477_; 
v_a_4474_ = lean_ctor_get(v___x_4473_, 0);
lean_inc(v_a_4474_);
lean_dec_ref_known(v___x_4473_, 1);
v___x_4475_ = ((size_t)1ULL);
v___x_4476_ = lean_usize_add(v_i_4461_, v___x_4475_);
v___x_4477_ = lean_array_uset(v_bs_x27_4471_, v_i_4461_, v_a_4474_);
v_i_4461_ = v___x_4476_;
v_bs_4462_ = v___x_4477_;
goto _start;
}
else
{
lean_object* v_a_4479_; lean_object* v___x_4481_; uint8_t v_isShared_4482_; uint8_t v_isSharedCheck_4486_; 
lean_dec_ref(v_bs_x27_4471_);
v_a_4479_ = lean_ctor_get(v___x_4473_, 0);
v_isSharedCheck_4486_ = !lean_is_exclusive(v___x_4473_);
if (v_isSharedCheck_4486_ == 0)
{
v___x_4481_ = v___x_4473_;
v_isShared_4482_ = v_isSharedCheck_4486_;
goto v_resetjp_4480_;
}
else
{
lean_inc(v_a_4479_);
lean_dec(v___x_4473_);
v___x_4481_ = lean_box(0);
v_isShared_4482_ = v_isSharedCheck_4486_;
goto v_resetjp_4480_;
}
v_resetjp_4480_:
{
lean_object* v___x_4484_; 
if (v_isShared_4482_ == 0)
{
v___x_4484_ = v___x_4481_;
goto v_reusejp_4483_;
}
else
{
lean_object* v_reuseFailAlloc_4485_; 
v_reuseFailAlloc_4485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4485_, 0, v_a_4479_);
v___x_4484_ = v_reuseFailAlloc_4485_;
goto v_reusejp_4483_;
}
v_reusejp_4483_:
{
return v___x_4484_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1___boxed(lean_object* v_sz_4487_, lean_object* v_i_4488_, lean_object* v_bs_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_){
_start:
{
size_t v_sz_boxed_4494_; size_t v_i_boxed_4495_; lean_object* v_res_4496_; 
v_sz_boxed_4494_ = lean_unbox_usize(v_sz_4487_);
lean_dec(v_sz_4487_);
v_i_boxed_4495_ = lean_unbox_usize(v_i_4488_);
lean_dec(v_i_4488_);
v_res_4496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(v_sz_boxed_4494_, v_i_boxed_4495_, v_bs_4489_, v___y_4490_, v___y_4491_, v___y_4492_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec(v___y_4490_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(lean_object* v_level_4497_, lean_object* v_part_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_){
_start:
{
lean_object* v_title_4503_; lean_object* v_content_4504_; lean_object* v_subParts_4505_; size_t v_sz_4506_; size_t v___x_4507_; lean_object* v___x_4508_; 
v_title_4503_ = lean_ctor_get(v_part_4498_, 0);
lean_inc_ref(v_title_4503_);
v_content_4504_ = lean_ctor_get(v_part_4498_, 3);
lean_inc_ref(v_content_4504_);
v_subParts_4505_ = lean_ctor_get(v_part_4498_, 4);
lean_inc_ref(v_subParts_4505_);
lean_dec_ref(v_part_4498_);
v_sz_4506_ = lean_array_size(v_title_4503_);
v___x_4507_ = ((size_t)0ULL);
v___x_4508_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__1(v_sz_4506_, v___x_4507_, v_title_4503_, v_a_4499_, v_a_4500_, v_a_4501_);
if (lean_ptr_tag(v___x_4508_) == 0)
{
lean_object* v_a_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; size_t v_sz_4521_; lean_object* v___x_4522_; 
v_a_4509_ = lean_ctor_get(v___x_4508_, 0);
lean_inc(v_a_4509_);
lean_dec_ref_known(v___x_4508_, 1);
v___x_4510_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_joinBlocks_spec__0___closed__0));
v___x_4511_ = lean_unsigned_to_nat(1u);
v___x_4512_ = lean_nat_add(v_level_4497_, v___x_4511_);
lean_inc(v___x_4512_);
v___x_4513_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__2(v___x_4512_, v___x_4510_);
v___x_4514_ = ((lean_object*)(l___private_Lean_DocString_Markdown_0__Lean_Doc_quoteCode___closed__0));
v___x_4515_ = lean_string_append(v___x_4513_, v___x_4514_);
v___x_4516_ = lean_mk_empty_array_with_capacity(v___x_4511_);
lean_inc_ref_n(v___x_4516_, 2);
v___x_4517_ = lean_array_push(v___x_4516_, v___x_4515_);
v___x_4518_ = lean_array_push(v___x_4516_, v___x_4517_);
v___x_4519_ = l_Array_append___redArg(v___x_4518_, v_a_4509_);
lean_dec(v_a_4509_);
v___x_4520_ = l_Lean_Doc_joinInlines(v___x_4519_);
lean_dec_ref(v___x_4519_);
v_sz_4521_ = lean_array_size(v_content_4504_);
v___x_4522_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4521_, v___x_4507_, v_content_4504_, v_a_4499_, v_a_4500_, v_a_4501_);
if (lean_ptr_tag(v___x_4522_) == 0)
{
lean_object* v_a_4523_; size_t v_sz_4524_; lean_object* v___x_4525_; 
v_a_4523_ = lean_ctor_get(v___x_4522_, 0);
lean_inc(v_a_4523_);
lean_dec_ref_known(v___x_4522_, 1);
v_sz_4524_ = lean_array_size(v_subParts_4505_);
v___x_4525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_4512_, v_sz_4524_, v___x_4507_, v_subParts_4505_, v_a_4499_, v_a_4500_, v_a_4501_);
lean_dec(v___x_4512_);
if (lean_ptr_tag(v___x_4525_) == 0)
{
lean_object* v_a_4526_; lean_object* v___x_4528_; uint8_t v_isShared_4529_; uint8_t v_isSharedCheck_4537_; 
v_a_4526_ = lean_ctor_get(v___x_4525_, 0);
v_isSharedCheck_4537_ = !lean_is_exclusive(v___x_4525_);
if (v_isSharedCheck_4537_ == 0)
{
v___x_4528_ = v___x_4525_;
v_isShared_4529_ = v_isSharedCheck_4537_;
goto v_resetjp_4527_;
}
else
{
lean_inc(v_a_4526_);
lean_dec(v___x_4525_);
v___x_4528_ = lean_box(0);
v_isShared_4529_ = v_isSharedCheck_4537_;
goto v_resetjp_4527_;
}
v_resetjp_4527_:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4535_; 
v___x_4530_ = lean_array_push(v___x_4516_, v___x_4520_);
v___x_4531_ = l_Array_append___redArg(v___x_4530_, v_a_4523_);
lean_dec(v_a_4523_);
v___x_4532_ = l_Array_append___redArg(v___x_4531_, v_a_4526_);
lean_dec(v_a_4526_);
v___x_4533_ = l_Lean_Doc_joinBlocks(v___x_4532_);
lean_dec_ref(v___x_4532_);
if (v_isShared_4529_ == 0)
{
lean_ctor_set(v___x_4528_, 0, v___x_4533_);
v___x_4535_ = v___x_4528_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v___x_4533_);
v___x_4535_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4534_;
}
v_reusejp_4534_:
{
return v___x_4535_;
}
}
}
else
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4545_; 
lean_dec(v_a_4523_);
lean_dec_ref(v___x_4520_);
lean_dec_ref(v___x_4516_);
v_a_4538_ = lean_ctor_get(v___x_4525_, 0);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4525_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4540_ = v___x_4525_;
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4525_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4543_; 
if (v_isShared_4541_ == 0)
{
v___x_4543_ = v___x_4540_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4544_; 
v_reuseFailAlloc_4544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4544_, 0, v_a_4538_);
v___x_4543_ = v_reuseFailAlloc_4544_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
return v___x_4543_;
}
}
}
}
else
{
lean_object* v_a_4546_; lean_object* v___x_4548_; uint8_t v_isShared_4549_; uint8_t v_isSharedCheck_4553_; 
lean_dec_ref(v___x_4520_);
lean_dec_ref(v___x_4516_);
lean_dec(v___x_4512_);
lean_dec_ref(v_subParts_4505_);
v_a_4546_ = lean_ctor_get(v___x_4522_, 0);
v_isSharedCheck_4553_ = !lean_is_exclusive(v___x_4522_);
if (v_isSharedCheck_4553_ == 0)
{
v___x_4548_ = v___x_4522_;
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
else
{
lean_inc(v_a_4546_);
lean_dec(v___x_4522_);
v___x_4548_ = lean_box(0);
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
v_resetjp_4547_:
{
lean_object* v___x_4551_; 
if (v_isShared_4549_ == 0)
{
v___x_4551_ = v___x_4548_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v_a_4546_);
v___x_4551_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
return v___x_4551_;
}
}
}
}
else
{
lean_object* v_a_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4561_; 
lean_dec_ref(v_subParts_4505_);
lean_dec_ref(v_content_4504_);
v_a_4554_ = lean_ctor_get(v___x_4508_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v___x_4508_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4556_ = v___x_4508_;
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_a_4554_);
lean_dec(v___x_4508_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4557_ == 0)
{
v___x_4559_ = v___x_4556_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v_a_4554_);
v___x_4559_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
return v___x_4559_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(lean_object* v___x_4562_, size_t v_sz_4563_, size_t v_i_4564_, lean_object* v_bs_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_){
_start:
{
uint8_t v___x_4570_; 
v___x_4570_ = lean_usize_dec_lt(v_i_4564_, v_sz_4563_);
if (v___x_4570_ == 0)
{
lean_object* v___x_4571_; 
v___x_4571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4571_, 0, v_bs_4565_);
return v___x_4571_;
}
else
{
lean_object* v_v_4572_; lean_object* v___x_4573_; lean_object* v_bs_x27_4574_; lean_object* v___x_4575_; 
v_v_4572_ = lean_array_uget(v_bs_4565_, v_i_4564_);
v___x_4573_ = lean_unsigned_to_nat(0u);
v_bs_x27_4574_ = lean_array_uset(v_bs_4565_, v_i_4564_, v___x_4573_);
v___x_4575_ = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v___x_4562_, v_v_4572_, v___y_4566_, v___y_4567_, v___y_4568_);
if (lean_ptr_tag(v___x_4575_) == 0)
{
lean_object* v_a_4576_; size_t v___x_4577_; size_t v___x_4578_; lean_object* v___x_4579_; 
v_a_4576_ = lean_ctor_get(v___x_4575_, 0);
lean_inc(v_a_4576_);
lean_dec_ref_known(v___x_4575_, 1);
v___x_4577_ = ((size_t)1ULL);
v___x_4578_ = lean_usize_add(v_i_4564_, v___x_4577_);
v___x_4579_ = lean_array_uset(v_bs_x27_4574_, v_i_4564_, v_a_4576_);
v_i_4564_ = v___x_4578_;
v_bs_4565_ = v___x_4579_;
goto _start;
}
else
{
lean_object* v_a_4581_; lean_object* v___x_4583_; uint8_t v_isShared_4584_; uint8_t v_isSharedCheck_4588_; 
lean_dec_ref(v_bs_x27_4574_);
v_a_4581_ = lean_ctor_get(v___x_4575_, 0);
v_isSharedCheck_4588_ = !lean_is_exclusive(v___x_4575_);
if (v_isSharedCheck_4588_ == 0)
{
v___x_4583_ = v___x_4575_;
v_isShared_4584_ = v_isSharedCheck_4588_;
goto v_resetjp_4582_;
}
else
{
lean_inc(v_a_4581_);
lean_dec(v___x_4575_);
v___x_4583_ = lean_box(0);
v_isShared_4584_ = v_isSharedCheck_4588_;
goto v_resetjp_4582_;
}
v_resetjp_4582_:
{
lean_object* v___x_4586_; 
if (v_isShared_4584_ == 0)
{
v___x_4586_ = v___x_4583_;
goto v_reusejp_4585_;
}
else
{
lean_object* v_reuseFailAlloc_4587_; 
v_reuseFailAlloc_4587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4587_, 0, v_a_4581_);
v___x_4586_ = v_reuseFailAlloc_4587_;
goto v_reusejp_4585_;
}
v_reusejp_4585_:
{
return v___x_4586_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg___boxed(lean_object* v___x_4589_, lean_object* v_sz_4590_, lean_object* v_i_4591_, lean_object* v_bs_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_){
_start:
{
size_t v_sz_boxed_4597_; size_t v_i_boxed_4598_; lean_object* v_res_4599_; 
v_sz_boxed_4597_ = lean_unbox_usize(v_sz_4590_);
lean_dec(v_sz_4590_);
v_i_boxed_4598_ = lean_unbox_usize(v_i_4591_);
lean_dec(v_i_4591_);
v_res_4599_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_4589_, v_sz_boxed_4597_, v_i_boxed_4598_, v_bs_4592_, v___y_4593_, v___y_4594_, v___y_4595_);
lean_dec(v___y_4595_);
lean_dec_ref(v___y_4594_);
lean_dec(v___y_4593_);
lean_dec(v___x_4589_);
return v_res_4599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg___boxed(lean_object* v_level_4600_, lean_object* v_part_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_, lean_object* v_a_4605_){
_start:
{
lean_object* v_res_4606_; 
v_res_4606_ = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v_level_4600_, v_part_4601_, v_a_4602_, v_a_4603_, v_a_4604_);
lean_dec(v_a_4604_);
lean_dec_ref(v_a_4603_);
lean_dec(v_a_4602_);
lean_dec(v_level_4600_);
return v_res_4606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(size_t v_sz_4607_, size_t v_i_4608_, lean_object* v_bs_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_){
_start:
{
uint8_t v___x_4614_; 
v___x_4614_ = lean_usize_dec_lt(v_i_4608_, v_sz_4607_);
if (v___x_4614_ == 0)
{
lean_object* v___x_4615_; 
v___x_4615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4615_, 0, v_bs_4609_);
return v___x_4615_;
}
else
{
lean_object* v_v_4616_; lean_object* v___x_4617_; lean_object* v_bs_x27_4618_; lean_object* v___x_4619_; 
v_v_4616_ = lean_array_uget(v_bs_4609_, v_i_4608_);
v___x_4617_ = lean_unsigned_to_nat(0u);
v_bs_x27_4618_ = lean_array_uset(v_bs_4609_, v_i_4608_, v___x_4617_);
v___x_4619_ = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v___x_4617_, v_v_4616_, v___y_4610_, v___y_4611_, v___y_4612_);
if (lean_ptr_tag(v___x_4619_) == 0)
{
lean_object* v_a_4620_; size_t v___x_4621_; size_t v___x_4622_; lean_object* v___x_4623_; 
v_a_4620_ = lean_ctor_get(v___x_4619_, 0);
lean_inc(v_a_4620_);
lean_dec_ref_known(v___x_4619_, 1);
v___x_4621_ = ((size_t)1ULL);
v___x_4622_ = lean_usize_add(v_i_4608_, v___x_4621_);
v___x_4623_ = lean_array_uset(v_bs_x27_4618_, v_i_4608_, v_a_4620_);
v_i_4608_ = v___x_4622_;
v_bs_4609_ = v___x_4623_;
goto _start;
}
else
{
lean_object* v_a_4625_; lean_object* v___x_4627_; uint8_t v_isShared_4628_; uint8_t v_isSharedCheck_4632_; 
lean_dec_ref(v_bs_x27_4618_);
v_a_4625_ = lean_ctor_get(v___x_4619_, 0);
v_isSharedCheck_4632_ = !lean_is_exclusive(v___x_4619_);
if (v_isSharedCheck_4632_ == 0)
{
v___x_4627_ = v___x_4619_;
v_isShared_4628_ = v_isSharedCheck_4632_;
goto v_resetjp_4626_;
}
else
{
lean_inc(v_a_4625_);
lean_dec(v___x_4619_);
v___x_4627_ = lean_box(0);
v_isShared_4628_ = v_isSharedCheck_4632_;
goto v_resetjp_4626_;
}
v_resetjp_4626_:
{
lean_object* v___x_4630_; 
if (v_isShared_4628_ == 0)
{
v___x_4630_ = v___x_4627_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4631_; 
v_reuseFailAlloc_4631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4631_, 0, v_a_4625_);
v___x_4630_ = v_reuseFailAlloc_4631_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
return v___x_4630_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3___boxed(lean_object* v_sz_4633_, lean_object* v_i_4634_, lean_object* v_bs_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_){
_start:
{
size_t v_sz_boxed_4640_; size_t v_i_boxed_4641_; lean_object* v_res_4642_; 
v_sz_boxed_4640_ = lean_unbox_usize(v_sz_4633_);
lean_dec(v_sz_4633_);
v_i_boxed_4641_ = lean_unbox_usize(v_i_4634_);
lean_dec(v_i_4634_);
v_res_4642_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(v_sz_boxed_4640_, v_i_boxed_4641_, v_bs_4635_, v___y_4636_, v___y_4637_, v___y_4638_);
lean_dec(v___y_4638_);
lean_dec_ref(v___y_4637_);
lean_dec(v___y_4636_);
return v_res_4642_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0(lean_object* v_val_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_){
_start:
{
lean_object* v_text_4648_; lean_object* v_subsections_4649_; size_t v_sz_4650_; size_t v___x_4651_; lean_object* v___x_4652_; 
v_text_4648_ = lean_ctor_get(v_val_4643_, 0);
lean_inc_ref(v_text_4648_);
v_subsections_4649_ = lean_ctor_get(v_val_4643_, 1);
lean_inc_ref(v_subsections_4649_);
lean_dec_ref(v_val_4643_);
v_sz_4650_ = lean_array_size(v_text_4648_);
v___x_4651_ = ((size_t)0ULL);
v___x_4652_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__2(v_sz_4650_, v___x_4651_, v_text_4648_, v___y_4644_, v___y_4645_, v___y_4646_);
if (lean_ptr_tag(v___x_4652_) == 0)
{
lean_object* v_a_4653_; size_t v_sz_4654_; lean_object* v___x_4655_; 
v_a_4653_ = lean_ctor_get(v___x_4652_, 0);
lean_inc(v_a_4653_);
lean_dec_ref_known(v___x_4652_, 1);
v_sz_4654_ = lean_array_size(v_subsections_4649_);
v___x_4655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_findSimpleDocString_x3f_spec__3(v_sz_4654_, v___x_4651_, v_subsections_4649_, v___y_4644_, v___y_4645_, v___y_4646_);
if (lean_ptr_tag(v___x_4655_) == 0)
{
lean_object* v_a_4656_; lean_object* v___x_4658_; uint8_t v_isShared_4659_; uint8_t v_isSharedCheck_4665_; 
v_a_4656_ = lean_ctor_get(v___x_4655_, 0);
v_isSharedCheck_4665_ = !lean_is_exclusive(v___x_4655_);
if (v_isSharedCheck_4665_ == 0)
{
v___x_4658_ = v___x_4655_;
v_isShared_4659_ = v_isSharedCheck_4665_;
goto v_resetjp_4657_;
}
else
{
lean_inc(v_a_4656_);
lean_dec(v___x_4655_);
v___x_4658_ = lean_box(0);
v_isShared_4659_ = v_isSharedCheck_4665_;
goto v_resetjp_4657_;
}
v_resetjp_4657_:
{
lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4663_; 
v___x_4660_ = l_Array_append___redArg(v_a_4653_, v_a_4656_);
lean_dec(v_a_4656_);
v___x_4661_ = l_Lean_Doc_joinBlocks(v___x_4660_);
lean_dec_ref(v___x_4660_);
if (v_isShared_4659_ == 0)
{
lean_ctor_set(v___x_4658_, 0, v___x_4661_);
v___x_4663_ = v___x_4658_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4664_; 
v_reuseFailAlloc_4664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4664_, 0, v___x_4661_);
v___x_4663_ = v_reuseFailAlloc_4664_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
return v___x_4663_;
}
}
}
else
{
lean_object* v_a_4666_; lean_object* v___x_4668_; uint8_t v_isShared_4669_; uint8_t v_isSharedCheck_4673_; 
lean_dec(v_a_4653_);
v_a_4666_ = lean_ctor_get(v___x_4655_, 0);
v_isSharedCheck_4673_ = !lean_is_exclusive(v___x_4655_);
if (v_isSharedCheck_4673_ == 0)
{
v___x_4668_ = v___x_4655_;
v_isShared_4669_ = v_isSharedCheck_4673_;
goto v_resetjp_4667_;
}
else
{
lean_inc(v_a_4666_);
lean_dec(v___x_4655_);
v___x_4668_ = lean_box(0);
v_isShared_4669_ = v_isSharedCheck_4673_;
goto v_resetjp_4667_;
}
v_resetjp_4667_:
{
lean_object* v___x_4671_; 
if (v_isShared_4669_ == 0)
{
v___x_4671_ = v___x_4668_;
goto v_reusejp_4670_;
}
else
{
lean_object* v_reuseFailAlloc_4672_; 
v_reuseFailAlloc_4672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4672_, 0, v_a_4666_);
v___x_4671_ = v_reuseFailAlloc_4672_;
goto v_reusejp_4670_;
}
v_reusejp_4670_:
{
return v___x_4671_;
}
}
}
}
else
{
lean_object* v_a_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4681_; 
lean_dec_ref(v_subsections_4649_);
v_a_4674_ = lean_ctor_get(v___x_4652_, 0);
v_isSharedCheck_4681_ = !lean_is_exclusive(v___x_4652_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4676_ = v___x_4652_;
v_isShared_4677_ = v_isSharedCheck_4681_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_a_4674_);
lean_dec(v___x_4652_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4681_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v___x_4679_; 
if (v_isShared_4677_ == 0)
{
v___x_4679_ = v___x_4676_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v_a_4674_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
return v___x_4679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___lam__0___boxed(lean_object* v_val_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_){
_start:
{
lean_object* v_res_4687_; 
v_res_4687_ = l_Lean_findSimpleDocString_x3f___lam__0(v_val_4682_, v___y_4683_, v___y_4684_, v___y_4685_);
lean_dec(v___y_4685_);
lean_dec_ref(v___y_4684_);
lean_dec(v___y_4683_);
return v_res_4687_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f(lean_object* v_env_4688_, lean_object* v_declName_4689_, uint8_t v_includeBuiltin_4690_, lean_object* v_options_4691_, lean_object* v_currNamespace_4692_, lean_object* v_openDecls_4693_, lean_object* v_cancelTk_x3f_4694_){
_start:
{
lean_object* v___x_4696_; 
v___x_4696_ = l_Lean_findInternalDocString_x3f(v_env_4688_, v_declName_4689_, v_includeBuiltin_4690_);
if (lean_ptr_tag(v___x_4696_) == 0)
{
lean_object* v_a_4697_; lean_object* v___x_4699_; uint8_t v_isShared_4700_; uint8_t v_isSharedCheck_4740_; 
v_a_4697_ = lean_ctor_get(v___x_4696_, 0);
v_isSharedCheck_4740_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4740_ == 0)
{
v___x_4699_ = v___x_4696_;
v_isShared_4700_ = v_isSharedCheck_4740_;
goto v_resetjp_4698_;
}
else
{
lean_inc(v_a_4697_);
lean_dec(v___x_4696_);
v___x_4699_ = lean_box(0);
v_isShared_4700_ = v_isSharedCheck_4740_;
goto v_resetjp_4698_;
}
v_resetjp_4698_:
{
if (!lean_is_scalar(v_a_4697_))
{
lean_object* v_val_4705_; lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4739_; 
v_val_4705_ = lean_ctor_get(v_a_4697_, 0);
v_isSharedCheck_4739_ = !lean_is_exclusive(v_a_4697_);
if (v_isSharedCheck_4739_ == 0)
{
v___x_4707_ = v_a_4697_;
v_isShared_4708_ = v_isSharedCheck_4739_;
goto v_resetjp_4706_;
}
else
{
lean_inc(v_val_4705_);
lean_dec(v_a_4697_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4739_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
if (lean_obj_tag(v_val_4705_) == 0)
{
lean_object* v_val_4709_; lean_object* v___x_4711_; 
lean_dec(v_cancelTk_x3f_4694_);
lean_dec(v_openDecls_4693_);
lean_dec(v_currNamespace_4692_);
lean_dec_ref(v_options_4691_);
lean_dec_ref(v_env_4688_);
v_val_4709_ = lean_ctor_get(v_val_4705_, 0);
lean_inc(v_val_4709_);
lean_dec_ref_known(v_val_4705_, 1);
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 0, v_val_4709_);
v___x_4711_ = v___x_4707_;
goto v_reusejp_4710_;
}
else
{
lean_object* v_reuseFailAlloc_4715_; 
v_reuseFailAlloc_4715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4715_, 0, v_val_4709_);
v___x_4711_ = v_reuseFailAlloc_4715_;
goto v_reusejp_4710_;
}
v_reusejp_4710_:
{
lean_object* v___x_4713_; 
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 0, v___x_4711_);
v___x_4713_ = v___x_4699_;
goto v_reusejp_4712_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v___x_4711_);
v___x_4713_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4712_;
}
v_reusejp_4712_:
{
return v___x_4713_;
}
}
}
else
{
lean_object* v_val_4716_; lean_object* v___f_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; 
lean_del_object(v___x_4699_);
v_val_4716_ = lean_ctor_get(v_val_4705_, 0);
lean_inc(v_val_4716_);
lean_dec_ref_known(v_val_4705_, 1);
v___f_4717_ = lean_alloc_closure((void*)(l_Lean_findSimpleDocString_x3f___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4717_, 0, v_val_4716_);
v___x_4718_ = lean_alloc_closure((void*)(l_Lean_Doc_MarkdownM_run_x27___boxed), 4, 1);
lean_closure_set(v___x_4718_, 0, v___f_4717_);
v___x_4719_ = l_Lean_Doc_runMarkdown___redArg(v_env_4688_, v___x_4718_, v_options_4691_, v_currNamespace_4692_, v_openDecls_4693_, v_cancelTk_x3f_4694_);
if (lean_ptr_tag(v___x_4719_) == 0)
{
lean_object* v_a_4720_; lean_object* v___x_4722_; uint8_t v_isShared_4723_; uint8_t v_isSharedCheck_4730_; 
v_a_4720_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4730_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4730_ == 0)
{
v___x_4722_ = v___x_4719_;
v_isShared_4723_ = v_isSharedCheck_4730_;
goto v_resetjp_4721_;
}
else
{
lean_inc(v_a_4720_);
lean_dec(v___x_4719_);
v___x_4722_ = lean_box(0);
v_isShared_4723_ = v_isSharedCheck_4730_;
goto v_resetjp_4721_;
}
v_resetjp_4721_:
{
lean_object* v___x_4725_; 
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 0, v_a_4720_);
v___x_4725_ = v___x_4707_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4729_; 
v_reuseFailAlloc_4729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4729_, 0, v_a_4720_);
v___x_4725_ = v_reuseFailAlloc_4729_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
lean_object* v___x_4727_; 
if (v_isShared_4723_ == 0)
{
lean_ctor_set(v___x_4722_, 0, v___x_4725_);
v___x_4727_ = v___x_4722_;
goto v_reusejp_4726_;
}
else
{
lean_object* v_reuseFailAlloc_4728_; 
v_reuseFailAlloc_4728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4728_, 0, v___x_4725_);
v___x_4727_ = v_reuseFailAlloc_4728_;
goto v_reusejp_4726_;
}
v_reusejp_4726_:
{
return v___x_4727_;
}
}
}
}
else
{
lean_object* v_a_4731_; lean_object* v___x_4733_; uint8_t v_isShared_4734_; uint8_t v_isSharedCheck_4738_; 
lean_del_object(v___x_4707_);
v_a_4731_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4738_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4738_ == 0)
{
v___x_4733_ = v___x_4719_;
v_isShared_4734_ = v_isSharedCheck_4738_;
goto v_resetjp_4732_;
}
else
{
lean_inc(v_a_4731_);
lean_dec(v___x_4719_);
v___x_4733_ = lean_box(0);
v_isShared_4734_ = v_isSharedCheck_4738_;
goto v_resetjp_4732_;
}
v_resetjp_4732_:
{
lean_object* v___x_4736_; 
if (v_isShared_4734_ == 0)
{
v___x_4736_ = v___x_4733_;
goto v_reusejp_4735_;
}
else
{
lean_object* v_reuseFailAlloc_4737_; 
v_reuseFailAlloc_4737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4737_, 0, v_a_4731_);
v___x_4736_ = v_reuseFailAlloc_4737_;
goto v_reusejp_4735_;
}
v_reusejp_4735_:
{
return v___x_4736_;
}
}
}
}
}
}
else
{
lean_object* v___x_4701_; lean_object* v___x_4703_; 
lean_dec(v_cancelTk_x3f_4694_);
lean_dec(v_openDecls_4693_);
lean_dec(v_currNamespace_4692_);
lean_dec_ref(v_options_4691_);
lean_dec_ref(v_env_4688_);
v___x_4701_ = lean_box(0);
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 0, v___x_4701_);
v___x_4703_ = v___x_4699_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v___x_4701_);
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
else
{
lean_object* v_a_4741_; lean_object* v___x_4743_; uint8_t v_isShared_4744_; uint8_t v_isSharedCheck_4748_; 
lean_dec(v_cancelTk_x3f_4694_);
lean_dec(v_openDecls_4693_);
lean_dec(v_currNamespace_4692_);
lean_dec_ref(v_options_4691_);
lean_dec_ref(v_env_4688_);
v_a_4741_ = lean_ctor_get(v___x_4696_, 0);
v_isSharedCheck_4748_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4748_ == 0)
{
v___x_4743_ = v___x_4696_;
v_isShared_4744_ = v_isSharedCheck_4748_;
goto v_resetjp_4742_;
}
else
{
lean_inc(v_a_4741_);
lean_dec(v___x_4696_);
v___x_4743_ = lean_box(0);
v_isShared_4744_ = v_isSharedCheck_4748_;
goto v_resetjp_4742_;
}
v_resetjp_4742_:
{
lean_object* v___x_4746_; 
if (v_isShared_4744_ == 0)
{
v___x_4746_ = v___x_4743_;
goto v_reusejp_4745_;
}
else
{
lean_object* v_reuseFailAlloc_4747_; 
v_reuseFailAlloc_4747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4747_, 0, v_a_4741_);
v___x_4746_ = v_reuseFailAlloc_4747_;
goto v_reusejp_4745_;
}
v_reusejp_4745_:
{
return v___x_4746_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSimpleDocString_x3f___boxed(lean_object* v_env_4749_, lean_object* v_declName_4750_, lean_object* v_includeBuiltin_4751_, lean_object* v_options_4752_, lean_object* v_currNamespace_4753_, lean_object* v_openDecls_4754_, lean_object* v_cancelTk_x3f_4755_, lean_object* v_a_4756_){
_start:
{
uint8_t v_includeBuiltin_boxed_4757_; lean_object* v_res_4758_; 
v_includeBuiltin_boxed_4757_ = lean_unbox(v_includeBuiltin_4751_);
v_res_4758_ = l_Lean_findSimpleDocString_x3f(v_env_4749_, v_declName_4750_, v_includeBuiltin_boxed_4757_, v_options_4752_, v_currNamespace_4753_, v_openDecls_4754_, v_cancelTk_x3f_4755_);
return v_res_4758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(lean_object* v_p_4759_, lean_object* v_level_4760_, lean_object* v_part_4761_, lean_object* v_a_4762_, lean_object* v_a_4763_, lean_object* v_a_4764_){
_start:
{
lean_object* v___x_4766_; 
v___x_4766_ = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___redArg(v_level_4760_, v_part_4761_, v_a_4762_, v_a_4763_, v_a_4764_);
return v___x_4766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0___boxed(lean_object* v_p_4767_, lean_object* v_level_4768_, lean_object* v_part_4769_, lean_object* v_a_4770_, lean_object* v_a_4771_, lean_object* v_a_4772_, lean_object* v_a_4773_){
_start:
{
lean_object* v_res_4774_; 
v_res_4774_ = l_Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0(v_p_4767_, v_level_4768_, v_part_4769_, v_a_4770_, v_a_4771_, v_a_4772_);
lean_dec(v_a_4772_);
lean_dec_ref(v_a_4771_);
lean_dec(v_a_4770_);
lean_dec(v_level_4768_);
return v_res_4774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(lean_object* v_p_4775_, lean_object* v___x_4776_, size_t v_sz_4777_, size_t v_i_4778_, lean_object* v_bs_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_){
_start:
{
lean_object* v___x_4784_; 
v___x_4784_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___redArg(v___x_4776_, v_sz_4777_, v_i_4778_, v_bs_4779_, v___y_4780_, v___y_4781_, v___y_4782_);
return v___x_4784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3___boxed(lean_object* v_p_4785_, lean_object* v___x_4786_, lean_object* v_sz_4787_, lean_object* v_i_4788_, lean_object* v_bs_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_){
_start:
{
size_t v_sz_boxed_4794_; size_t v_i_boxed_4795_; lean_object* v_res_4796_; 
v_sz_boxed_4794_ = lean_unbox_usize(v_sz_4787_);
lean_dec(v_sz_4787_);
v_i_boxed_4795_ = lean_unbox_usize(v_i_4788_);
lean_dec(v_i_4788_);
v_res_4796_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Doc_partMarkdown___at___00Lean_findSimpleDocString_x3f_spec__0_spec__3(v_p_4785_, v___x_4786_, v_sz_boxed_4794_, v_i_boxed_4795_, v_bs_4789_, v___y_4790_, v___y_4791_, v___y_4792_);
lean_dec(v___y_4792_);
lean_dec_ref(v___y_4791_);
lean_dec(v___y_4790_);
lean_dec(v___x_4786_);
return v_res_4796_;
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
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Doc_docInlineMdExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Doc_docInlineMdExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_1277071390____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Doc_docBlockMdExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Doc_docBlockMdExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2917630591____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers);
lean_dec_ref(res);
res = l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn_00___x40_Lean_DocString_Markdown_2639420957____hygCtx___hyg_2_();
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
