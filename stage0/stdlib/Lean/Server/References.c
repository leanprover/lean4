// Lean compiler output
// Module: Lean.Server.References
// Imports: public import Lean.Data.Lsp.Internal public import Lean.Server.Ilean public import Lean.Server.Utils public import Lean.Elab.Import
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
uint8_t l_Lean_Lsp_instOrdPosition_ord(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint64_t l_Lean_Lsp_instHashableRange_hash(lean_object*);
uint8_t l_Lean_Lsp_instBEqRange_beq(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instBEqRefIdent_beq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link2___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t l_Lean_Lsp_instHashableRefIdent_hash(lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instOrdRange_ord(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_readBinFile(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_IO_throwServerError___redArg(lean_object*);
lean_object* l_Lean_Server_Ilean_decode(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
extern lean_object* l_Lean_declRangeExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges(lean_object*);
lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object*, uint8_t);
uint8_t l_IO_CancelToken_isSet(lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* lean_io_metadata(lean_object*);
lean_object* lean_compacted_region_read(lean_object*, lean_object*);
uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ImportInfo_ofImport(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_collectImports(lean_object*);
static const lean_array_object l_Lean_Server_RefInfo_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_RefInfo_empty___closed__0 = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__0_value;
static const lean_ctor_object l_Lean_Server_RefInfo_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_RefInfo_empty___closed__0_value)}};
static const lean_object* l_Lean_Server_RefInfo_empty___closed__1 = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_RefInfo_empty = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_addRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_addRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_RefInfo_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_RefInfo_empty___closed__0 = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_RefInfo_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__0_value)}};
static const lean_object* l_Lean_Lsp_RefInfo_empty___closed__1 = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefInfo_empty = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_merge(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_RefInfo_contains(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_contains___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_ModuleRefs_findAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_ModuleRefs_findAt___closed__0 = (const lean_object*)&l_Lean_Lsp_ModuleRefs_findAt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_compactedExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ilean.mmap"};
static const lean_object* l_Lean_Server_Ilean_compactedExt___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_compactedExt = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
static const lean_array_object l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Ilean.loadCompacted\?: '"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "' not an .ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Failed to load ilean at "};
static const lean_object* l_Lean_Server_Ilean_load___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Server_Ilean_load___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ": not valid UTF-8"};
static const lean_object* l_Lean_Server_Ilean_load___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not a binary .ilean file"};
static const lean_object* l_Lean_Server_Ilean_load___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unsupported .ilean format version "};
static const lean_object* l_Lean_Server_Ilean_load___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__4_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (expected "};
static const lean_object* l_Lean_Server_Ilean_load___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__5_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "7"};
static const lean_object* l_Lean_Server_Ilean_load___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__6_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Server_Ilean_load___closed__7 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__7_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "truncated .ilean file"};
static const lean_object* l_Lean_Server_Ilean_load___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__8_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ".ilean content does not match its hash"};
static const lean_object* l_Lean_Server_Ilean_load___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__9_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "malformed .ilean file: "};
static const lean_object* l_Lean_Server_Ilean_load___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_combineIdents___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_combineIdents___closed__0;
static lean_once_cell_t l_Lean_Server_combineIdents___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_combineIdents___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_dedupReferences___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_dedupReferences___closed__0;
static lean_once_cell_t l_Lean_Server_dedupReferences___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_dedupReferences___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instInhabitedModuleImport_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_instInhabitedModuleImport_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value;
static const lean_ctor_object l_Lean_Server_instInhabitedModuleImport_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_instInhabitedModuleImport_default___closed__1 = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport_default = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_instEmptyCollectionDirectImports___closed__0 = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value;
static const lean_ctor_object l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_instEmptyCollectionDirectImports___closed__1 = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instEmptyCollectionDirectImports = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0;
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_DirectImports_convertImportInfos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_DirectImports_convertImportInfos___closed__0 = (const lean_object*)&l_Lean_Server_DirectImports_convertImportInfos___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object*);
static const lean_ctor_object l_Lean_Server_instInhabitedReferences_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_instInhabitedReferences_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedReferences_default = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedReferences = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_References_empty = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_References_updateWorkerRefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_References_updateWorkerRefs___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_References_updateWorkerRefs___closed__0 = (const lean_object*)&l_Lean_Server_References_updateWorkerRefs___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__0 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__0_value;
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__1 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__1_value;
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__2 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_referringTo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_referringTo___closed__0 = (const lean_object*)&l_Lean_Server_References_referringTo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_definitionsMatching___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_definitionsMatching___redArg___closed__0 = (const lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Server_References_definitionsMatching___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__0_value)}};
static const lean_object* l_Lean_Server_References_definitionsMatching___redArg___closed__1 = (const lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ImportInfo_ofImport(lean_object* v_i_1_){
_start:
{
lean_object* v_module_2_; uint8_t v_importAll_3_; uint8_t v_isExported_4_; uint8_t v_isMeta_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_18_; 
v_module_2_ = lean_ctor_get(v_i_1_, 0);
v_importAll_3_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1);
v_isExported_4_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1 + 1);
v_isMeta_5_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1 + 2);
v_isSharedCheck_18_ = !lean_is_exclusive(v_i_1_);
if (v_isSharedCheck_18_ == 0)
{
v___x_7_ = v_i_1_;
v_isShared_8_ = v_isSharedCheck_18_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_module_2_);
lean_dec(v_i_1_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_18_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
uint8_t v___x_9_; lean_object* v___x_10_; 
v___x_9_ = 1;
v___x_10_ = l_Lean_Name_toString(v_module_2_, v___x_9_);
if (v_isExported_4_ == 0)
{
lean_object* v___x_12_; 
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 0, v___x_10_);
v___x_12_ = v___x_7_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v___x_10_);
lean_ctor_set_uint8(v_reuseFailAlloc_13_, sizeof(void*)*1 + 2, v_isMeta_5_);
v___x_12_ = v_reuseFailAlloc_13_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*1, v___x_9_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*1 + 1, v_importAll_3_);
return v___x_12_;
}
}
else
{
uint8_t v___x_14_; lean_object* v___x_16_; 
v___x_14_ = 0;
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 0, v___x_10_);
v___x_16_ = v___x_7_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_17_; 
v_reuseFailAlloc_17_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_17_, 0, v___x_10_);
lean_ctor_set_uint8(v_reuseFailAlloc_17_, sizeof(void*)*1 + 2, v_isMeta_5_);
v___x_16_ = v_reuseFailAlloc_17_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_ctor_set_uint8(v___x_16_, sizeof(void*)*1, v___x_14_);
lean_ctor_set_uint8(v___x_16_, sizeof(void*)*1 + 1, v_importAll_3_);
return v___x_16_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(size_t v_sz_19_, size_t v_i_20_, lean_object* v_bs_21_){
_start:
{
uint8_t v___x_22_; 
v___x_22_ = lean_usize_dec_lt(v_i_20_, v_sz_19_);
if (v___x_22_ == 0)
{
return v_bs_21_;
}
else
{
lean_object* v_v_23_; lean_object* v___x_24_; lean_object* v_bs_x27_25_; lean_object* v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; 
v_v_23_ = lean_array_uget(v_bs_21_, v_i_20_);
v___x_24_ = lean_unsigned_to_nat(0u);
v_bs_x27_25_ = lean_array_uset(v_bs_21_, v_i_20_, v___x_24_);
v___x_26_ = l_Lean_Server_ImportInfo_ofImport(v_v_23_);
v___x_27_ = ((size_t)1ULL);
v___x_28_ = lean_usize_add(v_i_20_, v___x_27_);
v___x_29_ = lean_array_uset(v_bs_x27_25_, v_i_20_, v___x_26_);
v_i_20_ = v___x_28_;
v_bs_21_ = v___x_29_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0___boxed(lean_object* v_sz_31_, lean_object* v_i_32_, lean_object* v_bs_33_){
_start:
{
size_t v_sz_boxed_34_; size_t v_i_boxed_35_; lean_object* v_res_36_; 
v_sz_boxed_34_ = lean_unbox_usize(v_sz_31_);
lean_dec(v_sz_31_);
v_i_boxed_35_ = lean_unbox_usize(v_i_32_);
lean_dec(v_i_32_);
v_res_36_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(v_sz_boxed_34_, v_i_boxed_35_, v_bs_33_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_collectImports(lean_object* v_headerStx_37_){
_start:
{
uint8_t v___x_38_; lean_object* v___x_39_; size_t v_sz_40_; size_t v___x_41_; lean_object* v___x_42_; 
v___x_38_ = 0;
v___x_39_ = l_Lean_Elab_HeaderSyntax_imports(v_headerStx_37_, v___x_38_);
v_sz_40_ = lean_array_size(v___x_39_);
v___x_41_ = ((size_t)0ULL);
v___x_42_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(v_sz_40_, v___x_41_, v___x_39_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_addRef(lean_object* v_i_49_, lean_object* v_ref_50_){
_start:
{
lean_object* v_definition_51_; lean_object* v_usages_52_; 
v_definition_51_ = lean_ctor_get(v_i_49_, 0);
v_usages_52_ = lean_ctor_get(v_i_49_, 1);
if (lean_obj_tag(v_definition_51_) == 0)
{
lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_64_; 
lean_inc(v_definition_51_);
lean_inc_ref(v_usages_52_);
v_isSharedCheck_64_ = !lean_is_exclusive(v_i_49_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; lean_object* v_unused_66_; 
v_unused_65_ = lean_ctor_get(v_i_49_, 1);
lean_dec(v_unused_65_);
v_unused_66_ = lean_ctor_get(v_i_49_, 0);
lean_dec(v_unused_66_);
v___x_57_ = v_i_49_;
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
else
{
lean_dec(v_i_49_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
uint8_t v_isBinder_59_; 
v_isBinder_59_ = lean_ctor_get_uint8(v_ref_50_, sizeof(void*)*6);
if (v_isBinder_59_ == 0)
{
lean_del_object(v___x_57_);
goto v___jp_53_;
}
else
{
lean_object* v___x_60_; lean_object* v___x_62_; 
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v_ref_50_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 0, v___x_60_);
v___x_62_ = v___x_57_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_60_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_usages_52_);
v___x_62_ = v_reuseFailAlloc_63_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
return v___x_62_;
}
}
}
}
else
{
uint8_t v_isBinder_67_; 
v_isBinder_67_ = lean_ctor_get_uint8(v_ref_50_, sizeof(void*)*6);
if (v_isBinder_67_ == 0)
{
lean_inc_ref(v_definition_51_);
lean_inc_ref(v_usages_52_);
lean_dec_ref(v_i_49_);
goto v___jp_53_;
}
else
{
lean_dec_ref(v_ref_50_);
return v_i_49_;
}
}
v___jp_53_:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_array_push(v_usages_52_, v_ref_50_);
v___x_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_55_, 0, v_definition_51_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(lean_object* v_k_68_, lean_object* v_v_69_, lean_object* v_t_70_){
_start:
{
if (lean_obj_tag(v_t_70_) == 0)
{
lean_object* v_size_71_; lean_object* v_k_72_; lean_object* v_v_73_; lean_object* v_l_74_; lean_object* v_r_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_355_; 
v_size_71_ = lean_ctor_get(v_t_70_, 0);
v_k_72_ = lean_ctor_get(v_t_70_, 1);
v_v_73_ = lean_ctor_get(v_t_70_, 2);
v_l_74_ = lean_ctor_get(v_t_70_, 3);
v_r_75_ = lean_ctor_get(v_t_70_, 4);
v_isSharedCheck_355_ = !lean_is_exclusive(v_t_70_);
if (v_isSharedCheck_355_ == 0)
{
v___x_77_ = v_t_70_;
v_isShared_78_ = v_isSharedCheck_355_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_r_75_);
lean_inc(v_l_74_);
lean_inc(v_v_73_);
lean_inc(v_k_72_);
lean_inc(v_size_71_);
lean_dec(v_t_70_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_355_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; 
v___x_79_ = lean_string_compare(v_k_68_, v_k_72_);
switch(v___x_79_)
{
case 0:
{
lean_object* v_impl_80_; lean_object* v___x_81_; 
lean_dec(v_size_71_);
v_impl_80_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_68_, v_v_69_, v_l_74_);
v___x_81_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_75_) == 0)
{
lean_object* v_size_82_; lean_object* v_size_83_; lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v_size_82_ = lean_ctor_get(v_r_75_, 0);
v_size_83_ = lean_ctor_get(v_impl_80_, 0);
v_k_84_ = lean_ctor_get(v_impl_80_, 1);
v_v_85_ = lean_ctor_get(v_impl_80_, 2);
v_l_86_ = lean_ctor_get(v_impl_80_, 3);
v_r_87_ = lean_ctor_get(v_impl_80_, 4);
lean_inc(v_r_87_);
v___x_88_ = lean_unsigned_to_nat(3u);
v___x_89_ = lean_nat_mul(v___x_88_, v_size_82_);
v___x_90_ = lean_nat_dec_lt(v___x_89_, v_size_83_);
lean_dec(v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
lean_dec(v_r_87_);
v___x_91_ = lean_nat_add(v___x_81_, v_size_83_);
v___x_92_ = lean_nat_add(v___x_91_, v_size_82_);
lean_dec(v___x_91_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 3, v_impl_80_);
lean_ctor_set(v___x_77_, 0, v___x_92_);
v___x_94_ = v___x_77_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_95_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_95_, 3, v_impl_80_);
lean_ctor_set(v_reuseFailAlloc_95_, 4, v_r_75_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
else
{
lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_161_; 
lean_inc(v_l_86_);
lean_inc(v_v_85_);
lean_inc(v_k_84_);
lean_inc(v_size_83_);
v_isSharedCheck_161_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_161_ == 0)
{
lean_object* v_unused_162_; lean_object* v_unused_163_; lean_object* v_unused_164_; lean_object* v_unused_165_; lean_object* v_unused_166_; 
v_unused_162_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_162_);
v_unused_163_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_163_);
v_unused_164_ = lean_ctor_get(v_impl_80_, 2);
lean_dec(v_unused_164_);
v_unused_165_ = lean_ctor_get(v_impl_80_, 1);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_166_);
v___x_97_ = v_impl_80_;
v_isShared_98_ = v_isSharedCheck_161_;
goto v_resetjp_96_;
}
else
{
lean_dec(v_impl_80_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_161_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v_size_99_; lean_object* v_size_100_; lean_object* v_k_101_; lean_object* v_v_102_; lean_object* v_l_103_; lean_object* v_r_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_size_99_ = lean_ctor_get(v_l_86_, 0);
v_size_100_ = lean_ctor_get(v_r_87_, 0);
v_k_101_ = lean_ctor_get(v_r_87_, 1);
v_v_102_ = lean_ctor_get(v_r_87_, 2);
v_l_103_ = lean_ctor_get(v_r_87_, 3);
v_r_104_ = lean_ctor_get(v_r_87_, 4);
v___x_105_ = lean_unsigned_to_nat(2u);
v___x_106_ = lean_nat_mul(v___x_105_, v_size_99_);
v___x_107_ = lean_nat_dec_lt(v_size_100_, v___x_106_);
lean_dec(v___x_106_);
if (v___x_107_ == 0)
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_136_; 
lean_inc(v_r_104_);
lean_inc(v_l_103_);
lean_inc(v_v_102_);
lean_inc(v_k_101_);
v_isSharedCheck_136_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; lean_object* v_unused_138_; lean_object* v_unused_139_; lean_object* v_unused_140_; lean_object* v_unused_141_; 
v_unused_137_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_137_);
v_unused_138_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_139_);
v_unused_140_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_140_);
v_unused_141_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_141_);
v___x_109_ = v_r_87_;
v_isShared_110_ = v_isSharedCheck_136_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_r_87_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_136_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___y_114_; lean_object* v___y_115_; lean_object* v___y_116_; lean_object* v___x_124_; lean_object* v___y_126_; 
v___x_111_ = lean_nat_add(v___x_81_, v_size_83_);
lean_dec(v_size_83_);
v___x_112_ = lean_nat_add(v___x_111_, v_size_82_);
lean_dec(v___x_111_);
v___x_124_ = lean_nat_add(v___x_81_, v_size_99_);
if (lean_obj_tag(v_l_103_) == 0)
{
lean_object* v_size_134_; 
v_size_134_ = lean_ctor_get(v_l_103_, 0);
lean_inc(v_size_134_);
v___y_126_ = v_size_134_;
goto v___jp_125_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_unsigned_to_nat(0u);
v___y_126_ = v___x_135_;
goto v___jp_125_;
}
v___jp_113_:
{
lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_117_ = lean_nat_add(v___y_115_, v___y_116_);
lean_dec(v___y_116_);
lean_dec(v___y_115_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_r_75_);
lean_ctor_set(v___x_109_, 3, v_r_104_);
lean_ctor_set(v___x_109_, 2, v_v_73_);
lean_ctor_set(v___x_109_, 1, v_k_72_);
lean_ctor_set(v___x_109_, 0, v___x_117_);
v___x_119_ = v___x_109_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v_r_104_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v_r_75_);
v___x_119_ = v_reuseFailAlloc_123_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
lean_object* v___x_121_; 
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 4, v___x_119_);
lean_ctor_set(v___x_97_, 3, v___y_114_);
lean_ctor_set(v___x_97_, 2, v_v_102_);
lean_ctor_set(v___x_97_, 1, v_k_101_);
lean_ctor_set(v___x_97_, 0, v___x_112_);
v___x_121_ = v___x_97_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_k_101_);
lean_ctor_set(v_reuseFailAlloc_122_, 2, v_v_102_);
lean_ctor_set(v_reuseFailAlloc_122_, 3, v___y_114_);
lean_ctor_set(v_reuseFailAlloc_122_, 4, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
v___jp_125_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_nat_add(v___x_124_, v___y_126_);
lean_dec(v___y_126_);
lean_dec(v___x_124_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_l_103_);
lean_ctor_set(v___x_77_, 3, v_l_86_);
lean_ctor_set(v___x_77_, 2, v_v_85_);
lean_ctor_set(v___x_77_, 1, v_k_84_);
lean_ctor_set(v___x_77_, 0, v___x_127_);
v___x_129_ = v___x_77_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v_l_103_);
v___x_129_ = v_reuseFailAlloc_133_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = lean_nat_add(v___x_81_, v_size_82_);
if (lean_obj_tag(v_r_104_) == 0)
{
lean_object* v_size_131_; 
v_size_131_ = lean_ctor_get(v_r_104_, 0);
lean_inc(v_size_131_);
v___y_114_ = v___x_129_;
v___y_115_ = v___x_130_;
v___y_116_ = v_size_131_;
goto v___jp_113_;
}
else
{
lean_object* v___x_132_; 
v___x_132_ = lean_unsigned_to_nat(0u);
v___y_114_ = v___x_129_;
v___y_115_ = v___x_130_;
v___y_116_ = v___x_132_;
goto v___jp_113_;
}
}
}
}
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_147_; 
lean_del_object(v___x_77_);
v___x_142_ = lean_nat_add(v___x_81_, v_size_83_);
lean_dec(v_size_83_);
v___x_143_ = lean_nat_add(v___x_142_, v_size_82_);
lean_dec(v___x_142_);
v___x_144_ = lean_nat_add(v___x_81_, v_size_82_);
v___x_145_ = lean_nat_add(v___x_144_, v_size_100_);
lean_dec(v___x_144_);
lean_inc_ref(v_r_75_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 4, v_r_75_);
lean_ctor_set(v___x_97_, 3, v_r_87_);
lean_ctor_set(v___x_97_, 2, v_v_73_);
lean_ctor_set(v___x_97_, 1, v_k_72_);
lean_ctor_set(v___x_97_, 0, v___x_145_);
v___x_147_ = v___x_97_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v_r_87_);
lean_ctor_set(v_reuseFailAlloc_160_, 4, v_r_75_);
v___x_147_ = v_reuseFailAlloc_160_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_154_; 
v_isSharedCheck_154_ = !lean_is_exclusive(v_r_75_);
if (v_isSharedCheck_154_ == 0)
{
lean_object* v_unused_155_; lean_object* v_unused_156_; lean_object* v_unused_157_; lean_object* v_unused_158_; lean_object* v_unused_159_; 
v_unused_155_ = lean_ctor_get(v_r_75_, 4);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_r_75_, 3);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_r_75_, 2);
lean_dec(v_unused_157_);
v_unused_158_ = lean_ctor_get(v_r_75_, 1);
lean_dec(v_unused_158_);
v_unused_159_ = lean_ctor_get(v_r_75_, 0);
lean_dec(v_unused_159_);
v___x_149_ = v_r_75_;
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
else
{
lean_dec(v_r_75_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_152_; 
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 4, v___x_147_);
lean_ctor_set(v___x_149_, 3, v_l_86_);
lean_ctor_set(v___x_149_, 2, v_v_85_);
lean_ctor_set(v___x_149_, 1, v_k_84_);
lean_ctor_set(v___x_149_, 0, v___x_143_);
v___x_152_ = v___x_149_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_143_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_153_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_153_, 4, v___x_147_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_167_; 
v_l_167_ = lean_ctor_get(v_impl_80_, 3);
if (lean_obj_tag(v_l_167_) == 0)
{
lean_object* v_r_168_; lean_object* v_k_169_; lean_object* v_v_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_181_; 
lean_inc_ref(v_l_167_);
v_r_168_ = lean_ctor_get(v_impl_80_, 4);
v_k_169_ = lean_ctor_get(v_impl_80_, 1);
v_v_170_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_181_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_181_ == 0)
{
lean_object* v_unused_182_; lean_object* v_unused_183_; 
v_unused_182_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_182_);
v_unused_183_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_183_);
v___x_172_ = v_impl_80_;
v_isShared_173_ = v_isSharedCheck_181_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_r_168_);
lean_inc(v_v_170_);
lean_inc(v_k_169_);
lean_dec(v_impl_80_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_181_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_168_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 3, v_r_168_);
lean_ctor_set(v___x_172_, 2, v_v_73_);
lean_ctor_set(v___x_172_, 1, v_k_72_);
lean_ctor_set(v___x_172_, 0, v___x_81_);
v___x_176_ = v___x_172_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_180_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_180_, 3, v_r_168_);
lean_ctor_set(v_reuseFailAlloc_180_, 4, v_r_168_);
v___x_176_ = v_reuseFailAlloc_180_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_178_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_176_);
lean_ctor_set(v___x_77_, 3, v_l_167_);
lean_ctor_set(v___x_77_, 2, v_v_170_);
lean_ctor_set(v___x_77_, 1, v_k_169_);
lean_ctor_set(v___x_77_, 0, v___x_174_);
v___x_178_ = v___x_77_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_k_169_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v_v_170_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
}
else
{
lean_object* v_r_184_; 
v_r_184_ = lean_ctor_get(v_impl_80_, 4);
lean_inc(v_r_184_);
if (lean_obj_tag(v_r_184_) == 0)
{
lean_object* v_k_185_; lean_object* v_v_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_209_; 
lean_inc(v_l_167_);
v_k_185_ = lean_ctor_get(v_impl_80_, 1);
v_v_186_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_209_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; lean_object* v_unused_211_; lean_object* v_unused_212_; 
v_unused_210_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_212_);
v___x_188_ = v_impl_80_;
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_v_186_);
lean_inc(v_k_185_);
lean_dec(v_impl_80_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_k_190_; lean_object* v_v_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_205_; 
v_k_190_ = lean_ctor_get(v_r_184_, 1);
v_v_191_ = lean_ctor_get(v_r_184_, 2);
v_isSharedCheck_205_ = !lean_is_exclusive(v_r_184_);
if (v_isSharedCheck_205_ == 0)
{
lean_object* v_unused_206_; lean_object* v_unused_207_; lean_object* v_unused_208_; 
v_unused_206_ = lean_ctor_get(v_r_184_, 4);
lean_dec(v_unused_206_);
v_unused_207_ = lean_ctor_get(v_r_184_, 3);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_r_184_, 0);
lean_dec(v_unused_208_);
v___x_193_ = v_r_184_;
v_isShared_194_ = v_isSharedCheck_205_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_v_191_);
lean_inc(v_k_190_);
lean_dec(v_r_184_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_205_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_195_ = lean_unsigned_to_nat(3u);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 4, v_l_167_);
lean_ctor_set(v___x_193_, 3, v_l_167_);
lean_ctor_set(v___x_193_, 2, v_v_186_);
lean_ctor_set(v___x_193_, 1, v_k_185_);
lean_ctor_set(v___x_193_, 0, v___x_81_);
v___x_197_ = v___x_193_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_k_185_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v_v_186_);
lean_ctor_set(v_reuseFailAlloc_204_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_204_, 4, v_l_167_);
v___x_197_ = v_reuseFailAlloc_204_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_199_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v_l_167_);
lean_ctor_set(v___x_188_, 2, v_v_73_);
lean_ctor_set(v___x_188_, 1, v_k_72_);
lean_ctor_set(v___x_188_, 0, v___x_81_);
v___x_199_ = v___x_188_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_l_167_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_199_);
lean_ctor_set(v___x_77_, 3, v___x_197_);
lean_ctor_set(v___x_77_, 2, v_v_191_);
lean_ctor_set(v___x_77_, 1, v_k_190_);
lean_ctor_set(v___x_77_, 0, v___x_195_);
v___x_201_ = v___x_77_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_k_190_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_v_191_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
}
}
else
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_184_);
lean_ctor_set(v___x_77_, 3, v_impl_80_);
lean_ctor_set(v___x_77_, 0, v___x_213_);
v___x_215_ = v___x_77_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v_impl_80_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v_r_184_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
case 1:
{
lean_object* v___x_218_; 
lean_dec(v_v_73_);
lean_dec(v_k_72_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 2, v_v_69_);
lean_ctor_set(v___x_77_, 1, v_k_68_);
v___x_218_ = v___x_77_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_size_71_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_68_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_69_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_r_75_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
default: 
{
lean_object* v_impl_220_; lean_object* v___x_221_; 
lean_dec(v_size_71_);
v_impl_220_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_68_, v_v_69_, v_r_75_);
v___x_221_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_74_) == 0)
{
lean_object* v_size_222_; lean_object* v_size_223_; lean_object* v_k_224_; lean_object* v_v_225_; lean_object* v_l_226_; lean_object* v_r_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v_size_222_ = lean_ctor_get(v_l_74_, 0);
v_size_223_ = lean_ctor_get(v_impl_220_, 0);
v_k_224_ = lean_ctor_get(v_impl_220_, 1);
v_v_225_ = lean_ctor_get(v_impl_220_, 2);
v_l_226_ = lean_ctor_get(v_impl_220_, 3);
lean_inc(v_l_226_);
v_r_227_ = lean_ctor_get(v_impl_220_, 4);
v___x_228_ = lean_unsigned_to_nat(3u);
v___x_229_ = lean_nat_mul(v___x_228_, v_size_222_);
v___x_230_ = lean_nat_dec_lt(v___x_229_, v_size_223_);
lean_dec(v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
lean_dec(v_l_226_);
v___x_231_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_232_ = lean_nat_add(v___x_231_, v_size_223_);
lean_dec(v___x_231_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_220_);
lean_ctor_set(v___x_77_, 0, v___x_232_);
v___x_234_ = v___x_77_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_235_, 4, v_impl_220_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
else
{
lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_299_; 
lean_inc(v_r_227_);
lean_inc(v_v_225_);
lean_inc(v_k_224_);
lean_inc(v_size_223_);
v_isSharedCheck_299_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_299_ == 0)
{
lean_object* v_unused_300_; lean_object* v_unused_301_; lean_object* v_unused_302_; lean_object* v_unused_303_; lean_object* v_unused_304_; 
v_unused_300_ = lean_ctor_get(v_impl_220_, 4);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_301_);
v_unused_302_ = lean_ctor_get(v_impl_220_, 2);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_impl_220_, 1);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_304_);
v___x_237_ = v_impl_220_;
v_isShared_238_ = v_isSharedCheck_299_;
goto v_resetjp_236_;
}
else
{
lean_dec(v_impl_220_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_299_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v_size_239_; lean_object* v_k_240_; lean_object* v_v_241_; lean_object* v_l_242_; lean_object* v_r_243_; lean_object* v_size_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v_size_239_ = lean_ctor_get(v_l_226_, 0);
v_k_240_ = lean_ctor_get(v_l_226_, 1);
v_v_241_ = lean_ctor_get(v_l_226_, 2);
v_l_242_ = lean_ctor_get(v_l_226_, 3);
v_r_243_ = lean_ctor_get(v_l_226_, 4);
v_size_244_ = lean_ctor_get(v_r_227_, 0);
v___x_245_ = lean_unsigned_to_nat(2u);
v___x_246_ = lean_nat_mul(v___x_245_, v_size_244_);
v___x_247_ = lean_nat_dec_lt(v_size_239_, v___x_246_);
lean_dec(v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_275_; 
lean_inc(v_r_243_);
lean_inc(v_l_242_);
lean_inc(v_v_241_);
lean_inc(v_k_240_);
v_isSharedCheck_275_ = !lean_is_exclusive(v_l_226_);
if (v_isSharedCheck_275_ == 0)
{
lean_object* v_unused_276_; lean_object* v_unused_277_; lean_object* v_unused_278_; lean_object* v_unused_279_; lean_object* v_unused_280_; 
v_unused_276_ = lean_ctor_get(v_l_226_, 4);
lean_dec(v_unused_276_);
v_unused_277_ = lean_ctor_get(v_l_226_, 3);
lean_dec(v_unused_277_);
v_unused_278_ = lean_ctor_get(v_l_226_, 2);
lean_dec(v_unused_278_);
v_unused_279_ = lean_ctor_get(v_l_226_, 1);
lean_dec(v_unused_279_);
v_unused_280_ = lean_ctor_get(v_l_226_, 0);
lean_dec(v_unused_280_);
v___x_249_ = v_l_226_;
v_isShared_250_ = v_isSharedCheck_275_;
goto v_resetjp_248_;
}
else
{
lean_dec(v_l_226_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_275_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___y_254_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___y_265_; 
v___x_251_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_252_ = lean_nat_add(v___x_251_, v_size_223_);
lean_dec(v_size_223_);
if (lean_obj_tag(v_l_242_) == 0)
{
lean_object* v_size_273_; 
v_size_273_ = lean_ctor_get(v_l_242_, 0);
lean_inc(v_size_273_);
v___y_265_ = v_size_273_;
goto v___jp_264_;
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_unsigned_to_nat(0u);
v___y_265_ = v___x_274_;
goto v___jp_264_;
}
v___jp_253_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = lean_nat_add(v___y_255_, v___y_256_);
lean_dec(v___y_256_);
lean_dec(v___y_255_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 4, v_r_227_);
lean_ctor_set(v___x_249_, 3, v_r_243_);
lean_ctor_set(v___x_249_, 2, v_v_225_);
lean_ctor_set(v___x_249_, 1, v_k_224_);
lean_ctor_set(v___x_249_, 0, v___x_257_);
v___x_259_ = v___x_249_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_r_243_);
lean_ctor_set(v_reuseFailAlloc_263_, 4, v_r_227_);
v___x_259_ = v_reuseFailAlloc_263_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_261_; 
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 4, v___x_259_);
lean_ctor_set(v___x_237_, 3, v___y_254_);
lean_ctor_set(v___x_237_, 2, v_v_241_);
lean_ctor_set(v___x_237_, 1, v_k_240_);
lean_ctor_set(v___x_237_, 0, v___x_252_);
v___x_261_ = v___x_237_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_240_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_241_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v___y_254_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
v___jp_264_:
{
lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_266_ = lean_nat_add(v___x_251_, v___y_265_);
lean_dec(v___y_265_);
lean_dec(v___x_251_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_l_242_);
lean_ctor_set(v___x_77_, 0, v___x_266_);
v___x_268_ = v___x_77_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_l_242_);
v___x_268_ = v_reuseFailAlloc_272_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_269_; 
v___x_269_ = lean_nat_add(v___x_221_, v_size_244_);
if (lean_obj_tag(v_r_243_) == 0)
{
lean_object* v_size_270_; 
v_size_270_ = lean_ctor_get(v_r_243_, 0);
lean_inc(v_size_270_);
v___y_254_ = v___x_268_;
v___y_255_ = v___x_269_;
v___y_256_ = v_size_270_;
goto v___jp_253_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___y_254_ = v___x_268_;
v___y_255_ = v___x_269_;
v___y_256_ = v___x_271_;
goto v___jp_253_;
}
}
}
}
}
else
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_285_; 
lean_del_object(v___x_77_);
v___x_281_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_282_ = lean_nat_add(v___x_281_, v_size_223_);
lean_dec(v_size_223_);
v___x_283_ = lean_nat_add(v___x_281_, v_size_239_);
lean_dec(v___x_281_);
lean_inc_ref(v_l_74_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 4, v_l_226_);
lean_ctor_set(v___x_237_, 3, v_l_74_);
lean_ctor_set(v___x_237_, 2, v_v_73_);
lean_ctor_set(v___x_237_, 1, v_k_72_);
lean_ctor_set(v___x_237_, 0, v___x_283_);
v___x_285_ = v___x_237_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_283_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_298_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_298_, 4, v_l_226_);
v___x_285_ = v_reuseFailAlloc_298_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_292_; 
v_isSharedCheck_292_ = !lean_is_exclusive(v_l_74_);
if (v_isSharedCheck_292_ == 0)
{
lean_object* v_unused_293_; lean_object* v_unused_294_; lean_object* v_unused_295_; lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_293_ = lean_ctor_get(v_l_74_, 4);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_l_74_, 3);
lean_dec(v_unused_294_);
v_unused_295_ = lean_ctor_get(v_l_74_, 2);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_l_74_, 1);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_l_74_, 0);
lean_dec(v_unused_297_);
v___x_287_ = v_l_74_;
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
else
{
lean_dec(v_l_74_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 4, v_r_227_);
lean_ctor_set(v___x_287_, 3, v___x_285_);
lean_ctor_set(v___x_287_, 2, v_v_225_);
lean_ctor_set(v___x_287_, 1, v_k_224_);
lean_ctor_set(v___x_287_, 0, v___x_282_);
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_282_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_r_227_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_305_; 
v_l_305_ = lean_ctor_get(v_impl_220_, 3);
lean_inc(v_l_305_);
if (lean_obj_tag(v_l_305_) == 0)
{
lean_object* v_r_306_; lean_object* v_k_307_; lean_object* v_v_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_331_; 
v_r_306_ = lean_ctor_get(v_impl_220_, 4);
v_k_307_ = lean_ctor_get(v_impl_220_, 1);
v_v_308_ = lean_ctor_get(v_impl_220_, 2);
v_isSharedCheck_331_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; 
v_unused_332_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_333_);
v___x_310_ = v_impl_220_;
v_isShared_311_ = v_isSharedCheck_331_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_r_306_);
lean_inc(v_v_308_);
lean_inc(v_k_307_);
lean_dec(v_impl_220_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_331_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v_k_312_; lean_object* v_v_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_327_; 
v_k_312_ = lean_ctor_get(v_l_305_, 1);
v_v_313_ = lean_ctor_get(v_l_305_, 2);
v_isSharedCheck_327_ = !lean_is_exclusive(v_l_305_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; lean_object* v_unused_329_; lean_object* v_unused_330_; 
v_unused_328_ = lean_ctor_get(v_l_305_, 4);
lean_dec(v_unused_328_);
v_unused_329_ = lean_ctor_get(v_l_305_, 3);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_l_305_, 0);
lean_dec(v_unused_330_);
v___x_315_ = v_l_305_;
v_isShared_316_ = v_isSharedCheck_327_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_v_313_);
lean_inc(v_k_312_);
lean_dec(v_l_305_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_327_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_306_, 2);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 4, v_r_306_);
lean_ctor_set(v___x_315_, 3, v_r_306_);
lean_ctor_set(v___x_315_, 2, v_v_73_);
lean_ctor_set(v___x_315_, 1, v_k_72_);
lean_ctor_set(v___x_315_, 0, v___x_221_);
v___x_319_ = v___x_315_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_326_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_326_, 3, v_r_306_);
lean_ctor_set(v_reuseFailAlloc_326_, 4, v_r_306_);
v___x_319_ = v_reuseFailAlloc_326_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
lean_inc(v_r_306_);
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 3, v_r_306_);
lean_ctor_set(v___x_310_, 0, v___x_221_);
v___x_321_ = v___x_310_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_325_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_325_, 3, v_r_306_);
lean_ctor_set(v_reuseFailAlloc_325_, 4, v_r_306_);
v___x_321_ = v_reuseFailAlloc_325_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_323_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_321_);
lean_ctor_set(v___x_77_, 3, v___x_319_);
lean_ctor_set(v___x_77_, 2, v_v_313_);
lean_ctor_set(v___x_77_, 1, v_k_312_);
lean_ctor_set(v___x_77_, 0, v___x_317_);
v___x_323_ = v___x_77_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_k_312_);
lean_ctor_set(v_reuseFailAlloc_324_, 2, v_v_313_);
lean_ctor_set(v_reuseFailAlloc_324_, 3, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_324_, 4, v___x_321_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
}
}
else
{
lean_object* v_r_334_; 
v_r_334_ = lean_ctor_get(v_impl_220_, 4);
lean_inc(v_r_334_);
if (lean_obj_tag(v_r_334_) == 0)
{
lean_object* v_k_335_; lean_object* v_v_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_347_; 
v_k_335_ = lean_ctor_get(v_impl_220_, 1);
v_v_336_ = lean_ctor_get(v_impl_220_, 2);
v_isSharedCheck_347_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_347_ == 0)
{
lean_object* v_unused_348_; lean_object* v_unused_349_; lean_object* v_unused_350_; 
v_unused_348_ = lean_ctor_get(v_impl_220_, 4);
lean_dec(v_unused_348_);
v_unused_349_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_349_);
v_unused_350_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_350_);
v___x_338_ = v_impl_220_;
v_isShared_339_ = v_isSharedCheck_347_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_v_336_);
lean_inc(v_k_335_);
lean_dec(v_impl_220_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_347_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_340_ = lean_unsigned_to_nat(3u);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 4, v_l_305_);
lean_ctor_set(v___x_338_, 2, v_v_73_);
lean_ctor_set(v___x_338_, 1, v_k_72_);
lean_ctor_set(v___x_338_, 0, v___x_221_);
v___x_342_ = v___x_338_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v_l_305_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_l_305_);
v___x_342_ = v_reuseFailAlloc_346_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_object* v___x_344_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_334_);
lean_ctor_set(v___x_77_, 3, v___x_342_);
lean_ctor_set(v___x_77_, 2, v_v_336_);
lean_ctor_set(v___x_77_, 1, v_k_335_);
lean_ctor_set(v___x_77_, 0, v___x_340_);
v___x_344_ = v___x_77_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_345_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_345_, 3, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_345_, 4, v_r_334_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
else
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_220_);
lean_ctor_set(v___x_77_, 3, v_r_334_);
lean_ctor_set(v___x_77_, 0, v___x_351_);
v___x_353_ = v___x_77_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v_r_334_);
lean_ctor_set(v_reuseFailAlloc_354_, 4, v_impl_220_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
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
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
lean_ctor_set(v___x_357_, 1, v_k_68_);
lean_ctor_set(v___x_357_, 2, v_v_69_);
lean_ctor_set(v___x_357_, 3, v_t_70_);
lean_ctor_set(v___x_357_, 4, v_t_70_);
return v___x_357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(size_t v_sz_358_, size_t v_i_359_, lean_object* v_bs_360_, lean_object* v___y_361_){
_start:
{
uint8_t v___x_363_; 
v___x_363_ = lean_usize_dec_lt(v_i_359_, v_sz_358_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; 
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v_bs_360_);
lean_ctor_set(v___x_364_, 1, v___y_361_);
return v___x_364_;
}
else
{
lean_object* v_v_365_; lean_object* v_ci_366_; lean_object* v_range_367_; lean_object* v_toCommandContextInfo_368_; lean_object* v_parentDecl_x3f_369_; lean_object* v___x_370_; lean_object* v_bs_x27_371_; lean_object* v___y_373_; lean_object* v___y_374_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_387_; 
v_v_365_ = lean_array_uget_borrowed(v_bs_360_, v_i_359_);
v_ci_366_ = lean_ctor_get(v_v_365_, 4);
v_range_367_ = lean_ctor_get(v_v_365_, 2);
lean_inc_ref(v_range_367_);
v_toCommandContextInfo_368_ = lean_ctor_get(v_ci_366_, 0);
lean_inc_ref(v_toCommandContextInfo_368_);
v_parentDecl_x3f_369_ = lean_ctor_get(v_ci_366_, 1);
lean_inc(v_parentDecl_x3f_369_);
v___x_370_ = lean_unsigned_to_nat(0u);
v_bs_x27_371_ = lean_array_uset(v_bs_360_, v_i_359_, v___x_370_);
if (lean_obj_tag(v_parentDecl_x3f_369_) == 0)
{
lean_object* v___x_407_; 
v___x_407_ = lean_box(0);
v___y_387_ = v___x_407_;
goto v___jp_386_;
}
else
{
lean_object* v_val_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_val_408_ = lean_ctor_get(v_parentDecl_x3f_369_, 0);
lean_inc(v_val_408_);
v___x_409_ = l_Lean_Name_toString(v_val_408_, v___x_363_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
v___y_387_ = v___x_410_;
goto v___jp_386_;
}
v___jp_372_:
{
lean_object* v___x_375_; size_t v___x_376_; size_t v___x_377_; lean_object* v___x_378_; 
v___x_375_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_367_, v___y_373_);
lean_dec(v___y_373_);
lean_dec_ref(v_range_367_);
v___x_376_ = ((size_t)1ULL);
v___x_377_ = lean_usize_add(v_i_359_, v___x_376_);
v___x_378_ = lean_array_uset(v_bs_x27_371_, v_i_359_, v___x_375_);
v_i_359_ = v___x_377_;
v_bs_360_ = v___x_378_;
v___y_361_ = v___y_374_;
goto _start;
}
v___jp_380_:
{
if (lean_obj_tag(v___y_381_) == 1)
{
if (lean_obj_tag(v___y_382_) == 1)
{
lean_object* v_val_383_; lean_object* v_val_384_; lean_object* v___x_385_; 
v_val_383_ = lean_ctor_get(v___y_381_, 0);
v_val_384_ = lean_ctor_get(v___y_382_, 0);
lean_inc(v_val_384_);
lean_dec_ref_known(v___y_382_, 1);
lean_inc(v_val_383_);
v___x_385_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_383_, v_val_384_, v___y_361_);
v___y_373_ = v___y_381_;
v___y_374_ = v___x_385_;
goto v___jp_372_;
}
else
{
lean_dec(v___y_382_);
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
}
else
{
lean_dec(v___y_382_);
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
}
v___jp_386_:
{
lean_object* v_cmdEnv_x3f_388_; 
v_cmdEnv_x3f_388_ = lean_ctor_get(v_toCommandContextInfo_368_, 1);
lean_inc(v_cmdEnv_x3f_388_);
lean_dec_ref(v_toCommandContextInfo_368_);
if (lean_obj_tag(v_cmdEnv_x3f_388_) == 0)
{
lean_object* v___x_389_; 
lean_dec(v_parentDecl_x3f_369_);
v___x_389_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_389_;
goto v___jp_380_;
}
else
{
if (lean_obj_tag(v_parentDecl_x3f_369_) == 0)
{
lean_object* v___x_390_; 
lean_dec_ref_known(v_cmdEnv_x3f_388_, 1);
v___x_390_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_390_;
goto v___jp_380_;
}
else
{
lean_object* v_val_391_; lean_object* v_val_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v___x_395_; lean_object* v___x_396_; 
v_val_391_ = lean_ctor_get(v_cmdEnv_x3f_388_, 0);
lean_inc(v_val_391_);
lean_dec_ref_known(v_cmdEnv_x3f_388_, 1);
v_val_392_ = lean_ctor_get(v_parentDecl_x3f_369_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v_parentDecl_x3f_369_, 1);
v___x_393_ = l_Lean_declRangeExt;
v___x_394_ = lean_box(1);
v___x_395_ = 0;
v___x_396_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_393_, v_val_391_, v_val_392_, v___x_394_, v___x_395_);
if (lean_obj_tag(v___x_396_) == 0)
{
lean_object* v___x_397_; 
v___x_397_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_397_;
goto v___jp_380_;
}
else
{
lean_object* v_val_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_406_; 
v_val_398_ = lean_ctor_get(v___x_396_, 0);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_406_ == 0)
{
v___x_400_ = v___x_396_;
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_val_398_);
lean_dec(v___x_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_402_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_398_);
lean_dec(v_val_398_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_402_);
v___x_404_ = v___x_400_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
v___y_381_ = v___y_387_;
v___y_382_ = v___x_404_;
goto v___jp_380_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1___boxed(lean_object* v_sz_411_, lean_object* v_i_412_, lean_object* v_bs_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
size_t v_sz_boxed_416_; size_t v_i_boxed_417_; lean_object* v_res_418_; 
v_sz_boxed_416_ = lean_unbox_usize(v_sz_411_);
lean_dec(v_sz_411_);
v_i_boxed_417_ = lean_unbox_usize(v_i_412_);
lean_dec(v_i_412_);
v_res_418_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_boxed_416_, v_i_boxed_417_, v_bs_413_, v___y_414_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo(lean_object* v_i_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_definition_422_; lean_object* v_usages_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_494_; 
v_definition_422_ = lean_ctor_get(v_i_419_, 0);
v_usages_423_ = lean_ctor_get(v_i_419_, 1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_i_419_);
if (v_isSharedCheck_494_ == 0)
{
v___x_425_ = v_i_419_;
v_isShared_426_ = v_isSharedCheck_494_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_usages_423_);
lean_inc(v_definition_422_);
lean_dec(v_i_419_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_494_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v_fst_428_; lean_object* v_snd_429_; 
if (lean_obj_tag(v_definition_422_) == 0)
{
lean_object* v___x_445_; 
v___x_445_ = lean_box(0);
v_fst_428_ = v___x_445_;
v_snd_429_ = v_a_420_;
goto v___jp_427_;
}
else
{
lean_object* v_val_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_493_; 
v_val_446_ = lean_ctor_get(v_definition_422_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v_definition_422_);
if (v_isSharedCheck_493_ == 0)
{
v___x_448_ = v_definition_422_;
v_isShared_449_ = v_isSharedCheck_493_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_val_446_);
lean_dec(v_definition_422_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_493_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v_range_450_; lean_object* v_ci_451_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v_toCommandContextInfo_465_; lean_object* v_parentDecl_x3f_466_; lean_object* v___y_468_; 
v_range_450_ = lean_ctor_get(v_val_446_, 2);
lean_inc_ref(v_range_450_);
v_ci_451_ = lean_ctor_get(v_val_446_, 4);
lean_inc_ref(v_ci_451_);
lean_dec(v_val_446_);
v_toCommandContextInfo_465_ = lean_ctor_get(v_ci_451_, 0);
lean_inc_ref(v_toCommandContextInfo_465_);
v_parentDecl_x3f_466_ = lean_ctor_get(v_ci_451_, 1);
lean_inc(v_parentDecl_x3f_466_);
lean_dec_ref(v_ci_451_);
if (lean_obj_tag(v_parentDecl_x3f_466_) == 0)
{
lean_object* v___x_488_; 
v___x_488_ = lean_box(0);
v___y_468_ = v___x_488_;
goto v___jp_467_;
}
else
{
lean_object* v_val_489_; uint8_t v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v_val_489_ = lean_ctor_get(v_parentDecl_x3f_466_, 0);
v___x_490_ = 1;
lean_inc(v_val_489_);
v___x_491_ = l_Lean_Name_toString(v_val_489_, v___x_490_);
v___x_492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
v___y_468_ = v___x_492_;
goto v___jp_467_;
}
v___jp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_450_, v___y_453_);
lean_dec(v___y_453_);
lean_dec_ref(v_range_450_);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v___x_455_);
v___x_457_ = v___x_448_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
v_fst_428_ = v___x_457_;
v_snd_429_ = v___y_454_;
goto v___jp_427_;
}
}
v___jp_459_:
{
if (lean_obj_tag(v___y_460_) == 1)
{
if (lean_obj_tag(v___y_461_) == 1)
{
lean_object* v_val_462_; lean_object* v_val_463_; lean_object* v___x_464_; 
v_val_462_ = lean_ctor_get(v___y_460_, 0);
v_val_463_ = lean_ctor_get(v___y_461_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v___y_461_, 1);
lean_inc(v_val_462_);
v___x_464_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_462_, v_val_463_, v_a_420_);
v___y_453_ = v___y_460_;
v___y_454_ = v___x_464_;
goto v___jp_452_;
}
else
{
lean_dec(v___y_461_);
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
}
else
{
lean_dec(v___y_461_);
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
}
v___jp_467_:
{
lean_object* v_cmdEnv_x3f_469_; 
v_cmdEnv_x3f_469_ = lean_ctor_get(v_toCommandContextInfo_465_, 1);
lean_inc(v_cmdEnv_x3f_469_);
lean_dec_ref(v_toCommandContextInfo_465_);
if (lean_obj_tag(v_cmdEnv_x3f_469_) == 0)
{
lean_object* v___x_470_; 
lean_dec(v_parentDecl_x3f_466_);
v___x_470_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_470_;
goto v___jp_459_;
}
else
{
if (lean_obj_tag(v_parentDecl_x3f_466_) == 0)
{
lean_object* v___x_471_; 
lean_dec_ref_known(v_cmdEnv_x3f_469_, 1);
v___x_471_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_471_;
goto v___jp_459_;
}
else
{
lean_object* v_val_472_; lean_object* v_val_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v___x_477_; 
v_val_472_ = lean_ctor_get(v_cmdEnv_x3f_469_, 0);
lean_inc(v_val_472_);
lean_dec_ref_known(v_cmdEnv_x3f_469_, 1);
v_val_473_ = lean_ctor_get(v_parentDecl_x3f_466_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v_parentDecl_x3f_466_, 1);
v___x_474_ = l_Lean_declRangeExt;
v___x_475_ = lean_box(1);
v___x_476_ = 0;
v___x_477_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_474_, v_val_472_, v_val_473_, v___x_475_, v___x_476_);
if (lean_obj_tag(v___x_477_) == 0)
{
lean_object* v___x_478_; 
v___x_478_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_478_;
goto v___jp_459_;
}
else
{
lean_object* v_val_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_487_; 
v_val_479_ = lean_ctor_get(v___x_477_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_487_ == 0)
{
v___x_481_ = v___x_477_;
v_isShared_482_ = v_isSharedCheck_487_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_val_479_);
lean_dec(v___x_477_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_487_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_479_);
lean_dec(v_val_479_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 0, v___x_483_);
v___x_485_ = v___x_481_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
v___y_460_ = v___y_468_;
v___y_461_ = v___x_485_;
goto v___jp_459_;
}
}
}
}
}
}
}
}
v___jp_427_:
{
size_t v_sz_430_; size_t v___x_431_; lean_object* v___x_432_; lean_object* v_fst_433_; lean_object* v_snd_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_444_; 
v_sz_430_ = lean_array_size(v_usages_423_);
v___x_431_ = ((size_t)0ULL);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_430_, v___x_431_, v_usages_423_, v_snd_429_);
v_fst_433_ = lean_ctor_get(v___x_432_, 0);
v_snd_434_ = lean_ctor_get(v___x_432_, 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_444_ == 0)
{
v___x_436_ = v___x_432_;
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_snd_434_);
lean_inc(v_fst_433_);
lean_dec(v___x_432_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_439_; 
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 1, v_fst_433_);
lean_ctor_set(v___x_425_, 0, v_fst_428_);
v___x_439_ = v___x_425_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_fst_428_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_fst_433_);
v___x_439_ = v_reuseFailAlloc_443_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_441_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_439_);
v___x_441_ = v___x_436_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_snd_434_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo___boxed(lean_object* v_i_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Lean_Server_RefInfo_toLspRefInfo(v_i_495_, v_a_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0(lean_object* v_00_u03b2_499_, lean_object* v_k_500_, lean_object* v_v_501_, lean_object* v_t_502_, lean_object* v_hl_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_500_, v_v_501_, v_t_502_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(lean_object* v_ref_505_, lean_object* v_x_506_){
_start:
{
if (lean_obj_tag(v_x_506_) == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_Lean_Server_RefInfo_empty));
v___x_508_ = l_Lean_Server_RefInfo_addRef(v___x_507_, v_ref_505_);
v___x_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
return v___x_509_;
}
else
{
lean_object* v_val_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_518_; 
v_val_510_ = lean_ctor_get(v_x_506_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v_x_506_);
if (v_isSharedCheck_518_ == 0)
{
v___x_512_ = v_x_506_;
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_val_510_);
lean_dec(v_x_506_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = l_Lean_Server_RefInfo_addRef(v_val_510_, v_ref_505_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_514_);
v___x_516_ = v___x_512_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object* v_ref_519_, lean_object* v_k_520_, lean_object* v_t_521_){
_start:
{
if (lean_obj_tag(v_t_521_) == 0)
{
lean_object* v_size_522_; lean_object* v_k_523_; lean_object* v_v_524_; lean_object* v_l_525_; lean_object* v_r_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_541_; 
v_size_522_ = lean_ctor_get(v_t_521_, 0);
v_k_523_ = lean_ctor_get(v_t_521_, 1);
v_v_524_ = lean_ctor_get(v_t_521_, 2);
v_l_525_ = lean_ctor_get(v_t_521_, 3);
v_r_526_ = lean_ctor_get(v_t_521_, 4);
v_isSharedCheck_541_ = !lean_is_exclusive(v_t_521_);
if (v_isSharedCheck_541_ == 0)
{
v___x_528_ = v_t_521_;
v_isShared_529_ = v_isSharedCheck_541_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_r_526_);
lean_inc(v_l_525_);
lean_inc(v_v_524_);
lean_inc(v_k_523_);
lean_inc(v_size_522_);
lean_dec(v_t_521_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_541_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
uint8_t v___x_530_; 
v___x_530_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_520_, v_k_523_);
switch(v___x_530_)
{
case 0:
{
lean_object* v_impl_531_; lean_object* v___x_532_; 
lean_del_object(v___x_528_);
lean_dec(v_size_522_);
v_impl_531_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_519_, v_k_520_, v_l_525_);
v___x_532_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_523_, v_v_524_, v_impl_531_, v_r_526_);
return v___x_532_;
}
case 1:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_val_535_; lean_object* v___x_537_; 
lean_dec(v_k_523_);
v___x_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_533_, 0, v_v_524_);
v___x_534_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_519_, v___x_533_);
v_val_535_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_val_535_);
lean_dec(v___x_534_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 2, v_val_535_);
lean_ctor_set(v___x_528_, 1, v_k_520_);
v___x_537_ = v___x_528_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_size_522_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_k_520_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v_val_535_);
lean_ctor_set(v_reuseFailAlloc_538_, 3, v_l_525_);
lean_ctor_set(v_reuseFailAlloc_538_, 4, v_r_526_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
default: 
{
lean_object* v_impl_539_; lean_object* v___x_540_; 
lean_del_object(v___x_528_);
lean_dec(v_size_522_);
v_impl_539_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_519_, v_k_520_, v_r_526_);
v___x_540_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_523_, v_v_524_, v_l_525_, v_impl_539_);
return v___x_540_;
}
}
}
}
else
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v_val_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_542_ = lean_box(0);
v___x_543_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_519_, v___x_542_);
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec(v___x_543_);
v___x_545_ = lean_unsigned_to_nat(1u);
v___x_546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v_k_520_);
lean_ctor_set(v___x_546_, 2, v_val_544_);
lean_ctor_set(v___x_546_, 3, v_t_521_);
lean_ctor_set(v___x_546_, 4, v_t_521_);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_addRef(lean_object* v_self_547_, lean_object* v_ref_548_){
_start:
{
lean_object* v_ident_549_; lean_object* v___x_550_; 
v_ident_549_ = lean_ctor_get(v_ref_548_, 0);
lean_inc_ref(v_ident_549_);
v___x_550_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_548_, v_ident_549_, v_self_547_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0(lean_object* v_ref_551_, lean_object* v_k_552_, lean_object* v_t_553_, lean_object* v_hl_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_551_, v_k_552_, v_t_553_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(lean_object* v_k_556_, lean_object* v_v_557_, lean_object* v_t_558_){
_start:
{
if (lean_obj_tag(v_t_558_) == 0)
{
lean_object* v_size_559_; lean_object* v_k_560_; lean_object* v_v_561_; lean_object* v_l_562_; lean_object* v_r_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_843_; 
v_size_559_ = lean_ctor_get(v_t_558_, 0);
v_k_560_ = lean_ctor_get(v_t_558_, 1);
v_v_561_ = lean_ctor_get(v_t_558_, 2);
v_l_562_ = lean_ctor_get(v_t_558_, 3);
v_r_563_ = lean_ctor_get(v_t_558_, 4);
v_isSharedCheck_843_ = !lean_is_exclusive(v_t_558_);
if (v_isSharedCheck_843_ == 0)
{
v___x_565_ = v_t_558_;
v_isShared_566_ = v_isSharedCheck_843_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_r_563_);
lean_inc(v_l_562_);
lean_inc(v_v_561_);
lean_inc(v_k_560_);
lean_inc(v_size_559_);
lean_dec(v_t_558_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_843_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
uint8_t v___x_567_; 
v___x_567_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_556_, v_k_560_);
switch(v___x_567_)
{
case 0:
{
lean_object* v_impl_568_; lean_object* v___x_569_; 
lean_dec(v_size_559_);
v_impl_568_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_556_, v_v_557_, v_l_562_);
v___x_569_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_563_) == 0)
{
lean_object* v_size_570_; lean_object* v_size_571_; lean_object* v_k_572_; lean_object* v_v_573_; lean_object* v_l_574_; lean_object* v_r_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v_size_570_ = lean_ctor_get(v_r_563_, 0);
v_size_571_ = lean_ctor_get(v_impl_568_, 0);
v_k_572_ = lean_ctor_get(v_impl_568_, 1);
v_v_573_ = lean_ctor_get(v_impl_568_, 2);
v_l_574_ = lean_ctor_get(v_impl_568_, 3);
v_r_575_ = lean_ctor_get(v_impl_568_, 4);
lean_inc(v_r_575_);
v___x_576_ = lean_unsigned_to_nat(3u);
v___x_577_ = lean_nat_mul(v___x_576_, v_size_570_);
v___x_578_ = lean_nat_dec_lt(v___x_577_, v_size_571_);
lean_dec(v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_582_; 
lean_dec(v_r_575_);
v___x_579_ = lean_nat_add(v___x_569_, v_size_571_);
v___x_580_ = lean_nat_add(v___x_579_, v_size_570_);
lean_dec(v___x_579_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 3, v_impl_568_);
lean_ctor_set(v___x_565_, 0, v___x_580_);
v___x_582_ = v___x_565_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_impl_568_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_r_563_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
else
{
lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_649_; 
lean_inc(v_l_574_);
lean_inc(v_v_573_);
lean_inc(v_k_572_);
lean_inc(v_size_571_);
v_isSharedCheck_649_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; lean_object* v_unused_651_; lean_object* v_unused_652_; lean_object* v_unused_653_; lean_object* v_unused_654_; 
v_unused_650_ = lean_ctor_get(v_impl_568_, 4);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_impl_568_, 2);
lean_dec(v_unused_652_);
v_unused_653_ = lean_ctor_get(v_impl_568_, 1);
lean_dec(v_unused_653_);
v_unused_654_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_654_);
v___x_585_ = v_impl_568_;
v_isShared_586_ = v_isSharedCheck_649_;
goto v_resetjp_584_;
}
else
{
lean_dec(v_impl_568_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_649_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v_size_587_; lean_object* v_size_588_; lean_object* v_k_589_; lean_object* v_v_590_; lean_object* v_l_591_; lean_object* v_r_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_size_587_ = lean_ctor_get(v_l_574_, 0);
v_size_588_ = lean_ctor_get(v_r_575_, 0);
v_k_589_ = lean_ctor_get(v_r_575_, 1);
v_v_590_ = lean_ctor_get(v_r_575_, 2);
v_l_591_ = lean_ctor_get(v_r_575_, 3);
v_r_592_ = lean_ctor_get(v_r_575_, 4);
v___x_593_ = lean_unsigned_to_nat(2u);
v___x_594_ = lean_nat_mul(v___x_593_, v_size_587_);
v___x_595_ = lean_nat_dec_lt(v_size_588_, v___x_594_);
lean_dec(v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_624_; 
lean_inc(v_r_592_);
lean_inc(v_l_591_);
lean_inc(v_v_590_);
lean_inc(v_k_589_);
v_isSharedCheck_624_ = !lean_is_exclusive(v_r_575_);
if (v_isSharedCheck_624_ == 0)
{
lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; lean_object* v_unused_629_; 
v_unused_625_ = lean_ctor_get(v_r_575_, 4);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_r_575_, 3);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_r_575_, 2);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_r_575_, 1);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_r_575_, 0);
lean_dec(v_unused_629_);
v___x_597_ = v_r_575_;
v_isShared_598_ = v_isSharedCheck_624_;
goto v_resetjp_596_;
}
else
{
lean_dec(v_r_575_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_624_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___x_612_; lean_object* v___y_614_; 
v___x_599_ = lean_nat_add(v___x_569_, v_size_571_);
lean_dec(v_size_571_);
v___x_600_ = lean_nat_add(v___x_599_, v_size_570_);
lean_dec(v___x_599_);
v___x_612_ = lean_nat_add(v___x_569_, v_size_587_);
if (lean_obj_tag(v_l_591_) == 0)
{
lean_object* v_size_622_; 
v_size_622_ = lean_ctor_get(v_l_591_, 0);
lean_inc(v_size_622_);
v___y_614_ = v_size_622_;
goto v___jp_613_;
}
else
{
lean_object* v___x_623_; 
v___x_623_ = lean_unsigned_to_nat(0u);
v___y_614_ = v___x_623_;
goto v___jp_613_;
}
v___jp_601_:
{
lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_605_ = lean_nat_add(v___y_603_, v___y_604_);
lean_dec(v___y_604_);
lean_dec(v___y_603_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 4, v_r_563_);
lean_ctor_set(v___x_597_, 3, v_r_592_);
lean_ctor_set(v___x_597_, 2, v_v_561_);
lean_ctor_set(v___x_597_, 1, v_k_560_);
lean_ctor_set(v___x_597_, 0, v___x_605_);
v___x_607_ = v___x_597_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v_r_592_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_r_563_);
v___x_607_ = v_reuseFailAlloc_611_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
lean_object* v___x_609_; 
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 4, v___x_607_);
lean_ctor_set(v___x_585_, 3, v___y_602_);
lean_ctor_set(v___x_585_, 2, v_v_590_);
lean_ctor_set(v___x_585_, 1, v_k_589_);
lean_ctor_set(v___x_585_, 0, v___x_600_);
v___x_609_ = v___x_585_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_k_589_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_v_590_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v___y_602_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v___x_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
v___jp_613_:
{
lean_object* v___x_615_; lean_object* v___x_617_; 
v___x_615_ = lean_nat_add(v___x_612_, v___y_614_);
lean_dec(v___y_614_);
lean_dec(v___x_612_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_l_591_);
lean_ctor_set(v___x_565_, 3, v_l_574_);
lean_ctor_set(v___x_565_, 2, v_v_573_);
lean_ctor_set(v___x_565_, 1, v_k_572_);
lean_ctor_set(v___x_565_, 0, v___x_615_);
v___x_617_ = v___x_565_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_k_572_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_v_573_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_l_574_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_l_591_);
v___x_617_ = v_reuseFailAlloc_621_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_618_; 
v___x_618_ = lean_nat_add(v___x_569_, v_size_570_);
if (lean_obj_tag(v_r_592_) == 0)
{
lean_object* v_size_619_; 
v_size_619_ = lean_ctor_get(v_r_592_, 0);
lean_inc(v_size_619_);
v___y_602_ = v___x_617_;
v___y_603_ = v___x_618_;
v___y_604_ = v_size_619_;
goto v___jp_601_;
}
else
{
lean_object* v___x_620_; 
v___x_620_ = lean_unsigned_to_nat(0u);
v___y_602_ = v___x_617_;
v___y_603_ = v___x_618_;
v___y_604_ = v___x_620_;
goto v___jp_601_;
}
}
}
}
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
lean_del_object(v___x_565_);
v___x_630_ = lean_nat_add(v___x_569_, v_size_571_);
lean_dec(v_size_571_);
v___x_631_ = lean_nat_add(v___x_630_, v_size_570_);
lean_dec(v___x_630_);
v___x_632_ = lean_nat_add(v___x_569_, v_size_570_);
v___x_633_ = lean_nat_add(v___x_632_, v_size_588_);
lean_dec(v___x_632_);
lean_inc_ref(v_r_563_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 4, v_r_563_);
lean_ctor_set(v___x_585_, 3, v_r_575_);
lean_ctor_set(v___x_585_, 2, v_v_561_);
lean_ctor_set(v___x_585_, 1, v_k_560_);
lean_ctor_set(v___x_585_, 0, v___x_633_);
v___x_635_ = v___x_585_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_633_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v_r_575_);
lean_ctor_set(v_reuseFailAlloc_648_, 4, v_r_563_);
v___x_635_ = v_reuseFailAlloc_648_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_642_; 
v_isSharedCheck_642_ = !lean_is_exclusive(v_r_563_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; lean_object* v_unused_644_; lean_object* v_unused_645_; lean_object* v_unused_646_; lean_object* v_unused_647_; 
v_unused_643_ = lean_ctor_get(v_r_563_, 4);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_r_563_, 3);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_r_563_, 2);
lean_dec(v_unused_645_);
v_unused_646_ = lean_ctor_get(v_r_563_, 1);
lean_dec(v_unused_646_);
v_unused_647_ = lean_ctor_get(v_r_563_, 0);
lean_dec(v_unused_647_);
v___x_637_ = v_r_563_;
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
else
{
lean_dec(v_r_563_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_640_; 
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 4, v___x_635_);
lean_ctor_set(v___x_637_, 3, v_l_574_);
lean_ctor_set(v___x_637_, 2, v_v_573_);
lean_ctor_set(v___x_637_, 1, v_k_572_);
lean_ctor_set(v___x_637_, 0, v___x_631_);
v___x_640_ = v___x_637_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_572_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_573_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_l_574_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v___x_635_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_655_; 
v_l_655_ = lean_ctor_get(v_impl_568_, 3);
if (lean_obj_tag(v_l_655_) == 0)
{
lean_object* v_r_656_; lean_object* v_k_657_; lean_object* v_v_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_669_; 
lean_inc_ref(v_l_655_);
v_r_656_ = lean_ctor_get(v_impl_568_, 4);
v_k_657_ = lean_ctor_get(v_impl_568_, 1);
v_v_658_ = lean_ctor_get(v_impl_568_, 2);
v_isSharedCheck_669_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_669_ == 0)
{
lean_object* v_unused_670_; lean_object* v_unused_671_; 
v_unused_670_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_670_);
v_unused_671_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_671_);
v___x_660_ = v_impl_568_;
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_r_656_);
lean_inc(v_v_658_);
lean_inc(v_k_657_);
lean_dec(v_impl_568_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v___x_664_; 
v___x_662_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_656_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 3, v_r_656_);
lean_ctor_set(v___x_660_, 2, v_v_561_);
lean_ctor_set(v___x_660_, 1, v_k_560_);
lean_ctor_set(v___x_660_, 0, v___x_569_);
v___x_664_ = v___x_660_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_r_656_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_r_656_);
v___x_664_ = v_reuseFailAlloc_668_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_666_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_664_);
lean_ctor_set(v___x_565_, 3, v_l_655_);
lean_ctor_set(v___x_565_, 2, v_v_658_);
lean_ctor_set(v___x_565_, 1, v_k_657_);
lean_ctor_set(v___x_565_, 0, v___x_662_);
v___x_666_ = v___x_565_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_k_657_);
lean_ctor_set(v_reuseFailAlloc_667_, 2, v_v_658_);
lean_ctor_set(v_reuseFailAlloc_667_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_667_, 4, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
lean_object* v_r_672_; 
v_r_672_ = lean_ctor_get(v_impl_568_, 4);
lean_inc(v_r_672_);
if (lean_obj_tag(v_r_672_) == 0)
{
lean_object* v_k_673_; lean_object* v_v_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_697_; 
lean_inc(v_l_655_);
v_k_673_ = lean_ctor_get(v_impl_568_, 1);
v_v_674_ = lean_ctor_get(v_impl_568_, 2);
v_isSharedCheck_697_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_697_ == 0)
{
lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; 
v_unused_698_ = lean_ctor_get(v_impl_568_, 4);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_700_);
v___x_676_ = v_impl_568_;
v_isShared_677_ = v_isSharedCheck_697_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_v_674_);
lean_inc(v_k_673_);
lean_dec(v_impl_568_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_697_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_k_678_; lean_object* v_v_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_693_; 
v_k_678_ = lean_ctor_get(v_r_672_, 1);
v_v_679_ = lean_ctor_get(v_r_672_, 2);
v_isSharedCheck_693_ = !lean_is_exclusive(v_r_672_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; lean_object* v_unused_695_; lean_object* v_unused_696_; 
v_unused_694_ = lean_ctor_get(v_r_672_, 4);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_r_672_, 3);
lean_dec(v_unused_695_);
v_unused_696_ = lean_ctor_get(v_r_672_, 0);
lean_dec(v_unused_696_);
v___x_681_ = v_r_672_;
v_isShared_682_ = v_isSharedCheck_693_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_v_679_);
lean_inc(v_k_678_);
lean_dec(v_r_672_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_693_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_683_; lean_object* v___x_685_; 
v___x_683_ = lean_unsigned_to_nat(3u);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 4, v_l_655_);
lean_ctor_set(v___x_681_, 3, v_l_655_);
lean_ctor_set(v___x_681_, 2, v_v_674_);
lean_ctor_set(v___x_681_, 1, v_k_673_);
lean_ctor_set(v___x_681_, 0, v___x_569_);
v___x_685_ = v___x_681_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_673_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_674_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_l_655_);
v___x_685_ = v_reuseFailAlloc_692_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v___x_687_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 4, v_l_655_);
lean_ctor_set(v___x_676_, 2, v_v_561_);
lean_ctor_set(v___x_676_, 1, v_k_560_);
lean_ctor_set(v___x_676_, 0, v___x_569_);
v___x_687_ = v___x_676_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_l_655_);
v___x_687_ = v_reuseFailAlloc_691_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_689_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_687_);
lean_ctor_set(v___x_565_, 3, v___x_685_);
lean_ctor_set(v___x_565_, 2, v_v_679_);
lean_ctor_set(v___x_565_, 1, v_k_678_);
lean_ctor_set(v___x_565_, 0, v___x_683_);
v___x_689_ = v___x_565_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_k_678_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_v_679_);
lean_ctor_set(v_reuseFailAlloc_690_, 3, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_690_, 4, v___x_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_unsigned_to_nat(2u);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_r_672_);
lean_ctor_set(v___x_565_, 3, v_impl_568_);
lean_ctor_set(v___x_565_, 0, v___x_701_);
v___x_703_ = v___x_565_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_704_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_704_, 3, v_impl_568_);
lean_ctor_set(v_reuseFailAlloc_704_, 4, v_r_672_);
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
}
case 1:
{
lean_object* v___x_706_; 
lean_dec(v_v_561_);
lean_dec(v_k_560_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 2, v_v_557_);
lean_ctor_set(v___x_565_, 1, v_k_556_);
v___x_706_ = v___x_565_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_size_559_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_k_556_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_v_557_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_707_, 4, v_r_563_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
default: 
{
lean_object* v_impl_708_; lean_object* v___x_709_; 
lean_dec(v_size_559_);
v_impl_708_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_556_, v_v_557_, v_r_563_);
v___x_709_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_562_) == 0)
{
lean_object* v_size_710_; lean_object* v_size_711_; lean_object* v_k_712_; lean_object* v_v_713_; lean_object* v_l_714_; lean_object* v_r_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_size_710_ = lean_ctor_get(v_l_562_, 0);
v_size_711_ = lean_ctor_get(v_impl_708_, 0);
v_k_712_ = lean_ctor_get(v_impl_708_, 1);
v_v_713_ = lean_ctor_get(v_impl_708_, 2);
v_l_714_ = lean_ctor_get(v_impl_708_, 3);
lean_inc(v_l_714_);
v_r_715_ = lean_ctor_get(v_impl_708_, 4);
v___x_716_ = lean_unsigned_to_nat(3u);
v___x_717_ = lean_nat_mul(v___x_716_, v_size_710_);
v___x_718_ = lean_nat_dec_lt(v___x_717_, v_size_711_);
lean_dec(v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_722_; 
lean_dec(v_l_714_);
v___x_719_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_720_ = lean_nat_add(v___x_719_, v_size_711_);
lean_dec(v___x_719_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_impl_708_);
lean_ctor_set(v___x_565_, 0, v___x_720_);
v___x_722_ = v___x_565_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_720_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_impl_708_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
else
{
lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_787_; 
lean_inc(v_r_715_);
lean_inc(v_v_713_);
lean_inc(v_k_712_);
lean_inc(v_size_711_);
v_isSharedCheck_787_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_787_ == 0)
{
lean_object* v_unused_788_; lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; lean_object* v_unused_792_; 
v_unused_788_ = lean_ctor_get(v_impl_708_, 4);
lean_dec(v_unused_788_);
v_unused_789_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_impl_708_, 2);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_impl_708_, 1);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_792_);
v___x_725_ = v_impl_708_;
v_isShared_726_ = v_isSharedCheck_787_;
goto v_resetjp_724_;
}
else
{
lean_dec(v_impl_708_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_787_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v_size_727_; lean_object* v_k_728_; lean_object* v_v_729_; lean_object* v_l_730_; lean_object* v_r_731_; lean_object* v_size_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_size_727_ = lean_ctor_get(v_l_714_, 0);
v_k_728_ = lean_ctor_get(v_l_714_, 1);
v_v_729_ = lean_ctor_get(v_l_714_, 2);
v_l_730_ = lean_ctor_get(v_l_714_, 3);
v_r_731_ = lean_ctor_get(v_l_714_, 4);
v_size_732_ = lean_ctor_get(v_r_715_, 0);
v___x_733_ = lean_unsigned_to_nat(2u);
v___x_734_ = lean_nat_mul(v___x_733_, v_size_732_);
v___x_735_ = lean_nat_dec_lt(v_size_727_, v___x_734_);
lean_dec(v___x_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_763_; 
lean_inc(v_r_731_);
lean_inc(v_l_730_);
lean_inc(v_v_729_);
lean_inc(v_k_728_);
v_isSharedCheck_763_ = !lean_is_exclusive(v_l_714_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; lean_object* v_unused_765_; lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_764_ = lean_ctor_get(v_l_714_, 4);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v_l_714_, 3);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v_l_714_, 2);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_l_714_, 1);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_l_714_, 0);
lean_dec(v_unused_768_);
v___x_737_ = v_l_714_;
v_isShared_738_ = v_isSharedCheck_763_;
goto v_resetjp_736_;
}
else
{
lean_dec(v_l_714_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_763_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_753_; 
v___x_739_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_740_ = lean_nat_add(v___x_739_, v_size_711_);
lean_dec(v_size_711_);
if (lean_obj_tag(v_l_730_) == 0)
{
lean_object* v_size_761_; 
v_size_761_ = lean_ctor_get(v_l_730_, 0);
lean_inc(v_size_761_);
v___y_753_ = v_size_761_;
goto v___jp_752_;
}
else
{
lean_object* v___x_762_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v___y_753_ = v___x_762_;
goto v___jp_752_;
}
v___jp_741_:
{
lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_745_ = lean_nat_add(v___y_742_, v___y_744_);
lean_dec(v___y_744_);
lean_dec(v___y_742_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 4, v_r_715_);
lean_ctor_set(v___x_737_, 3, v_r_731_);
lean_ctor_set(v___x_737_, 2, v_v_713_);
lean_ctor_set(v___x_737_, 1, v_k_712_);
lean_ctor_set(v___x_737_, 0, v___x_745_);
v___x_747_ = v___x_737_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v_k_712_);
lean_ctor_set(v_reuseFailAlloc_751_, 2, v_v_713_);
lean_ctor_set(v_reuseFailAlloc_751_, 3, v_r_731_);
lean_ctor_set(v_reuseFailAlloc_751_, 4, v_r_715_);
v___x_747_ = v_reuseFailAlloc_751_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_749_; 
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 4, v___x_747_);
lean_ctor_set(v___x_725_, 3, v___y_743_);
lean_ctor_set(v___x_725_, 2, v_v_729_);
lean_ctor_set(v___x_725_, 1, v_k_728_);
lean_ctor_set(v___x_725_, 0, v___x_740_);
v___x_749_ = v___x_725_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_k_728_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_v_729_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v___y_743_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v___x_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
}
v___jp_752_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_nat_add(v___x_739_, v___y_753_);
lean_dec(v___y_753_);
lean_dec(v___x_739_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_l_730_);
lean_ctor_set(v___x_565_, 0, v___x_754_);
v___x_756_ = v___x_565_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_760_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_760_, 4, v_l_730_);
v___x_756_ = v_reuseFailAlloc_760_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_757_; 
v___x_757_ = lean_nat_add(v___x_709_, v_size_732_);
if (lean_obj_tag(v_r_731_) == 0)
{
lean_object* v_size_758_; 
v_size_758_ = lean_ctor_get(v_r_731_, 0);
lean_inc(v_size_758_);
v___y_742_ = v___x_757_;
v___y_743_ = v___x_756_;
v___y_744_ = v_size_758_;
goto v___jp_741_;
}
else
{
lean_object* v___x_759_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v___y_742_ = v___x_757_;
v___y_743_ = v___x_756_;
v___y_744_ = v___x_759_;
goto v___jp_741_;
}
}
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
lean_del_object(v___x_565_);
v___x_769_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_770_ = lean_nat_add(v___x_769_, v_size_711_);
lean_dec(v_size_711_);
v___x_771_ = lean_nat_add(v___x_769_, v_size_727_);
lean_dec(v___x_769_);
lean_inc_ref(v_l_562_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 4, v_l_714_);
lean_ctor_set(v___x_725_, 3, v_l_562_);
lean_ctor_set(v___x_725_, 2, v_v_561_);
lean_ctor_set(v___x_725_, 1, v_k_560_);
lean_ctor_set(v___x_725_, 0, v___x_771_);
v___x_773_ = v___x_725_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_786_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_786_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_786_, 4, v_l_714_);
v___x_773_ = v_reuseFailAlloc_786_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_780_; 
v_isSharedCheck_780_ = !lean_is_exclusive(v_l_562_);
if (v_isSharedCheck_780_ == 0)
{
lean_object* v_unused_781_; lean_object* v_unused_782_; lean_object* v_unused_783_; lean_object* v_unused_784_; lean_object* v_unused_785_; 
v_unused_781_ = lean_ctor_get(v_l_562_, 4);
lean_dec(v_unused_781_);
v_unused_782_ = lean_ctor_get(v_l_562_, 3);
lean_dec(v_unused_782_);
v_unused_783_ = lean_ctor_get(v_l_562_, 2);
lean_dec(v_unused_783_);
v_unused_784_ = lean_ctor_get(v_l_562_, 1);
lean_dec(v_unused_784_);
v_unused_785_ = lean_ctor_get(v_l_562_, 0);
lean_dec(v_unused_785_);
v___x_775_ = v_l_562_;
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
else
{
lean_dec(v_l_562_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v_r_715_);
lean_ctor_set(v___x_775_, 3, v___x_773_);
lean_ctor_set(v___x_775_, 2, v_v_713_);
lean_ctor_set(v___x_775_, 1, v_k_712_);
lean_ctor_set(v___x_775_, 0, v___x_770_);
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_k_712_);
lean_ctor_set(v_reuseFailAlloc_779_, 2, v_v_713_);
lean_ctor_set(v_reuseFailAlloc_779_, 3, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_779_, 4, v_r_715_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_793_; 
v_l_793_ = lean_ctor_get(v_impl_708_, 3);
lean_inc(v_l_793_);
if (lean_obj_tag(v_l_793_) == 0)
{
lean_object* v_r_794_; lean_object* v_k_795_; lean_object* v_v_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_819_; 
v_r_794_ = lean_ctor_get(v_impl_708_, 4);
v_k_795_ = lean_ctor_get(v_impl_708_, 1);
v_v_796_ = lean_ctor_get(v_impl_708_, 2);
v_isSharedCheck_819_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; lean_object* v_unused_821_; 
v_unused_820_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_820_);
v_unused_821_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_821_);
v___x_798_ = v_impl_708_;
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_r_794_);
lean_inc(v_v_796_);
lean_inc(v_k_795_);
lean_dec(v_impl_708_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_k_800_; lean_object* v_v_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_815_; 
v_k_800_ = lean_ctor_get(v_l_793_, 1);
v_v_801_ = lean_ctor_get(v_l_793_, 2);
v_isSharedCheck_815_ = !lean_is_exclusive(v_l_793_);
if (v_isSharedCheck_815_ == 0)
{
lean_object* v_unused_816_; lean_object* v_unused_817_; lean_object* v_unused_818_; 
v_unused_816_ = lean_ctor_get(v_l_793_, 4);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_l_793_, 3);
lean_dec(v_unused_817_);
v_unused_818_ = lean_ctor_get(v_l_793_, 0);
lean_dec(v_unused_818_);
v___x_803_ = v_l_793_;
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_v_801_);
lean_inc(v_k_800_);
lean_dec(v_l_793_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_805_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_794_, 2);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 4, v_r_794_);
lean_ctor_set(v___x_803_, 3, v_r_794_);
lean_ctor_set(v___x_803_, 2, v_v_561_);
lean_ctor_set(v___x_803_, 1, v_k_560_);
lean_ctor_set(v___x_803_, 0, v___x_709_);
v___x_807_ = v___x_803_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_814_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_814_, 3, v_r_794_);
lean_ctor_set(v_reuseFailAlloc_814_, 4, v_r_794_);
v___x_807_ = v_reuseFailAlloc_814_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_809_; 
lean_inc(v_r_794_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 3, v_r_794_);
lean_ctor_set(v___x_798_, 0, v___x_709_);
v___x_809_ = v___x_798_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_k_795_);
lean_ctor_set(v_reuseFailAlloc_813_, 2, v_v_796_);
lean_ctor_set(v_reuseFailAlloc_813_, 3, v_r_794_);
lean_ctor_set(v_reuseFailAlloc_813_, 4, v_r_794_);
v___x_809_ = v_reuseFailAlloc_813_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
lean_object* v___x_811_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_809_);
lean_ctor_set(v___x_565_, 3, v___x_807_);
lean_ctor_set(v___x_565_, 2, v_v_801_);
lean_ctor_set(v___x_565_, 1, v_k_800_);
lean_ctor_set(v___x_565_, 0, v___x_805_);
v___x_811_ = v___x_565_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_k_800_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v_v_801_);
lean_ctor_set(v_reuseFailAlloc_812_, 3, v___x_807_);
lean_ctor_set(v_reuseFailAlloc_812_, 4, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
}
}
else
{
lean_object* v_r_822_; 
v_r_822_ = lean_ctor_get(v_impl_708_, 4);
lean_inc(v_r_822_);
if (lean_obj_tag(v_r_822_) == 0)
{
lean_object* v_k_823_; lean_object* v_v_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_835_; 
v_k_823_ = lean_ctor_get(v_impl_708_, 1);
v_v_824_ = lean_ctor_get(v_impl_708_, 2);
v_isSharedCheck_835_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; lean_object* v_unused_837_; lean_object* v_unused_838_; 
v_unused_836_ = lean_ctor_get(v_impl_708_, 4);
lean_dec(v_unused_836_);
v_unused_837_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_837_);
v_unused_838_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_838_);
v___x_826_ = v_impl_708_;
v_isShared_827_ = v_isSharedCheck_835_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_v_824_);
lean_inc(v_k_823_);
lean_dec(v_impl_708_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_835_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = lean_unsigned_to_nat(3u);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 4, v_l_793_);
lean_ctor_set(v___x_826_, 2, v_v_561_);
lean_ctor_set(v___x_826_, 1, v_k_560_);
lean_ctor_set(v___x_826_, 0, v___x_709_);
v___x_830_ = v___x_826_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_834_, 3, v_l_793_);
lean_ctor_set(v_reuseFailAlloc_834_, 4, v_l_793_);
v___x_830_ = v_reuseFailAlloc_834_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_832_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_r_822_);
lean_ctor_set(v___x_565_, 3, v___x_830_);
lean_ctor_set(v___x_565_, 2, v_v_824_);
lean_ctor_set(v___x_565_, 1, v_k_823_);
lean_ctor_set(v___x_565_, 0, v___x_828_);
v___x_832_ = v___x_565_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_k_823_);
lean_ctor_set(v_reuseFailAlloc_833_, 2, v_v_824_);
lean_ctor_set(v_reuseFailAlloc_833_, 3, v___x_830_);
lean_ctor_set(v_reuseFailAlloc_833_, 4, v_r_822_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
else
{
lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_839_ = lean_unsigned_to_nat(2u);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_impl_708_);
lean_ctor_set(v___x_565_, 3, v_r_822_);
lean_ctor_set(v___x_565_, 0, v___x_839_);
v___x_841_ = v___x_565_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_842_, 3, v_r_822_);
lean_ctor_set(v_reuseFailAlloc_842_, 4, v_impl_708_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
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
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
lean_ctor_set(v___x_845_, 1, v_k_556_);
lean_ctor_set(v___x_845_, 2, v_v_557_);
lean_ctor_set(v___x_845_, 3, v_t_558_);
lean_ctor_set(v___x_845_, 4, v_t_558_);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(lean_object* v_init_846_, lean_object* v_x_847_, lean_object* v___y_848_){
_start:
{
if (lean_obj_tag(v_x_847_) == 0)
{
lean_object* v_k_850_; lean_object* v_v_851_; lean_object* v_l_852_; lean_object* v_r_853_; lean_object* v___x_854_; lean_object* v_fst_855_; lean_object* v_snd_856_; lean_object* v_a_857_; lean_object* v___x_858_; lean_object* v_fst_859_; lean_object* v_snd_860_; lean_object* v___x_861_; 
v_k_850_ = lean_ctor_get(v_x_847_, 1);
lean_inc(v_k_850_);
v_v_851_ = lean_ctor_get(v_x_847_, 2);
lean_inc(v_v_851_);
v_l_852_ = lean_ctor_get(v_x_847_, 3);
lean_inc(v_l_852_);
v_r_853_ = lean_ctor_get(v_x_847_, 4);
lean_inc(v_r_853_);
lean_dec_ref_known(v_x_847_, 5);
v___x_854_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_846_, v_l_852_, v___y_848_);
v_fst_855_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_fst_855_);
v_snd_856_ = lean_ctor_get(v___x_854_, 1);
lean_inc(v_snd_856_);
lean_dec_ref(v___x_854_);
v_a_857_ = lean_ctor_get(v_fst_855_, 0);
lean_inc(v_a_857_);
lean_dec(v_fst_855_);
v___x_858_ = l_Lean_Server_RefInfo_toLspRefInfo(v_v_851_, v_snd_856_);
v_fst_859_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_fst_859_);
v_snd_860_ = lean_ctor_get(v___x_858_, 1);
lean_inc(v_snd_860_);
lean_dec_ref(v___x_858_);
v___x_861_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_850_, v_fst_859_, v_a_857_);
v_init_846_ = v___x_861_;
v_x_847_ = v_r_853_;
v___y_848_ = v_snd_860_;
goto _start;
}
else
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_863_, 0, v_init_846_);
v___x_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___y_848_);
return v___x_864_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1___boxed(lean_object* v_init_865_, lean_object* v_x_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_865_, v_x_866_, v___y_867_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object* v_refs_870_){
_start:
{
lean_object* v_refs_x27_872_; lean_object* v___x_873_; lean_object* v_fst_874_; lean_object* v_snd_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_885_; 
v_refs_x27_872_ = lean_box(1);
v___x_873_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_refs_x27_872_, v_refs_870_, v_refs_x27_872_);
v_fst_874_ = lean_ctor_get(v___x_873_, 0);
v_snd_875_ = lean_ctor_get(v___x_873_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_885_ == 0)
{
v___x_877_ = v___x_873_;
v_isShared_878_ = v_isSharedCheck_885_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_snd_875_);
lean_inc(v_fst_874_);
lean_dec(v___x_873_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_885_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v_d_880_; lean_object* v_a_884_; 
v_a_884_ = lean_ctor_get(v_fst_874_, 0);
lean_inc(v_a_884_);
lean_dec(v_fst_874_);
v_d_880_ = v_a_884_;
goto v___jp_879_;
v___jp_879_:
{
lean_object* v___x_882_; 
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 0, v_d_880_);
v___x_882_ = v___x_877_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_d_880_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_snd_875_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
return v___x_882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs___boxed(lean_object* v_refs_886_, lean_object* v_a_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_Server_ModuleRefs_toLspModuleRefs(v_refs_886_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0(lean_object* v_00_u03b2_889_, lean_object* v_k_890_, lean_object* v_v_891_, lean_object* v_t_892_, lean_object* v_hl_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_890_, v_v_891_, v_t_892_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_merge(lean_object* v_a_901_, lean_object* v_b_902_){
_start:
{
lean_object* v_definition_x3f_903_; lean_object* v_usages_904_; lean_object* v___y_906_; 
v_definition_x3f_903_ = lean_ctor_get(v_b_902_, 0);
lean_inc(v_definition_x3f_903_);
v_usages_904_ = lean_ctor_get(v_b_902_, 1);
lean_inc_ref(v_usages_904_);
lean_dec_ref(v_b_902_);
if (lean_obj_tag(v_definition_x3f_903_) == 0)
{
lean_object* v_definition_x3f_917_; 
v_definition_x3f_917_ = lean_ctor_get(v_a_901_, 0);
lean_inc(v_definition_x3f_917_);
v___y_906_ = v_definition_x3f_917_;
goto v___jp_905_;
}
else
{
v___y_906_ = v_definition_x3f_903_;
goto v___jp_905_;
}
v___jp_905_:
{
lean_object* v_usages_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_915_; 
v_usages_907_ = lean_ctor_get(v_a_901_, 1);
v_isSharedCheck_915_ = !lean_is_exclusive(v_a_901_);
if (v_isSharedCheck_915_ == 0)
{
lean_object* v_unused_916_; 
v_unused_916_ = lean_ctor_get(v_a_901_, 0);
lean_dec(v_unused_916_);
v___x_909_ = v_a_901_;
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_usages_907_);
lean_dec(v_a_901_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_911_; lean_object* v___x_913_; 
v___x_911_ = l_Array_append___redArg(v_usages_907_, v_usages_904_);
lean_dec_ref(v_usages_904_);
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 1, v___x_911_);
lean_ctor_set(v___x_909_, 0, v___y_906_);
v___x_913_ = v___x_909_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___y_906_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v___x_911_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(uint8_t v_includeStop_918_, lean_object* v_range_919_, lean_object* v_pos_920_){
_start:
{
lean_object* v_start_921_; lean_object* v_end_922_; uint8_t v___x_923_; 
v_start_921_ = lean_ctor_get(v_range_919_, 0);
v_end_922_ = lean_ctor_get(v_range_919_, 1);
v___x_923_ = l_Lean_Lsp_instOrdPosition_ord(v_start_921_, v_pos_920_);
if (v___x_923_ == 2)
{
uint8_t v___x_924_; 
v___x_924_ = 0;
return v___x_924_;
}
else
{
if (v_includeStop_918_ == 0)
{
uint8_t v___x_925_; 
v___x_925_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_920_, v_end_922_);
if (v___x_925_ == 0)
{
uint8_t v___x_926_; 
v___x_926_ = 1;
return v___x_926_;
}
else
{
return v_includeStop_918_;
}
}
else
{
uint8_t v___x_927_; 
v___x_927_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_920_, v_end_922_);
if (v___x_927_ == 2)
{
uint8_t v___x_928_; 
v___x_928_ = 0;
return v___x_928_;
}
else
{
return v_includeStop_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains___boxed(lean_object* v_includeStop_929_, lean_object* v_range_930_, lean_object* v_pos_931_){
_start:
{
uint8_t v_includeStop_boxed_932_; uint8_t v_res_933_; lean_object* v_r_934_; 
v_includeStop_boxed_932_ = lean_unbox(v_includeStop_929_);
v_res_933_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_boxed_932_, v_range_930_, v_pos_931_);
lean_dec_ref(v_pos_931_);
lean_dec_ref(v_range_930_);
v_r_934_ = lean_box(v_res_933_);
return v_r_934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(uint8_t v_includeStop_938_, lean_object* v_pos_939_, lean_object* v_as_940_, size_t v_sz_941_, size_t v_i_942_, lean_object* v_b_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_i_942_, v_sz_941_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_b_943_);
return v___x_945_;
}
else
{
lean_object* v___x_946_; lean_object* v_a_947_; lean_object* v___x_948_; uint8_t v___x_949_; 
lean_dec_ref(v_b_943_);
v___x_946_ = lean_box(0);
v_a_947_ = lean_array_uget_borrowed(v_as_940_, v_i_942_);
v___x_948_ = l_Lean_Lsp_RefInfo_Location_range(v_a_947_);
v___x_949_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_938_, v___x_948_, v_pos_939_);
lean_dec_ref(v___x_948_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; size_t v___x_951_; size_t v___x_952_; 
v___x_950_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_942_, v___x_951_);
v_i_942_ = v___x_952_;
v_b_943_ = v___x_950_;
goto _start;
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
lean_inc(v_a_947_);
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v_a_947_);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_954_);
lean_ctor_set(v___x_955_, 1, v___x_946_);
v___x_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_956_, 0, v___x_955_);
return v___x_956_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___boxed(lean_object* v_includeStop_957_, lean_object* v_pos_958_, lean_object* v_as_959_, lean_object* v_sz_960_, lean_object* v_i_961_, lean_object* v_b_962_){
_start:
{
uint8_t v_includeStop_boxed_963_; size_t v_sz_boxed_964_; size_t v_i_boxed_965_; lean_object* v_res_966_; 
v_includeStop_boxed_963_ = lean_unbox(v_includeStop_957_);
v_sz_boxed_964_ = lean_unbox_usize(v_sz_960_);
lean_dec(v_sz_960_);
v_i_boxed_965_ = lean_unbox_usize(v_i_961_);
lean_dec(v_i_961_);
v_res_966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_boxed_963_, v_pos_958_, v_as_959_, v_sz_boxed_964_, v_i_boxed_965_, v_b_962_);
lean_dec_ref(v_as_959_);
lean_dec_ref(v_pos_958_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(lean_object* v_self_967_, lean_object* v_pos_968_, uint8_t v_includeStop_969_){
_start:
{
lean_object* v_definition_x3f_970_; lean_object* v_usages_971_; 
v_definition_x3f_970_ = lean_ctor_get(v_self_967_, 0);
v_usages_971_ = lean_ctor_get(v_self_967_, 1);
if (lean_obj_tag(v_definition_x3f_970_) == 1)
{
lean_object* v_val_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
v_val_980_ = lean_ctor_get(v_definition_x3f_970_, 0);
v___x_981_ = l_Lean_Lsp_RefInfo_Location_range(v_val_980_);
v___x_982_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_969_, v___x_981_, v_pos_968_);
lean_dec_ref(v___x_981_);
if (v___x_982_ == 0)
{
goto v___jp_972_;
}
else
{
lean_inc_ref(v_definition_x3f_970_);
return v_definition_x3f_970_;
}
}
else
{
goto v___jp_972_;
}
v___jp_972_:
{
lean_object* v___x_973_; lean_object* v___x_974_; size_t v_sz_975_; size_t v___x_976_; lean_object* v___x_977_; 
v___x_973_ = lean_box(0);
v___x_974_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v_sz_975_ = lean_array_size(v_usages_971_);
v___x_976_ = ((size_t)0ULL);
v___x_977_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_969_, v_pos_968_, v_usages_971_, v_sz_975_, v___x_976_, v___x_974_);
if (lean_obj_tag(v___x_977_) == 0)
{
return v___x_973_;
}
else
{
lean_object* v_val_978_; lean_object* v_fst_979_; 
v_val_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_977_, 1);
v_fst_979_ = lean_ctor_get(v_val_978_, 0);
lean_inc(v_fst_979_);
lean_dec(v_val_978_);
if (lean_obj_tag(v_fst_979_) == 0)
{
return v___x_973_;
}
else
{
return v_fst_979_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f___boxed(lean_object* v_self_983_, lean_object* v_pos_984_, lean_object* v_includeStop_985_){
_start:
{
uint8_t v_includeStop_boxed_986_; lean_object* v_res_987_; 
v_includeStop_boxed_986_ = lean_unbox(v_includeStop_985_);
v_res_987_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_983_, v_pos_984_, v_includeStop_boxed_986_);
lean_dec_ref(v_pos_984_);
lean_dec_ref(v_self_983_);
return v_res_987_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_RefInfo_contains(lean_object* v_self_988_, lean_object* v_pos_989_, uint8_t v_includeStop_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_988_, v_pos_989_, v_includeStop_990_);
if (lean_obj_tag(v___x_991_) == 0)
{
uint8_t v___x_992_; 
v___x_992_ = 0;
return v___x_992_;
}
else
{
uint8_t v___x_993_; 
lean_dec_ref_known(v___x_991_, 1);
v___x_993_ = 1;
return v___x_993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_contains___boxed(lean_object* v_self_994_, lean_object* v_pos_995_, lean_object* v_includeStop_996_){
_start:
{
uint8_t v_includeStop_boxed_997_; uint8_t v_res_998_; lean_object* v_r_999_; 
v_includeStop_boxed_997_ = lean_unbox(v_includeStop_996_);
v_res_998_ = l_Lean_Lsp_RefInfo_contains(v_self_994_, v_pos_995_, v_includeStop_boxed_997_);
lean_dec_ref(v_pos_995_);
lean_dec_ref(v_self_994_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(lean_object* v_pos_1000_, uint8_t v_includeStop_1001_, lean_object* v_init_1002_, lean_object* v_x_1003_){
_start:
{
if (lean_obj_tag(v_x_1003_) == 0)
{
lean_object* v_k_1004_; lean_object* v_v_1005_; lean_object* v_l_1006_; lean_object* v_r_1007_; lean_object* v___x_1008_; lean_object* v_a_1009_; uint8_t v___x_1010_; 
v_k_1004_ = lean_ctor_get(v_x_1003_, 1);
lean_inc(v_k_1004_);
v_v_1005_ = lean_ctor_get(v_x_1003_, 2);
lean_inc(v_v_1005_);
v_l_1006_ = lean_ctor_get(v_x_1003_, 3);
lean_inc(v_l_1006_);
v_r_1007_ = lean_ctor_get(v_x_1003_, 4);
lean_inc(v_r_1007_);
lean_dec_ref_known(v_x_1003_, 5);
v___x_1008_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1000_, v_includeStop_1001_, v_init_1002_, v_l_1006_);
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1009_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = l_Lean_Lsp_RefInfo_contains(v_v_1005_, v_pos_1000_, v_includeStop_1001_);
lean_dec(v_v_1005_);
if (v___x_1010_ == 0)
{
lean_dec(v_k_1004_);
v_init_1002_ = v_a_1009_;
v_x_1003_ = v_r_1007_;
goto _start;
}
else
{
lean_object* v___x_1012_; 
v___x_1012_ = lean_array_push(v_a_1009_, v_k_1004_);
v_init_1002_ = v___x_1012_;
v_x_1003_ = v_r_1007_;
goto _start;
}
}
else
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1014_, 0, v_init_1002_);
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0___boxed(lean_object* v_pos_1015_, lean_object* v_includeStop_1016_, lean_object* v_init_1017_, lean_object* v_x_1018_){
_start:
{
uint8_t v_includeStop_boxed_1019_; lean_object* v_res_1020_; 
v_includeStop_boxed_1019_ = lean_unbox(v_includeStop_1016_);
v_res_1020_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1015_, v_includeStop_boxed_1019_, v_init_1017_, v_x_1018_);
lean_dec_ref(v_pos_1015_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt(lean_object* v_self_1023_, lean_object* v_pos_1024_, uint8_t v_includeStop_1025_){
_start:
{
lean_object* v_result_1026_; lean_object* v___x_1027_; lean_object* v_a_1028_; 
v_result_1026_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_1027_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1024_, v_includeStop_1025_, v_result_1026_, v_self_1023_);
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
lean_inc(v_a_1028_);
lean_dec_ref(v___x_1027_);
return v_a_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt___boxed(lean_object* v_self_1029_, lean_object* v_pos_1030_, lean_object* v_includeStop_1031_){
_start:
{
uint8_t v_includeStop_boxed_1032_; lean_object* v_res_1033_; 
v_includeStop_boxed_1032_ = lean_unbox(v_includeStop_1031_);
v_res_1033_ = l_Lean_Lsp_ModuleRefs_findAt(v_self_1029_, v_pos_1030_, v_includeStop_boxed_1032_);
lean_dec_ref(v_pos_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(lean_object* v_pos_1037_, uint8_t v_includeStop_1038_, lean_object* v_init_1039_, lean_object* v_x_1040_){
_start:
{
lean_object* v_d_1042_; 
if (lean_obj_tag(v_x_1040_) == 0)
{
lean_object* v_v_1045_; lean_object* v_l_1046_; lean_object* v_r_1047_; lean_object* v___x_1048_; lean_object* v_val_1049_; 
v_v_1045_ = lean_ctor_get(v_x_1040_, 2);
v_l_1046_ = lean_ctor_get(v_x_1040_, 3);
v_r_1047_ = lean_ctor_get(v_x_1040_, 4);
v___x_1048_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1037_, v_includeStop_1038_, v_init_1039_, v_l_1046_);
v_val_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_val_1049_);
lean_dec(v___x_1048_);
if (lean_obj_tag(v_val_1049_) == 0)
{
lean_object* v_a_1050_; 
v_a_1050_ = lean_ctor_get(v_val_1049_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v_val_1049_, 1);
v_d_1042_ = v_a_1050_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec_ref_known(v_val_1049_, 1);
v___x_1051_ = lean_box(0);
v___x_1052_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_v_1045_, v_pos_1037_, v_includeStop_1038_);
if (lean_obj_tag(v___x_1052_) == 1)
{
lean_object* v_val_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1062_; 
v_val_1053_ = lean_ctor_get(v___x_1052_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1052_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1055_ = v___x_1052_;
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_val_1053_);
lean_dec(v___x_1052_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1057_; lean_object* v___x_1059_; 
v___x_1057_ = l_Lean_Lsp_RefInfo_Location_range(v_val_1053_);
lean_dec(v_val_1053_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 0, v___x_1057_);
v___x_1059_ = v___x_1055_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
lean_ctor_set(v___x_1060_, 1, v___x_1051_);
v_d_1042_ = v___x_1060_;
goto v___jp_1041_;
}
}
}
else
{
lean_object* v___x_1063_; 
lean_dec(v___x_1052_);
v___x_1063_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v_init_1039_ = v___x_1063_;
v_x_1040_ = v_r_1047_;
goto _start;
}
}
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_init_1039_);
v___x_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
return v___x_1066_;
}
v___jp_1041_:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1043_, 0, v_d_1042_);
v___x_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
return v___x_1044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___boxed(lean_object* v_pos_1067_, lean_object* v_includeStop_1068_, lean_object* v_init_1069_, lean_object* v_x_1070_){
_start:
{
uint8_t v_includeStop_boxed_1071_; lean_object* v_res_1072_; 
v_includeStop_boxed_1071_ = lean_unbox(v_includeStop_1068_);
v_res_1072_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1067_, v_includeStop_boxed_1071_, v_init_1069_, v_x_1070_);
lean_dec(v_x_1070_);
lean_dec_ref(v_pos_1067_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f(lean_object* v_self_1073_, lean_object* v_pos_1074_, uint8_t v_includeStop_1075_){
_start:
{
lean_object* v___x_1076_; lean_object* v_val_1078_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_val_1082_; lean_object* v_a_1083_; 
v___x_1076_ = lean_box(0);
v___x_1080_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v___x_1081_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1074_, v_includeStop_1075_, v___x_1080_, v_self_1073_);
v_val_1082_ = lean_ctor_get(v___x_1081_, 0);
lean_inc(v_val_1082_);
lean_dec(v___x_1081_);
v_a_1083_ = lean_ctor_get(v_val_1082_, 0);
lean_inc(v_a_1083_);
lean_dec(v_val_1082_);
v_val_1078_ = v_a_1083_;
goto v___jp_1077_;
v___jp_1077_:
{
lean_object* v_fst_1079_; 
v_fst_1079_ = lean_ctor_get(v_val_1078_, 0);
lean_inc(v_fst_1079_);
lean_dec_ref(v_val_1078_);
if (lean_obj_tag(v_fst_1079_) == 0)
{
return v___x_1076_;
}
else
{
return v_fst_1079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f___boxed(lean_object* v_self_1084_, lean_object* v_pos_1085_, lean_object* v_includeStop_1086_){
_start:
{
uint8_t v_includeStop_boxed_1087_; lean_object* v_res_1088_; 
v_includeStop_boxed_1087_ = lean_unbox(v_includeStop_1086_);
v_res_1088_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_self_1084_, v_pos_1085_, v_includeStop_boxed_1087_);
lean_dec_ref(v_pos_1085_);
lean_dec(v_self_1084_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object* v_compactedIleanPath_1093_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_1096_ = lean_compacted_region_read(v_compactedIleanPath_1093_, v___x_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object* v_compactedIleanPath_1097_, lean_object* v_a_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(v_compactedIleanPath_1097_);
lean_dec_ref(v_compactedIleanPath_1097_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object* v_ileanPath_1105_){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1107_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v_ileanPath_1105_);
v___x_1108_ = l_System_FilePath_extension(v_ileanPath_1105_);
v___x_1109_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__1));
v___x_1110_ = l_Option_instDecidableEq___redArg(v___x_1107_, v___x_1108_, v___x_1109_);
if (v___x_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1111_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__2));
v___x_1112_ = lean_string_append(v___x_1111_, v_ileanPath_1105_);
lean_dec_ref(v_ileanPath_1105_);
v___x_1113_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__3));
v___x_1114_ = lean_string_append(v___x_1112_, v___x_1113_);
v___x_1115_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
v___x_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
return v___x_1116_;
}
else
{
lean_object* v___x_1117_; lean_object* v_compactedIleanPath_1118_; lean_object* v___x_1119_; 
v___x_1117_ = ((lean_object*)(l_Lean_Server_Ilean_compactedExt___closed__0));
lean_inc_ref(v_ileanPath_1105_);
v_compactedIleanPath_1118_ = l_System_FilePath_withExtension(v_ileanPath_1105_, v___x_1117_);
v___x_1119_ = lean_io_metadata(v_compactedIleanPath_1118_);
if (lean_obj_tag(v___x_1119_) == 0)
{
lean_object* v_a_1120_; lean_object* v_modified_1121_; lean_object* v___x_1122_; 
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1119_, 1);
v_modified_1121_ = lean_ctor_get(v_a_1120_, 1);
lean_inc_ref(v_modified_1121_);
lean_dec(v_a_1120_);
v___x_1122_ = lean_io_metadata(v_ileanPath_1105_);
lean_dec_ref(v_ileanPath_1105_);
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1154_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1125_ = v___x_1122_;
v_isShared_1126_ = v_isSharedCheck_1154_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1122_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1154_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v_modified_1148_; uint8_t v___x_1149_; 
v_modified_1148_ = lean_ctor_get(v_a_1123_, 1);
lean_inc_ref(v_modified_1148_);
lean_dec(v_a_1123_);
v___x_1149_ = l_IO_FS_instOrdSystemTime_ord(v_modified_1121_, v_modified_1148_);
lean_dec_ref(v_modified_1148_);
lean_dec_ref(v_modified_1121_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1152_; 
lean_dec_ref(v_compactedIleanPath_1118_);
v___x_1150_ = lean_box(0);
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 0, v___x_1150_);
v___x_1152_ = v___x_1125_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v___x_1150_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
return v___x_1152_;
}
}
else
{
lean_del_object(v___x_1125_);
goto v___jp_1127_;
}
v___jp_1127_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_1129_ = lean_compacted_region_read(v_compactedIleanPath_1118_, v___x_1128_);
lean_dec_ref(v_compactedIleanPath_1118_);
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1139_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1132_ = v___x_1129_;
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_dec(v___x_1129_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_fst_1134_; lean_object* v___x_1135_; lean_object* v___x_1137_; 
v_fst_1134_ = lean_ctor_get(v_a_1130_, 0);
lean_inc(v_fst_1134_);
lean_dec(v_a_1130_);
v___x_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1135_, 0, v_fst_1134_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1135_);
v___x_1137_ = v___x_1132_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1135_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
}
else
{
lean_object* v_a_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1147_; 
v_a_1140_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1142_ = v___x_1129_;
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_a_1140_);
lean_dec(v___x_1129_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1145_; 
if (v_isShared_1143_ == 0)
{
v___x_1145_ = v___x_1142_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v_a_1140_);
v___x_1145_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
return v___x_1145_;
}
}
}
}
}
}
else
{
lean_object* v_a_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1162_; 
lean_dec_ref(v_modified_1121_);
lean_dec_ref(v_compactedIleanPath_1118_);
v_a_1155_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1157_ = v___x_1122_;
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_a_1155_);
lean_dec(v___x_1122_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1160_; 
if (v_isShared_1158_ == 0)
{
v___x_1160_ = v___x_1157_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v_a_1155_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
}
else
{
lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1170_; 
lean_dec_ref(v_compactedIleanPath_1118_);
lean_dec_ref(v_ileanPath_1105_);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1119_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v___x_1119_, 0);
lean_dec(v_unused_1171_);
v___x_1164_ = v___x_1119_;
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
else
{
lean_dec(v___x_1119_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1166_ = lean_box(0);
if (v_isShared_1165_ == 0)
{
lean_ctor_set_tag(v___x_1164_, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1166_);
v___x_1168_ = v___x_1164_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v___x_1166_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object* v_ileanPath_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_Server_Ilean_loadCompacted_x3f(v_ileanPath_1172_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object* v_path_1186_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_IO_FS_readBinFile(v_path_1186_);
if (lean_obj_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1249_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1191_ = v___x_1188_;
v_isShared_1192_ = v_isSharedCheck_1249_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_a_1189_);
lean_dec(v___x_1188_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1249_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v_a_1194_; lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Server_Ilean_decode(v_a_1189_);
if (lean_obj_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1202_);
lean_dec_ref_known(v___x_1201_, 1);
if (lean_obj_tag(v_a_1202_) == 0)
{
uint8_t v___x_1203_; 
v___x_1203_ = lean_string_validate_utf8(v_a_1189_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
lean_del_object(v___x_1191_);
lean_dec(v_a_1189_);
v___x_1204_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1205_ = lean_string_append(v___x_1204_, v_path_1186_);
v___x_1206_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__2));
v___x_1207_ = lean_string_append(v___x_1205_, v___x_1206_);
v___x_1208_ = l_Lean_IO_throwServerError___redArg(v___x_1207_);
return v___x_1208_;
}
else
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = lean_string_from_utf8_unchecked(v_a_1189_);
v___x_1210_ = l_Lean_Json_parse(v___x_1209_);
if (lean_obj_tag(v___x_1210_) == 0)
{
lean_object* v_a_1211_; 
lean_del_object(v___x_1191_);
v_a_1211_ = lean_ctor_get(v___x_1210_, 0);
lean_inc(v_a_1211_);
lean_dec_ref_known(v___x_1210_, 1);
v_a_1194_ = v_a_1211_;
goto v___jp_1193_;
}
else
{
lean_object* v_a_1212_; lean_object* v___x_1213_; 
v_a_1212_ = lean_ctor_get(v___x_1210_, 0);
lean_inc(v_a_1212_);
lean_dec_ref_known(v___x_1210_, 1);
v___x_1213_ = l_Lean_Server_instFromJsonIlean_fromJson(v_a_1212_);
if (lean_obj_tag(v___x_1213_) == 0)
{
lean_object* v_a_1214_; 
lean_del_object(v___x_1191_);
v_a_1214_ = lean_ctor_get(v___x_1213_, 0);
lean_inc(v_a_1214_);
lean_dec_ref_known(v___x_1213_, 1);
v_a_1194_ = v_a_1214_;
goto v___jp_1193_;
}
else
{
lean_object* v_a_1215_; lean_object* v___x_1217_; 
v_a_1215_ = lean_ctor_get(v___x_1213_, 0);
lean_inc(v_a_1215_);
lean_dec_ref_known(v___x_1213_, 1);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 0, v_a_1215_);
v___x_1217_ = v___x_1191_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_a_1215_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
}
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___y_1224_; 
lean_del_object(v___x_1191_);
lean_dec(v_a_1189_);
v___x_1219_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1220_ = lean_string_append(v___x_1219_, v_path_1186_);
v___x_1221_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__1));
v___x_1222_ = lean_string_append(v___x_1220_, v___x_1221_);
switch(lean_obj_tag(v_a_1202_))
{
case 0:
{
lean_object* v___x_1227_; 
v___x_1227_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__3));
v___y_1224_ = v___x_1227_;
goto v___jp_1223_;
}
case 1:
{
uint32_t v_version_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v_version_1228_ = lean_ctor_get_uint32(v_a_1202_, 0);
lean_dec_ref_known(v_a_1202_, 0);
v___x_1229_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__4));
v___x_1230_ = lean_uint32_to_nat(v_version_1228_);
v___x_1231_ = l_Nat_reprFast(v___x_1230_);
lean_dec(v___x_1230_);
v___x_1232_ = lean_string_append(v___x_1229_, v___x_1231_);
lean_dec_ref(v___x_1231_);
v___x_1233_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__5));
v___x_1234_ = lean_string_append(v___x_1232_, v___x_1233_);
v___x_1235_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__6));
v___x_1236_ = lean_string_append(v___x_1234_, v___x_1235_);
v___x_1237_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__7));
v___x_1238_ = lean_string_append(v___x_1236_, v___x_1237_);
v___y_1224_ = v___x_1238_;
goto v___jp_1223_;
}
case 2:
{
lean_object* v___x_1239_; 
v___x_1239_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__8));
v___y_1224_ = v___x_1239_;
goto v___jp_1223_;
}
case 3:
{
lean_object* v___x_1240_; 
v___x_1240_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__9));
v___y_1224_ = v___x_1240_;
goto v___jp_1223_;
}
default: 
{
lean_object* v_msg_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v_msg_1241_ = lean_ctor_get(v_a_1202_, 0);
lean_inc_ref(v_msg_1241_);
lean_dec_ref_known(v_a_1202_, 1);
v___x_1242_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__10));
v___x_1243_ = lean_string_append(v___x_1242_, v_msg_1241_);
lean_dec_ref(v_msg_1241_);
v___y_1224_ = v___x_1243_;
goto v___jp_1223_;
}
}
v___jp_1223_:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1225_ = lean_string_append(v___x_1222_, v___y_1224_);
lean_dec_ref(v___y_1224_);
v___x_1226_ = l_Lean_IO_throwServerError___redArg(v___x_1225_);
return v___x_1226_;
}
}
}
else
{
lean_object* v_a_1244_; lean_object* v_ilean_1245_; lean_object* v___x_1247_; 
lean_dec(v_a_1189_);
v_a_1244_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1244_);
lean_dec_ref_known(v___x_1201_, 1);
v_ilean_1245_ = lean_ctor_get(v_a_1244_, 1);
lean_inc_ref(v_ilean_1245_);
lean_dec(v_a_1244_);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 0, v_ilean_1245_);
v___x_1247_ = v___x_1191_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_ilean_1245_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
v___jp_1193_:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1195_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1196_ = lean_string_append(v___x_1195_, v_path_1186_);
v___x_1197_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__1));
v___x_1198_ = lean_string_append(v___x_1196_, v___x_1197_);
v___x_1199_ = lean_string_append(v___x_1198_, v_a_1194_);
lean_dec_ref(v_a_1194_);
v___x_1200_ = l_Lean_IO_throwServerError___redArg(v___x_1199_);
return v___x_1200_;
}
}
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1257_; 
v_a_1250_ = lean_ctor_get(v___x_1188_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1252_ = v___x_1188_;
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1188_);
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
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object* v_path_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_res_1260_; 
v_res_1260_ = l_Lean_Server_Ilean_load(v_path_1258_);
lean_dec_ref(v_path_1258_);
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object* v_env_1261_, lean_object* v_declName_1262_){
_start:
{
lean_object* v___x_1263_; 
v___x_1263_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1261_, v_declName_1262_);
if (lean_obj_tag(v___x_1263_) == 1)
{
lean_object* v_val_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1276_; 
v_val_1264_ = lean_ctor_get(v___x_1263_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1266_ = v___x_1263_;
v_isShared_1267_ = v_isSharedCheck_1276_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_val_1264_);
lean_dec(v___x_1263_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1276_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1268_ = l_Lean_Environment_allImportedModuleNames(v_env_1261_);
v___x_1269_ = lean_array_get_size(v___x_1268_);
v___x_1270_ = lean_nat_dec_lt(v_val_1264_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; 
lean_dec_ref(v___x_1268_);
lean_del_object(v___x_1266_);
lean_dec(v_val_1264_);
v___x_1271_ = lean_box(0);
return v___x_1271_;
}
else
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = lean_array_fget(v___x_1268_, v_val_1264_);
lean_dec(v_val_1264_);
lean_dec_ref(v___x_1268_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 0, v___x_1272_);
v___x_1274_ = v___x_1266_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
else
{
lean_object* v___x_1277_; lean_object* v_mainModule_1278_; lean_object* v___x_1279_; 
lean_dec(v___x_1263_);
v___x_1277_ = l_Lean_Environment_header(v_env_1261_);
v_mainModule_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_mainModule_1278_);
lean_dec_ref(v___x_1277_);
v___x_1279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1279_, 0, v_mainModule_1278_);
return v___x_1279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object* v_env_1280_, lean_object* v_declName_1281_){
_start:
{
lean_object* v_res_1282_; 
v_res_1282_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1280_, v_declName_1281_);
lean_dec(v_declName_1281_);
lean_dec_ref(v_env_1280_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object* v_ci_1283_, lean_object* v_i_1284_){
_start:
{
switch(lean_obj_tag(v_i_1284_))
{
case 1:
{
lean_object* v_i_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1326_; 
v_i_1285_ = lean_ctor_get(v_i_1284_, 0);
v_isSharedCheck_1326_ = !lean_is_exclusive(v_i_1284_);
if (v_isSharedCheck_1326_ == 0)
{
v___x_1287_ = v_i_1284_;
v_isShared_1288_ = v_isSharedCheck_1326_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_i_1285_);
lean_dec(v_i_1284_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1326_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v_expr_1289_; 
v_expr_1289_ = lean_ctor_get(v_i_1285_, 3);
lean_inc_ref(v_expr_1289_);
switch(lean_obj_tag(v_expr_1289_))
{
case 4:
{
lean_object* v_toCommandContextInfo_1290_; uint8_t v_isBinder_1291_; lean_object* v_declName_1292_; lean_object* v_env_1293_; lean_object* v___x_1294_; 
lean_del_object(v___x_1287_);
v_toCommandContextInfo_1290_ = lean_ctor_get(v_ci_1283_, 0);
v_isBinder_1291_ = lean_ctor_get_uint8(v_i_1285_, sizeof(void*)*4);
lean_dec_ref(v_i_1285_);
v_declName_1292_ = lean_ctor_get(v_expr_1289_, 0);
lean_inc(v_declName_1292_);
lean_dec_ref_known(v_expr_1289_, 2);
v_env_1293_ = lean_ctor_get(v_toCommandContextInfo_1290_, 0);
v___x_1294_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1293_, v_declName_1292_);
if (lean_obj_tag(v___x_1294_) == 0)
{
lean_object* v___x_1295_; 
lean_dec(v_declName_1292_);
v___x_1295_ = lean_box(0);
return v___x_1295_;
}
else
{
lean_object* v_val_1296_; lean_object* v___x_1298_; uint8_t v_isShared_1299_; uint8_t v_isSharedCheck_1309_; 
v_val_1296_ = lean_ctor_get(v___x_1294_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v___x_1294_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1298_ = v___x_1294_;
v_isShared_1299_ = v_isSharedCheck_1309_;
goto v_resetjp_1297_;
}
else
{
lean_inc(v_val_1296_);
lean_dec(v___x_1294_);
v___x_1298_ = lean_box(0);
v_isShared_1299_ = v_isSharedCheck_1309_;
goto v_resetjp_1297_;
}
v_resetjp_1297_:
{
uint8_t v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1307_; 
v___x_1300_ = 1;
v___x_1301_ = l_Lean_Name_toString(v_val_1296_, v___x_1300_);
v___x_1302_ = l_Lean_Name_toString(v_declName_1292_, v___x_1300_);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1301_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = lean_box(v_isBinder_1291_);
v___x_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1303_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
if (v_isShared_1299_ == 0)
{
lean_ctor_set(v___x_1298_, 0, v___x_1305_);
v___x_1307_ = v___x_1298_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1305_);
v___x_1307_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
return v___x_1307_;
}
}
}
}
case 1:
{
lean_object* v_toCommandContextInfo_1310_; uint8_t v_isBinder_1311_; lean_object* v_fvarId_1312_; lean_object* v_env_1313_; lean_object* v___x_1314_; lean_object* v_mainModule_1315_; uint8_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
v_toCommandContextInfo_1310_ = lean_ctor_get(v_ci_1283_, 0);
v_isBinder_1311_ = lean_ctor_get_uint8(v_i_1285_, sizeof(void*)*4);
lean_dec_ref(v_i_1285_);
v_fvarId_1312_ = lean_ctor_get(v_expr_1289_, 0);
lean_inc(v_fvarId_1312_);
lean_dec_ref_known(v_expr_1289_, 1);
v_env_1313_ = lean_ctor_get(v_toCommandContextInfo_1310_, 0);
v___x_1314_ = l_Lean_Environment_header(v_env_1313_);
v_mainModule_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_mainModule_1315_);
lean_dec_ref(v___x_1314_);
v___x_1316_ = 1;
v___x_1317_ = l_Lean_Name_toString(v_mainModule_1315_, v___x_1316_);
v___x_1318_ = l_Lean_Name_toString(v_fvarId_1312_, v___x_1316_);
v___x_1319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1317_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
v___x_1320_ = lean_box(v_isBinder_1311_);
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v___x_1321_);
v___x_1323_ = v___x_1287_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
default: 
{
lean_object* v___x_1325_; 
lean_dec_ref(v_expr_1289_);
lean_del_object(v___x_1287_);
lean_dec_ref(v_i_1285_);
v___x_1325_ = lean_box(0);
return v___x_1325_;
}
}
}
}
case 7:
{
lean_object* v_toCommandContextInfo_1327_; lean_object* v_i_1328_; lean_object* v_env_1329_; lean_object* v_projName_1330_; lean_object* v___x_1331_; 
v_toCommandContextInfo_1327_ = lean_ctor_get(v_ci_1283_, 0);
v_i_1328_ = lean_ctor_get(v_i_1284_, 0);
lean_inc_ref(v_i_1328_);
lean_dec_ref_known(v_i_1284_, 1);
v_env_1329_ = lean_ctor_get(v_toCommandContextInfo_1327_, 0);
v_projName_1330_ = lean_ctor_get(v_i_1328_, 0);
lean_inc(v_projName_1330_);
lean_dec_ref(v_i_1328_);
v___x_1331_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1329_, v_projName_1330_);
if (lean_obj_tag(v___x_1331_) == 0)
{
lean_object* v___x_1332_; 
lean_dec(v_projName_1330_);
v___x_1332_ = lean_box(0);
return v___x_1332_;
}
else
{
lean_object* v_val_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1347_; 
v_val_1333_ = lean_ctor_get(v___x_1331_, 0);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___x_1331_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1335_ = v___x_1331_;
v_isShared_1336_ = v_isSharedCheck_1347_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_val_1333_);
lean_dec(v___x_1331_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1347_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
uint8_t v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1345_; 
v___x_1337_ = 1;
v___x_1338_ = l_Lean_Name_toString(v_val_1333_, v___x_1337_);
v___x_1339_ = l_Lean_Name_toString(v_projName_1330_, v___x_1337_);
v___x_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1338_);
lean_ctor_set(v___x_1340_, 1, v___x_1339_);
v___x_1341_ = 0;
v___x_1342_ = lean_box(v___x_1341_);
v___x_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1340_);
lean_ctor_set(v___x_1343_, 1, v___x_1342_);
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v___x_1343_);
v___x_1345_ = v___x_1335_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1343_);
v___x_1345_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
return v___x_1345_;
}
}
}
}
case 5:
{
lean_object* v_toCommandContextInfo_1348_; lean_object* v_i_1349_; lean_object* v_env_1350_; lean_object* v_declName_1351_; lean_object* v___x_1352_; 
v_toCommandContextInfo_1348_ = lean_ctor_get(v_ci_1283_, 0);
v_i_1349_ = lean_ctor_get(v_i_1284_, 0);
lean_inc_ref(v_i_1349_);
lean_dec_ref_known(v_i_1284_, 1);
v_env_1350_ = lean_ctor_get(v_toCommandContextInfo_1348_, 0);
v_declName_1351_ = lean_ctor_get(v_i_1349_, 2);
lean_inc(v_declName_1351_);
lean_dec_ref(v_i_1349_);
v___x_1352_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1350_, v_declName_1351_);
if (lean_obj_tag(v___x_1352_) == 0)
{
lean_object* v___x_1353_; 
lean_dec(v_declName_1351_);
v___x_1353_ = lean_box(0);
return v___x_1353_;
}
else
{
lean_object* v_val_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1368_; 
v_val_1354_ = lean_ctor_get(v___x_1352_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1352_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1356_ = v___x_1352_;
v_isShared_1357_ = v_isSharedCheck_1368_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_val_1354_);
lean_dec(v___x_1352_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1368_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
uint8_t v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1358_ = 1;
v___x_1359_ = l_Lean_Name_toString(v_val_1354_, v___x_1358_);
v___x_1360_ = l_Lean_Name_toString(v_declName_1351_, v___x_1358_);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1359_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
v___x_1362_ = 0;
v___x_1363_ = lean_box(v___x_1362_);
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1361_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v___x_1364_);
v___x_1366_ = v___x_1356_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1364_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
case 17:
{
lean_object* v_toCommandContextInfo_1369_; lean_object* v_i_1370_; lean_object* v_env_1371_; lean_object* v_name_1372_; lean_object* v___x_1373_; 
v_toCommandContextInfo_1369_ = lean_ctor_get(v_ci_1283_, 0);
v_i_1370_ = lean_ctor_get(v_i_1284_, 0);
lean_inc_ref(v_i_1370_);
lean_dec_ref_known(v_i_1284_, 1);
v_env_1371_ = lean_ctor_get(v_toCommandContextInfo_1369_, 0);
v_name_1372_ = lean_ctor_get(v_i_1370_, 1);
lean_inc(v_name_1372_);
lean_dec_ref(v_i_1370_);
v___x_1373_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1371_, v_name_1372_);
if (lean_obj_tag(v___x_1373_) == 0)
{
lean_object* v___x_1374_; 
lean_dec(v_name_1372_);
v___x_1374_ = lean_box(0);
return v___x_1374_;
}
else
{
lean_object* v_val_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1389_; 
v_val_1375_ = lean_ctor_get(v___x_1373_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1373_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1377_ = v___x_1373_;
v_isShared_1378_ = v_isSharedCheck_1389_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_val_1375_);
lean_dec(v___x_1373_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1389_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
uint8_t v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; uint8_t v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1387_; 
v___x_1379_ = 1;
v___x_1380_ = l_Lean_Name_toString(v_val_1375_, v___x_1379_);
v___x_1381_ = l_Lean_Name_toString(v_name_1372_, v___x_1379_);
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1380_);
lean_ctor_set(v___x_1382_, 1, v___x_1381_);
v___x_1383_ = 0;
v___x_1384_ = lean_box(v___x_1383_);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1382_);
lean_ctor_set(v___x_1385_, 1, v___x_1384_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 0, v___x_1385_);
v___x_1387_ = v___x_1377_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
}
default: 
{
lean_object* v___x_1390_; 
lean_dec_ref(v_i_1284_);
v___x_1390_ = lean_box(0);
return v___x_1390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object* v_ci_1391_, lean_object* v_i_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_Lean_Server_identOf(v_ci_1391_, v_i_1392_);
lean_dec_ref(v_ci_1391_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t v___x_1394_, lean_object* v_x_1395_, lean_object* v_x_1396_, lean_object* v_x_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = lean_box(v___x_1394_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v___y_1398_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object* v___x_1401_, lean_object* v_x_1402_, lean_object* v_x_1403_, lean_object* v_x_1404_, lean_object* v___y_1405_){
_start:
{
uint8_t v___x_3525__boxed_1406_; lean_object* v_res_1407_; 
v___x_3525__boxed_1406_ = lean_unbox(v___x_1401_);
v_res_1407_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_3525__boxed_1406_, v_x_1402_, v_x_1403_, v_x_1404_, v___y_1405_);
lean_dec_ref(v_x_1404_);
lean_dec_ref(v_x_1403_);
lean_dec_ref(v_x_1402_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object* v_text_1408_, lean_object* v_ci_1409_, lean_object* v_info_1410_, lean_object* v_x_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v___x_1413_; 
lean_inc_ref(v_info_1410_);
v___x_1413_ = l_Lean_Server_identOf(v_ci_1409_, v_info_1410_);
if (lean_obj_tag(v___x_1413_) == 1)
{
lean_object* v_val_1414_; lean_object* v_fst_1415_; lean_object* v_snd_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1441_; 
v_val_1414_ = lean_ctor_get(v___x_1413_, 0);
lean_inc(v_val_1414_);
lean_dec_ref_known(v___x_1413_, 1);
v_fst_1415_ = lean_ctor_get(v_val_1414_, 0);
v_snd_1416_ = lean_ctor_get(v_val_1414_, 1);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_val_1414_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1418_ = v_val_1414_;
v_isShared_1419_ = v_isSharedCheck_1441_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_snd_1416_);
lean_inc(v_fst_1415_);
lean_dec(v_val_1414_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1441_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_Elab_Info_range_x3f(v_info_1410_);
if (lean_obj_tag(v___x_1420_) == 1)
{
lean_object* v_val_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v_val_1421_ = lean_ctor_get(v___x_1420_, 0);
lean_inc(v_val_1421_);
lean_dec_ref_known(v___x_1420_, 1);
v___x_1422_ = l_Lean_Elab_Info_stx(v_info_1410_);
v___x_1423_ = l_Lean_Syntax_getHeadInfo(v___x_1422_);
if (lean_obj_tag(v___x_1423_) == 0)
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1431_; 
lean_dec_ref_known(v___x_1423_, 4);
v___x_1424_ = lean_box(0);
v___x_1425_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_1426_ = l_Lean_Syntax_Range_toLspRange(v_text_1408_, v_val_1421_);
v___x_1427_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1427_, 0, v_fst_1415_);
lean_ctor_set(v___x_1427_, 1, v___x_1425_);
lean_ctor_set(v___x_1427_, 2, v___x_1426_);
lean_ctor_set(v___x_1427_, 3, v___x_1422_);
lean_ctor_set(v___x_1427_, 4, v_ci_1409_);
lean_ctor_set(v___x_1427_, 5, v_info_1410_);
v___x_1428_ = lean_unbox(v_snd_1416_);
lean_dec(v_snd_1416_);
lean_ctor_set_uint8(v___x_1427_, sizeof(void*)*6, v___x_1428_);
v___x_1429_ = lean_array_push(v___y_1412_, v___x_1427_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 1, v___x_1429_);
lean_ctor_set(v___x_1418_, 0, v___x_1424_);
v___x_1431_ = v___x_1418_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1435_; 
lean_dec(v___x_1423_);
lean_dec(v___x_1422_);
lean_dec(v_val_1421_);
lean_dec(v_snd_1416_);
lean_dec(v_fst_1415_);
lean_dec_ref(v_info_1410_);
lean_dec_ref(v_ci_1409_);
lean_dec_ref(v_text_1408_);
v___x_1433_ = lean_box(0);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 1, v___y_1412_);
lean_ctor_set(v___x_1418_, 0, v___x_1433_);
v___x_1435_ = v___x_1418_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v___y_1412_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1439_; 
lean_dec(v___x_1420_);
lean_dec(v_snd_1416_);
lean_dec(v_fst_1415_);
lean_dec_ref(v_info_1410_);
lean_dec_ref(v_ci_1409_);
lean_dec_ref(v_text_1408_);
v___x_1437_ = lean_box(0);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 1, v___y_1412_);
lean_ctor_set(v___x_1418_, 0, v___x_1437_);
v___x_1439_ = v___x_1418_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1437_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v___y_1412_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
lean_dec(v___x_1413_);
lean_dec_ref(v_info_1410_);
lean_dec_ref(v_ci_1409_);
lean_dec_ref(v_text_1408_);
v___x_1442_ = lean_box(0);
v___x_1443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1442_);
lean_ctor_set(v___x_1443_, 1, v___y_1412_);
return v___x_1443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object* v_text_1444_, lean_object* v_ci_1445_, lean_object* v_info_1446_, lean_object* v_x_1447_, lean_object* v___y_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(v_text_1444_, v_ci_1445_, v_info_1446_, v_x_1447_, v___y_1448_);
lean_dec_ref(v_x_1447_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v___f_1459_; lean_object* v___f_1460_; lean_object* v___f_1461_; lean_object* v___f_1462_; lean_object* v___f_1463_; lean_object* v___f_1464_; lean_object* v___f_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___f_1469_; lean_object* v___f_1470_; lean_object* v___f_1471_; lean_object* v___f_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_3116__overap_1481_; lean_object* v___x_1482_; 
v___f_1459_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_1460_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_1461_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_1462_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_1463_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_1464_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_1465_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___f_1459_);
lean_ctor_set(v___x_1466_, 1, v___f_1460_);
v___x_1467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___f_1461_);
lean_ctor_set(v___x_1467_, 2, v___f_1462_);
lean_ctor_set(v___x_1467_, 3, v___f_1463_);
lean_ctor_set(v___x_1467_, 4, v___f_1464_);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v___f_1465_);
lean_inc_ref_n(v___x_1468_, 6);
v___f_1469_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1469_, 0, v___x_1468_);
v___f_1470_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1470_, 0, v___x_1468_);
v___f_1471_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1471_, 0, v___x_1468_);
v___f_1472_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1472_, 0, v___x_1468_);
v___x_1473_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1473_, 0, lean_box(0));
lean_closure_set(v___x_1473_, 1, lean_box(0));
lean_closure_set(v___x_1473_, 2, v___x_1468_);
v___x_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_ctor_set(v___x_1474_, 1, v___f_1469_);
v___x_1475_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1475_, 0, lean_box(0));
lean_closure_set(v___x_1475_, 1, lean_box(0));
lean_closure_set(v___x_1475_, 2, v___x_1468_);
v___x_1476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1474_);
lean_ctor_set(v___x_1476_, 1, v___x_1475_);
lean_ctor_set(v___x_1476_, 2, v___f_1470_);
lean_ctor_set(v___x_1476_, 3, v___f_1471_);
lean_ctor_set(v___x_1476_, 4, v___f_1472_);
v___x_1477_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1477_, 0, lean_box(0));
lean_closure_set(v___x_1477_, 1, lean_box(0));
lean_closure_set(v___x_1477_, 2, v___x_1468_);
v___x_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = lean_box(0);
v___x_1480_ = l_instInhabitedOfMonad___redArg(v___x_1478_, v___x_1479_);
v___x_3116__overap_1481_ = lean_panic_fn_borrowed(v___x_1480_, v_msg_1457_);
lean_dec(v___x_1480_);
v___x_1482_ = lean_apply_1(v___x_3116__overap_1481_, v___y_1458_);
return v___x_1482_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1486_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2));
v___x_1487_ = lean_unsigned_to_nat(21u);
v___x_1488_ = lean_unsigned_to_nat(65u);
v___x_1489_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1));
v___x_1490_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0));
v___x_1491_ = l_mkPanicMessageWithDecl(v___x_1490_, v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object* v_preNode_1492_, lean_object* v_postNode_1493_, lean_object* v_x_1494_, lean_object* v_x_1495_, lean_object* v___y_1496_){
_start:
{
switch(lean_obj_tag(v_x_1495_))
{
case 0:
{
lean_object* v_i_1497_; lean_object* v_t_1498_; lean_object* v___x_1499_; 
v_i_1497_ = lean_ctor_get(v_x_1495_, 0);
lean_inc_ref(v_i_1497_);
v_t_1498_ = lean_ctor_get(v_x_1495_, 1);
lean_inc_ref(v_t_1498_);
lean_dec_ref_known(v_x_1495_, 2);
v___x_1499_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1497_, v_x_1494_);
v_x_1494_ = v___x_1499_;
v_x_1495_ = v_t_1498_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_1494_) == 0)
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_dec_ref_known(v_x_1495_, 2);
lean_dec_ref(v_postNode_1493_);
lean_dec_ref(v_preNode_1492_);
v___x_1501_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_1502_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v___x_1501_, v___y_1496_);
return v___x_1502_;
}
else
{
lean_object* v_i_1503_; lean_object* v_children_1504_; lean_object* v_val_1505_; lean_object* v___x_1506_; lean_object* v_fst_1507_; uint8_t v___x_1508_; 
v_i_1503_ = lean_ctor_get(v_x_1495_, 0);
lean_inc_ref_n(v_i_1503_, 2);
v_children_1504_ = lean_ctor_get(v_x_1495_, 1);
lean_inc_ref_n(v_children_1504_, 2);
lean_dec_ref_known(v_x_1495_, 2);
v_val_1505_ = lean_ctor_get(v_x_1494_, 0);
lean_inc_n(v_val_1505_, 2);
lean_inc_ref(v_preNode_1492_);
v___x_1506_ = lean_apply_4(v_preNode_1492_, v_val_1505_, v_i_1503_, v_children_1504_, v___y_1496_);
v_fst_1507_ = lean_ctor_get(v___x_1506_, 0);
lean_inc(v_fst_1507_);
v___x_1508_ = lean_unbox(v_fst_1507_);
lean_dec(v_fst_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1527_; 
lean_dec_ref(v_preNode_1492_);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_x_1494_);
if (v_isSharedCheck_1527_ == 0)
{
lean_object* v_unused_1528_; 
v_unused_1528_ = lean_ctor_get(v_x_1494_, 0);
lean_dec(v_unused_1528_);
v___x_1510_ = v_x_1494_;
v_isShared_1511_ = v_isSharedCheck_1527_;
goto v_resetjp_1509_;
}
else
{
lean_dec(v_x_1494_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1527_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_snd_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v_fst_1515_; lean_object* v_snd_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1526_; 
v_snd_1512_ = lean_ctor_get(v___x_1506_, 1);
lean_inc(v_snd_1512_);
lean_dec_ref(v___x_1506_);
v___x_1513_ = lean_box(0);
v___x_1514_ = lean_apply_5(v_postNode_1493_, v_val_1505_, v_i_1503_, v_children_1504_, v___x_1513_, v_snd_1512_);
v_fst_1515_ = lean_ctor_get(v___x_1514_, 0);
v_snd_1516_ = lean_ctor_get(v___x_1514_, 1);
v_isSharedCheck_1526_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1518_ = v___x_1514_;
v_isShared_1519_ = v_isSharedCheck_1526_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snd_1516_);
lean_inc(v_fst_1515_);
lean_dec(v___x_1514_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1526_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1521_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 0, v_fst_1515_);
v___x_1521_ = v___x_1510_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_fst_1515_);
v___x_1521_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
lean_object* v___x_1523_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___x_1521_);
v___x_1523_ = v___x_1518_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1524_, 1, v_snd_1516_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
}
}
}
}
}
else
{
lean_object* v_snd_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v_fst_1534_; lean_object* v_snd_1535_; lean_object* v___x_1536_; lean_object* v_fst_1537_; lean_object* v_snd_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1546_; 
v_snd_1529_ = lean_ctor_get(v___x_1506_, 1);
lean_inc(v_snd_1529_);
lean_dec_ref(v___x_1506_);
v___x_1530_ = l_Lean_Elab_Info_updateContext_x3f(v_x_1494_, v_i_1503_);
v___x_1531_ = l_Lean_PersistentArray_toList___redArg(v_children_1504_);
v___x_1532_ = lean_box(0);
lean_inc_ref(v_postNode_1493_);
v___x_1533_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_1492_, v_postNode_1493_, v___x_1530_, v___x_1531_, v___x_1532_, v_snd_1529_);
v_fst_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_fst_1534_);
v_snd_1535_ = lean_ctor_get(v___x_1533_, 1);
lean_inc(v_snd_1535_);
lean_dec_ref(v___x_1533_);
v___x_1536_ = lean_apply_5(v_postNode_1493_, v_val_1505_, v_i_1503_, v_children_1504_, v_fst_1534_, v_snd_1535_);
v_fst_1537_ = lean_ctor_get(v___x_1536_, 0);
v_snd_1538_ = lean_ctor_get(v___x_1536_, 1);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1536_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1540_ = v___x_1536_;
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_snd_1538_);
lean_inc(v_fst_1537_);
lean_dec(v___x_1536_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1542_; lean_object* v___x_1544_; 
v___x_1542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1542_, 0, v_fst_1537_);
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 0, v___x_1542_);
v___x_1544_ = v___x_1540_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_snd_1538_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
}
default: 
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
lean_dec_ref_known(v_x_1495_, 1);
lean_dec(v_x_1494_);
lean_dec_ref(v_postNode_1493_);
lean_dec_ref(v_preNode_1492_);
v___x_1547_ = lean_box(0);
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___y_1496_);
return v___x_1548_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_1549_, lean_object* v_postNode_1550_, lean_object* v___x_1551_, lean_object* v_x_1552_, lean_object* v_x_1553_, lean_object* v___y_1554_){
_start:
{
if (lean_obj_tag(v_x_1552_) == 0)
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
lean_dec(v___x_1551_);
lean_dec_ref(v_postNode_1550_);
lean_dec_ref(v_preNode_1549_);
v___x_1555_ = l_List_reverse___redArg(v_x_1553_);
v___x_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
lean_ctor_set(v___x_1556_, 1, v___y_1554_);
return v___x_1556_;
}
else
{
lean_object* v_head_1557_; lean_object* v_tail_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1569_; 
v_head_1557_ = lean_ctor_get(v_x_1552_, 0);
v_tail_1558_ = lean_ctor_get(v_x_1552_, 1);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_x_1552_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1560_ = v_x_1552_;
v_isShared_1561_ = v_isSharedCheck_1569_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_tail_1558_);
lean_inc(v_head_1557_);
lean_dec(v_x_1552_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1569_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1562_; lean_object* v_fst_1563_; lean_object* v_snd_1564_; lean_object* v___x_1566_; 
lean_inc(v___x_1551_);
lean_inc_ref(v_postNode_1550_);
lean_inc_ref(v_preNode_1549_);
v___x_1562_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1549_, v_postNode_1550_, v___x_1551_, v_head_1557_, v___y_1554_);
v_fst_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_fst_1563_);
v_snd_1564_ = lean_ctor_get(v___x_1562_, 1);
lean_inc(v_snd_1564_);
lean_dec_ref(v___x_1562_);
if (v_isShared_1561_ == 0)
{
lean_ctor_set(v___x_1560_, 1, v_x_1553_);
lean_ctor_set(v___x_1560_, 0, v_fst_1563_);
v___x_1566_ = v___x_1560_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_fst_1563_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_x_1553_);
v___x_1566_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
v_x_1552_ = v_tail_1558_;
v_x_1553_ = v___x_1566_;
v___y_1554_ = v_snd_1564_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object* v_postNode_1570_, lean_object* v_ci_1571_, lean_object* v_i_1572_, lean_object* v_cs_1573_, lean_object* v_x_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v___x_1576_; 
v___x_1576_ = lean_apply_4(v_postNode_1570_, v_ci_1571_, v_i_1572_, v_cs_1573_, v___y_1575_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object* v_postNode_1577_, lean_object* v_ci_1578_, lean_object* v_i_1579_, lean_object* v_cs_1580_, lean_object* v_x_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(v_postNode_1577_, v_ci_1578_, v_i_1579_, v_cs_1580_, v_x_1581_, v___y_1582_);
lean_dec(v_x_1581_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object* v_preNode_1584_, lean_object* v_postNode_1585_, lean_object* v_ctx_x3f_1586_, lean_object* v_t_1587_, lean_object* v___y_1588_){
_start:
{
lean_object* v___f_1589_; lean_object* v___x_1590_; lean_object* v_snd_1591_; lean_object* v___x_1593_; uint8_t v_isShared_1594_; uint8_t v_isSharedCheck_1599_; 
v___f_1589_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1589_, 0, v_postNode_1585_);
v___x_1590_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1584_, v___f_1589_, v_ctx_x3f_1586_, v_t_1587_, v___y_1588_);
v_snd_1591_ = lean_ctor_get(v___x_1590_, 1);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1590_);
if (v_isSharedCheck_1599_ == 0)
{
lean_object* v_unused_1600_; 
v_unused_1600_ = lean_ctor_get(v___x_1590_, 0);
lean_dec(v_unused_1600_);
v___x_1593_ = v___x_1590_;
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
else
{
lean_inc(v_snd_1591_);
lean_dec(v___x_1590_);
v___x_1593_ = lean_box(0);
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
v_resetjp_1592_:
{
lean_object* v___x_1595_; lean_object* v___x_1597_; 
v___x_1595_ = lean_box(0);
if (v_isShared_1594_ == 0)
{
lean_ctor_set(v___x_1593_, 0, v___x_1595_);
v___x_1597_ = v___x_1593_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_snd_1591_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object* v_text_1601_, lean_object* v_as_1602_, size_t v_sz_1603_, size_t v_i_1604_, lean_object* v_b_1605_, lean_object* v___y_1606_){
_start:
{
uint8_t v___x_1607_; 
v___x_1607_ = lean_usize_dec_lt(v_i_1604_, v_sz_1603_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; 
lean_dec_ref(v_text_1601_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v_b_1605_);
lean_ctor_set(v___x_1608_, 1, v___y_1606_);
return v___x_1608_;
}
else
{
lean_object* v___x_1609_; lean_object* v___f_1610_; lean_object* v___f_1611_; lean_object* v_a_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v_snd_1615_; lean_object* v___x_1616_; size_t v___x_1617_; size_t v___x_1618_; 
v___x_1609_ = lean_box(v___x_1607_);
v___f_1610_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed), 5, 1);
lean_closure_set(v___f_1610_, 0, v___x_1609_);
lean_inc_ref(v_text_1601_);
v___f_1611_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed), 5, 1);
lean_closure_set(v___f_1611_, 0, v_text_1601_);
v_a_1612_ = lean_array_uget_borrowed(v_as_1602_, v_i_1604_);
v___x_1613_ = lean_box(0);
lean_inc(v_a_1612_);
v___x_1614_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(v___f_1610_, v___f_1611_, v___x_1613_, v_a_1612_, v___y_1606_);
v_snd_1615_ = lean_ctor_get(v___x_1614_, 1);
lean_inc(v_snd_1615_);
lean_dec_ref(v___x_1614_);
v___x_1616_ = lean_box(0);
v___x_1617_ = ((size_t)1ULL);
v___x_1618_ = lean_usize_add(v_i_1604_, v___x_1617_);
v_i_1604_ = v___x_1618_;
v_b_1605_ = v___x_1616_;
v___y_1606_ = v_snd_1615_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object* v_text_1620_, lean_object* v_as_1621_, lean_object* v_sz_1622_, lean_object* v_i_1623_, lean_object* v_b_1624_, lean_object* v___y_1625_){
_start:
{
size_t v_sz_boxed_1626_; size_t v_i_boxed_1627_; lean_object* v_res_1628_; 
v_sz_boxed_1626_ = lean_unbox_usize(v_sz_1622_);
lean_dec(v_sz_1622_);
v_i_boxed_1627_ = lean_unbox_usize(v_i_1623_);
lean_dec(v_i_1623_);
v_res_1628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_1620_, v_as_1621_, v_sz_boxed_1626_, v_i_boxed_1627_, v_b_1624_, v___y_1625_);
lean_dec_ref(v_as_1621_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object* v_text_1629_, lean_object* v_trees_1630_){
_start:
{
lean_object* v___x_1631_; size_t v_sz_1632_; size_t v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v_snd_1636_; 
v___x_1631_ = lean_box(0);
v_sz_1632_ = lean_array_size(v_trees_1630_);
v___x_1633_ = ((size_t)0ULL);
v___x_1634_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_1635_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_1629_, v_trees_1630_, v_sz_1632_, v___x_1633_, v___x_1631_, v___x_1634_);
v_snd_1636_ = lean_ctor_get(v___x_1635_, 1);
lean_inc(v_snd_1636_);
lean_dec_ref(v___x_1635_);
return v_snd_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object* v_text_1637_, lean_object* v_trees_1638_){
_start:
{
lean_object* v_res_1639_; 
v_res_1639_ = l_Lean_Server_findReferences(v_text_1637_, v_trees_1638_);
lean_dec_ref(v_trees_1638_);
return v_res_1639_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1640_, lean_object* v_msg_1641_, lean_object* v___y_1642_){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v_msg_1641_, v___y_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object* v_00_u03b1_1644_, lean_object* v_preNode_1645_, lean_object* v_postNode_1646_, lean_object* v_x_1647_, lean_object* v_x_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1645_, v_postNode_1646_, v_x_1647_, v_x_1648_, v___y_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_1651_, lean_object* v_preNode_1652_, lean_object* v_postNode_1653_, lean_object* v___x_1654_, lean_object* v_x_1655_, lean_object* v_x_1656_, lean_object* v___y_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_1652_, v_postNode_1653_, v___x_1654_, v_x_1655_, v_x_1656_, v___y_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object* v_a_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v_key_1661_; lean_object* v_value_1662_; lean_object* v_tail_1663_; uint8_t v___x_1664_; 
v_key_1661_ = lean_ctor_get(v_x_1660_, 0);
v_value_1662_ = lean_ctor_get(v_x_1660_, 1);
v_tail_1663_ = lean_ctor_get(v_x_1660_, 2);
v___x_1664_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1661_, v_a_1659_);
if (v___x_1664_ == 0)
{
v_x_1660_ = v_tail_1663_;
goto _start;
}
else
{
lean_inc(v_value_1662_);
return v_value_1662_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object* v_a_1666_, lean_object* v_x_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1666_, v_x_1667_);
lean_dec(v_x_1667_);
lean_dec_ref(v_a_1666_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object* v_m_1669_, lean_object* v_a_1670_){
_start:
{
lean_object* v_buckets_1671_; lean_object* v___x_1672_; uint64_t v___x_1673_; uint64_t v___x_1674_; uint64_t v___x_1675_; uint64_t v_fold_1676_; uint64_t v___x_1677_; uint64_t v___x_1678_; uint64_t v___x_1679_; size_t v___x_1680_; size_t v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; size_t v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v_buckets_1671_ = lean_ctor_get(v_m_1669_, 1);
v___x_1672_ = lean_array_get_size(v_buckets_1671_);
v___x_1673_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1670_);
v___x_1674_ = 32ULL;
v___x_1675_ = lean_uint64_shift_right(v___x_1673_, v___x_1674_);
v_fold_1676_ = lean_uint64_xor(v___x_1673_, v___x_1675_);
v___x_1677_ = 16ULL;
v___x_1678_ = lean_uint64_shift_right(v_fold_1676_, v___x_1677_);
v___x_1679_ = lean_uint64_xor(v_fold_1676_, v___x_1678_);
v___x_1680_ = lean_uint64_to_usize(v___x_1679_);
v___x_1681_ = lean_usize_of_nat(v___x_1672_);
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_sub(v___x_1681_, v___x_1682_);
v___x_1684_ = lean_usize_land(v___x_1680_, v___x_1683_);
v___x_1685_ = lean_array_uget_borrowed(v_buckets_1671_, v___x_1684_);
v___x_1686_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1670_, v___x_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object* v_m_1687_, lean_object* v_a_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_1687_, v_a_1688_);
lean_dec_ref(v_a_1688_);
lean_dec_ref(v_m_1687_);
return v_res_1689_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object* v_a_1690_, lean_object* v_x_1691_){
_start:
{
if (lean_obj_tag(v_x_1691_) == 0)
{
uint8_t v___x_1692_; 
v___x_1692_ = 0;
return v___x_1692_;
}
else
{
lean_object* v_key_1693_; lean_object* v_tail_1694_; uint8_t v___x_1695_; 
v_key_1693_ = lean_ctor_get(v_x_1691_, 0);
v_tail_1694_ = lean_ctor_get(v_x_1691_, 2);
v___x_1695_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1693_, v_a_1690_);
if (v___x_1695_ == 0)
{
v_x_1691_ = v_tail_1694_;
goto _start;
}
else
{
return v___x_1695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object* v_a_1697_, lean_object* v_x_1698_){
_start:
{
uint8_t v_res_1699_; lean_object* v_r_1700_; 
v_res_1699_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1697_, v_x_1698_);
lean_dec(v_x_1698_);
lean_dec_ref(v_a_1697_);
v_r_1700_ = lean_box(v_res_1699_);
return v_r_1700_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object* v_m_1701_, lean_object* v_a_1702_){
_start:
{
lean_object* v_buckets_1703_; lean_object* v___x_1704_; uint64_t v___x_1705_; uint64_t v___x_1706_; uint64_t v___x_1707_; uint64_t v_fold_1708_; uint64_t v___x_1709_; uint64_t v___x_1710_; uint64_t v___x_1711_; size_t v___x_1712_; size_t v___x_1713_; size_t v___x_1714_; size_t v___x_1715_; size_t v___x_1716_; lean_object* v___x_1717_; uint8_t v___x_1718_; 
v_buckets_1703_ = lean_ctor_get(v_m_1701_, 1);
v___x_1704_ = lean_array_get_size(v_buckets_1703_);
v___x_1705_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1702_);
v___x_1706_ = 32ULL;
v___x_1707_ = lean_uint64_shift_right(v___x_1705_, v___x_1706_);
v_fold_1708_ = lean_uint64_xor(v___x_1705_, v___x_1707_);
v___x_1709_ = 16ULL;
v___x_1710_ = lean_uint64_shift_right(v_fold_1708_, v___x_1709_);
v___x_1711_ = lean_uint64_xor(v_fold_1708_, v___x_1710_);
v___x_1712_ = lean_uint64_to_usize(v___x_1711_);
v___x_1713_ = lean_usize_of_nat(v___x_1704_);
v___x_1714_ = ((size_t)1ULL);
v___x_1715_ = lean_usize_sub(v___x_1713_, v___x_1714_);
v___x_1716_ = lean_usize_land(v___x_1712_, v___x_1715_);
v___x_1717_ = lean_array_uget_borrowed(v_buckets_1703_, v___x_1716_);
v___x_1718_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1702_, v___x_1717_);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object* v_m_1719_, lean_object* v_a_1720_){
_start:
{
uint8_t v_res_1721_; lean_object* v_r_1722_; 
v_res_1721_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_1719_, v_a_1720_);
lean_dec_ref(v_a_1720_);
lean_dec_ref(v_m_1719_);
v_r_1722_ = lean_box(v_res_1721_);
return v_r_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object* v_idMap_1723_, lean_object* v_a_1724_){
_start:
{
uint8_t v___x_1725_; 
v___x_1725_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_idMap_1723_, v_a_1724_);
if (v___x_1725_ == 0)
{
return v_a_1724_;
}
else
{
lean_object* v___x_1726_; 
v___x_1726_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_idMap_1723_, v_a_1724_);
lean_dec_ref(v_a_1724_);
v_a_1724_ = v___x_1726_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object* v_idMap_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1728_, v_a_1729_);
lean_dec_ref(v_idMap_1728_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object* v_idMap_1731_, lean_object* v_id_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1731_, v_id_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object* v_idMap_1734_, lean_object* v_id_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(v_idMap_1734_, v_id_1735_);
lean_dec_ref(v_idMap_1734_);
return v_res_1736_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object* v_00_u03b2_1737_, lean_object* v_m_1738_, lean_object* v_a_1739_){
_start:
{
uint8_t v___x_1740_; 
v___x_1740_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_1738_, v_a_1739_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object* v_00_u03b2_1741_, lean_object* v_m_1742_, lean_object* v_a_1743_){
_start:
{
uint8_t v_res_1744_; lean_object* v_r_1745_; 
v_res_1744_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(v_00_u03b2_1741_, v_m_1742_, v_a_1743_);
lean_dec_ref(v_a_1743_);
lean_dec_ref(v_m_1742_);
v_r_1745_ = lean_box(v_res_1744_);
return v_r_1745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object* v_00_u03b2_1746_, lean_object* v_m_1747_, lean_object* v_a_1748_, lean_object* v_hma_1749_){
_start:
{
lean_object* v___x_1750_; 
v___x_1750_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_1747_, v_a_1748_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object* v_00_u03b2_1751_, lean_object* v_m_1752_, lean_object* v_a_1753_, lean_object* v_hma_1754_){
_start:
{
lean_object* v_res_1755_; 
v_res_1755_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(v_00_u03b2_1751_, v_m_1752_, v_a_1753_, v_hma_1754_);
lean_dec_ref(v_a_1753_);
lean_dec_ref(v_m_1752_);
return v_res_1755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object* v_idMap_1756_, lean_object* v_inst_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v___x_1759_; 
v___x_1759_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1756_, v_a_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object* v_idMap_1760_, lean_object* v_inst_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_res_1763_; 
v_res_1763_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(v_idMap_1760_, v_inst_1761_, v_a_1762_);
lean_dec_ref(v_idMap_1760_);
return v_res_1763_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object* v_00_u03b2_1764_, lean_object* v_a_1765_, lean_object* v_x_1766_){
_start:
{
uint8_t v___x_1767_; 
v___x_1767_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1765_, v_x_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1768_, lean_object* v_a_1769_, lean_object* v_x_1770_){
_start:
{
uint8_t v_res_1771_; lean_object* v_r_1772_; 
v_res_1771_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(v_00_u03b2_1768_, v_a_1769_, v_x_1770_);
lean_dec(v_x_1770_);
lean_dec_ref(v_a_1769_);
v_r_1772_ = lean_box(v_res_1771_);
return v_r_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object* v_00_u03b2_1773_, lean_object* v_a_1774_, lean_object* v_x_1775_, lean_object* v_x_1776_){
_start:
{
lean_object* v___x_1777_; 
v___x_1777_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1774_, v_x_1775_);
return v___x_1777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1778_, lean_object* v_a_1779_, lean_object* v_x_1780_, lean_object* v_x_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(v_00_u03b2_1778_, v_a_1779_, v_x_1780_, v_x_1781_);
lean_dec(v_x_1780_);
lean_dec_ref(v_a_1779_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object* v_a_1783_, lean_object* v_a_1784_){
_start:
{
if (lean_obj_tag(v_a_1783_) == 0)
{
lean_object* v___x_1785_; 
v___x_1785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1785_, 0, v_a_1784_);
return v___x_1785_;
}
else
{
if (lean_obj_tag(v_a_1784_) == 0)
{
lean_object* v_tail_1786_; 
v_tail_1786_ = lean_ctor_get(v_a_1783_, 2);
lean_inc(v_tail_1786_);
lean_dec_ref_known(v_a_1783_, 3);
v_a_1783_ = v_tail_1786_;
goto _start;
}
else
{
lean_object* v_key_1788_; 
v_key_1788_ = lean_ctor_get(v_a_1783_, 0);
if (lean_obj_tag(v_key_1788_) == 0)
{
lean_object* v_tail_1789_; 
lean_inc_ref(v_key_1788_);
lean_dec_ref_known(v_a_1784_, 2);
v_tail_1789_ = lean_ctor_get(v_a_1783_, 2);
lean_inc(v_tail_1789_);
lean_dec_ref_known(v_a_1783_, 3);
v_a_1783_ = v_tail_1789_;
v_a_1784_ = v_key_1788_;
goto _start;
}
else
{
lean_object* v_tail_1791_; 
v_tail_1791_ = lean_ctor_get(v_a_1783_, 2);
lean_inc(v_tail_1791_);
lean_dec_ref_known(v_a_1783_, 3);
v_a_1783_ = v_tail_1791_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object* v_as_1793_, size_t v_sz_1794_, size_t v_i_1795_, lean_object* v_b_1796_){
_start:
{
uint8_t v___x_1797_; 
v___x_1797_ = lean_usize_dec_lt(v_i_1795_, v_sz_1794_);
if (v___x_1797_ == 0)
{
return v_b_1796_;
}
else
{
lean_object* v_a_1798_; lean_object* v___x_1799_; 
v_a_1798_ = lean_array_uget_borrowed(v_as_1793_, v_i_1795_);
lean_inc(v_a_1798_);
v___x_1799_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(v_a_1798_, v_b_1796_);
if (lean_obj_tag(v___x_1799_) == 0)
{
lean_object* v_a_1800_; 
v_a_1800_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_a_1800_);
lean_dec_ref_known(v___x_1799_, 1);
return v_a_1800_;
}
else
{
lean_object* v_a_1801_; size_t v___x_1802_; size_t v___x_1803_; 
v_a_1801_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_a_1801_);
lean_dec_ref_known(v___x_1799_, 1);
v___x_1802_ = ((size_t)1ULL);
v___x_1803_ = lean_usize_add(v_i_1795_, v___x_1802_);
v_i_1795_ = v___x_1803_;
v_b_1796_ = v_a_1801_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object* v_as_1805_, lean_object* v_sz_1806_, lean_object* v_i_1807_, lean_object* v_b_1808_){
_start:
{
size_t v_sz_boxed_1809_; size_t v_i_boxed_1810_; lean_object* v_res_1811_; 
v_sz_boxed_1809_ = lean_unbox_usize(v_sz_1806_);
lean_dec(v_sz_1806_);
v_i_boxed_1810_ = lean_unbox_usize(v_i_1807_);
lean_dec(v_i_1807_);
v_res_1811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_as_1805_, v_sz_boxed_1809_, v_i_boxed_1810_, v_b_1808_);
lean_dec_ref(v_as_1805_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object* v_a_1812_, lean_object* v_b_1813_, lean_object* v_x_1814_){
_start:
{
if (lean_obj_tag(v_x_1814_) == 0)
{
lean_dec(v_b_1813_);
lean_dec_ref(v_a_1812_);
return v_x_1814_;
}
else
{
lean_object* v_key_1815_; lean_object* v_value_1816_; lean_object* v_tail_1817_; lean_object* v___x_1819_; uint8_t v_isShared_1820_; uint8_t v_isSharedCheck_1829_; 
v_key_1815_ = lean_ctor_get(v_x_1814_, 0);
v_value_1816_ = lean_ctor_get(v_x_1814_, 1);
v_tail_1817_ = lean_ctor_get(v_x_1814_, 2);
v_isSharedCheck_1829_ = !lean_is_exclusive(v_x_1814_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1819_ = v_x_1814_;
v_isShared_1820_ = v_isSharedCheck_1829_;
goto v_resetjp_1818_;
}
else
{
lean_inc(v_tail_1817_);
lean_inc(v_value_1816_);
lean_inc(v_key_1815_);
lean_dec(v_x_1814_);
v___x_1819_ = lean_box(0);
v_isShared_1820_ = v_isSharedCheck_1829_;
goto v_resetjp_1818_;
}
v_resetjp_1818_:
{
uint8_t v___x_1821_; 
v___x_1821_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1815_, v_a_1812_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1824_; 
v___x_1822_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_1812_, v_b_1813_, v_tail_1817_);
if (v_isShared_1820_ == 0)
{
lean_ctor_set(v___x_1819_, 2, v___x_1822_);
v___x_1824_ = v___x_1819_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_key_1815_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v_value_1816_);
lean_ctor_set(v_reuseFailAlloc_1825_, 2, v___x_1822_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
else
{
lean_object* v___x_1827_; 
lean_dec(v_value_1816_);
lean_dec(v_key_1815_);
if (v_isShared_1820_ == 0)
{
lean_ctor_set(v___x_1819_, 1, v_b_1813_);
lean_ctor_set(v___x_1819_, 0, v_a_1812_);
v___x_1827_ = v___x_1819_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_a_1812_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_b_1813_);
lean_ctor_set(v_reuseFailAlloc_1828_, 2, v_tail_1817_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_1830_, lean_object* v_x_1831_){
_start:
{
if (lean_obj_tag(v_x_1831_) == 0)
{
return v_x_1830_;
}
else
{
lean_object* v_key_1832_; lean_object* v_value_1833_; lean_object* v_tail_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1857_; 
v_key_1832_ = lean_ctor_get(v_x_1831_, 0);
v_value_1833_ = lean_ctor_get(v_x_1831_, 1);
v_tail_1834_ = lean_ctor_get(v_x_1831_, 2);
v_isSharedCheck_1857_ = !lean_is_exclusive(v_x_1831_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1836_ = v_x_1831_;
v_isShared_1837_ = v_isSharedCheck_1857_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_tail_1834_);
lean_inc(v_value_1833_);
lean_inc(v_key_1832_);
lean_dec(v_x_1831_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1857_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; uint64_t v___x_1839_; uint64_t v___x_1840_; uint64_t v___x_1841_; uint64_t v_fold_1842_; uint64_t v___x_1843_; uint64_t v___x_1844_; uint64_t v___x_1845_; size_t v___x_1846_; size_t v___x_1847_; size_t v___x_1848_; size_t v___x_1849_; size_t v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1853_; 
v___x_1838_ = lean_array_get_size(v_x_1830_);
v___x_1839_ = l_Lean_Lsp_instHashableRefIdent_hash(v_key_1832_);
v___x_1840_ = 32ULL;
v___x_1841_ = lean_uint64_shift_right(v___x_1839_, v___x_1840_);
v_fold_1842_ = lean_uint64_xor(v___x_1839_, v___x_1841_);
v___x_1843_ = 16ULL;
v___x_1844_ = lean_uint64_shift_right(v_fold_1842_, v___x_1843_);
v___x_1845_ = lean_uint64_xor(v_fold_1842_, v___x_1844_);
v___x_1846_ = lean_uint64_to_usize(v___x_1845_);
v___x_1847_ = lean_usize_of_nat(v___x_1838_);
v___x_1848_ = ((size_t)1ULL);
v___x_1849_ = lean_usize_sub(v___x_1847_, v___x_1848_);
v___x_1850_ = lean_usize_land(v___x_1846_, v___x_1849_);
v___x_1851_ = lean_array_uget_borrowed(v_x_1830_, v___x_1850_);
lean_inc(v___x_1851_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 2, v___x_1851_);
v___x_1853_ = v___x_1836_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_key_1832_);
lean_ctor_set(v_reuseFailAlloc_1856_, 1, v_value_1833_);
lean_ctor_set(v_reuseFailAlloc_1856_, 2, v___x_1851_);
v___x_1853_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_array_uset(v_x_1830_, v___x_1850_, v___x_1853_);
v_x_1830_ = v___x_1854_;
v_x_1831_ = v_tail_1834_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object* v_i_1858_, lean_object* v_source_1859_, lean_object* v_target_1860_){
_start:
{
lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = lean_array_get_size(v_source_1859_);
v___x_1862_ = lean_nat_dec_lt(v_i_1858_, v___x_1861_);
if (v___x_1862_ == 0)
{
lean_dec_ref(v_source_1859_);
lean_dec(v_i_1858_);
return v_target_1860_;
}
else
{
lean_object* v_es_1863_; lean_object* v___x_1864_; lean_object* v_source_1865_; lean_object* v_target_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v_es_1863_ = lean_array_fget(v_source_1859_, v_i_1858_);
v___x_1864_ = lean_box(0);
v_source_1865_ = lean_array_fset(v_source_1859_, v_i_1858_, v___x_1864_);
v_target_1866_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_1860_, v_es_1863_);
v___x_1867_ = lean_unsigned_to_nat(1u);
v___x_1868_ = lean_nat_add(v_i_1858_, v___x_1867_);
lean_dec(v_i_1858_);
v_i_1858_ = v___x_1868_;
v_source_1859_ = v_source_1865_;
v_target_1860_ = v_target_1866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object* v_data_1870_){
_start:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v_nbuckets_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1871_ = lean_array_get_size(v_data_1870_);
v___x_1872_ = lean_unsigned_to_nat(2u);
v_nbuckets_1873_ = lean_nat_mul(v___x_1871_, v___x_1872_);
v___x_1874_ = lean_unsigned_to_nat(0u);
v___x_1875_ = lean_box(0);
v___x_1876_ = lean_mk_array(v_nbuckets_1873_, v___x_1875_);
v___x_1877_ = lean_array_propagate_mark(v_data_1870_, v___x_1876_);
v___x_1878_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v___x_1874_, v_data_1870_, v___x_1877_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object* v_m_1879_, lean_object* v_a_1880_, lean_object* v_b_1881_){
_start:
{
lean_object* v_size_1882_; lean_object* v_buckets_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1926_; 
v_size_1882_ = lean_ctor_get(v_m_1879_, 0);
v_buckets_1883_ = lean_ctor_get(v_m_1879_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_m_1879_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1885_ = v_m_1879_;
v_isShared_1886_ = v_isSharedCheck_1926_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_buckets_1883_);
lean_inc(v_size_1882_);
lean_dec(v_m_1879_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1926_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1887_; uint64_t v___x_1888_; uint64_t v___x_1889_; uint64_t v___x_1890_; uint64_t v_fold_1891_; uint64_t v___x_1892_; uint64_t v___x_1893_; uint64_t v___x_1894_; size_t v___x_1895_; size_t v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; size_t v___x_1899_; lean_object* v_bkt_1900_; uint8_t v___x_1901_; 
v___x_1887_ = lean_array_get_size(v_buckets_1883_);
v___x_1888_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1880_);
v___x_1889_ = 32ULL;
v___x_1890_ = lean_uint64_shift_right(v___x_1888_, v___x_1889_);
v_fold_1891_ = lean_uint64_xor(v___x_1888_, v___x_1890_);
v___x_1892_ = 16ULL;
v___x_1893_ = lean_uint64_shift_right(v_fold_1891_, v___x_1892_);
v___x_1894_ = lean_uint64_xor(v_fold_1891_, v___x_1893_);
v___x_1895_ = lean_uint64_to_usize(v___x_1894_);
v___x_1896_ = lean_usize_of_nat(v___x_1887_);
v___x_1897_ = ((size_t)1ULL);
v___x_1898_ = lean_usize_sub(v___x_1896_, v___x_1897_);
v___x_1899_ = lean_usize_land(v___x_1895_, v___x_1898_);
v_bkt_1900_ = lean_array_uget_borrowed(v_buckets_1883_, v___x_1899_);
v___x_1901_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1880_, v_bkt_1900_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v_size_x27_1903_; lean_object* v___x_1904_; lean_object* v_buckets_x27_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; 
v___x_1902_ = lean_unsigned_to_nat(1u);
v_size_x27_1903_ = lean_nat_add(v_size_1882_, v___x_1902_);
lean_dec(v_size_1882_);
lean_inc(v_bkt_1900_);
v___x_1904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1904_, 0, v_a_1880_);
lean_ctor_set(v___x_1904_, 1, v_b_1881_);
lean_ctor_set(v___x_1904_, 2, v_bkt_1900_);
v_buckets_x27_1905_ = lean_array_uset(v_buckets_1883_, v___x_1899_, v___x_1904_);
v___x_1906_ = lean_unsigned_to_nat(4u);
v___x_1907_ = lean_nat_mul(v_size_x27_1903_, v___x_1906_);
v___x_1908_ = lean_unsigned_to_nat(3u);
v___x_1909_ = lean_nat_div(v___x_1907_, v___x_1908_);
lean_dec(v___x_1907_);
v___x_1910_ = lean_array_get_size(v_buckets_x27_1905_);
v___x_1911_ = lean_nat_dec_le(v___x_1909_, v___x_1910_);
lean_dec(v___x_1909_);
if (v___x_1911_ == 0)
{
lean_object* v_val_1912_; lean_object* v___x_1914_; 
v_val_1912_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_1905_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v_val_1912_);
lean_ctor_set(v___x_1885_, 0, v_size_x27_1903_);
v___x_1914_ = v___x_1885_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_size_x27_1903_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_val_1912_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
else
{
lean_object* v___x_1917_; 
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v_buckets_x27_1905_);
lean_ctor_set(v___x_1885_, 0, v_size_x27_1903_);
v___x_1917_ = v___x_1885_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_size_x27_1903_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_buckets_x27_1905_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
else
{
lean_object* v___x_1919_; lean_object* v_buckets_x27_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1924_; 
lean_inc(v_bkt_1900_);
v___x_1919_ = lean_box(0);
v_buckets_x27_1920_ = lean_array_uset(v_buckets_1883_, v___x_1899_, v___x_1919_);
v___x_1921_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_1880_, v_b_1881_, v_bkt_1900_);
v___x_1922_ = lean_array_uset(v_buckets_x27_1920_, v___x_1899_, v___x_1921_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v___x_1922_);
v___x_1924_ = v___x_1885_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_size_1882_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object* v___x_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_){
_start:
{
if (lean_obj_tag(v_a_1928_) == 0)
{
lean_object* v___x_1930_; 
lean_dec_ref(v___x_1927_);
v___x_1930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1930_, 0, v_a_1929_);
return v___x_1930_;
}
else
{
lean_object* v_key_1931_; lean_object* v_tail_1932_; uint8_t v___x_1933_; 
v_key_1931_ = lean_ctor_get(v_a_1928_, 0);
lean_inc(v_key_1931_);
v_tail_1932_ = lean_ctor_get(v_a_1928_, 2);
lean_inc(v_tail_1932_);
lean_dec_ref_known(v_a_1928_, 3);
v___x_1933_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1931_, v___x_1927_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; 
lean_inc_ref(v___x_1927_);
v___x_1934_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_1929_, v_key_1931_, v___x_1927_);
v_a_1928_ = v_tail_1932_;
v_a_1929_ = v___x_1934_;
goto _start;
}
else
{
lean_dec(v_key_1931_);
v_a_1928_ = v_tail_1932_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object* v___x_1937_, lean_object* v_as_1938_, size_t v_sz_1939_, size_t v_i_1940_, lean_object* v_b_1941_){
_start:
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_usize_dec_lt(v_i_1940_, v_sz_1939_);
if (v___x_1942_ == 0)
{
lean_dec_ref(v___x_1937_);
return v_b_1941_;
}
else
{
lean_object* v_a_1943_; lean_object* v___x_1944_; 
v_a_1943_ = lean_array_uget_borrowed(v_as_1938_, v_i_1940_);
lean_inc(v_a_1943_);
lean_inc_ref(v___x_1937_);
v___x_1944_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(v___x_1937_, v_a_1943_, v_b_1941_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; 
lean_dec_ref(v___x_1937_);
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1944_, 1);
return v_a_1945_;
}
else
{
lean_object* v_a_1946_; size_t v___x_1947_; size_t v___x_1948_; 
v_a_1946_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1946_);
lean_dec_ref_known(v___x_1944_, 1);
v___x_1947_ = ((size_t)1ULL);
v___x_1948_ = lean_usize_add(v_i_1940_, v___x_1947_);
v_i_1940_ = v___x_1948_;
v_b_1941_ = v_a_1946_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object* v___x_1950_, lean_object* v_as_1951_, lean_object* v_sz_1952_, lean_object* v_i_1953_, lean_object* v_b_1954_){
_start:
{
size_t v_sz_boxed_1955_; size_t v_i_boxed_1956_; lean_object* v_res_1957_; 
v_sz_boxed_1955_ = lean_unbox_usize(v_sz_1952_);
lean_dec(v_sz_1952_);
v_i_boxed_1956_ = lean_unbox_usize(v_i_1953_);
lean_dec(v_i_1953_);
v_res_1957_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_1950_, v_as_1951_, v_sz_boxed_1955_, v_i_boxed_1956_, v_b_1954_);
lean_dec_ref(v_as_1951_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object* v_a_1958_, lean_object* v_a_1959_){
_start:
{
if (lean_obj_tag(v_a_1958_) == 0)
{
lean_object* v___x_1960_; 
v___x_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1960_, 0, v_a_1959_);
return v___x_1960_;
}
else
{
lean_object* v_value_1961_; lean_object* v_key_1962_; lean_object* v_tail_1963_; lean_object* v_buckets_1964_; size_t v_sz_1965_; size_t v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v_value_1961_ = lean_ctor_get(v_a_1958_, 1);
lean_inc(v_value_1961_);
v_key_1962_ = lean_ctor_get(v_a_1958_, 0);
lean_inc(v_key_1962_);
v_tail_1963_ = lean_ctor_get(v_a_1958_, 2);
lean_inc(v_tail_1963_);
lean_dec_ref_known(v_a_1958_, 3);
v_buckets_1964_ = lean_ctor_get(v_value_1961_, 1);
lean_inc_ref(v_buckets_1964_);
lean_dec(v_value_1961_);
v_sz_1965_ = lean_array_size(v_buckets_1964_);
v___x_1966_ = ((size_t)0ULL);
v___x_1967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_buckets_1964_, v_sz_1965_, v___x_1966_, v_key_1962_);
v___x_1968_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_1967_, v_buckets_1964_, v_sz_1965_, v___x_1966_, v_a_1959_);
lean_dec_ref(v_buckets_1964_);
v_a_1958_ = v_tail_1963_;
v_a_1959_ = v___x_1968_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object* v_as_1970_, size_t v_sz_1971_, size_t v_i_1972_, lean_object* v_b_1973_){
_start:
{
uint8_t v___x_1974_; 
v___x_1974_ = lean_usize_dec_lt(v_i_1972_, v_sz_1971_);
if (v___x_1974_ == 0)
{
return v_b_1973_;
}
else
{
lean_object* v_a_1975_; lean_object* v___x_1976_; 
v_a_1975_ = lean_array_uget_borrowed(v_as_1970_, v_i_1972_);
lean_inc(v_a_1975_);
v___x_1976_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(v_a_1975_, v_b_1973_);
if (lean_obj_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; 
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___x_1976_, 1);
return v_a_1977_;
}
else
{
lean_object* v_a_1978_; size_t v___x_1979_; size_t v___x_1980_; 
v_a_1978_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1978_);
lean_dec_ref_known(v___x_1976_, 1);
v___x_1979_ = ((size_t)1ULL);
v___x_1980_ = lean_usize_add(v_i_1972_, v___x_1979_);
v_i_1972_ = v___x_1980_;
v_b_1973_ = v_a_1978_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object* v_as_1982_, lean_object* v_sz_1983_, lean_object* v_i_1984_, lean_object* v_b_1985_){
_start:
{
size_t v_sz_boxed_1986_; size_t v_i_boxed_1987_; lean_object* v_res_1988_; 
v_sz_boxed_1986_ = lean_unbox_usize(v_sz_1983_);
lean_dec(v_sz_1983_);
v_i_boxed_1987_ = lean_unbox_usize(v_i_1984_);
lean_dec(v_i_1984_);
v_res_1988_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_as_1982_, v_sz_boxed_1986_, v_i_boxed_1987_, v_b_1985_);
lean_dec_ref(v_as_1982_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object* v_a_1989_, lean_object* v_x_1990_){
_start:
{
if (lean_obj_tag(v_x_1990_) == 0)
{
return v_x_1990_;
}
else
{
lean_object* v_key_1991_; lean_object* v_value_1992_; lean_object* v_tail_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2002_; 
v_key_1991_ = lean_ctor_get(v_x_1990_, 0);
v_value_1992_ = lean_ctor_get(v_x_1990_, 1);
v_tail_1993_ = lean_ctor_get(v_x_1990_, 2);
v_isSharedCheck_2002_ = !lean_is_exclusive(v_x_1990_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1995_ = v_x_1990_;
v_isShared_1996_ = v_isSharedCheck_2002_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_tail_1993_);
lean_inc(v_value_1992_);
lean_inc(v_key_1991_);
lean_dec(v_x_1990_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2002_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
uint8_t v___x_1997_; 
v___x_1997_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1991_, v_a_1989_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; lean_object* v___x_2000_; 
v___x_1998_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_1989_, v_tail_1993_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 2, v___x_1998_);
v___x_2000_ = v___x_1995_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_key_1991_);
lean_ctor_set(v_reuseFailAlloc_2001_, 1, v_value_1992_);
lean_ctor_set(v_reuseFailAlloc_2001_, 2, v___x_1998_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
else
{
lean_del_object(v___x_1995_);
lean_dec(v_value_1992_);
lean_dec(v_key_1991_);
return v_tail_1993_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object* v_a_2003_, lean_object* v_x_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2003_, v_x_2004_);
lean_dec_ref(v_a_2003_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object* v_m_2006_, lean_object* v_a_2007_){
_start:
{
lean_object* v_size_2008_; lean_object* v_buckets_2009_; lean_object* v___x_2010_; uint64_t v___x_2011_; uint64_t v___x_2012_; uint64_t v___x_2013_; uint64_t v_fold_2014_; uint64_t v___x_2015_; uint64_t v___x_2016_; uint64_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; size_t v___x_2020_; size_t v___x_2021_; size_t v___x_2022_; lean_object* v_bkt_2023_; uint8_t v___x_2024_; 
v_size_2008_ = lean_ctor_get(v_m_2006_, 0);
v_buckets_2009_ = lean_ctor_get(v_m_2006_, 1);
v___x_2010_ = lean_array_get_size(v_buckets_2009_);
v___x_2011_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2007_);
v___x_2012_ = 32ULL;
v___x_2013_ = lean_uint64_shift_right(v___x_2011_, v___x_2012_);
v_fold_2014_ = lean_uint64_xor(v___x_2011_, v___x_2013_);
v___x_2015_ = 16ULL;
v___x_2016_ = lean_uint64_shift_right(v_fold_2014_, v___x_2015_);
v___x_2017_ = lean_uint64_xor(v_fold_2014_, v___x_2016_);
v___x_2018_ = lean_uint64_to_usize(v___x_2017_);
v___x_2019_ = lean_usize_of_nat(v___x_2010_);
v___x_2020_ = ((size_t)1ULL);
v___x_2021_ = lean_usize_sub(v___x_2019_, v___x_2020_);
v___x_2022_ = lean_usize_land(v___x_2018_, v___x_2021_);
v_bkt_2023_ = lean_array_uget_borrowed(v_buckets_2009_, v___x_2022_);
v___x_2024_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2007_, v_bkt_2023_);
if (v___x_2024_ == 0)
{
return v_m_2006_;
}
else
{
lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2037_; 
lean_inc(v_bkt_2023_);
lean_inc_ref(v_buckets_2009_);
lean_inc(v_size_2008_);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_m_2006_);
if (v_isSharedCheck_2037_ == 0)
{
lean_object* v_unused_2038_; lean_object* v_unused_2039_; 
v_unused_2038_ = lean_ctor_get(v_m_2006_, 1);
lean_dec(v_unused_2038_);
v_unused_2039_ = lean_ctor_get(v_m_2006_, 0);
lean_dec(v_unused_2039_);
v___x_2026_ = v_m_2006_;
v_isShared_2027_ = v_isSharedCheck_2037_;
goto v_resetjp_2025_;
}
else
{
lean_dec(v_m_2006_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2037_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___x_2028_; lean_object* v_buckets_x27_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2035_; 
v___x_2028_ = lean_box(0);
v_buckets_x27_2029_ = lean_array_uset(v_buckets_2009_, v___x_2022_, v___x_2028_);
v___x_2030_ = lean_unsigned_to_nat(1u);
v___x_2031_ = lean_nat_sub(v_size_2008_, v___x_2030_);
lean_dec(v_size_2008_);
v___x_2032_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2007_, v_bkt_2023_);
v___x_2033_ = lean_array_uset(v_buckets_x27_2029_, v___x_2022_, v___x_2032_);
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v___x_2033_);
lean_ctor_set(v___x_2026_, 0, v___x_2031_);
v___x_2035_ = v___x_2026_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v___x_2031_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v___x_2033_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object* v_m_2040_, lean_object* v_a_2041_){
_start:
{
lean_object* v_res_2042_; 
v_res_2042_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_2040_, v_a_2041_);
lean_dec_ref(v_a_2041_);
return v_res_2042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object* v_m_2043_, lean_object* v_a_2044_, lean_object* v_b_2045_){
_start:
{
lean_object* v_size_2046_; lean_object* v_buckets_2047_; lean_object* v___x_2048_; uint64_t v___x_2049_; uint64_t v___x_2050_; uint64_t v___x_2051_; uint64_t v_fold_2052_; uint64_t v___x_2053_; uint64_t v___x_2054_; uint64_t v___x_2055_; size_t v___x_2056_; size_t v___x_2057_; size_t v___x_2058_; size_t v___x_2059_; size_t v___x_2060_; lean_object* v_bkt_2061_; uint8_t v___x_2062_; 
v_size_2046_ = lean_ctor_get(v_m_2043_, 0);
v_buckets_2047_ = lean_ctor_get(v_m_2043_, 1);
v___x_2048_ = lean_array_get_size(v_buckets_2047_);
v___x_2049_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2044_);
v___x_2050_ = 32ULL;
v___x_2051_ = lean_uint64_shift_right(v___x_2049_, v___x_2050_);
v_fold_2052_ = lean_uint64_xor(v___x_2049_, v___x_2051_);
v___x_2053_ = 16ULL;
v___x_2054_ = lean_uint64_shift_right(v_fold_2052_, v___x_2053_);
v___x_2055_ = lean_uint64_xor(v_fold_2052_, v___x_2054_);
v___x_2056_ = lean_uint64_to_usize(v___x_2055_);
v___x_2057_ = lean_usize_of_nat(v___x_2048_);
v___x_2058_ = ((size_t)1ULL);
v___x_2059_ = lean_usize_sub(v___x_2057_, v___x_2058_);
v___x_2060_ = lean_usize_land(v___x_2056_, v___x_2059_);
v_bkt_2061_ = lean_array_uget_borrowed(v_buckets_2047_, v___x_2060_);
v___x_2062_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2044_, v_bkt_2061_);
if (v___x_2062_ == 0)
{
lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2083_; 
lean_inc_ref(v_buckets_2047_);
lean_inc(v_size_2046_);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_m_2043_);
if (v_isSharedCheck_2083_ == 0)
{
lean_object* v_unused_2084_; lean_object* v_unused_2085_; 
v_unused_2084_ = lean_ctor_get(v_m_2043_, 1);
lean_dec(v_unused_2084_);
v_unused_2085_ = lean_ctor_get(v_m_2043_, 0);
lean_dec(v_unused_2085_);
v___x_2064_ = v_m_2043_;
v_isShared_2065_ = v_isSharedCheck_2083_;
goto v_resetjp_2063_;
}
else
{
lean_dec(v_m_2043_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2083_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v___x_2066_; lean_object* v_size_x27_2067_; lean_object* v___x_2068_; lean_object* v_buckets_x27_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
v___x_2066_ = lean_unsigned_to_nat(1u);
v_size_x27_2067_ = lean_nat_add(v_size_2046_, v___x_2066_);
lean_dec(v_size_2046_);
lean_inc(v_bkt_2061_);
v___x_2068_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2068_, 0, v_a_2044_);
lean_ctor_set(v___x_2068_, 1, v_b_2045_);
lean_ctor_set(v___x_2068_, 2, v_bkt_2061_);
v_buckets_x27_2069_ = lean_array_uset(v_buckets_2047_, v___x_2060_, v___x_2068_);
v___x_2070_ = lean_unsigned_to_nat(4u);
v___x_2071_ = lean_nat_mul(v_size_x27_2067_, v___x_2070_);
v___x_2072_ = lean_unsigned_to_nat(3u);
v___x_2073_ = lean_nat_div(v___x_2071_, v___x_2072_);
lean_dec(v___x_2071_);
v___x_2074_ = lean_array_get_size(v_buckets_x27_2069_);
v___x_2075_ = lean_nat_dec_le(v___x_2073_, v___x_2074_);
lean_dec(v___x_2073_);
if (v___x_2075_ == 0)
{
lean_object* v_val_2076_; lean_object* v___x_2078_; 
v_val_2076_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_2069_);
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 1, v_val_2076_);
lean_ctor_set(v___x_2064_, 0, v_size_x27_2067_);
v___x_2078_ = v___x_2064_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v_size_x27_2067_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_val_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
return v___x_2078_;
}
}
else
{
lean_object* v___x_2081_; 
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 1, v_buckets_x27_2069_);
lean_ctor_set(v___x_2064_, 0, v_size_x27_2067_);
v___x_2081_ = v___x_2064_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_size_x27_2067_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_buckets_x27_2069_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
else
{
lean_dec(v_b_2045_);
lean_dec_ref(v_a_2044_);
return v_m_2043_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object* v_a_2086_, lean_object* v_fallback_2087_, lean_object* v_x_2088_){
_start:
{
if (lean_obj_tag(v_x_2088_) == 0)
{
lean_inc(v_fallback_2087_);
return v_fallback_2087_;
}
else
{
lean_object* v_key_2089_; lean_object* v_value_2090_; lean_object* v_tail_2091_; uint8_t v___x_2092_; 
v_key_2089_ = lean_ctor_get(v_x_2088_, 0);
v_value_2090_ = lean_ctor_get(v_x_2088_, 1);
v_tail_2091_ = lean_ctor_get(v_x_2088_, 2);
v___x_2092_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2089_, v_a_2086_);
if (v___x_2092_ == 0)
{
v_x_2088_ = v_tail_2091_;
goto _start;
}
else
{
lean_inc(v_value_2090_);
return v_value_2090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object* v_a_2094_, lean_object* v_fallback_2095_, lean_object* v_x_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2094_, v_fallback_2095_, v_x_2096_);
lean_dec(v_x_2096_);
lean_dec(v_fallback_2095_);
lean_dec_ref(v_a_2094_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object* v_m_2098_, lean_object* v_a_2099_, lean_object* v_fallback_2100_){
_start:
{
lean_object* v_buckets_2101_; lean_object* v___x_2102_; uint64_t v___x_2103_; uint64_t v___x_2104_; uint64_t v___x_2105_; uint64_t v_fold_2106_; uint64_t v___x_2107_; uint64_t v___x_2108_; uint64_t v___x_2109_; size_t v___x_2110_; size_t v___x_2111_; size_t v___x_2112_; size_t v___x_2113_; size_t v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v_buckets_2101_ = lean_ctor_get(v_m_2098_, 1);
v___x_2102_ = lean_array_get_size(v_buckets_2101_);
v___x_2103_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2099_);
v___x_2104_ = 32ULL;
v___x_2105_ = lean_uint64_shift_right(v___x_2103_, v___x_2104_);
v_fold_2106_ = lean_uint64_xor(v___x_2103_, v___x_2105_);
v___x_2107_ = 16ULL;
v___x_2108_ = lean_uint64_shift_right(v_fold_2106_, v___x_2107_);
v___x_2109_ = lean_uint64_xor(v_fold_2106_, v___x_2108_);
v___x_2110_ = lean_uint64_to_usize(v___x_2109_);
v___x_2111_ = lean_usize_of_nat(v___x_2102_);
v___x_2112_ = ((size_t)1ULL);
v___x_2113_ = lean_usize_sub(v___x_2111_, v___x_2112_);
v___x_2114_ = lean_usize_land(v___x_2110_, v___x_2113_);
v___x_2115_ = lean_array_uget_borrowed(v_buckets_2101_, v___x_2114_);
v___x_2116_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2099_, v_fallback_2100_, v___x_2115_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object* v_m_2117_, lean_object* v_a_2118_, lean_object* v_fallback_2119_){
_start:
{
lean_object* v_res_2120_; 
v_res_2120_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_2117_, v_a_2118_, v_fallback_2119_);
lean_dec(v_fallback_2119_);
lean_dec_ref(v_a_2118_);
lean_dec_ref(v_m_2117_);
return v_res_2120_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2121_ = lean_box(0);
v___x_2122_ = lean_unsigned_to_nat(16u);
v___x_2123_ = lean_mk_array(v___x_2122_, v___x_2121_);
return v___x_2123_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2124_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0);
v___x_2125_ = lean_unsigned_to_nat(0u);
v___x_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2125_);
lean_ctor_set(v___x_2126_, 1, v___x_2124_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object* v_idMap_2127_, lean_object* v_classesById_2128_, lean_object* v_id_2129_){
_start:
{
lean_object* v_representative_2130_; lean_object* v___x_2131_; lean_object* v_class_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v_class_2135_; lean_object* v___x_2136_; 
lean_inc_ref(v_id_2129_);
v_representative_2130_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2127_, v_id_2129_);
v___x_2131_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_class_2132_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_classesById_2128_, v_representative_2130_, v___x_2131_);
v___x_2133_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_classesById_2128_, v_representative_2130_);
v___x_2134_ = lean_box(0);
v_class_2135_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_class_2132_, v_id_2129_, v___x_2134_);
v___x_2136_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v___x_2133_, v_representative_2130_, v_class_2135_);
return v___x_2136_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object* v_idMap_2137_, lean_object* v_classesById_2138_, lean_object* v_id_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2137_, v_classesById_2138_, v_id_2139_);
lean_dec_ref(v_idMap_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object* v_idMap_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_){
_start:
{
if (lean_obj_tag(v_a_2142_) == 0)
{
lean_object* v___x_2144_; 
v___x_2144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2144_, 0, v_a_2143_);
return v___x_2144_;
}
else
{
lean_object* v_key_2145_; lean_object* v_value_2146_; lean_object* v_tail_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v_key_2145_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_key_2145_);
v_value_2146_ = lean_ctor_get(v_a_2142_, 1);
lean_inc(v_value_2146_);
v_tail_2147_ = lean_ctor_get(v_a_2142_, 2);
lean_inc(v_tail_2147_);
lean_dec_ref_known(v_a_2142_, 3);
v___x_2148_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2141_, v_a_2143_, v_key_2145_);
v___x_2149_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2141_, v___x_2148_, v_value_2146_);
v_a_2142_ = v_tail_2147_;
v_a_2143_ = v___x_2149_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object* v_idMap_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_){
_start:
{
lean_object* v_res_2154_; 
v_res_2154_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_2151_, v_a_2152_, v_a_2153_);
lean_dec_ref(v_idMap_2151_);
return v_res_2154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object* v_idMap_2155_, lean_object* v_as_2156_, size_t v_sz_2157_, size_t v_i_2158_, lean_object* v_b_2159_){
_start:
{
uint8_t v___x_2160_; 
v___x_2160_ = lean_usize_dec_lt(v_i_2158_, v_sz_2157_);
if (v___x_2160_ == 0)
{
return v_b_2159_;
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2162_; 
v_a_2161_ = lean_array_uget_borrowed(v_as_2156_, v_i_2158_);
lean_inc(v_a_2161_);
v___x_2162_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_2155_, v_a_2161_, v_b_2159_);
if (lean_obj_tag(v___x_2162_) == 0)
{
lean_object* v_a_2163_; 
v_a_2163_ = lean_ctor_get(v___x_2162_, 0);
lean_inc(v_a_2163_);
lean_dec_ref_known(v___x_2162_, 1);
return v_a_2163_;
}
else
{
lean_object* v_a_2164_; size_t v___x_2165_; size_t v___x_2166_; 
v_a_2164_ = lean_ctor_get(v___x_2162_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v___x_2162_, 1);
v___x_2165_ = ((size_t)1ULL);
v___x_2166_ = lean_usize_add(v_i_2158_, v___x_2165_);
v_i_2158_ = v___x_2166_;
v_b_2159_ = v_a_2164_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object* v_idMap_2168_, lean_object* v_as_2169_, lean_object* v_sz_2170_, lean_object* v_i_2171_, lean_object* v_b_2172_){
_start:
{
size_t v_sz_boxed_2173_; size_t v_i_boxed_2174_; lean_object* v_res_2175_; 
v_sz_boxed_2173_ = lean_unbox_usize(v_sz_2170_);
lean_dec(v_sz_2170_);
v_i_boxed_2174_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
v_res_2175_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_2168_, v_as_2169_, v_sz_boxed_2173_, v_i_boxed_2174_, v_b_2172_);
lean_dec_ref(v_as_2169_);
lean_dec_ref(v_idMap_2168_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object* v_idMap_2176_){
_start:
{
lean_object* v_buckets_2177_; lean_object* v_classesById_2178_; size_t v_sz_2179_; size_t v___x_2180_; lean_object* v___x_2181_; lean_object* v_buckets_2182_; size_t v_sz_2183_; lean_object* v___x_2184_; 
v_buckets_2177_ = lean_ctor_get(v_idMap_2176_, 1);
v_classesById_2178_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_sz_2179_ = lean_array_size(v_buckets_2177_);
v___x_2180_ = ((size_t)0ULL);
v___x_2181_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_2176_, v_buckets_2177_, v_sz_2179_, v___x_2180_, v_classesById_2178_);
v_buckets_2182_ = lean_ctor_get(v___x_2181_, 1);
lean_inc_ref(v_buckets_2182_);
lean_dec_ref(v___x_2181_);
v_sz_2183_ = lean_array_size(v_buckets_2182_);
v___x_2184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_buckets_2182_, v_sz_2183_, v___x_2180_, v_classesById_2178_);
lean_dec_ref(v_buckets_2182_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object* v_idMap_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v_idMap_2185_);
lean_dec_ref(v_idMap_2185_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object* v_00_u03b2_2187_, lean_object* v_m_2188_, lean_object* v_a_2189_, lean_object* v_fallback_2190_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_2188_, v_a_2189_, v_fallback_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object* v_00_u03b2_2192_, lean_object* v_m_2193_, lean_object* v_a_2194_, lean_object* v_fallback_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(v_00_u03b2_2192_, v_m_2193_, v_a_2194_, v_fallback_2195_);
lean_dec(v_fallback_2195_);
lean_dec_ref(v_a_2194_);
lean_dec_ref(v_m_2193_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object* v_00_u03b2_2197_, lean_object* v_m_2198_, lean_object* v_a_2199_){
_start:
{
lean_object* v___x_2200_; 
v___x_2200_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_2198_, v_a_2199_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object* v_00_u03b2_2201_, lean_object* v_m_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(v_00_u03b2_2201_, v_m_2202_, v_a_2203_);
lean_dec_ref(v_a_2203_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object* v_00_u03b2_2205_, lean_object* v_m_2206_, lean_object* v_a_2207_, lean_object* v_b_2208_){
_start:
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_m_2206_, v_a_2207_, v_b_2208_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object* v_00_u03b2_2210_, lean_object* v_m_2211_, lean_object* v_a_2212_, lean_object* v_b_2213_){
_start:
{
lean_object* v___x_2214_; 
v___x_2214_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_m_2211_, v_a_2212_, v_b_2213_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object* v_00_u03b2_2215_, lean_object* v_a_2216_, lean_object* v_fallback_2217_, lean_object* v_x_2218_){
_start:
{
lean_object* v___x_2219_; 
v___x_2219_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2216_, v_fallback_2217_, v_x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2220_, lean_object* v_a_2221_, lean_object* v_fallback_2222_, lean_object* v_x_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(v_00_u03b2_2220_, v_a_2221_, v_fallback_2222_, v_x_2223_);
lean_dec(v_x_2223_);
lean_dec(v_fallback_2222_);
lean_dec_ref(v_a_2221_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object* v_00_u03b2_2225_, lean_object* v_a_2226_, lean_object* v_x_2227_){
_start:
{
lean_object* v___x_2228_; 
v___x_2228_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2226_, v_x_2227_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2229_, lean_object* v_a_2230_, lean_object* v_x_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(v_00_u03b2_2229_, v_a_2230_, v_x_2231_);
lean_dec_ref(v_a_2230_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object* v_00_u03b2_2233_, lean_object* v_data_2234_){
_start:
{
lean_object* v___x_2235_; 
v___x_2235_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_data_2234_);
return v___x_2235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object* v_00_u03b2_2236_, lean_object* v_a_2237_, lean_object* v_b_2238_, lean_object* v_x_2239_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2237_, v_b_2238_, v_x_2239_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_2241_, lean_object* v_i_2242_, lean_object* v_source_2243_, lean_object* v_target_2244_){
_start:
{
lean_object* v___x_2245_; 
v___x_2245_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v_i_2242_, v_source_2243_, v_target_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object* v_00_u03b2_2246_, lean_object* v_x_2247_, lean_object* v_x_2248_){
_start:
{
lean_object* v___x_2249_; 
v___x_2249_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_x_2247_, v_x_2248_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object* v_id_2250_, lean_object* v_baseId_2251_, lean_object* v_a_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; uint8_t v___x_2255_; 
v___x_2253_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_2252_, v_id_2250_);
v___x_2254_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_2252_, v_baseId_2251_);
v___x_2255_ = l_Lean_Lsp_instBEqRefIdent_beq(v___x_2254_, v___x_2253_);
if (v___x_2255_ == 0)
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = lean_box(0);
v___x_2257_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_2252_, v___x_2253_, v___x_2254_);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2256_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
return v___x_2258_;
}
else
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
lean_dec_ref(v___x_2254_);
lean_dec_ref(v___x_2253_);
v___x_2259_ = lean_box(0);
v___x_2260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2259_);
lean_ctor_set(v___x_2260_, 1, v_a_2252_);
return v___x_2260_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object* v_ci_2261_, lean_object* v_info_2262_, lean_object* v_x_2263_, lean_object* v___y_2264_){
_start:
{
if (lean_obj_tag(v_info_2262_) == 11)
{
lean_object* v_toCommandContextInfo_2265_; lean_object* v_i_2266_; lean_object* v_env_2267_; lean_object* v___x_2268_; lean_object* v_mainModule_2269_; lean_object* v_id_2270_; lean_object* v_baseId_2271_; uint8_t v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v_toCommandContextInfo_2265_ = lean_ctor_get(v_ci_2261_, 0);
v_i_2266_ = lean_ctor_get(v_info_2262_, 0);
lean_inc_ref(v_i_2266_);
lean_dec_ref_known(v_info_2262_, 1);
v_env_2267_ = lean_ctor_get(v_toCommandContextInfo_2265_, 0);
v___x_2268_ = l_Lean_Environment_header(v_env_2267_);
v_mainModule_2269_ = lean_ctor_get(v___x_2268_, 0);
lean_inc(v_mainModule_2269_);
lean_dec_ref(v___x_2268_);
v_id_2270_ = lean_ctor_get(v_i_2266_, 1);
lean_inc(v_id_2270_);
v_baseId_2271_ = lean_ctor_get(v_i_2266_, 2);
lean_inc(v_baseId_2271_);
lean_dec_ref(v_i_2266_);
v___x_2272_ = 1;
v___x_2273_ = l_Lean_Name_toString(v_mainModule_2269_, v___x_2272_);
v___x_2274_ = l_Lean_Name_toString(v_id_2270_, v___x_2272_);
lean_inc_ref(v___x_2273_);
v___x_2275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2273_);
lean_ctor_set(v___x_2275_, 1, v___x_2274_);
v___x_2276_ = l_Lean_Name_toString(v_baseId_2271_, v___x_2272_);
v___x_2277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2273_);
lean_ctor_set(v___x_2277_, 1, v___x_2276_);
v___x_2278_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v___x_2275_, v___x_2277_, v___y_2264_);
return v___x_2278_;
}
else
{
lean_object* v___x_2279_; lean_object* v___x_2280_; 
lean_dec_ref(v_info_2262_);
v___x_2279_ = lean_box(0);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
lean_ctor_set(v___x_2280_, 1, v___y_2264_);
return v___x_2280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object* v_ci_2281_, lean_object* v_info_2282_, lean_object* v_x_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(v_ci_2281_, v_info_2282_, v_x_2283_, v___y_2284_);
lean_dec_ref(v_x_2283_);
lean_dec_ref(v_ci_2281_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object* v_x_2286_, lean_object* v_x_2287_, lean_object* v_x_2288_, lean_object* v___y_2289_){
_start:
{
uint8_t v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2290_ = 1;
v___x_2291_ = lean_box(v___x_2290_);
v___x_2292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2292_, 0, v___x_2291_);
lean_ctor_set(v___x_2292_, 1, v___y_2289_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object* v_x_2293_, lean_object* v_x_2294_, lean_object* v_x_2295_, lean_object* v___y_2296_){
_start:
{
lean_object* v_res_2297_; 
v_res_2297_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(v_x_2293_, v_x_2294_, v_x_2295_, v___y_2296_);
lean_dec_ref(v_x_2295_);
lean_dec_ref(v_x_2294_);
lean_dec_ref(v_x_2293_);
return v_res_2297_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2298_, lean_object* v___y_2299_){
_start:
{
lean_object* v___f_2300_; lean_object* v___f_2301_; lean_object* v___f_2302_; lean_object* v___f_2303_; lean_object* v___f_2304_; lean_object* v___f_2305_; lean_object* v___f_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___f_2310_; lean_object* v___f_2311_; lean_object* v___f_2312_; lean_object* v___f_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_3750__overap_2322_; lean_object* v___x_2323_; 
v___f_2300_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_2301_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_2302_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_2303_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_2304_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_2305_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_2306_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_2307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2307_, 0, v___f_2300_);
lean_ctor_set(v___x_2307_, 1, v___f_2301_);
v___x_2308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2307_);
lean_ctor_set(v___x_2308_, 1, v___f_2302_);
lean_ctor_set(v___x_2308_, 2, v___f_2303_);
lean_ctor_set(v___x_2308_, 3, v___f_2304_);
lean_ctor_set(v___x_2308_, 4, v___f_2305_);
v___x_2309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2308_);
lean_ctor_set(v___x_2309_, 1, v___f_2306_);
lean_inc_ref_n(v___x_2309_, 6);
v___f_2310_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2310_, 0, v___x_2309_);
v___f_2311_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2311_, 0, v___x_2309_);
v___f_2312_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2312_, 0, v___x_2309_);
v___f_2313_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2313_, 0, v___x_2309_);
v___x_2314_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2314_, 0, lean_box(0));
lean_closure_set(v___x_2314_, 1, lean_box(0));
lean_closure_set(v___x_2314_, 2, v___x_2309_);
v___x_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
lean_ctor_set(v___x_2315_, 1, v___f_2310_);
v___x_2316_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2316_, 0, lean_box(0));
lean_closure_set(v___x_2316_, 1, lean_box(0));
lean_closure_set(v___x_2316_, 2, v___x_2309_);
v___x_2317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2315_);
lean_ctor_set(v___x_2317_, 1, v___x_2316_);
lean_ctor_set(v___x_2317_, 2, v___f_2311_);
lean_ctor_set(v___x_2317_, 3, v___f_2312_);
lean_ctor_set(v___x_2317_, 4, v___f_2313_);
v___x_2318_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2318_, 0, lean_box(0));
lean_closure_set(v___x_2318_, 1, lean_box(0));
lean_closure_set(v___x_2318_, 2, v___x_2309_);
v___x_2319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2317_);
lean_ctor_set(v___x_2319_, 1, v___x_2318_);
v___x_2320_ = lean_box(0);
v___x_2321_ = l_instInhabitedOfMonad___redArg(v___x_2319_, v___x_2320_);
v___x_3750__overap_2322_ = lean_panic_fn_borrowed(v___x_2321_, v_msg_2298_);
lean_dec(v___x_2321_);
v___x_2323_ = lean_apply_1(v___x_3750__overap_2322_, v___y_2299_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object* v_preNode_2324_, lean_object* v_postNode_2325_, lean_object* v_x_2326_, lean_object* v_x_2327_, lean_object* v___y_2328_){
_start:
{
switch(lean_obj_tag(v_x_2327_))
{
case 0:
{
lean_object* v_i_2329_; lean_object* v_t_2330_; lean_object* v___x_2331_; 
v_i_2329_ = lean_ctor_get(v_x_2327_, 0);
lean_inc_ref(v_i_2329_);
v_t_2330_ = lean_ctor_get(v_x_2327_, 1);
lean_inc_ref(v_t_2330_);
lean_dec_ref_known(v_x_2327_, 2);
v___x_2331_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_2329_, v_x_2326_);
v_x_2326_ = v___x_2331_;
v_x_2327_ = v_t_2330_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_2326_) == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; 
lean_dec_ref_known(v_x_2327_, 2);
lean_dec_ref(v_postNode_2325_);
lean_dec_ref(v_preNode_2324_);
v___x_2333_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_2334_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v___x_2333_, v___y_2328_);
return v___x_2334_;
}
else
{
lean_object* v_i_2335_; lean_object* v_children_2336_; lean_object* v_val_2337_; lean_object* v___x_2338_; lean_object* v_fst_2339_; uint8_t v___x_2340_; 
v_i_2335_ = lean_ctor_get(v_x_2327_, 0);
lean_inc_ref_n(v_i_2335_, 2);
v_children_2336_ = lean_ctor_get(v_x_2327_, 1);
lean_inc_ref_n(v_children_2336_, 2);
lean_dec_ref_known(v_x_2327_, 2);
v_val_2337_ = lean_ctor_get(v_x_2326_, 0);
lean_inc_n(v_val_2337_, 2);
lean_inc_ref(v_preNode_2324_);
v___x_2338_ = lean_apply_4(v_preNode_2324_, v_val_2337_, v_i_2335_, v_children_2336_, v___y_2328_);
v_fst_2339_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_fst_2339_);
v___x_2340_ = lean_unbox(v_fst_2339_);
lean_dec(v_fst_2339_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2359_; 
lean_dec_ref(v_preNode_2324_);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_x_2326_);
if (v_isSharedCheck_2359_ == 0)
{
lean_object* v_unused_2360_; 
v_unused_2360_ = lean_ctor_get(v_x_2326_, 0);
lean_dec(v_unused_2360_);
v___x_2342_ = v_x_2326_;
v_isShared_2343_ = v_isSharedCheck_2359_;
goto v_resetjp_2341_;
}
else
{
lean_dec(v_x_2326_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2359_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v_snd_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v_fst_2347_; lean_object* v_snd_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2358_; 
v_snd_2344_ = lean_ctor_get(v___x_2338_, 1);
lean_inc(v_snd_2344_);
lean_dec_ref(v___x_2338_);
v___x_2345_ = lean_box(0);
v___x_2346_ = lean_apply_5(v_postNode_2325_, v_val_2337_, v_i_2335_, v_children_2336_, v___x_2345_, v_snd_2344_);
v_fst_2347_ = lean_ctor_get(v___x_2346_, 0);
v_snd_2348_ = lean_ctor_get(v___x_2346_, 1);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2346_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2350_ = v___x_2346_;
v_isShared_2351_ = v_isSharedCheck_2358_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_snd_2348_);
lean_inc(v_fst_2347_);
lean_dec(v___x_2346_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2358_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
lean_object* v___x_2353_; 
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 0, v_fst_2347_);
v___x_2353_ = v___x_2342_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_fst_2347_);
v___x_2353_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
lean_object* v___x_2355_; 
if (v_isShared_2351_ == 0)
{
lean_ctor_set(v___x_2350_, 0, v___x_2353_);
v___x_2355_ = v___x_2350_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v___x_2353_);
lean_ctor_set(v_reuseFailAlloc_2356_, 1, v_snd_2348_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
}
}
}
else
{
lean_object* v_snd_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v_fst_2366_; lean_object* v_snd_2367_; lean_object* v___x_2368_; lean_object* v_fst_2369_; lean_object* v_snd_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2378_; 
v_snd_2361_ = lean_ctor_get(v___x_2338_, 1);
lean_inc(v_snd_2361_);
lean_dec_ref(v___x_2338_);
v___x_2362_ = l_Lean_Elab_Info_updateContext_x3f(v_x_2326_, v_i_2335_);
v___x_2363_ = l_Lean_PersistentArray_toList___redArg(v_children_2336_);
v___x_2364_ = lean_box(0);
lean_inc_ref(v_postNode_2325_);
v___x_2365_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_2324_, v_postNode_2325_, v___x_2362_, v___x_2363_, v___x_2364_, v_snd_2361_);
v_fst_2366_ = lean_ctor_get(v___x_2365_, 0);
lean_inc(v_fst_2366_);
v_snd_2367_ = lean_ctor_get(v___x_2365_, 1);
lean_inc(v_snd_2367_);
lean_dec_ref(v___x_2365_);
v___x_2368_ = lean_apply_5(v_postNode_2325_, v_val_2337_, v_i_2335_, v_children_2336_, v_fst_2366_, v_snd_2367_);
v_fst_2369_ = lean_ctor_get(v___x_2368_, 0);
v_snd_2370_ = lean_ctor_get(v___x_2368_, 1);
v_isSharedCheck_2378_ = !lean_is_exclusive(v___x_2368_);
if (v_isSharedCheck_2378_ == 0)
{
v___x_2372_ = v___x_2368_;
v_isShared_2373_ = v_isSharedCheck_2378_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_snd_2370_);
lean_inc(v_fst_2369_);
lean_dec(v___x_2368_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2378_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2374_; lean_object* v___x_2376_; 
v___x_2374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2374_, 0, v_fst_2369_);
if (v_isShared_2373_ == 0)
{
lean_ctor_set(v___x_2372_, 0, v___x_2374_);
v___x_2376_ = v___x_2372_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v___x_2374_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v_snd_2370_);
v___x_2376_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
return v___x_2376_;
}
}
}
}
}
default: 
{
lean_object* v___x_2379_; lean_object* v___x_2380_; 
lean_dec_ref_known(v_x_2327_, 1);
lean_dec(v_x_2326_);
lean_dec_ref(v_postNode_2325_);
lean_dec_ref(v_preNode_2324_);
v___x_2379_ = lean_box(0);
v___x_2380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2380_, 0, v___x_2379_);
lean_ctor_set(v___x_2380_, 1, v___y_2328_);
return v___x_2380_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_2381_, lean_object* v_postNode_2382_, lean_object* v___x_2383_, lean_object* v_x_2384_, lean_object* v_x_2385_, lean_object* v___y_2386_){
_start:
{
if (lean_obj_tag(v_x_2384_) == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
lean_dec(v___x_2383_);
lean_dec_ref(v_postNode_2382_);
lean_dec_ref(v_preNode_2381_);
v___x_2387_ = l_List_reverse___redArg(v_x_2385_);
v___x_2388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2387_);
lean_ctor_set(v___x_2388_, 1, v___y_2386_);
return v___x_2388_;
}
else
{
lean_object* v_head_2389_; lean_object* v_tail_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2401_; 
v_head_2389_ = lean_ctor_get(v_x_2384_, 0);
v_tail_2390_ = lean_ctor_get(v_x_2384_, 1);
v_isSharedCheck_2401_ = !lean_is_exclusive(v_x_2384_);
if (v_isSharedCheck_2401_ == 0)
{
v___x_2392_ = v_x_2384_;
v_isShared_2393_ = v_isSharedCheck_2401_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_tail_2390_);
lean_inc(v_head_2389_);
lean_dec(v_x_2384_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2401_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2394_; lean_object* v_fst_2395_; lean_object* v_snd_2396_; lean_object* v___x_2398_; 
lean_inc(v___x_2383_);
lean_inc_ref(v_postNode_2382_);
lean_inc_ref(v_preNode_2381_);
v___x_2394_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2381_, v_postNode_2382_, v___x_2383_, v_head_2389_, v___y_2386_);
v_fst_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_fst_2395_);
v_snd_2396_ = lean_ctor_get(v___x_2394_, 1);
lean_inc(v_snd_2396_);
lean_dec_ref(v___x_2394_);
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 1, v_x_2385_);
lean_ctor_set(v___x_2392_, 0, v_fst_2395_);
v___x_2398_ = v___x_2392_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v_fst_2395_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v_x_2385_);
v___x_2398_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
v_x_2384_ = v_tail_2390_;
v_x_2385_ = v___x_2398_;
v___y_2386_ = v_snd_2396_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object* v_postNode_2402_, lean_object* v_ci_2403_, lean_object* v_i_2404_, lean_object* v_cs_2405_, lean_object* v_x_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_apply_4(v_postNode_2402_, v_ci_2403_, v_i_2404_, v_cs_2405_, v___y_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object* v_postNode_2409_, lean_object* v_ci_2410_, lean_object* v_i_2411_, lean_object* v_cs_2412_, lean_object* v_x_2413_, lean_object* v___y_2414_){
_start:
{
lean_object* v_res_2415_; 
v_res_2415_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(v_postNode_2409_, v_ci_2410_, v_i_2411_, v_cs_2412_, v_x_2413_, v___y_2414_);
lean_dec(v_x_2413_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object* v_preNode_2416_, lean_object* v_postNode_2417_, lean_object* v_ctx_x3f_2418_, lean_object* v_t_2419_, lean_object* v___y_2420_){
_start:
{
lean_object* v___f_2421_; lean_object* v___x_2422_; lean_object* v_snd_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2431_; 
v___f_2421_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2421_, 0, v_postNode_2417_);
v___x_2422_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2416_, v___f_2421_, v_ctx_x3f_2418_, v_t_2419_, v___y_2420_);
v_snd_2423_ = lean_ctor_get(v___x_2422_, 1);
v_isSharedCheck_2431_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2431_ == 0)
{
lean_object* v_unused_2432_; 
v_unused_2432_ = lean_ctor_get(v___x_2422_, 0);
lean_dec(v_unused_2432_);
v___x_2425_ = v___x_2422_;
v_isShared_2426_ = v_isSharedCheck_2431_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_snd_2423_);
lean_dec(v___x_2422_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2431_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2427_ = lean_box(0);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 0, v___x_2427_);
v___x_2429_ = v___x_2425_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v___x_2427_);
lean_ctor_set(v_reuseFailAlloc_2430_, 1, v_snd_2423_);
v___x_2429_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
return v___x_2429_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object* v_as_2435_, size_t v_i_2436_, size_t v_stop_2437_, lean_object* v_b_2438_, lean_object* v___y_2439_){
_start:
{
uint8_t v___x_2440_; 
v___x_2440_ = lean_usize_dec_eq(v_i_2436_, v_stop_2437_);
if (v___x_2440_ == 0)
{
lean_object* v___f_2441_; lean_object* v___f_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v_fst_2446_; lean_object* v_snd_2447_; size_t v___x_2448_; size_t v___x_2449_; 
v___f_2441_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0));
v___f_2442_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1));
v___x_2443_ = lean_array_uget_borrowed(v_as_2435_, v_i_2436_);
v___x_2444_ = lean_box(0);
lean_inc(v___x_2443_);
v___x_2445_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v___f_2441_, v___f_2442_, v___x_2444_, v___x_2443_, v___y_2439_);
v_fst_2446_ = lean_ctor_get(v___x_2445_, 0);
lean_inc(v_fst_2446_);
v_snd_2447_ = lean_ctor_get(v___x_2445_, 1);
lean_inc(v_snd_2447_);
lean_dec_ref(v___x_2445_);
v___x_2448_ = ((size_t)1ULL);
v___x_2449_ = lean_usize_add(v_i_2436_, v___x_2448_);
v_i_2436_ = v___x_2449_;
v_b_2438_ = v_fst_2446_;
v___y_2439_ = v_snd_2447_;
goto _start;
}
else
{
lean_object* v___x_2451_; 
v___x_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2451_, 0, v_b_2438_);
lean_ctor_set(v___x_2451_, 1, v___y_2439_);
return v___x_2451_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object* v_as_2452_, lean_object* v_i_2453_, lean_object* v_stop_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_){
_start:
{
size_t v_i_boxed_2457_; size_t v_stop_boxed_2458_; lean_object* v_res_2459_; 
v_i_boxed_2457_ = lean_unbox_usize(v_i_2453_);
lean_dec(v_i_2453_);
v_stop_boxed_2458_ = lean_unbox_usize(v_stop_2454_);
lean_dec(v_stop_2454_);
v_res_2459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_as_2452_, v_i_boxed_2457_, v_stop_boxed_2458_, v_b_2455_, v___y_2456_);
lean_dec_ref(v_as_2452_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object* v_a_2460_, lean_object* v_x_2461_){
_start:
{
if (lean_obj_tag(v_x_2461_) == 0)
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_box(0);
return v___x_2462_;
}
else
{
lean_object* v_key_2463_; lean_object* v_value_2464_; lean_object* v_tail_2465_; uint8_t v___x_2466_; 
v_key_2463_ = lean_ctor_get(v_x_2461_, 0);
v_value_2464_ = lean_ctor_get(v_x_2461_, 1);
v_tail_2465_ = lean_ctor_get(v_x_2461_, 2);
v___x_2466_ = l_Lean_Lsp_instBEqRange_beq(v_key_2463_, v_a_2460_);
if (v___x_2466_ == 0)
{
v_x_2461_ = v_tail_2465_;
goto _start;
}
else
{
lean_object* v___x_2468_; 
lean_inc(v_value_2464_);
v___x_2468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2468_, 0, v_value_2464_);
return v___x_2468_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object* v_a_2469_, lean_object* v_x_2470_){
_start:
{
lean_object* v_res_2471_; 
v_res_2471_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2469_, v_x_2470_);
lean_dec(v_x_2470_);
lean_dec_ref(v_a_2469_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object* v_m_2472_, lean_object* v_a_2473_){
_start:
{
lean_object* v_buckets_2474_; lean_object* v___x_2475_; uint64_t v___x_2476_; uint64_t v___x_2477_; uint64_t v___x_2478_; uint64_t v_fold_2479_; uint64_t v___x_2480_; uint64_t v___x_2481_; uint64_t v___x_2482_; size_t v___x_2483_; size_t v___x_2484_; size_t v___x_2485_; size_t v___x_2486_; size_t v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v_buckets_2474_ = lean_ctor_get(v_m_2472_, 1);
v___x_2475_ = lean_array_get_size(v_buckets_2474_);
v___x_2476_ = l_Lean_Lsp_instHashableRange_hash(v_a_2473_);
v___x_2477_ = 32ULL;
v___x_2478_ = lean_uint64_shift_right(v___x_2476_, v___x_2477_);
v_fold_2479_ = lean_uint64_xor(v___x_2476_, v___x_2478_);
v___x_2480_ = 16ULL;
v___x_2481_ = lean_uint64_shift_right(v_fold_2479_, v___x_2480_);
v___x_2482_ = lean_uint64_xor(v_fold_2479_, v___x_2481_);
v___x_2483_ = lean_uint64_to_usize(v___x_2482_);
v___x_2484_ = lean_usize_of_nat(v___x_2475_);
v___x_2485_ = ((size_t)1ULL);
v___x_2486_ = lean_usize_sub(v___x_2484_, v___x_2485_);
v___x_2487_ = lean_usize_land(v___x_2483_, v___x_2486_);
v___x_2488_ = lean_array_uget_borrowed(v_buckets_2474_, v___x_2487_);
v___x_2489_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2473_, v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object* v_m_2490_, lean_object* v_a_2491_){
_start:
{
lean_object* v_res_2492_; 
v_res_2492_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_2490_, v_a_2491_);
lean_dec_ref(v_a_2491_);
lean_dec_ref(v_m_2490_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object* v_posMap_2493_, lean_object* v_as_2494_, size_t v_sz_2495_, size_t v_i_2496_, lean_object* v_b_2497_, lean_object* v___y_2498_){
_start:
{
lean_object* v_a_2500_; lean_object* v_snd_2501_; uint8_t v___x_2505_; 
v___x_2505_ = lean_usize_dec_lt(v_i_2496_, v_sz_2495_);
if (v___x_2505_ == 0)
{
lean_object* v___x_2506_; 
v___x_2506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2506_, 0, v_b_2497_);
lean_ctor_set(v___x_2506_, 1, v___y_2498_);
return v___x_2506_;
}
else
{
lean_object* v_a_2507_; lean_object* v_ident_2508_; lean_object* v_range_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v_a_2507_ = lean_array_uget_borrowed(v_as_2494_, v_i_2496_);
v_ident_2508_ = lean_ctor_get(v_a_2507_, 0);
v_range_2509_ = lean_ctor_get(v_a_2507_, 2);
v___x_2510_ = lean_box(0);
v___x_2511_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_posMap_2493_, v_range_2509_);
if (lean_obj_tag(v___x_2511_) == 1)
{
lean_object* v_val_2512_; lean_object* v___x_2513_; lean_object* v_snd_2514_; 
v_val_2512_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_val_2512_);
lean_dec_ref_known(v___x_2511_, 1);
lean_inc_ref(v_ident_2508_);
v___x_2513_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v_val_2512_, v_ident_2508_, v___y_2498_);
v_snd_2514_ = lean_ctor_get(v___x_2513_, 1);
lean_inc(v_snd_2514_);
lean_dec_ref(v___x_2513_);
v_a_2500_ = v___x_2510_;
v_snd_2501_ = v_snd_2514_;
goto v___jp_2499_;
}
else
{
lean_dec(v___x_2511_);
v_a_2500_ = v___x_2510_;
v_snd_2501_ = v___y_2498_;
goto v___jp_2499_;
}
}
v___jp_2499_:
{
size_t v___x_2502_; size_t v___x_2503_; 
v___x_2502_ = ((size_t)1ULL);
v___x_2503_ = lean_usize_add(v_i_2496_, v___x_2502_);
v_i_2496_ = v___x_2503_;
v_b_2497_ = v_a_2500_;
v___y_2498_ = v_snd_2501_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object* v_posMap_2515_, lean_object* v_as_2516_, lean_object* v_sz_2517_, lean_object* v_i_2518_, lean_object* v_b_2519_, lean_object* v___y_2520_){
_start:
{
size_t v_sz_boxed_2521_; size_t v_i_boxed_2522_; lean_object* v_res_2523_; 
v_sz_boxed_2521_ = lean_unbox_usize(v_sz_2517_);
lean_dec(v_sz_2517_);
v_i_boxed_2522_ = lean_unbox_usize(v_i_2518_);
lean_dec(v_i_2518_);
v_res_2523_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_2515_, v_as_2516_, v_sz_boxed_2521_, v_i_boxed_2522_, v_b_2519_, v___y_2520_);
lean_dec_ref(v_as_2516_);
lean_dec_ref(v_posMap_2515_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object* v_trees_2524_, lean_object* v_refs_2525_, lean_object* v_posMap_2526_){
_start:
{
lean_object* v___x_2527_; size_t v_sz_2528_; size_t v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v_snd_2533_; lean_object* v___x_2534_; uint8_t v___x_2535_; 
v___x_2527_ = lean_box(0);
v_sz_2528_ = lean_array_size(v_refs_2525_);
v___x_2529_ = ((size_t)0ULL);
v___x_2530_ = lean_unsigned_to_nat(0u);
v___x_2531_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v___x_2532_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_2526_, v_refs_2525_, v_sz_2528_, v___x_2529_, v___x_2527_, v___x_2531_);
v_snd_2533_ = lean_ctor_get(v___x_2532_, 1);
lean_inc(v_snd_2533_);
lean_dec_ref(v___x_2532_);
v___x_2534_ = lean_array_get_size(v_trees_2524_);
v___x_2535_ = lean_nat_dec_lt(v___x_2530_, v___x_2534_);
if (v___x_2535_ == 0)
{
return v_snd_2533_;
}
else
{
size_t v___x_2536_; lean_object* v___x_2537_; lean_object* v_snd_2538_; 
v___x_2536_ = lean_usize_of_nat(v___x_2534_);
v___x_2537_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_trees_2524_, v___x_2529_, v___x_2536_, v___x_2527_, v_snd_2533_);
v_snd_2538_ = lean_ctor_get(v___x_2537_, 1);
lean_inc(v_snd_2538_);
lean_dec_ref(v___x_2537_);
return v_snd_2538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object* v_trees_2539_, lean_object* v_refs_2540_, lean_object* v_posMap_2541_){
_start:
{
lean_object* v_res_2542_; 
v_res_2542_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_2539_, v_refs_2540_, v_posMap_2541_);
lean_dec_ref(v_posMap_2541_);
lean_dec_ref(v_refs_2540_);
lean_dec_ref(v_trees_2539_);
return v_res_2542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object* v_00_u03b2_2543_, lean_object* v_m_2544_, lean_object* v_a_2545_){
_start:
{
lean_object* v___x_2546_; 
v___x_2546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_2544_, v_a_2545_);
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object* v_00_u03b2_2547_, lean_object* v_m_2548_, lean_object* v_a_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(v_00_u03b2_2547_, v_m_2548_, v_a_2549_);
lean_dec_ref(v_a_2549_);
lean_dec_ref(v_m_2548_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2551_, lean_object* v_msg_2552_, lean_object* v___y_2553_){
_start:
{
lean_object* v___x_2554_; 
v___x_2554_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v_msg_2552_, v___y_2553_);
return v___x_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object* v_00_u03b1_2555_, lean_object* v_preNode_2556_, lean_object* v_postNode_2557_, lean_object* v_x_2558_, lean_object* v_x_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v___x_2561_; 
v___x_2561_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2556_, v_postNode_2557_, v_x_2558_, v_x_2559_, v___y_2560_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object* v_00_u03b2_2562_, lean_object* v_a_2563_, lean_object* v_x_2564_){
_start:
{
lean_object* v___x_2565_; 
v___x_2565_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2563_, v_x_2564_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2566_, lean_object* v_a_2567_, lean_object* v_x_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(v_00_u03b2_2566_, v_a_2567_, v_x_2568_);
lean_dec(v_x_2568_);
lean_dec_ref(v_a_2567_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2570_, lean_object* v_preNode_2571_, lean_object* v_postNode_2572_, lean_object* v___x_2573_, lean_object* v_x_2574_, lean_object* v_x_2575_, lean_object* v___y_2576_){
_start:
{
lean_object* v___x_2577_; 
v___x_2577_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_2571_, v_postNode_2572_, v___x_2573_, v_x_2574_, v_x_2575_, v___y_2576_);
return v___x_2577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object* v_a_2578_, lean_object* v_b_2579_, lean_object* v_x_2580_){
_start:
{
if (lean_obj_tag(v_x_2580_) == 0)
{
lean_dec(v_b_2579_);
lean_dec_ref(v_a_2578_);
return v_x_2580_;
}
else
{
lean_object* v_key_2581_; lean_object* v_value_2582_; lean_object* v_tail_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2595_; 
v_key_2581_ = lean_ctor_get(v_x_2580_, 0);
v_value_2582_ = lean_ctor_get(v_x_2580_, 1);
v_tail_2583_ = lean_ctor_get(v_x_2580_, 2);
v_isSharedCheck_2595_ = !lean_is_exclusive(v_x_2580_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2585_ = v_x_2580_;
v_isShared_2586_ = v_isSharedCheck_2595_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_tail_2583_);
lean_inc(v_value_2582_);
lean_inc(v_key_2581_);
lean_dec(v_x_2580_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2595_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
uint8_t v___x_2587_; 
v___x_2587_ = l_Lean_Lsp_instBEqRange_beq(v_key_2581_, v_a_2578_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; lean_object* v___x_2590_; 
v___x_2588_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2578_, v_b_2579_, v_tail_2583_);
if (v_isShared_2586_ == 0)
{
lean_ctor_set(v___x_2585_, 2, v___x_2588_);
v___x_2590_ = v___x_2585_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v_key_2581_);
lean_ctor_set(v_reuseFailAlloc_2591_, 1, v_value_2582_);
lean_ctor_set(v_reuseFailAlloc_2591_, 2, v___x_2588_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
else
{
lean_object* v___x_2593_; 
lean_dec(v_value_2582_);
lean_dec(v_key_2581_);
if (v_isShared_2586_ == 0)
{
lean_ctor_set(v___x_2585_, 1, v_b_2579_);
lean_ctor_set(v___x_2585_, 0, v_a_2578_);
v___x_2593_ = v___x_2585_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v_a_2578_);
lean_ctor_set(v_reuseFailAlloc_2594_, 1, v_b_2579_);
lean_ctor_set(v_reuseFailAlloc_2594_, 2, v_tail_2583_);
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
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_2596_, lean_object* v_x_2597_){
_start:
{
if (lean_obj_tag(v_x_2597_) == 0)
{
return v_x_2596_;
}
else
{
lean_object* v_key_2598_; lean_object* v_value_2599_; lean_object* v_tail_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2623_; 
v_key_2598_ = lean_ctor_get(v_x_2597_, 0);
v_value_2599_ = lean_ctor_get(v_x_2597_, 1);
v_tail_2600_ = lean_ctor_get(v_x_2597_, 2);
v_isSharedCheck_2623_ = !lean_is_exclusive(v_x_2597_);
if (v_isSharedCheck_2623_ == 0)
{
v___x_2602_ = v_x_2597_;
v_isShared_2603_ = v_isSharedCheck_2623_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_tail_2600_);
lean_inc(v_value_2599_);
lean_inc(v_key_2598_);
lean_dec(v_x_2597_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2623_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2604_; uint64_t v___x_2605_; uint64_t v___x_2606_; uint64_t v___x_2607_; uint64_t v_fold_2608_; uint64_t v___x_2609_; uint64_t v___x_2610_; uint64_t v___x_2611_; size_t v___x_2612_; size_t v___x_2613_; size_t v___x_2614_; size_t v___x_2615_; size_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2604_ = lean_array_get_size(v_x_2596_);
v___x_2605_ = l_Lean_Lsp_instHashableRange_hash(v_key_2598_);
v___x_2606_ = 32ULL;
v___x_2607_ = lean_uint64_shift_right(v___x_2605_, v___x_2606_);
v_fold_2608_ = lean_uint64_xor(v___x_2605_, v___x_2607_);
v___x_2609_ = 16ULL;
v___x_2610_ = lean_uint64_shift_right(v_fold_2608_, v___x_2609_);
v___x_2611_ = lean_uint64_xor(v_fold_2608_, v___x_2610_);
v___x_2612_ = lean_uint64_to_usize(v___x_2611_);
v___x_2613_ = lean_usize_of_nat(v___x_2604_);
v___x_2614_ = ((size_t)1ULL);
v___x_2615_ = lean_usize_sub(v___x_2613_, v___x_2614_);
v___x_2616_ = lean_usize_land(v___x_2612_, v___x_2615_);
v___x_2617_ = lean_array_uget_borrowed(v_x_2596_, v___x_2616_);
lean_inc(v___x_2617_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 2, v___x_2617_);
v___x_2619_ = v___x_2602_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2622_; 
v_reuseFailAlloc_2622_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2622_, 0, v_key_2598_);
lean_ctor_set(v_reuseFailAlloc_2622_, 1, v_value_2599_);
lean_ctor_set(v_reuseFailAlloc_2622_, 2, v___x_2617_);
v___x_2619_ = v_reuseFailAlloc_2622_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2620_; 
v___x_2620_ = lean_array_uset(v_x_2596_, v___x_2616_, v___x_2619_);
v_x_2596_ = v___x_2620_;
v_x_2597_ = v_tail_2600_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2624_, lean_object* v_source_2625_, lean_object* v_target_2626_){
_start:
{
lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = lean_array_get_size(v_source_2625_);
v___x_2628_ = lean_nat_dec_lt(v_i_2624_, v___x_2627_);
if (v___x_2628_ == 0)
{
lean_dec_ref(v_source_2625_);
lean_dec(v_i_2624_);
return v_target_2626_;
}
else
{
lean_object* v_es_2629_; lean_object* v___x_2630_; lean_object* v_source_2631_; lean_object* v_target_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v_es_2629_ = lean_array_fget(v_source_2625_, v_i_2624_);
v___x_2630_ = lean_box(0);
v_source_2631_ = lean_array_fset(v_source_2625_, v_i_2624_, v___x_2630_);
v_target_2632_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_2626_, v_es_2629_);
v___x_2633_ = lean_unsigned_to_nat(1u);
v___x_2634_ = lean_nat_add(v_i_2624_, v___x_2633_);
lean_dec(v_i_2624_);
v_i_2624_ = v___x_2634_;
v_source_2625_ = v_source_2631_;
v_target_2626_ = v_target_2632_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_2636_){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v_nbuckets_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2637_ = lean_array_get_size(v_data_2636_);
v___x_2638_ = lean_unsigned_to_nat(2u);
v_nbuckets_2639_ = lean_nat_mul(v___x_2637_, v___x_2638_);
v___x_2640_ = lean_unsigned_to_nat(0u);
v___x_2641_ = lean_box(0);
v___x_2642_ = lean_mk_array(v_nbuckets_2639_, v___x_2641_);
v___x_2643_ = lean_array_propagate_mark(v_data_2636_, v___x_2642_);
v___x_2644_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_2640_, v_data_2636_, v___x_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_2645_, lean_object* v_x_2646_){
_start:
{
if (lean_obj_tag(v_x_2646_) == 0)
{
uint8_t v___x_2647_; 
v___x_2647_ = 0;
return v___x_2647_;
}
else
{
lean_object* v_key_2648_; lean_object* v_tail_2649_; uint8_t v___x_2650_; 
v_key_2648_ = lean_ctor_get(v_x_2646_, 0);
v_tail_2649_ = lean_ctor_get(v_x_2646_, 2);
v___x_2650_ = l_Lean_Lsp_instBEqRange_beq(v_key_2648_, v_a_2645_);
if (v___x_2650_ == 0)
{
v_x_2646_ = v_tail_2649_;
goto _start;
}
else
{
return v___x_2650_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_2652_, lean_object* v_x_2653_){
_start:
{
uint8_t v_res_2654_; lean_object* v_r_2655_; 
v_res_2654_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2652_, v_x_2653_);
lean_dec(v_x_2653_);
lean_dec_ref(v_a_2652_);
v_r_2655_ = lean_box(v_res_2654_);
return v_r_2655_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_2656_, lean_object* v_a_2657_, lean_object* v_b_2658_){
_start:
{
lean_object* v_size_2659_; lean_object* v_buckets_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2703_; 
v_size_2659_ = lean_ctor_get(v_m_2656_, 0);
v_buckets_2660_ = lean_ctor_get(v_m_2656_, 1);
v_isSharedCheck_2703_ = !lean_is_exclusive(v_m_2656_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2662_ = v_m_2656_;
v_isShared_2663_ = v_isSharedCheck_2703_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_buckets_2660_);
lean_inc(v_size_2659_);
lean_dec(v_m_2656_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2703_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2664_; uint64_t v___x_2665_; uint64_t v___x_2666_; uint64_t v___x_2667_; uint64_t v_fold_2668_; uint64_t v___x_2669_; uint64_t v___x_2670_; uint64_t v___x_2671_; size_t v___x_2672_; size_t v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; size_t v___x_2676_; lean_object* v_bkt_2677_; uint8_t v___x_2678_; 
v___x_2664_ = lean_array_get_size(v_buckets_2660_);
v___x_2665_ = l_Lean_Lsp_instHashableRange_hash(v_a_2657_);
v___x_2666_ = 32ULL;
v___x_2667_ = lean_uint64_shift_right(v___x_2665_, v___x_2666_);
v_fold_2668_ = lean_uint64_xor(v___x_2665_, v___x_2667_);
v___x_2669_ = 16ULL;
v___x_2670_ = lean_uint64_shift_right(v_fold_2668_, v___x_2669_);
v___x_2671_ = lean_uint64_xor(v_fold_2668_, v___x_2670_);
v___x_2672_ = lean_uint64_to_usize(v___x_2671_);
v___x_2673_ = lean_usize_of_nat(v___x_2664_);
v___x_2674_ = ((size_t)1ULL);
v___x_2675_ = lean_usize_sub(v___x_2673_, v___x_2674_);
v___x_2676_ = lean_usize_land(v___x_2672_, v___x_2675_);
v_bkt_2677_ = lean_array_uget_borrowed(v_buckets_2660_, v___x_2676_);
v___x_2678_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2657_, v_bkt_2677_);
if (v___x_2678_ == 0)
{
lean_object* v___x_2679_; lean_object* v_size_x27_2680_; lean_object* v___x_2681_; lean_object* v_buckets_x27_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; uint8_t v___x_2688_; 
v___x_2679_ = lean_unsigned_to_nat(1u);
v_size_x27_2680_ = lean_nat_add(v_size_2659_, v___x_2679_);
lean_dec(v_size_2659_);
lean_inc(v_bkt_2677_);
v___x_2681_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2681_, 0, v_a_2657_);
lean_ctor_set(v___x_2681_, 1, v_b_2658_);
lean_ctor_set(v___x_2681_, 2, v_bkt_2677_);
v_buckets_x27_2682_ = lean_array_uset(v_buckets_2660_, v___x_2676_, v___x_2681_);
v___x_2683_ = lean_unsigned_to_nat(4u);
v___x_2684_ = lean_nat_mul(v_size_x27_2680_, v___x_2683_);
v___x_2685_ = lean_unsigned_to_nat(3u);
v___x_2686_ = lean_nat_div(v___x_2684_, v___x_2685_);
lean_dec(v___x_2684_);
v___x_2687_ = lean_array_get_size(v_buckets_x27_2682_);
v___x_2688_ = lean_nat_dec_le(v___x_2686_, v___x_2687_);
lean_dec(v___x_2686_);
if (v___x_2688_ == 0)
{
lean_object* v_val_2689_; lean_object* v___x_2691_; 
v_val_2689_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_2682_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 1, v_val_2689_);
lean_ctor_set(v___x_2662_, 0, v_size_x27_2680_);
v___x_2691_ = v___x_2662_;
goto v_reusejp_2690_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_size_x27_2680_);
lean_ctor_set(v_reuseFailAlloc_2692_, 1, v_val_2689_);
v___x_2691_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2690_;
}
v_reusejp_2690_:
{
return v___x_2691_;
}
}
else
{
lean_object* v___x_2694_; 
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 1, v_buckets_x27_2682_);
lean_ctor_set(v___x_2662_, 0, v_size_x27_2680_);
v___x_2694_ = v___x_2662_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v_size_x27_2680_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v_buckets_x27_2682_);
v___x_2694_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
return v___x_2694_;
}
}
}
else
{
lean_object* v___x_2696_; lean_object* v_buckets_x27_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2701_; 
lean_inc(v_bkt_2677_);
v___x_2696_ = lean_box(0);
v_buckets_x27_2697_ = lean_array_uset(v_buckets_2660_, v___x_2676_, v___x_2696_);
v___x_2698_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2657_, v_b_2658_, v_bkt_2677_);
v___x_2699_ = lean_array_uset(v_buckets_x27_2697_, v___x_2676_, v___x_2698_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 1, v___x_2699_);
v___x_2701_ = v___x_2662_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_size_2659_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v___x_2699_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_2704_, size_t v_sz_2705_, size_t v_i_2706_, lean_object* v_b_2707_){
_start:
{
lean_object* v_a_2709_; uint8_t v___x_2713_; 
v___x_2713_ = lean_usize_dec_lt(v_i_2706_, v_sz_2705_);
if (v___x_2713_ == 0)
{
return v_b_2707_;
}
else
{
lean_object* v_a_2714_; uint8_t v_isBinder_2715_; 
v_a_2714_ = lean_array_uget_borrowed(v_as_2704_, v_i_2706_);
v_isBinder_2715_ = lean_ctor_get_uint8(v_a_2714_, sizeof(void*)*6);
if (v_isBinder_2715_ == 1)
{
lean_object* v_ident_2716_; lean_object* v_range_2717_; lean_object* v___x_2718_; 
v_ident_2716_ = lean_ctor_get(v_a_2714_, 0);
v_range_2717_ = lean_ctor_get(v_a_2714_, 2);
lean_inc_ref(v_ident_2716_);
lean_inc_ref(v_range_2717_);
v___x_2718_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_2707_, v_range_2717_, v_ident_2716_);
v_a_2709_ = v___x_2718_;
goto v___jp_2708_;
}
else
{
v_a_2709_ = v_b_2707_;
goto v___jp_2708_;
}
}
v___jp_2708_:
{
size_t v___x_2710_; size_t v___x_2711_; 
v___x_2710_ = ((size_t)1ULL);
v___x_2711_ = lean_usize_add(v_i_2706_, v___x_2710_);
v_i_2706_ = v___x_2711_;
v_b_2707_ = v_a_2709_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_2719_, lean_object* v_sz_2720_, lean_object* v_i_2721_, lean_object* v_b_2722_){
_start:
{
size_t v_sz_boxed_2723_; size_t v_i_boxed_2724_; lean_object* v_res_2725_; 
v_sz_boxed_2723_ = lean_unbox_usize(v_sz_2720_);
lean_dec(v_sz_2720_);
v_i_boxed_2724_ = lean_unbox_usize(v_i_2721_);
lean_dec(v_i_2721_);
v_res_2725_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_2719_, v_sz_boxed_2723_, v_i_boxed_2724_, v_b_2722_);
lean_dec_ref(v_as_2719_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_2726_, lean_object* v_as_2727_, size_t v_sz_2728_, size_t v_i_2729_, lean_object* v_b_2730_){
_start:
{
lean_object* v_a_2732_; uint8_t v___x_2736_; 
v___x_2736_ = lean_usize_dec_lt(v_i_2729_, v_sz_2728_);
if (v___x_2736_ == 0)
{
return v_b_2730_;
}
else
{
lean_object* v_a_2737_; lean_object* v_ident_2738_; lean_object* v_range_2739_; lean_object* v_stx_2740_; lean_object* v_ci_2741_; lean_object* v_info_2742_; uint8_t v_isBinder_2743_; uint8_t v___x_2744_; 
v_a_2737_ = lean_array_uget(v_as_2727_, v_i_2729_);
v_ident_2738_ = lean_ctor_get(v_a_2737_, 0);
v_range_2739_ = lean_ctor_get(v_a_2737_, 2);
v_stx_2740_ = lean_ctor_get(v_a_2737_, 3);
v_ci_2741_ = lean_ctor_get(v_a_2737_, 4);
v_info_2742_ = lean_ctor_get(v_a_2737_, 5);
v_isBinder_2743_ = lean_ctor_get_uint8(v_a_2737_, sizeof(void*)*6);
v___x_2744_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_2726_, v_ident_2738_);
if (v___x_2744_ == 0)
{
lean_object* v___x_2745_; 
v___x_2745_ = lean_array_push(v_b_2730_, v_a_2737_);
v_a_2732_ = v___x_2745_;
goto v___jp_2731_;
}
else
{
lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2757_; 
lean_inc_ref(v_info_2742_);
lean_inc_ref(v_ci_2741_);
lean_inc(v_stx_2740_);
lean_inc_ref(v_range_2739_);
lean_inc_ref(v_ident_2738_);
v_isSharedCheck_2757_ = !lean_is_exclusive(v_a_2737_);
if (v_isSharedCheck_2757_ == 0)
{
lean_object* v_unused_2758_; lean_object* v_unused_2759_; lean_object* v_unused_2760_; lean_object* v_unused_2761_; lean_object* v_unused_2762_; lean_object* v_unused_2763_; 
v_unused_2758_ = lean_ctor_get(v_a_2737_, 5);
lean_dec(v_unused_2758_);
v_unused_2759_ = lean_ctor_get(v_a_2737_, 4);
lean_dec(v_unused_2759_);
v_unused_2760_ = lean_ctor_get(v_a_2737_, 3);
lean_dec(v_unused_2760_);
v_unused_2761_ = lean_ctor_get(v_a_2737_, 2);
lean_dec(v_unused_2761_);
v_unused_2762_ = lean_ctor_get(v_a_2737_, 1);
lean_dec(v_unused_2762_);
v_unused_2763_ = lean_ctor_get(v_a_2737_, 0);
lean_dec(v_unused_2763_);
v___x_2747_ = v_a_2737_;
v_isShared_2748_ = v_isSharedCheck_2757_;
goto v_resetjp_2746_;
}
else
{
lean_dec(v_a_2737_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2757_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2754_; 
lean_inc_ref(v_ident_2738_);
v___x_2749_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_2726_, v_ident_2738_);
v___x_2750_ = lean_unsigned_to_nat(1u);
v___x_2751_ = lean_mk_empty_array_with_capacity(v___x_2750_);
v___x_2752_ = lean_array_push(v___x_2751_, v_ident_2738_);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 1, v___x_2752_);
lean_ctor_set(v___x_2747_, 0, v___x_2749_);
v___x_2754_ = v___x_2747_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2756_, 2, v_range_2739_);
lean_ctor_set(v_reuseFailAlloc_2756_, 3, v_stx_2740_);
lean_ctor_set(v_reuseFailAlloc_2756_, 4, v_ci_2741_);
lean_ctor_set(v_reuseFailAlloc_2756_, 5, v_info_2742_);
lean_ctor_set_uint8(v_reuseFailAlloc_2756_, sizeof(void*)*6, v_isBinder_2743_);
v___x_2754_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
lean_object* v___x_2755_; 
v___x_2755_ = lean_array_push(v_b_2730_, v___x_2754_);
v_a_2732_ = v___x_2755_;
goto v___jp_2731_;
}
}
}
}
v___jp_2731_:
{
size_t v___x_2733_; size_t v___x_2734_; 
v___x_2733_ = ((size_t)1ULL);
v___x_2734_ = lean_usize_add(v_i_2729_, v___x_2733_);
v_i_2729_ = v___x_2734_;
v_b_2730_ = v_a_2732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_2764_, lean_object* v_as_2765_, lean_object* v_sz_2766_, lean_object* v_i_2767_, lean_object* v_b_2768_){
_start:
{
size_t v_sz_boxed_2769_; size_t v_i_boxed_2770_; lean_object* v_res_2771_; 
v_sz_boxed_2769_ = lean_unbox_usize(v_sz_2766_);
lean_dec(v_sz_2766_);
v_i_boxed_2770_ = lean_unbox_usize(v_i_2767_);
lean_dec(v_i_2767_);
v_res_2771_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_2764_, v_as_2765_, v_sz_boxed_2769_, v_i_boxed_2770_, v_b_2768_);
lean_dec_ref(v_as_2765_);
lean_dec_ref(v___x_2764_);
return v_res_2771_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2772_ = lean_box(0);
v___x_2773_ = lean_unsigned_to_nat(16u);
v___x_2774_ = lean_mk_array(v___x_2773_, v___x_2772_);
return v___x_2774_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v_posMap_2777_; 
v___x_2775_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_2776_ = lean_unsigned_to_nat(0u);
v_posMap_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_2777_, 0, v___x_2776_);
lean_ctor_set(v_posMap_2777_, 1, v___x_2775_);
return v_posMap_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_2778_, lean_object* v_refs_2779_){
_start:
{
lean_object* v_posMap_2780_; size_t v_sz_2781_; size_t v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; 
v_posMap_2780_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_2781_ = lean_array_size(v_refs_2779_);
v___x_2782_ = ((size_t)0ULL);
v___x_2783_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_2779_, v_sz_2781_, v___x_2782_, v_posMap_2780_);
v___x_2784_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_2778_, v_refs_2779_, v___x_2783_);
lean_dec_ref(v___x_2783_);
v___x_2785_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_2784_);
lean_dec_ref(v___x_2784_);
v___x_2786_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_2787_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_2785_, v_refs_2779_, v_sz_2781_, v___x_2782_, v___x_2786_);
lean_dec_ref(v___x_2785_);
return v___x_2787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_2788_, lean_object* v_refs_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Lean_Server_combineIdents(v_trees_2788_, v_refs_2789_);
lean_dec_ref(v_refs_2789_);
lean_dec_ref(v_trees_2788_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_2791_, lean_object* v_m_2792_, lean_object* v_a_2793_, lean_object* v_b_2794_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_2792_, v_a_2793_, v_b_2794_);
return v___x_2795_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_2796_, lean_object* v_a_2797_, lean_object* v_x_2798_){
_start:
{
uint8_t v___x_2799_; 
v___x_2799_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2797_, v_x_2798_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2800_, lean_object* v_a_2801_, lean_object* v_x_2802_){
_start:
{
uint8_t v_res_2803_; lean_object* v_r_2804_; 
v_res_2803_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_2800_, v_a_2801_, v_x_2802_);
lean_dec(v_x_2802_);
lean_dec_ref(v_a_2801_);
v_r_2804_ = lean_box(v_res_2803_);
return v_r_2804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_2805_, lean_object* v_data_2806_){
_start:
{
lean_object* v___x_2807_; 
v___x_2807_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_2806_);
return v___x_2807_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_2808_, lean_object* v_a_2809_, lean_object* v_b_2810_, lean_object* v_x_2811_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2809_, v_b_2810_, v_x_2811_);
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2813_, lean_object* v_i_2814_, lean_object* v_source_2815_, lean_object* v_target_2816_){
_start:
{
lean_object* v___x_2817_; 
v___x_2817_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_2814_, v_source_2815_, v_target_2816_);
return v___x_2817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_2818_, lean_object* v_x_2819_, lean_object* v_x_2820_){
_start:
{
lean_object* v___x_2821_; 
v___x_2821_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_2819_, v_x_2820_);
return v___x_2821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object* v_hi_2822_, lean_object* v_pivot_2823_, lean_object* v_as_2824_, lean_object* v_i_2825_, lean_object* v_k_2826_){
_start:
{
uint8_t v___x_2831_; 
v___x_2831_ = lean_nat_dec_lt(v_k_2826_, v_hi_2822_);
if (v___x_2831_ == 0)
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
lean_dec(v_k_2826_);
v___x_2832_ = lean_array_fswap(v_as_2824_, v_i_2825_, v_hi_2822_);
v___x_2833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2833_, 0, v_i_2825_);
lean_ctor_set(v___x_2833_, 1, v___x_2832_);
return v___x_2833_;
}
else
{
lean_object* v___x_2834_; lean_object* v_range_2835_; lean_object* v_range_2836_; uint8_t v___x_2837_; 
v___x_2834_ = lean_array_fget_borrowed(v_as_2824_, v_k_2826_);
v_range_2835_ = lean_ctor_get(v___x_2834_, 2);
v_range_2836_ = lean_ctor_get(v_pivot_2823_, 2);
v___x_2837_ = l_Lean_Lsp_instOrdRange_ord(v_range_2835_, v_range_2836_);
if (v___x_2837_ == 0)
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
v___x_2838_ = lean_array_fswap(v_as_2824_, v_i_2825_, v_k_2826_);
v___x_2839_ = lean_unsigned_to_nat(1u);
v___x_2840_ = lean_nat_add(v_i_2825_, v___x_2839_);
lean_dec(v_i_2825_);
v___x_2841_ = lean_nat_add(v_k_2826_, v___x_2839_);
lean_dec(v_k_2826_);
v_as_2824_ = v___x_2838_;
v_i_2825_ = v___x_2840_;
v_k_2826_ = v___x_2841_;
goto _start;
}
else
{
goto v___jp_2827_;
}
}
v___jp_2827_:
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = lean_unsigned_to_nat(1u);
v___x_2829_ = lean_nat_add(v_k_2826_, v___x_2828_);
lean_dec(v_k_2826_);
v_k_2826_ = v___x_2829_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object* v_hi_2843_, lean_object* v_pivot_2844_, lean_object* v_as_2845_, lean_object* v_i_2846_, lean_object* v_k_2847_){
_start:
{
lean_object* v_res_2848_; 
v_res_2848_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_2843_, v_pivot_2844_, v_as_2845_, v_i_2846_, v_k_2847_);
lean_dec_ref(v_pivot_2844_);
lean_dec(v_hi_2843_);
return v_res_2848_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_2849_, lean_object* v_x1_2850_, lean_object* v_x2_2851_){
_start:
{
lean_object* v_range_2852_; lean_object* v_range_2853_; uint8_t v___x_2854_; 
v_range_2852_ = lean_ctor_get(v_x1_2850_, 2);
v_range_2853_ = lean_ctor_get(v_x2_2851_, 2);
v___x_2854_ = l_Lean_Lsp_instOrdRange_ord(v_range_2852_, v_range_2853_);
if (v___x_2854_ == 0)
{
return v___x_2849_;
}
else
{
uint8_t v___x_2855_; 
v___x_2855_ = 0;
return v___x_2855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_2856_, lean_object* v_x1_2857_, lean_object* v_x2_2858_){
_start:
{
uint8_t v___x_2172__boxed_2859_; uint8_t v_res_2860_; lean_object* v_r_2861_; 
v___x_2172__boxed_2859_ = lean_unbox(v___x_2856_);
v_res_2860_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2172__boxed_2859_, v_x1_2857_, v_x2_2858_);
lean_dec_ref(v_x2_2858_);
lean_dec_ref(v_x1_2857_);
v_r_2861_ = lean_box(v_res_2860_);
return v_r_2861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_n_2862_, lean_object* v_as_2863_, lean_object* v_lo_2864_, lean_object* v_hi_2865_){
_start:
{
lean_object* v___y_2867_; uint8_t v___x_2877_; 
v___x_2877_ = lean_nat_dec_lt(v_lo_2864_, v_hi_2865_);
if (v___x_2877_ == 0)
{
lean_dec(v_lo_2864_);
return v_as_2863_;
}
else
{
lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v_mid_2880_; lean_object* v___y_2882_; lean_object* v___y_2888_; lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v___x_2895_; 
v___x_2878_ = lean_nat_add(v_lo_2864_, v_hi_2865_);
v___x_2879_ = lean_unsigned_to_nat(1u);
v_mid_2880_ = lean_nat_shiftr(v___x_2878_, v___x_2879_);
lean_dec(v___x_2878_);
v___x_2893_ = lean_array_fget_borrowed(v_as_2863_, v_mid_2880_);
v___x_2894_ = lean_array_fget_borrowed(v_as_2863_, v_lo_2864_);
v___x_2895_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2877_, v___x_2893_, v___x_2894_);
if (v___x_2895_ == 0)
{
v___y_2888_ = v_as_2863_;
goto v___jp_2887_;
}
else
{
lean_object* v___x_2896_; 
v___x_2896_ = lean_array_fswap(v_as_2863_, v_lo_2864_, v_mid_2880_);
v___y_2888_ = v___x_2896_;
goto v___jp_2887_;
}
v___jp_2881_:
{
lean_object* v___x_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; 
v___x_2883_ = lean_array_fget_borrowed(v___y_2882_, v_mid_2880_);
v___x_2884_ = lean_array_fget_borrowed(v___y_2882_, v_hi_2865_);
v___x_2885_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2877_, v___x_2883_, v___x_2884_);
if (v___x_2885_ == 0)
{
lean_dec(v_mid_2880_);
v___y_2867_ = v___y_2882_;
goto v___jp_2866_;
}
else
{
lean_object* v___x_2886_; 
v___x_2886_ = lean_array_fswap(v___y_2882_, v_mid_2880_, v_hi_2865_);
lean_dec(v_mid_2880_);
v___y_2867_ = v___x_2886_;
goto v___jp_2866_;
}
}
v___jp_2887_:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; 
v___x_2889_ = lean_array_fget_borrowed(v___y_2888_, v_hi_2865_);
v___x_2890_ = lean_array_fget_borrowed(v___y_2888_, v_lo_2864_);
v___x_2891_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2877_, v___x_2889_, v___x_2890_);
if (v___x_2891_ == 0)
{
v___y_2882_ = v___y_2888_;
goto v___jp_2881_;
}
else
{
lean_object* v___x_2892_; 
v___x_2892_ = lean_array_fswap(v___y_2888_, v_lo_2864_, v_hi_2865_);
v___y_2882_ = v___x_2892_;
goto v___jp_2881_;
}
}
}
v___jp_2866_:
{
lean_object* v_pivot_2868_; lean_object* v___x_2869_; lean_object* v_fst_2870_; lean_object* v_snd_2871_; uint8_t v___x_2872_; 
v_pivot_2868_ = lean_array_fget(v___y_2867_, v_hi_2865_);
lean_inc_n(v_lo_2864_, 2);
v___x_2869_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_2865_, v_pivot_2868_, v___y_2867_, v_lo_2864_, v_lo_2864_);
lean_dec(v_pivot_2868_);
v_fst_2870_ = lean_ctor_get(v___x_2869_, 0);
lean_inc(v_fst_2870_);
v_snd_2871_ = lean_ctor_get(v___x_2869_, 1);
lean_inc(v_snd_2871_);
lean_dec_ref(v___x_2869_);
v___x_2872_ = lean_nat_dec_le(v_hi_2865_, v_fst_2870_);
if (v___x_2872_ == 0)
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2873_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_2862_, v_snd_2871_, v_lo_2864_, v_fst_2870_);
v___x_2874_ = lean_unsigned_to_nat(1u);
v___x_2875_ = lean_nat_add(v_fst_2870_, v___x_2874_);
lean_dec(v_fst_2870_);
v_as_2863_ = v___x_2873_;
v_lo_2864_ = v___x_2875_;
goto _start;
}
else
{
lean_dec(v_fst_2870_);
lean_dec(v_lo_2864_);
return v_snd_2871_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_n_2897_, lean_object* v_as_2898_, lean_object* v_lo_2899_, lean_object* v_hi_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_2897_, v_as_2898_, v_lo_2899_, v_hi_2900_);
lean_dec(v_hi_2900_);
lean_dec(v_n_2897_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object* v_x_2902_, lean_object* v_x_2903_){
_start:
{
if (lean_obj_tag(v_x_2903_) == 0)
{
return v_x_2902_;
}
else
{
lean_object* v_key_2904_; lean_object* v_snd_2905_; lean_object* v_value_2906_; lean_object* v_tail_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2947_; 
v_key_2904_ = lean_ctor_get(v_x_2903_, 0);
lean_inc(v_key_2904_);
v_snd_2905_ = lean_ctor_get(v_key_2904_, 1);
v_value_2906_ = lean_ctor_get(v_x_2903_, 1);
v_tail_2907_ = lean_ctor_get(v_x_2903_, 2);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_x_2903_);
if (v_isSharedCheck_2947_ == 0)
{
lean_object* v_unused_2948_; 
v_unused_2948_ = lean_ctor_get(v_x_2903_, 0);
lean_dec(v_unused_2948_);
v___x_2909_ = v_x_2903_;
v_isShared_2910_ = v_isSharedCheck_2947_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_tail_2907_);
lean_inc(v_value_2906_);
lean_dec(v_x_2903_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2947_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v_fst_2911_; lean_object* v_fst_2912_; lean_object* v_snd_2913_; lean_object* v___x_2914_; uint64_t v___x_2915_; uint64_t v___y_2917_; uint64_t v___y_2939_; 
v_fst_2911_ = lean_ctor_get(v_key_2904_, 0);
v_fst_2912_ = lean_ctor_get(v_snd_2905_, 0);
v_snd_2913_ = lean_ctor_get(v_snd_2905_, 1);
v___x_2914_ = lean_array_get_size(v_x_2902_);
v___x_2915_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_2911_);
if (lean_obj_tag(v_fst_2912_) == 0)
{
uint64_t v___x_2942_; 
v___x_2942_ = 11ULL;
v___y_2917_ = v___x_2942_;
goto v___jp_2916_;
}
else
{
lean_object* v_val_2943_; uint8_t v___x_2944_; 
v_val_2943_ = lean_ctor_get(v_fst_2912_, 0);
v___x_2944_ = lean_unbox(v_val_2943_);
if (v___x_2944_ == 0)
{
uint64_t v___x_2945_; 
v___x_2945_ = 13ULL;
v___y_2939_ = v___x_2945_;
goto v___jp_2938_;
}
else
{
uint64_t v___x_2946_; 
v___x_2946_ = 11ULL;
v___y_2939_ = v___x_2946_;
goto v___jp_2938_;
}
}
v___jp_2916_:
{
uint64_t v___x_2918_; uint64_t v___x_2919_; uint64_t v___x_2920_; uint64_t v___x_2921_; uint64_t v___x_2922_; uint64_t v_fold_2923_; uint64_t v___x_2924_; uint64_t v___x_2925_; uint64_t v___x_2926_; size_t v___x_2927_; size_t v___x_2928_; size_t v___x_2929_; size_t v___x_2930_; size_t v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2934_; 
v___x_2918_ = l_Lean_Lsp_instHashableRange_hash(v_snd_2913_);
v___x_2919_ = lean_uint64_mix_hash(v___y_2917_, v___x_2918_);
v___x_2920_ = lean_uint64_mix_hash(v___x_2915_, v___x_2919_);
v___x_2921_ = 32ULL;
v___x_2922_ = lean_uint64_shift_right(v___x_2920_, v___x_2921_);
v_fold_2923_ = lean_uint64_xor(v___x_2920_, v___x_2922_);
v___x_2924_ = 16ULL;
v___x_2925_ = lean_uint64_shift_right(v_fold_2923_, v___x_2924_);
v___x_2926_ = lean_uint64_xor(v_fold_2923_, v___x_2925_);
v___x_2927_ = lean_uint64_to_usize(v___x_2926_);
v___x_2928_ = lean_usize_of_nat(v___x_2914_);
v___x_2929_ = ((size_t)1ULL);
v___x_2930_ = lean_usize_sub(v___x_2928_, v___x_2929_);
v___x_2931_ = lean_usize_land(v___x_2927_, v___x_2930_);
v___x_2932_ = lean_array_uget_borrowed(v_x_2902_, v___x_2931_);
lean_inc(v___x_2932_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 2, v___x_2932_);
v___x_2934_ = v___x_2909_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v_key_2904_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v_value_2906_);
lean_ctor_set(v_reuseFailAlloc_2937_, 2, v___x_2932_);
v___x_2934_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_array_uset(v_x_2902_, v___x_2931_, v___x_2934_);
v_x_2902_ = v___x_2935_;
v_x_2903_ = v_tail_2907_;
goto _start;
}
}
v___jp_2938_:
{
uint64_t v___x_2940_; uint64_t v___x_2941_; 
v___x_2940_ = 13ULL;
v___x_2941_ = lean_uint64_mix_hash(v___y_2939_, v___x_2940_);
v___y_2917_ = v___x_2941_;
goto v___jp_2916_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object* v_i_2949_, lean_object* v_source_2950_, lean_object* v_target_2951_){
_start:
{
lean_object* v___x_2952_; uint8_t v___x_2953_; 
v___x_2952_ = lean_array_get_size(v_source_2950_);
v___x_2953_ = lean_nat_dec_lt(v_i_2949_, v___x_2952_);
if (v___x_2953_ == 0)
{
lean_dec_ref(v_source_2950_);
lean_dec(v_i_2949_);
return v_target_2951_;
}
else
{
lean_object* v_es_2954_; lean_object* v___x_2955_; lean_object* v_source_2956_; lean_object* v_target_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; 
v_es_2954_ = lean_array_fget(v_source_2950_, v_i_2949_);
v___x_2955_ = lean_box(0);
v_source_2956_ = lean_array_fset(v_source_2950_, v_i_2949_, v___x_2955_);
v_target_2957_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_target_2951_, v_es_2954_);
v___x_2958_ = lean_unsigned_to_nat(1u);
v___x_2959_ = lean_nat_add(v_i_2949_, v___x_2958_);
lean_dec(v_i_2949_);
v_i_2949_ = v___x_2959_;
v_source_2950_ = v_source_2956_;
v_target_2951_ = v_target_2957_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object* v_data_2961_){
_start:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v_nbuckets_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___x_2962_ = lean_array_get_size(v_data_2961_);
v___x_2963_ = lean_unsigned_to_nat(2u);
v_nbuckets_2964_ = lean_nat_mul(v___x_2962_, v___x_2963_);
v___x_2965_ = lean_unsigned_to_nat(0u);
v___x_2966_ = lean_box(0);
v___x_2967_ = lean_mk_array(v_nbuckets_2964_, v___x_2966_);
v___x_2968_ = lean_array_propagate_mark(v_data_2961_, v___x_2967_);
v___x_2969_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v___x_2965_, v_data_2961_, v___x_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object* v_x_2970_, lean_object* v_x_2971_){
_start:
{
if (lean_obj_tag(v_x_2970_) == 0)
{
if (lean_obj_tag(v_x_2971_) == 0)
{
uint8_t v___x_2972_; 
v___x_2972_ = 1;
return v___x_2972_;
}
else
{
uint8_t v___x_2973_; 
v___x_2973_ = 0;
return v___x_2973_;
}
}
else
{
if (lean_obj_tag(v_x_2971_) == 0)
{
uint8_t v___x_2974_; 
v___x_2974_ = 0;
return v___x_2974_;
}
else
{
lean_object* v_val_2975_; uint8_t v___x_2976_; 
v_val_2975_ = lean_ctor_get(v_x_2971_, 0);
v___x_2976_ = lean_unbox(v_val_2975_);
if (v___x_2976_ == 0)
{
lean_object* v_val_2977_; uint8_t v___x_2978_; 
v_val_2977_ = lean_ctor_get(v_x_2970_, 0);
v___x_2978_ = lean_unbox(v_val_2977_);
if (v___x_2978_ == 0)
{
uint8_t v___x_2979_; 
v___x_2979_ = 1;
return v___x_2979_;
}
else
{
uint8_t v___x_2980_; 
v___x_2980_ = lean_unbox(v_val_2975_);
return v___x_2980_;
}
}
else
{
lean_object* v_val_2981_; uint8_t v___x_2982_; 
v_val_2981_ = lean_ctor_get(v_x_2970_, 0);
v___x_2982_ = lean_unbox(v_val_2981_);
return v___x_2982_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2983_, lean_object* v_x_2984_){
_start:
{
uint8_t v_res_2985_; lean_object* v_r_2986_; 
v_res_2985_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_x_2983_, v_x_2984_);
lean_dec(v_x_2984_);
lean_dec(v_x_2983_);
v_r_2986_ = lean_box(v_res_2985_);
return v_r_2986_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object* v_a_2987_, lean_object* v_x_2988_){
_start:
{
if (lean_obj_tag(v_x_2988_) == 0)
{
lean_object* v___x_2989_; 
v___x_2989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2989_, 0, v_a_2987_);
return v___x_2989_;
}
else
{
lean_object* v_val_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_3018_; 
v_val_2990_ = lean_ctor_get(v_x_2988_, 0);
v_isSharedCheck_3018_ = !lean_is_exclusive(v_x_2988_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_2992_ = v_x_2988_;
v_isShared_2993_ = v_isSharedCheck_3018_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_val_2990_);
lean_dec(v_x_2988_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_3018_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v_ident_2994_; lean_object* v_aliases_2995_; lean_object* v_range_2996_; lean_object* v_stx_2997_; lean_object* v_ci_2998_; lean_object* v_info_2999_; uint8_t v_isBinder_3000_; lean_object* v_aliases_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3012_; 
v_ident_2994_ = lean_ctor_get(v_val_2990_, 0);
lean_inc_ref(v_ident_2994_);
v_aliases_2995_ = lean_ctor_get(v_val_2990_, 1);
lean_inc_ref(v_aliases_2995_);
v_range_2996_ = lean_ctor_get(v_val_2990_, 2);
lean_inc_ref(v_range_2996_);
v_stx_2997_ = lean_ctor_get(v_val_2990_, 3);
lean_inc(v_stx_2997_);
v_ci_2998_ = lean_ctor_get(v_val_2990_, 4);
lean_inc_ref(v_ci_2998_);
v_info_2999_ = lean_ctor_get(v_val_2990_, 5);
lean_inc_ref(v_info_2999_);
v_isBinder_3000_ = lean_ctor_get_uint8(v_val_2990_, sizeof(void*)*6);
lean_dec(v_val_2990_);
v_aliases_3001_ = lean_ctor_get(v_a_2987_, 1);
v_isSharedCheck_3012_ = !lean_is_exclusive(v_a_2987_);
if (v_isSharedCheck_3012_ == 0)
{
lean_object* v_unused_3013_; lean_object* v_unused_3014_; lean_object* v_unused_3015_; lean_object* v_unused_3016_; lean_object* v_unused_3017_; 
v_unused_3013_ = lean_ctor_get(v_a_2987_, 5);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_a_2987_, 4);
lean_dec(v_unused_3014_);
v_unused_3015_ = lean_ctor_get(v_a_2987_, 3);
lean_dec(v_unused_3015_);
v_unused_3016_ = lean_ctor_get(v_a_2987_, 2);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_a_2987_, 0);
lean_dec(v_unused_3017_);
v___x_3003_ = v_a_2987_;
v_isShared_3004_ = v_isSharedCheck_3012_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_aliases_3001_);
lean_dec(v_a_2987_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3012_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v___x_3005_; lean_object* v___x_3007_; 
v___x_3005_ = l_Array_append___redArg(v_aliases_2995_, v_aliases_3001_);
lean_dec_ref(v_aliases_3001_);
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 5, v_info_2999_);
lean_ctor_set(v___x_3003_, 4, v_ci_2998_);
lean_ctor_set(v___x_3003_, 3, v_stx_2997_);
lean_ctor_set(v___x_3003_, 2, v_range_2996_);
lean_ctor_set(v___x_3003_, 1, v___x_3005_);
lean_ctor_set(v___x_3003_, 0, v_ident_2994_);
v___x_3007_ = v___x_3003_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_ident_2994_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v___x_3005_);
lean_ctor_set(v_reuseFailAlloc_3011_, 2, v_range_2996_);
lean_ctor_set(v_reuseFailAlloc_3011_, 3, v_stx_2997_);
lean_ctor_set(v_reuseFailAlloc_3011_, 4, v_ci_2998_);
lean_ctor_set(v_reuseFailAlloc_3011_, 5, v_info_2999_);
v___x_3007_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
lean_object* v___x_3009_; 
lean_ctor_set_uint8(v___x_3007_, sizeof(void*)*6, v_isBinder_3000_);
if (v_isShared_2993_ == 0)
{
lean_ctor_set(v___x_2992_, 0, v___x_3007_);
v___x_3009_ = v___x_2992_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v___x_3007_);
v___x_3009_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
return v___x_3009_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_x_3021_){
_start:
{
if (lean_obj_tag(v_x_3021_) == 0)
{
lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v_val_3024_; lean_object* v___x_3025_; 
v___x_3022_ = lean_box(0);
v___x_3023_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_3019_, v___x_3022_);
v_val_3024_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_val_3024_);
lean_dec(v___x_3023_);
v___x_3025_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3025_, 0, v_a_3020_);
lean_ctor_set(v___x_3025_, 1, v_val_3024_);
lean_ctor_set(v___x_3025_, 2, v_x_3021_);
return v___x_3025_;
}
else
{
lean_object* v_key_3026_; lean_object* v_value_3027_; lean_object* v_tail_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3052_; 
v_key_3026_ = lean_ctor_get(v_x_3021_, 0);
v_value_3027_ = lean_ctor_get(v_x_3021_, 1);
v_tail_3028_ = lean_ctor_get(v_x_3021_, 2);
v_isSharedCheck_3052_ = !lean_is_exclusive(v_x_3021_);
if (v_isSharedCheck_3052_ == 0)
{
v___x_3030_ = v_x_3021_;
v_isShared_3031_ = v_isSharedCheck_3052_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_tail_3028_);
lean_inc(v_value_3027_);
lean_inc(v_key_3026_);
lean_dec(v_x_3021_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3052_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v_fst_3037_; lean_object* v_snd_3038_; lean_object* v_fst_3039_; lean_object* v_snd_3040_; uint8_t v___x_3041_; 
v_fst_3037_ = lean_ctor_get(v_key_3026_, 0);
v_snd_3038_ = lean_ctor_get(v_key_3026_, 1);
v_fst_3039_ = lean_ctor_get(v_a_3020_, 0);
v_snd_3040_ = lean_ctor_get(v_a_3020_, 1);
v___x_3041_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_3037_, v_fst_3039_);
if (v___x_3041_ == 0)
{
goto v___jp_3032_;
}
else
{
lean_object* v_fst_3042_; lean_object* v_snd_3043_; lean_object* v_fst_3044_; lean_object* v_snd_3045_; uint8_t v___x_3046_; 
v_fst_3042_ = lean_ctor_get(v_snd_3038_, 0);
v_snd_3043_ = lean_ctor_get(v_snd_3038_, 1);
v_fst_3044_ = lean_ctor_get(v_snd_3040_, 0);
v_snd_3045_ = lean_ctor_get(v_snd_3040_, 1);
v___x_3046_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_3042_, v_fst_3044_);
if (v___x_3046_ == 0)
{
goto v___jp_3032_;
}
else
{
uint8_t v___x_3047_; 
v___x_3047_ = l_Lean_Lsp_instBEqRange_beq(v_snd_3043_, v_snd_3045_);
if (v___x_3047_ == 0)
{
goto v___jp_3032_;
}
else
{
lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v_val_3050_; lean_object* v___x_3051_; 
lean_del_object(v___x_3030_);
lean_dec(v_key_3026_);
v___x_3048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3048_, 0, v_value_3027_);
v___x_3049_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_3019_, v___x_3048_);
v_val_3050_ = lean_ctor_get(v___x_3049_, 0);
lean_inc(v_val_3050_);
lean_dec(v___x_3049_);
v___x_3051_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3051_, 0, v_a_3020_);
lean_ctor_set(v___x_3051_, 1, v_val_3050_);
lean_ctor_set(v___x_3051_, 2, v_tail_3028_);
return v___x_3051_;
}
}
}
v___jp_3032_:
{
lean_object* v_tail_3033_; lean_object* v___x_3035_; 
v_tail_3033_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_3019_, v_a_3020_, v_tail_3028_);
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 2, v_tail_3033_);
v___x_3035_ = v___x_3030_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3036_; 
v_reuseFailAlloc_3036_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3036_, 0, v_key_3026_);
lean_ctor_set(v_reuseFailAlloc_3036_, 1, v_value_3027_);
lean_ctor_set(v_reuseFailAlloc_3036_, 2, v_tail_3033_);
v___x_3035_ = v_reuseFailAlloc_3036_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
return v___x_3035_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_a_3053_, lean_object* v_x_3054_){
_start:
{
if (lean_obj_tag(v_x_3054_) == 0)
{
uint8_t v___x_3055_; 
v___x_3055_ = 0;
return v___x_3055_;
}
else
{
lean_object* v_key_3056_; lean_object* v_tail_3057_; lean_object* v_fst_3058_; lean_object* v_snd_3059_; lean_object* v_fst_3060_; lean_object* v_snd_3061_; uint8_t v___x_3062_; 
v_key_3056_ = lean_ctor_get(v_x_3054_, 0);
v_tail_3057_ = lean_ctor_get(v_x_3054_, 2);
v_fst_3058_ = lean_ctor_get(v_key_3056_, 0);
v_snd_3059_ = lean_ctor_get(v_key_3056_, 1);
v_fst_3060_ = lean_ctor_get(v_a_3053_, 0);
v_snd_3061_ = lean_ctor_get(v_a_3053_, 1);
v___x_3062_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_3058_, v_fst_3060_);
if (v___x_3062_ == 0)
{
v_x_3054_ = v_tail_3057_;
goto _start;
}
else
{
lean_object* v_fst_3064_; lean_object* v_snd_3065_; lean_object* v_fst_3066_; lean_object* v_snd_3067_; uint8_t v___x_3068_; 
v_fst_3064_ = lean_ctor_get(v_snd_3059_, 0);
v_snd_3065_ = lean_ctor_get(v_snd_3059_, 1);
v_fst_3066_ = lean_ctor_get(v_snd_3061_, 0);
v_snd_3067_ = lean_ctor_get(v_snd_3061_, 1);
v___x_3068_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_3064_, v_fst_3066_);
if (v___x_3068_ == 0)
{
v_x_3054_ = v_tail_3057_;
goto _start;
}
else
{
uint8_t v___x_3070_; 
v___x_3070_ = l_Lean_Lsp_instBEqRange_beq(v_snd_3065_, v_snd_3067_);
if (v___x_3070_ == 0)
{
v_x_3054_ = v_tail_3057_;
goto _start;
}
else
{
return v___x_3070_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object* v_a_3072_, lean_object* v_x_3073_){
_start:
{
uint8_t v_res_3074_; lean_object* v_r_3075_; 
v_res_3074_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3072_, v_x_3073_);
lean_dec(v_x_3073_);
lean_dec_ref(v_a_3072_);
v_r_3075_ = lean_box(v_res_3074_);
return v_r_3075_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_3076_, lean_object* v_m_3077_, lean_object* v_a_3078_){
_start:
{
lean_object* v___y_3080_; lean_object* v___y_3081_; size_t v___y_3082_; lean_object* v___y_3083_; lean_object* v_snd_3086_; lean_object* v_size_3087_; lean_object* v_buckets_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3147_; 
v_snd_3086_ = lean_ctor_get(v_a_3078_, 1);
v_size_3087_ = lean_ctor_get(v_m_3077_, 0);
v_buckets_3088_ = lean_ctor_get(v_m_3077_, 1);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_m_3077_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3090_ = v_m_3077_;
v_isShared_3091_ = v_isSharedCheck_3147_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_buckets_3088_);
lean_inc(v_size_3087_);
lean_dec(v_m_3077_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3147_;
goto v_resetjp_3089_;
}
v___jp_3079_:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; 
v___x_3084_ = lean_array_uset(v___y_3081_, v___y_3082_, v___y_3080_);
v___x_3085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3085_, 0, v___y_3083_);
lean_ctor_set(v___x_3085_, 1, v___x_3084_);
return v___x_3085_;
}
v_resetjp_3089_:
{
lean_object* v_fst_3092_; lean_object* v_fst_3093_; lean_object* v_snd_3094_; lean_object* v___x_3095_; uint64_t v___x_3096_; uint64_t v___y_3098_; uint64_t v___y_3139_; 
v_fst_3092_ = lean_ctor_get(v_a_3078_, 0);
v_fst_3093_ = lean_ctor_get(v_snd_3086_, 0);
v_snd_3094_ = lean_ctor_get(v_snd_3086_, 1);
v___x_3095_ = lean_array_get_size(v_buckets_3088_);
v___x_3096_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_3092_);
if (lean_obj_tag(v_fst_3093_) == 0)
{
uint64_t v___x_3142_; 
v___x_3142_ = 11ULL;
v___y_3098_ = v___x_3142_;
goto v___jp_3097_;
}
else
{
lean_object* v_val_3143_; uint8_t v___x_3144_; 
v_val_3143_ = lean_ctor_get(v_fst_3093_, 0);
v___x_3144_ = lean_unbox(v_val_3143_);
if (v___x_3144_ == 0)
{
uint64_t v___x_3145_; 
v___x_3145_ = 13ULL;
v___y_3139_ = v___x_3145_;
goto v___jp_3138_;
}
else
{
uint64_t v___x_3146_; 
v___x_3146_ = 11ULL;
v___y_3139_ = v___x_3146_;
goto v___jp_3138_;
}
}
v___jp_3097_:
{
uint64_t v___x_3099_; uint64_t v___x_3100_; uint64_t v___x_3101_; uint64_t v___x_3102_; uint64_t v___x_3103_; uint64_t v_fold_3104_; uint64_t v___x_3105_; uint64_t v___x_3106_; uint64_t v___x_3107_; size_t v___x_3108_; size_t v___x_3109_; size_t v___x_3110_; size_t v___x_3111_; size_t v___x_3112_; lean_object* v_bkt_3113_; uint8_t v___x_3114_; 
v___x_3099_ = l_Lean_Lsp_instHashableRange_hash(v_snd_3094_);
v___x_3100_ = lean_uint64_mix_hash(v___y_3098_, v___x_3099_);
v___x_3101_ = lean_uint64_mix_hash(v___x_3096_, v___x_3100_);
v___x_3102_ = 32ULL;
v___x_3103_ = lean_uint64_shift_right(v___x_3101_, v___x_3102_);
v_fold_3104_ = lean_uint64_xor(v___x_3101_, v___x_3103_);
v___x_3105_ = 16ULL;
v___x_3106_ = lean_uint64_shift_right(v_fold_3104_, v___x_3105_);
v___x_3107_ = lean_uint64_xor(v_fold_3104_, v___x_3106_);
v___x_3108_ = lean_uint64_to_usize(v___x_3107_);
v___x_3109_ = lean_usize_of_nat(v___x_3095_);
v___x_3110_ = ((size_t)1ULL);
v___x_3111_ = lean_usize_sub(v___x_3109_, v___x_3110_);
v___x_3112_ = lean_usize_land(v___x_3108_, v___x_3111_);
v_bkt_3113_ = lean_array_uget_borrowed(v_buckets_3088_, v___x_3112_);
v___x_3114_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3078_, v_bkt_3113_);
if (v___x_3114_ == 0)
{
lean_object* v___x_3115_; lean_object* v_size_x27_3116_; lean_object* v___x_3117_; lean_object* v_buckets_x27_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3115_ = lean_unsigned_to_nat(1u);
v_size_x27_3116_ = lean_nat_add(v_size_3087_, v___x_3115_);
lean_dec(v_size_3087_);
lean_inc(v_bkt_3113_);
v___x_3117_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3117_, 0, v_a_3078_);
lean_ctor_set(v___x_3117_, 1, v_a_3076_);
lean_ctor_set(v___x_3117_, 2, v_bkt_3113_);
v_buckets_x27_3118_ = lean_array_uset(v_buckets_3088_, v___x_3112_, v___x_3117_);
v___x_3119_ = lean_unsigned_to_nat(4u);
v___x_3120_ = lean_nat_mul(v_size_x27_3116_, v___x_3119_);
v___x_3121_ = lean_unsigned_to_nat(3u);
v___x_3122_ = lean_nat_div(v___x_3120_, v___x_3121_);
lean_dec(v___x_3120_);
v___x_3123_ = lean_array_get_size(v_buckets_x27_3118_);
v___x_3124_ = lean_nat_dec_le(v___x_3122_, v___x_3123_);
lean_dec(v___x_3122_);
if (v___x_3124_ == 0)
{
lean_object* v_val_3125_; lean_object* v___x_3127_; 
v_val_3125_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_buckets_x27_3118_);
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v_val_3125_);
lean_ctor_set(v___x_3090_, 0, v_size_x27_3116_);
v___x_3127_ = v___x_3090_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v_size_x27_3116_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_val_3125_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
return v___x_3127_;
}
}
else
{
lean_object* v___x_3130_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v_buckets_x27_3118_);
lean_ctor_set(v___x_3090_, 0, v_size_x27_3116_);
v___x_3130_ = v___x_3090_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v_size_x27_3116_);
lean_ctor_set(v_reuseFailAlloc_3131_, 1, v_buckets_x27_3118_);
v___x_3130_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
return v___x_3130_;
}
}
}
else
{
lean_object* v___x_3132_; lean_object* v_buckets_x27_3133_; lean_object* v_bkt_x27_3134_; uint8_t v___x_3135_; 
lean_inc(v_bkt_3113_);
lean_del_object(v___x_3090_);
v___x_3132_ = lean_box(0);
v_buckets_x27_3133_ = lean_array_uset(v_buckets_3088_, v___x_3112_, v___x_3132_);
lean_inc_ref(v_a_3078_);
v_bkt_x27_3134_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_3076_, v_a_3078_, v_bkt_3113_);
v___x_3135_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3078_, v_bkt_x27_3134_);
lean_dec_ref(v_a_3078_);
if (v___x_3135_ == 0)
{
lean_object* v___x_3136_; lean_object* v___x_3137_; 
v___x_3136_ = lean_unsigned_to_nat(1u);
v___x_3137_ = lean_nat_sub(v_size_3087_, v___x_3136_);
lean_dec(v_size_3087_);
v___y_3080_ = v_bkt_x27_3134_;
v___y_3081_ = v_buckets_x27_3133_;
v___y_3082_ = v___x_3112_;
v___y_3083_ = v___x_3137_;
goto v___jp_3079_;
}
else
{
v___y_3080_ = v_bkt_x27_3134_;
v___y_3081_ = v_buckets_x27_3133_;
v___y_3082_ = v___x_3112_;
v___y_3083_ = v_size_3087_;
goto v___jp_3079_;
}
}
}
v___jp_3138_:
{
uint64_t v___x_3140_; uint64_t v___x_3141_; 
v___x_3140_ = 13ULL;
v___x_3141_ = lean_uint64_mix_hash(v___y_3139_, v___x_3140_);
v___y_3098_ = v___x_3141_;
goto v___jp_3097_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_3148_, lean_object* v_as_3149_, size_t v_sz_3150_, size_t v_i_3151_, lean_object* v_b_3152_){
_start:
{
uint8_t v___x_3153_; 
v___x_3153_ = lean_usize_dec_lt(v_i_3151_, v_sz_3150_);
if (v___x_3153_ == 0)
{
return v_b_3152_;
}
else
{
lean_object* v_a_3154_; lean_object* v___y_3156_; 
v_a_3154_ = lean_array_uget_borrowed(v_as_3149_, v_i_3151_);
if (v_allowSimultaneousBinderUse_3148_ == 0)
{
lean_object* v___x_3165_; 
v___x_3165_ = lean_box(0);
v___y_3156_ = v___x_3165_;
goto v___jp_3155_;
}
else
{
uint8_t v_isBinder_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; 
v_isBinder_3166_ = lean_ctor_get_uint8(v_a_3154_, sizeof(void*)*6);
v___x_3167_ = lean_box(v_isBinder_3166_);
v___x_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3168_, 0, v___x_3167_);
v___y_3156_ = v___x_3168_;
goto v___jp_3155_;
}
v___jp_3155_:
{
lean_object* v_ident_3157_; lean_object* v_range_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; size_t v___x_3162_; size_t v___x_3163_; 
v_ident_3157_ = lean_ctor_get(v_a_3154_, 0);
v_range_3158_ = lean_ctor_get(v_a_3154_, 2);
lean_inc_ref(v_range_3158_);
v___x_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3159_, 0, v___y_3156_);
lean_ctor_set(v___x_3159_, 1, v_range_3158_);
lean_inc_ref(v_ident_3157_);
v___x_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3160_, 0, v_ident_3157_);
lean_ctor_set(v___x_3160_, 1, v___x_3159_);
lean_inc(v_a_3154_);
v___x_3161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_3154_, v_b_3152_, v___x_3160_);
v___x_3162_ = ((size_t)1ULL);
v___x_3163_ = lean_usize_add(v_i_3151_, v___x_3162_);
v_i_3151_ = v___x_3163_;
v_b_3152_ = v___x_3161_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_3169_, lean_object* v_as_3170_, lean_object* v_sz_3171_, lean_object* v_i_3172_, lean_object* v_b_3173_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_3174_; size_t v_sz_boxed_3175_; size_t v_i_boxed_3176_; lean_object* v_res_3177_; 
v_allowSimultaneousBinderUse_boxed_3174_ = lean_unbox(v_allowSimultaneousBinderUse_3169_);
v_sz_boxed_3175_ = lean_unbox_usize(v_sz_3171_);
lean_dec(v_sz_3171_);
v_i_boxed_3176_ = lean_unbox_usize(v_i_3172_);
lean_dec(v_i_3172_);
v_res_3177_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_3174_, v_as_3170_, v_sz_boxed_3175_, v_i_boxed_3176_, v_b_3173_);
lean_dec_ref(v_as_3170_);
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_3178_, lean_object* v_x_3179_){
_start:
{
if (lean_obj_tag(v_x_3179_) == 0)
{
return v_x_3178_;
}
else
{
lean_object* v_value_3180_; lean_object* v_tail_3181_; lean_object* v___x_3182_; 
v_value_3180_ = lean_ctor_get(v_x_3179_, 1);
lean_inc(v_value_3180_);
v_tail_3181_ = lean_ctor_get(v_x_3179_, 2);
lean_inc(v_tail_3181_);
lean_dec_ref_known(v_x_3179_, 3);
v___x_3182_ = lean_array_push(v_x_3178_, v_value_3180_);
v_x_3178_ = v___x_3182_;
v_x_3179_ = v_tail_3181_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_3184_, size_t v_i_3185_, size_t v_stop_3186_, lean_object* v_b_3187_){
_start:
{
uint8_t v___x_3188_; 
v___x_3188_ = lean_usize_dec_eq(v_i_3185_, v_stop_3186_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3189_; lean_object* v___x_3190_; size_t v___x_3191_; size_t v___x_3192_; 
v___x_3189_ = lean_array_uget_borrowed(v_as_3184_, v_i_3185_);
lean_inc(v___x_3189_);
v___x_3190_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_3187_, v___x_3189_);
v___x_3191_ = ((size_t)1ULL);
v___x_3192_ = lean_usize_add(v_i_3185_, v___x_3191_);
v_i_3185_ = v___x_3192_;
v_b_3187_ = v___x_3190_;
goto _start;
}
else
{
return v_b_3187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_3194_, lean_object* v_i_3195_, lean_object* v_stop_3196_, lean_object* v_b_3197_){
_start:
{
size_t v_i_boxed_3198_; size_t v_stop_boxed_3199_; lean_object* v_res_3200_; 
v_i_boxed_3198_ = lean_unbox_usize(v_i_3195_);
lean_dec(v_i_3195_);
v_stop_boxed_3199_ = lean_unbox_usize(v_stop_3196_);
lean_dec(v_stop_3196_);
v_res_3200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_3194_, v_i_boxed_3198_, v_stop_boxed_3199_, v_b_3197_);
lean_dec_ref(v_as_3194_);
return v_res_3200_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; 
v___x_3201_ = lean_box(0);
v___x_3202_ = lean_unsigned_to_nat(16u);
v___x_3203_ = lean_mk_array(v___x_3202_, v___x_3201_);
return v___x_3203_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v_refsByIdAndRange_3206_; 
v___x_3204_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_3205_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_3206_, 0, v___x_3205_);
lean_ctor_set(v_refsByIdAndRange_3206_, 1, v___x_3204_);
return v_refsByIdAndRange_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_3207_, uint8_t v_allowSimultaneousBinderUse_3208_){
_start:
{
lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3218_; lean_object* v___x_3225_; lean_object* v_refsByIdAndRange_3226_; size_t v_sz_3227_; size_t v___x_3228_; lean_object* v___x_3229_; lean_object* v_buckets_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; uint8_t v___x_3233_; 
v___x_3225_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_3226_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_3227_ = lean_array_size(v_refs_3207_);
v___x_3228_ = ((size_t)0ULL);
v___x_3229_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_3208_, v_refs_3207_, v_sz_3227_, v___x_3228_, v_refsByIdAndRange_3226_);
v_buckets_3230_ = lean_ctor_get(v___x_3229_, 1);
lean_inc_ref(v_buckets_3230_);
lean_dec_ref(v___x_3229_);
v___x_3231_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3232_ = lean_array_get_size(v_buckets_3230_);
v___x_3233_ = lean_nat_dec_lt(v___x_3225_, v___x_3232_);
if (v___x_3233_ == 0)
{
lean_dec_ref(v_buckets_3230_);
v___y_3218_ = v___x_3231_;
goto v___jp_3217_;
}
else
{
size_t v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = lean_usize_of_nat(v___x_3232_);
v___x_3235_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_3230_, v___x_3228_, v___x_3234_, v___x_3231_);
lean_dec_ref(v_buckets_3230_);
v___y_3218_ = v___x_3235_;
goto v___jp_3217_;
}
v___jp_3209_:
{
uint8_t v___x_3214_; 
v___x_3214_ = lean_nat_dec_le(v___y_3213_, v___y_3211_);
if (v___x_3214_ == 0)
{
lean_object* v___x_3215_; 
lean_dec(v___y_3211_);
lean_inc(v___y_3213_);
v___x_3215_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_3212_, v___y_3210_, v___y_3213_, v___y_3213_);
lean_dec(v___y_3213_);
lean_dec(v___y_3212_);
return v___x_3215_;
}
else
{
lean_object* v___x_3216_; 
v___x_3216_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_3212_, v___y_3210_, v___y_3213_, v___y_3211_);
lean_dec(v___y_3211_);
lean_dec(v___y_3212_);
return v___x_3216_;
}
}
v___jp_3217_:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; uint8_t v___x_3221_; 
v___x_3219_ = lean_array_get_size(v___y_3218_);
v___x_3220_ = lean_unsigned_to_nat(0u);
v___x_3221_ = lean_nat_dec_eq(v___x_3219_, v___x_3220_);
if (v___x_3221_ == 0)
{
lean_object* v___x_3222_; lean_object* v___x_3223_; uint8_t v___x_3224_; 
v___x_3222_ = lean_unsigned_to_nat(1u);
v___x_3223_ = lean_nat_sub(v___x_3219_, v___x_3222_);
v___x_3224_ = lean_nat_dec_le(v___x_3220_, v___x_3223_);
if (v___x_3224_ == 0)
{
lean_inc(v___x_3223_);
v___y_3210_ = v___y_3218_;
v___y_3211_ = v___x_3223_;
v___y_3212_ = v___x_3219_;
v___y_3213_ = v___x_3223_;
goto v___jp_3209_;
}
else
{
v___y_3210_ = v___y_3218_;
v___y_3211_ = v___x_3223_;
v___y_3212_ = v___x_3219_;
v___y_3213_ = v___x_3220_;
goto v___jp_3209_;
}
}
else
{
return v___y_3218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_3236_, lean_object* v_allowSimultaneousBinderUse_3237_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_3238_; lean_object* v_res_3239_; 
v_allowSimultaneousBinderUse_boxed_3238_ = lean_unbox(v_allowSimultaneousBinderUse_3237_);
v_res_3239_ = l_Lean_Server_dedupReferences(v_refs_3236_, v_allowSimultaneousBinderUse_boxed_3238_);
lean_dec_ref(v_refs_3236_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_3240_, lean_object* v_as_3241_, lean_object* v_lo_3242_, lean_object* v_hi_3243_, lean_object* v_w_3244_, lean_object* v_hlo_3245_, lean_object* v_hhi_3246_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_3240_, v_as_3241_, v_lo_3242_, v_hi_3243_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_3248_, lean_object* v_as_3249_, lean_object* v_lo_3250_, lean_object* v_hi_3251_, lean_object* v_w_3252_, lean_object* v_hlo_3253_, lean_object* v_hhi_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_3248_, v_as_3249_, v_lo_3250_, v_hi_3251_, v_w_3252_, v_hlo_3253_, v_hhi_3254_);
lean_dec(v_hi_3251_);
lean_dec(v_n_3248_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object* v_n_3256_, lean_object* v_lo_3257_, lean_object* v_hi_3258_, lean_object* v_hhi_3259_, lean_object* v_pivot_3260_, lean_object* v_as_3261_, lean_object* v_i_3262_, lean_object* v_k_3263_, lean_object* v_ilo_3264_, lean_object* v_ik_3265_, lean_object* v_w_3266_){
_start:
{
lean_object* v___x_3267_; 
v___x_3267_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3258_, v_pivot_3260_, v_as_3261_, v_i_3262_, v_k_3263_);
return v___x_3267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object* v_n_3268_, lean_object* v_lo_3269_, lean_object* v_hi_3270_, lean_object* v_hhi_3271_, lean_object* v_pivot_3272_, lean_object* v_as_3273_, lean_object* v_i_3274_, lean_object* v_k_3275_, lean_object* v_ilo_3276_, lean_object* v_ik_3277_, lean_object* v_w_3278_){
_start:
{
lean_object* v_res_3279_; 
v_res_3279_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(v_n_3268_, v_lo_3269_, v_hi_3270_, v_hhi_3271_, v_pivot_3272_, v_as_3273_, v_i_3274_, v_k_3275_, v_ilo_3276_, v_ik_3277_, v_w_3278_);
lean_dec_ref(v_pivot_3272_);
lean_dec(v_hi_3270_);
lean_dec(v_lo_3269_);
lean_dec(v_n_3268_);
return v_res_3279_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_3280_, lean_object* v_a_3281_, lean_object* v_x_3282_){
_start:
{
uint8_t v___x_3283_; 
v___x_3283_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3281_, v_x_3282_);
return v___x_3283_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3284_, lean_object* v_a_3285_, lean_object* v_x_3286_){
_start:
{
uint8_t v_res_3287_; lean_object* v_r_3288_; 
v_res_3287_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(v_00_u03b2_3284_, v_a_3285_, v_x_3286_);
lean_dec(v_x_3286_);
lean_dec_ref(v_a_3285_);
v_r_3288_ = lean_box(v_res_3287_);
return v_r_3288_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_00_u03b2_3289_, lean_object* v_data_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_data_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_3292_, lean_object* v_i_3293_, lean_object* v_source_3294_, lean_object* v_target_3295_){
_start:
{
lean_object* v___x_3296_; 
v___x_3296_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v_i_3293_, v_source_3294_, v_target_3295_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_){
_start:
{
lean_object* v___x_3300_; 
v___x_3300_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_x_3298_, v_x_3299_);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_3301_, size_t v_i_3302_, size_t v_stop_3303_, lean_object* v_b_3304_){
_start:
{
uint8_t v___x_3305_; 
v___x_3305_ = lean_usize_dec_eq(v_i_3302_, v_stop_3303_);
if (v___x_3305_ == 0)
{
lean_object* v___x_3306_; lean_object* v___x_3307_; size_t v___x_3308_; size_t v___x_3309_; 
v___x_3306_ = lean_array_uget_borrowed(v_as_3301_, v_i_3302_);
lean_inc(v___x_3306_);
v___x_3307_ = l_Lean_Server_ModuleRefs_addRef(v_b_3304_, v___x_3306_);
v___x_3308_ = ((size_t)1ULL);
v___x_3309_ = lean_usize_add(v_i_3302_, v___x_3308_);
v_i_3302_ = v___x_3309_;
v_b_3304_ = v___x_3307_;
goto _start;
}
else
{
return v_b_3304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_3311_, lean_object* v_i_3312_, lean_object* v_stop_3313_, lean_object* v_b_3314_){
_start:
{
size_t v_i_boxed_3315_; size_t v_stop_boxed_3316_; lean_object* v_res_3317_; 
v_i_boxed_3315_ = lean_unbox_usize(v_i_3312_);
lean_dec(v_i_3312_);
v_stop_boxed_3316_ = lean_unbox_usize(v_stop_3313_);
lean_dec(v_stop_3313_);
v_res_3317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_3311_, v_i_boxed_3315_, v_stop_boxed_3316_, v_b_3314_);
lean_dec_ref(v_as_3311_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_3318_, size_t v_i_3319_, size_t v_stop_3320_, lean_object* v_b_3321_){
_start:
{
lean_object* v___y_3323_; uint8_t v___x_3327_; 
v___x_3327_ = lean_usize_dec_eq(v_i_3319_, v_stop_3320_);
if (v___x_3327_ == 0)
{
lean_object* v___x_3328_; lean_object* v_ident_3329_; 
v___x_3328_ = lean_array_uget_borrowed(v_as_3318_, v_i_3319_);
v_ident_3329_ = lean_ctor_get(v___x_3328_, 0);
if (lean_obj_tag(v_ident_3329_) == 1)
{
v___y_3323_ = v_b_3321_;
goto v___jp_3322_;
}
else
{
lean_object* v___x_3330_; 
lean_inc(v___x_3328_);
v___x_3330_ = lean_array_push(v_b_3321_, v___x_3328_);
v___y_3323_ = v___x_3330_;
goto v___jp_3322_;
}
}
else
{
return v_b_3321_;
}
v___jp_3322_:
{
size_t v___x_3324_; size_t v___x_3325_; 
v___x_3324_ = ((size_t)1ULL);
v___x_3325_ = lean_usize_add(v_i_3319_, v___x_3324_);
v_i_3319_ = v___x_3325_;
v_b_3321_ = v___y_3323_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_3331_, lean_object* v_i_3332_, lean_object* v_stop_3333_, lean_object* v_b_3334_){
_start:
{
size_t v_i_boxed_3335_; size_t v_stop_boxed_3336_; lean_object* v_res_3337_; 
v_i_boxed_3335_ = lean_unbox_usize(v_i_3332_);
lean_dec(v_i_3332_);
v_stop_boxed_3336_ = lean_unbox_usize(v_stop_3333_);
lean_dec(v_stop_3333_);
v_res_3337_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_3331_, v_i_boxed_3335_, v_stop_boxed_3336_, v_b_3334_);
lean_dec_ref(v_as_3331_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_3338_, lean_object* v_trees_3339_, uint8_t v_localVars_3340_, uint8_t v_allowSimultaneousBinderUse_3341_){
_start:
{
lean_object* v_refs_3343_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v_refs_3353_; 
v___x_3351_ = l_Lean_Server_findReferences(v_text_3338_, v_trees_3339_);
v___x_3352_ = l_Lean_Server_combineIdents(v_trees_3339_, v___x_3351_);
lean_dec_ref(v___x_3351_);
v_refs_3353_ = l_Lean_Server_dedupReferences(v___x_3352_, v_allowSimultaneousBinderUse_3341_);
lean_dec_ref(v___x_3352_);
if (v_localVars_3340_ == 0)
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; uint8_t v___x_3357_; 
v___x_3354_ = lean_unsigned_to_nat(0u);
v___x_3355_ = lean_array_get_size(v_refs_3353_);
v___x_3356_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3357_ = lean_nat_dec_lt(v___x_3354_, v___x_3355_);
if (v___x_3357_ == 0)
{
lean_dec_ref(v_refs_3353_);
v_refs_3343_ = v___x_3356_;
goto v___jp_3342_;
}
else
{
size_t v___x_3358_; size_t v___x_3359_; lean_object* v___x_3360_; 
v___x_3358_ = ((size_t)0ULL);
v___x_3359_ = lean_usize_of_nat(v___x_3355_);
v___x_3360_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_3353_, v___x_3358_, v___x_3359_, v___x_3356_);
lean_dec_ref(v_refs_3353_);
v_refs_3343_ = v___x_3360_;
goto v___jp_3342_;
}
}
else
{
v_refs_3343_ = v_refs_3353_;
goto v___jp_3342_;
}
v___jp_3342_:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3344_ = lean_box(1);
v___x_3345_ = lean_unsigned_to_nat(0u);
v___x_3346_ = lean_array_get_size(v_refs_3343_);
v___x_3347_ = lean_nat_dec_lt(v___x_3345_, v___x_3346_);
if (v___x_3347_ == 0)
{
lean_dec_ref(v_refs_3343_);
return v___x_3344_;
}
else
{
size_t v___x_3348_; size_t v___x_3349_; lean_object* v___x_3350_; 
v___x_3348_ = ((size_t)0ULL);
v___x_3349_ = lean_usize_of_nat(v___x_3346_);
v___x_3350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_3343_, v___x_3348_, v___x_3349_, v___x_3344_);
lean_dec_ref(v_refs_3343_);
return v___x_3350_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_3361_, lean_object* v_trees_3362_, lean_object* v_localVars_3363_, lean_object* v_allowSimultaneousBinderUse_3364_){
_start:
{
uint8_t v_localVars_boxed_3365_; uint8_t v_allowSimultaneousBinderUse_boxed_3366_; lean_object* v_res_3367_; 
v_localVars_boxed_3365_ = lean_unbox(v_localVars_3363_);
v_allowSimultaneousBinderUse_boxed_3366_ = lean_unbox(v_allowSimultaneousBinderUse_3364_);
v_res_3367_ = l_Lean_Server_findModuleRefs(v_text_3361_, v_trees_3362_, v_localVars_boxed_3365_, v_allowSimultaneousBinderUse_boxed_3366_);
lean_dec_ref(v_trees_3362_);
return v_res_3367_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_3376_, uint8_t v_a_3377_){
_start:
{
switch(v_a_3376_)
{
case 0:
{
if (v_a_3377_ == 1)
{
uint8_t v___x_3378_; 
v___x_3378_ = 2;
return v___x_3378_;
}
else
{
return v_a_3377_;
}
}
case 1:
{
if (v_a_3377_ == 0)
{
uint8_t v___x_3379_; 
v___x_3379_ = 2;
return v___x_3379_;
}
else
{
return v_a_3377_;
}
}
default: 
{
return v_a_3376_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_3380_, lean_object* v_a_3381_){
_start:
{
uint8_t v_a_46__boxed_3382_; uint8_t v_a_47__boxed_3383_; uint8_t v_res_3384_; lean_object* v_r_3385_; 
v_a_46__boxed_3382_ = lean_unbox(v_a_3380_);
v_a_47__boxed_3383_ = lean_unbox(v_a_3381_);
v_res_3384_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_3382_, v_a_47__boxed_3383_);
v_r_3385_ = lean_box(v_res_3384_);
return v_r_3385_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_3386_, lean_object* v_identicalImports_3387_, lean_object* v_a_3388_, lean_object* v_b_3389_){
_start:
{
uint8_t v___x_3390_; 
v___x_3390_ = lean_nat_dec_lt(v_a_3388_, v_upperBound_3386_);
if (v___x_3390_ == 0)
{
lean_object* v___x_3391_; 
lean_dec(v_a_3388_);
v___x_3391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3391_, 0, v_b_3389_);
return v___x_3391_;
}
else
{
lean_object* v_module_3392_; lean_object* v_uri_3393_; uint8_t v_isAll_3394_; uint8_t v_isPrivate_3395_; uint8_t v_metaKind_3396_; lean_object* v___x_3397_; lean_object* v_module_3398_; lean_object* v_uri_3399_; uint8_t v_isAll_3400_; uint8_t v_isPrivate_3401_; uint8_t v_metaKind_3402_; lean_object* v___x_3404_; uint8_t v_isShared_3405_; uint8_t v_isSharedCheck_3422_; 
v_module_3392_ = lean_ctor_get(v_b_3389_, 0);
lean_inc(v_module_3392_);
v_uri_3393_ = lean_ctor_get(v_b_3389_, 1);
lean_inc_ref(v_uri_3393_);
v_isAll_3394_ = lean_ctor_get_uint8(v_b_3389_, sizeof(void*)*2);
v_isPrivate_3395_ = lean_ctor_get_uint8(v_b_3389_, sizeof(void*)*2 + 1);
v_metaKind_3396_ = lean_ctor_get_uint8(v_b_3389_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_3389_);
v___x_3397_ = lean_array_fget(v_identicalImports_3387_, v_a_3388_);
v_module_3398_ = lean_ctor_get(v___x_3397_, 0);
v_uri_3399_ = lean_ctor_get(v___x_3397_, 1);
v_isAll_3400_ = lean_ctor_get_uint8(v___x_3397_, sizeof(void*)*2);
v_isPrivate_3401_ = lean_ctor_get_uint8(v___x_3397_, sizeof(void*)*2 + 1);
v_metaKind_3402_ = lean_ctor_get_uint8(v___x_3397_, sizeof(void*)*2 + 2);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3397_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3404_ = v___x_3397_;
v_isShared_3405_ = v_isSharedCheck_3422_;
goto v_resetjp_3403_;
}
else
{
lean_inc(v_uri_3399_);
lean_inc(v_module_3398_);
lean_dec(v___x_3397_);
v___x_3404_ = lean_box(0);
v_isShared_3405_ = v_isSharedCheck_3422_;
goto v_resetjp_3403_;
}
v_resetjp_3403_:
{
uint8_t v___y_3407_; uint8_t v___y_3408_; uint8_t v___y_3417_; uint8_t v___x_3418_; 
v___x_3418_ = lean_name_eq(v_module_3392_, v_module_3398_);
lean_dec(v_module_3398_);
if (v___x_3418_ == 0)
{
lean_object* v___x_3419_; 
lean_del_object(v___x_3404_);
lean_dec_ref(v_uri_3399_);
lean_dec_ref(v_uri_3393_);
lean_dec(v_module_3392_);
lean_dec(v_a_3388_);
v___x_3419_ = lean_box(0);
return v___x_3419_;
}
else
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_string_dec_eq(v_uri_3393_, v_uri_3399_);
lean_dec_ref(v_uri_3399_);
if (v___x_3420_ == 0)
{
lean_object* v___x_3421_; 
lean_del_object(v___x_3404_);
lean_dec_ref(v_uri_3393_);
lean_dec(v_module_3392_);
lean_dec(v_a_3388_);
v___x_3421_ = lean_box(0);
return v___x_3421_;
}
else
{
if (v_isAll_3394_ == 0)
{
v___y_3417_ = v_isAll_3400_;
goto v___jp_3416_;
}
else
{
v___y_3417_ = v___x_3390_;
goto v___jp_3416_;
}
}
}
v___jp_3406_:
{
uint8_t v___x_3409_; lean_object* v___x_3411_; 
v___x_3409_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_3396_, v_metaKind_3402_);
if (v_isShared_3405_ == 0)
{
lean_ctor_set(v___x_3404_, 1, v_uri_3393_);
lean_ctor_set(v___x_3404_, 0, v_module_3392_);
v___x_3411_ = v___x_3404_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_module_3392_);
lean_ctor_set(v_reuseFailAlloc_3415_, 1, v_uri_3393_);
v___x_3411_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
lean_ctor_set_uint8(v___x_3411_, sizeof(void*)*2, v___y_3407_);
lean_ctor_set_uint8(v___x_3411_, sizeof(void*)*2 + 1, v___y_3408_);
lean_ctor_set_uint8(v___x_3411_, sizeof(void*)*2 + 2, v___x_3409_);
v___x_3412_ = lean_unsigned_to_nat(1u);
v___x_3413_ = lean_nat_add(v_a_3388_, v___x_3412_);
lean_dec(v_a_3388_);
v_a_3388_ = v___x_3413_;
v_b_3389_ = v___x_3411_;
goto _start;
}
}
v___jp_3416_:
{
if (v_isPrivate_3395_ == 0)
{
v___y_3407_ = v___y_3417_;
v___y_3408_ = v_isPrivate_3395_;
goto v___jp_3406_;
}
else
{
v___y_3407_ = v___y_3417_;
v___y_3408_ = v_isPrivate_3401_;
goto v___jp_3406_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_3423_, lean_object* v_identicalImports_3424_, lean_object* v_a_3425_, lean_object* v_b_3426_){
_start:
{
lean_object* v_res_3427_; 
v_res_3427_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_3423_, v_identicalImports_3424_, v_a_3425_, v_b_3426_);
lean_dec_ref(v_identicalImports_3424_);
lean_dec(v_upperBound_3423_);
return v_res_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_3428_){
_start:
{
lean_object* v___x_3429_; lean_object* v___x_3430_; uint8_t v___x_3431_; 
v___x_3429_ = lean_unsigned_to_nat(0u);
v___x_3430_ = lean_array_get_size(v_identicalImports_3428_);
v___x_3431_ = lean_nat_dec_lt(v___x_3429_, v___x_3430_);
if (v___x_3431_ == 0)
{
lean_object* v___x_3432_; 
v___x_3432_ = lean_box(0);
return v___x_3432_;
}
else
{
lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; 
v___x_3433_ = lean_unsigned_to_nat(1u);
v___x_3434_ = lean_array_fget_borrowed(v_identicalImports_3428_, v___x_3429_);
lean_inc(v___x_3434_);
v___x_3435_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_3430_, v_identicalImports_3428_, v___x_3433_, v___x_3434_);
return v___x_3435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_3436_){
_start:
{
lean_object* v_res_3437_; 
v_res_3437_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_3436_);
lean_dec_ref(v_identicalImports_3436_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_3438_, lean_object* v_identicalImports_3439_, lean_object* v_inst_3440_, lean_object* v_R_3441_, lean_object* v_a_3442_, lean_object* v_b_3443_, lean_object* v_c_3444_){
_start:
{
lean_object* v___x_3445_; 
v___x_3445_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_3438_, v_identicalImports_3439_, v_a_3442_, v_b_3443_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_3446_, lean_object* v_identicalImports_3447_, lean_object* v_inst_3448_, lean_object* v_R_3449_, lean_object* v_a_3450_, lean_object* v_b_3451_, lean_object* v_c_3452_){
_start:
{
lean_object* v_res_3453_; 
v_res_3453_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_3446_, v_identicalImports_3447_, v_inst_3448_, v_R_3449_, v_a_3450_, v_b_3451_, v_c_3452_);
lean_dec_ref(v_identicalImports_3447_);
lean_dec(v_upperBound_3446_);
return v_res_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_3460_){
_start:
{
lean_object* v_module_3461_; 
v_module_3461_ = lean_ctor_get(v_x_3460_, 0);
lean_inc(v_module_3461_);
return v_module_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_3462_){
_start:
{
lean_object* v_res_3463_; 
v_res_3463_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_3462_);
lean_dec_ref(v_x_3462_);
return v_res_3463_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_3464_, lean_object* v_x_3465_){
_start:
{
if (lean_obj_tag(v_x_3465_) == 0)
{
return v_x_3464_;
}
else
{
lean_object* v_key_3466_; lean_object* v_value_3467_; lean_object* v_tail_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; 
v_key_3466_ = lean_ctor_get(v_x_3465_, 0);
v_value_3467_ = lean_ctor_get(v_x_3465_, 1);
v_tail_3468_ = lean_ctor_get(v_x_3465_, 2);
lean_inc(v_value_3467_);
lean_inc(v_key_3466_);
v___x_3469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3469_, 0, v_key_3466_);
lean_ctor_set(v___x_3469_, 1, v_value_3467_);
v___x_3470_ = lean_array_push(v_x_3464_, v___x_3469_);
v_x_3464_ = v___x_3470_;
v_x_3465_ = v_tail_3468_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_3472_, lean_object* v_x_3473_){
_start:
{
lean_object* v_res_3474_; 
v_res_3474_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_3472_, v_x_3473_);
lean_dec(v_x_3473_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_3475_, size_t v_i_3476_, size_t v_stop_3477_, lean_object* v_b_3478_){
_start:
{
uint8_t v___x_3479_; 
v___x_3479_ = lean_usize_dec_eq(v_i_3476_, v_stop_3477_);
if (v___x_3479_ == 0)
{
lean_object* v___x_3480_; lean_object* v___x_3481_; size_t v___x_3482_; size_t v___x_3483_; 
v___x_3480_ = lean_array_uget_borrowed(v_as_3475_, v_i_3476_);
v___x_3481_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_3478_, v___x_3480_);
v___x_3482_ = ((size_t)1ULL);
v___x_3483_ = lean_usize_add(v_i_3476_, v___x_3482_);
v_i_3476_ = v___x_3483_;
v_b_3478_ = v___x_3481_;
goto _start;
}
else
{
return v_b_3478_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_3485_, lean_object* v_i_3486_, lean_object* v_stop_3487_, lean_object* v_b_3488_){
_start:
{
size_t v_i_boxed_3489_; size_t v_stop_boxed_3490_; lean_object* v_res_3491_; 
v_i_boxed_3489_ = lean_unbox_usize(v_i_3486_);
lean_dec(v_i_3486_);
v_stop_boxed_3490_ = lean_unbox_usize(v_stop_3487_);
lean_dec(v_stop_3487_);
v_res_3491_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_3485_, v_i_boxed_3489_, v_stop_boxed_3490_, v_b_3488_);
lean_dec_ref(v_as_3485_);
return v_res_3491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_3492_, size_t v_i_3493_, size_t v_stop_3494_, lean_object* v_b_3495_){
_start:
{
lean_object* v_a_3498_; uint8_t v___x_3502_; 
v___x_3502_ = lean_usize_dec_eq(v_i_3493_, v_stop_3494_);
if (v___x_3502_ == 0)
{
lean_object* v___x_3503_; lean_object* v_module_3504_; uint8_t v_isPrivate_3505_; uint8_t v_isAll_3506_; uint8_t v_isMeta_3507_; lean_object* v_module_3508_; lean_object* v___x_3509_; 
v___x_3503_ = lean_array_uget_borrowed(v_as_3492_, v_i_3493_);
v_module_3504_ = lean_ctor_get(v___x_3503_, 0);
v_isPrivate_3505_ = lean_ctor_get_uint8(v___x_3503_, sizeof(void*)*1);
v_isAll_3506_ = lean_ctor_get_uint8(v___x_3503_, sizeof(void*)*1 + 1);
v_isMeta_3507_ = lean_ctor_get_uint8(v___x_3503_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_3504_);
v_module_3508_ = l_String_toName(v_module_3504_);
lean_inc(v_module_3508_);
v___x_3509_ = l_Lean_Server_documentUriFromModule_x3f(v_module_3508_);
if (lean_obj_tag(v___x_3509_) == 0)
{
lean_object* v_a_3510_; 
v_a_3510_ = lean_ctor_get(v___x_3509_, 0);
lean_inc(v_a_3510_);
lean_dec_ref_known(v___x_3509_, 1);
if (lean_obj_tag(v_a_3510_) == 1)
{
lean_object* v_val_3511_; uint8_t v___y_3513_; 
v_val_3511_ = lean_ctor_get(v_a_3510_, 0);
lean_inc(v_val_3511_);
lean_dec_ref_known(v_a_3510_, 1);
if (v_isMeta_3507_ == 0)
{
uint8_t v___x_3516_; 
v___x_3516_ = 0;
v___y_3513_ = v___x_3516_;
goto v___jp_3512_;
}
else
{
uint8_t v___x_3517_; 
v___x_3517_ = 1;
v___y_3513_ = v___x_3517_;
goto v___jp_3512_;
}
v___jp_3512_:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; 
v___x_3514_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_3514_, 0, v_module_3508_);
lean_ctor_set(v___x_3514_, 1, v_val_3511_);
lean_ctor_set_uint8(v___x_3514_, sizeof(void*)*2, v_isAll_3506_);
lean_ctor_set_uint8(v___x_3514_, sizeof(void*)*2 + 1, v_isPrivate_3505_);
lean_ctor_set_uint8(v___x_3514_, sizeof(void*)*2 + 2, v___y_3513_);
v___x_3515_ = lean_array_push(v_b_3495_, v___x_3514_);
v_a_3498_ = v___x_3515_;
goto v___jp_3497_;
}
}
else
{
lean_dec(v_a_3510_);
lean_dec(v_module_3508_);
v_a_3498_ = v_b_3495_;
goto v___jp_3497_;
}
}
else
{
lean_object* v_a_3518_; lean_object* v___x_3520_; uint8_t v_isShared_3521_; uint8_t v_isSharedCheck_3525_; 
lean_dec(v_module_3508_);
lean_dec_ref(v_b_3495_);
v_a_3518_ = lean_ctor_get(v___x_3509_, 0);
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3509_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3520_ = v___x_3509_;
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
else
{
lean_inc(v_a_3518_);
lean_dec(v___x_3509_);
v___x_3520_ = lean_box(0);
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
v_resetjp_3519_:
{
lean_object* v___x_3523_; 
if (v_isShared_3521_ == 0)
{
v___x_3523_ = v___x_3520_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_a_3518_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
return v___x_3523_;
}
}
}
}
else
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_b_3495_);
return v___x_3526_;
}
v___jp_3497_:
{
size_t v___x_3499_; size_t v___x_3500_; 
v___x_3499_ = ((size_t)1ULL);
v___x_3500_ = lean_usize_add(v_i_3493_, v___x_3499_);
v_i_3493_ = v___x_3500_;
v_b_3495_ = v_a_3498_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_3527_, lean_object* v_i_3528_, lean_object* v_stop_3529_, lean_object* v_b_3530_, lean_object* v___y_3531_){
_start:
{
size_t v_i_boxed_3532_; size_t v_stop_boxed_3533_; lean_object* v_res_3534_; 
v_i_boxed_3532_ = lean_unbox_usize(v_i_3528_);
lean_dec(v_i_3528_);
v_stop_boxed_3533_ = lean_unbox_usize(v_stop_3529_);
lean_dec(v_stop_3529_);
v_res_3534_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3527_, v_i_boxed_3532_, v_stop_boxed_3533_, v_b_3530_);
lean_dec_ref(v_as_3527_);
return v_res_3534_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_3535_, lean_object* v_start_3536_, lean_object* v_stop_3537_){
_start:
{
lean_object* v___x_3539_; uint8_t v___x_3540_; 
v___x_3539_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_3540_ = lean_nat_dec_lt(v_start_3536_, v_stop_3537_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3541_; 
v___x_3541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3541_, 0, v___x_3539_);
return v___x_3541_;
}
else
{
lean_object* v___x_3542_; uint8_t v___x_3543_; 
v___x_3542_ = lean_array_get_size(v_as_3535_);
v___x_3543_ = lean_nat_dec_le(v_stop_3537_, v___x_3542_);
if (v___x_3543_ == 0)
{
uint8_t v___x_3544_; 
v___x_3544_ = lean_nat_dec_lt(v_start_3536_, v___x_3542_);
if (v___x_3544_ == 0)
{
lean_object* v___x_3545_; 
v___x_3545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3539_);
return v___x_3545_;
}
else
{
size_t v___x_3546_; size_t v___x_3547_; lean_object* v___x_3548_; 
v___x_3546_ = lean_usize_of_nat(v_start_3536_);
v___x_3547_ = lean_usize_of_nat(v___x_3542_);
v___x_3548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3535_, v___x_3546_, v___x_3547_, v___x_3539_);
return v___x_3548_;
}
}
else
{
size_t v___x_3549_; size_t v___x_3550_; lean_object* v___x_3551_; 
v___x_3549_ = lean_usize_of_nat(v_start_3536_);
v___x_3550_ = lean_usize_of_nat(v_stop_3537_);
v___x_3551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3535_, v___x_3549_, v___x_3550_, v___x_3539_);
return v___x_3551_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_3552_, lean_object* v_start_3553_, lean_object* v_stop_3554_, lean_object* v___y_3555_){
_start:
{
lean_object* v_res_3556_; 
v_res_3556_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_3552_, v_start_3553_, v_stop_3554_);
lean_dec(v_stop_3554_);
lean_dec(v_start_3553_);
lean_dec_ref(v_as_3552_);
return v_res_3556_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_3557_, lean_object* v_v_3558_, lean_object* v_t_3559_){
_start:
{
if (lean_obj_tag(v_t_3559_) == 0)
{
lean_object* v_size_3560_; lean_object* v_k_3561_; lean_object* v_v_3562_; lean_object* v_l_3563_; lean_object* v_r_3564_; lean_object* v___x_3566_; uint8_t v_isShared_3567_; uint8_t v_isSharedCheck_3844_; 
v_size_3560_ = lean_ctor_get(v_t_3559_, 0);
v_k_3561_ = lean_ctor_get(v_t_3559_, 1);
v_v_3562_ = lean_ctor_get(v_t_3559_, 2);
v_l_3563_ = lean_ctor_get(v_t_3559_, 3);
v_r_3564_ = lean_ctor_get(v_t_3559_, 4);
v_isSharedCheck_3844_ = !lean_is_exclusive(v_t_3559_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3566_ = v_t_3559_;
v_isShared_3567_ = v_isSharedCheck_3844_;
goto v_resetjp_3565_;
}
else
{
lean_inc(v_r_3564_);
lean_inc(v_l_3563_);
lean_inc(v_v_3562_);
lean_inc(v_k_3561_);
lean_inc(v_size_3560_);
lean_dec(v_t_3559_);
v___x_3566_ = lean_box(0);
v_isShared_3567_ = v_isSharedCheck_3844_;
goto v_resetjp_3565_;
}
v_resetjp_3565_:
{
uint8_t v___x_3568_; 
v___x_3568_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_3557_, v_k_3561_);
switch(v___x_3568_)
{
case 0:
{
lean_object* v_impl_3569_; lean_object* v___x_3570_; 
lean_dec(v_size_3560_);
v_impl_3569_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_3557_, v_v_3558_, v_l_3563_);
v___x_3570_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_3564_) == 0)
{
lean_object* v_size_3571_; lean_object* v_size_3572_; lean_object* v_k_3573_; lean_object* v_v_3574_; lean_object* v_l_3575_; lean_object* v_r_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; uint8_t v___x_3579_; 
v_size_3571_ = lean_ctor_get(v_r_3564_, 0);
v_size_3572_ = lean_ctor_get(v_impl_3569_, 0);
v_k_3573_ = lean_ctor_get(v_impl_3569_, 1);
v_v_3574_ = lean_ctor_get(v_impl_3569_, 2);
v_l_3575_ = lean_ctor_get(v_impl_3569_, 3);
v_r_3576_ = lean_ctor_get(v_impl_3569_, 4);
lean_inc(v_r_3576_);
v___x_3577_ = lean_unsigned_to_nat(3u);
v___x_3578_ = lean_nat_mul(v___x_3577_, v_size_3571_);
v___x_3579_ = lean_nat_dec_lt(v___x_3578_, v_size_3572_);
lean_dec(v___x_3578_);
if (v___x_3579_ == 0)
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3583_; 
lean_dec(v_r_3576_);
v___x_3580_ = lean_nat_add(v___x_3570_, v_size_3572_);
v___x_3581_ = lean_nat_add(v___x_3580_, v_size_3571_);
lean_dec(v___x_3580_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 3, v_impl_3569_);
lean_ctor_set(v___x_3566_, 0, v___x_3581_);
v___x_3583_ = v___x_3566_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v___x_3581_);
lean_ctor_set(v_reuseFailAlloc_3584_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3584_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3584_, 3, v_impl_3569_);
lean_ctor_set(v_reuseFailAlloc_3584_, 4, v_r_3564_);
v___x_3583_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
return v___x_3583_;
}
}
else
{
lean_object* v___x_3586_; uint8_t v_isShared_3587_; uint8_t v_isSharedCheck_3650_; 
lean_inc(v_l_3575_);
lean_inc(v_v_3574_);
lean_inc(v_k_3573_);
lean_inc(v_size_3572_);
v_isSharedCheck_3650_ = !lean_is_exclusive(v_impl_3569_);
if (v_isSharedCheck_3650_ == 0)
{
lean_object* v_unused_3651_; lean_object* v_unused_3652_; lean_object* v_unused_3653_; lean_object* v_unused_3654_; lean_object* v_unused_3655_; 
v_unused_3651_ = lean_ctor_get(v_impl_3569_, 4);
lean_dec(v_unused_3651_);
v_unused_3652_ = lean_ctor_get(v_impl_3569_, 3);
lean_dec(v_unused_3652_);
v_unused_3653_ = lean_ctor_get(v_impl_3569_, 2);
lean_dec(v_unused_3653_);
v_unused_3654_ = lean_ctor_get(v_impl_3569_, 1);
lean_dec(v_unused_3654_);
v_unused_3655_ = lean_ctor_get(v_impl_3569_, 0);
lean_dec(v_unused_3655_);
v___x_3586_ = v_impl_3569_;
v_isShared_3587_ = v_isSharedCheck_3650_;
goto v_resetjp_3585_;
}
else
{
lean_dec(v_impl_3569_);
v___x_3586_ = lean_box(0);
v_isShared_3587_ = v_isSharedCheck_3650_;
goto v_resetjp_3585_;
}
v_resetjp_3585_:
{
lean_object* v_size_3588_; lean_object* v_size_3589_; lean_object* v_k_3590_; lean_object* v_v_3591_; lean_object* v_l_3592_; lean_object* v_r_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; uint8_t v___x_3596_; 
v_size_3588_ = lean_ctor_get(v_l_3575_, 0);
v_size_3589_ = lean_ctor_get(v_r_3576_, 0);
v_k_3590_ = lean_ctor_get(v_r_3576_, 1);
v_v_3591_ = lean_ctor_get(v_r_3576_, 2);
v_l_3592_ = lean_ctor_get(v_r_3576_, 3);
v_r_3593_ = lean_ctor_get(v_r_3576_, 4);
v___x_3594_ = lean_unsigned_to_nat(2u);
v___x_3595_ = lean_nat_mul(v___x_3594_, v_size_3588_);
v___x_3596_ = lean_nat_dec_lt(v_size_3589_, v___x_3595_);
lean_dec(v___x_3595_);
if (v___x_3596_ == 0)
{
lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3625_; 
lean_inc(v_r_3593_);
lean_inc(v_l_3592_);
lean_inc(v_v_3591_);
lean_inc(v_k_3590_);
v_isSharedCheck_3625_ = !lean_is_exclusive(v_r_3576_);
if (v_isSharedCheck_3625_ == 0)
{
lean_object* v_unused_3626_; lean_object* v_unused_3627_; lean_object* v_unused_3628_; lean_object* v_unused_3629_; lean_object* v_unused_3630_; 
v_unused_3626_ = lean_ctor_get(v_r_3576_, 4);
lean_dec(v_unused_3626_);
v_unused_3627_ = lean_ctor_get(v_r_3576_, 3);
lean_dec(v_unused_3627_);
v_unused_3628_ = lean_ctor_get(v_r_3576_, 2);
lean_dec(v_unused_3628_);
v_unused_3629_ = lean_ctor_get(v_r_3576_, 1);
lean_dec(v_unused_3629_);
v_unused_3630_ = lean_ctor_get(v_r_3576_, 0);
lean_dec(v_unused_3630_);
v___x_3598_ = v_r_3576_;
v_isShared_3599_ = v_isSharedCheck_3625_;
goto v_resetjp_3597_;
}
else
{
lean_dec(v_r_3576_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3625_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___x_3613_; lean_object* v___y_3615_; 
v___x_3600_ = lean_nat_add(v___x_3570_, v_size_3572_);
lean_dec(v_size_3572_);
v___x_3601_ = lean_nat_add(v___x_3600_, v_size_3571_);
lean_dec(v___x_3600_);
v___x_3613_ = lean_nat_add(v___x_3570_, v_size_3588_);
if (lean_obj_tag(v_l_3592_) == 0)
{
lean_object* v_size_3623_; 
v_size_3623_ = lean_ctor_get(v_l_3592_, 0);
lean_inc(v_size_3623_);
v___y_3615_ = v_size_3623_;
goto v___jp_3614_;
}
else
{
lean_object* v___x_3624_; 
v___x_3624_ = lean_unsigned_to_nat(0u);
v___y_3615_ = v___x_3624_;
goto v___jp_3614_;
}
v___jp_3602_:
{
lean_object* v___x_3606_; lean_object* v___x_3608_; 
v___x_3606_ = lean_nat_add(v___y_3603_, v___y_3605_);
lean_dec(v___y_3605_);
lean_dec(v___y_3603_);
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 4, v_r_3564_);
lean_ctor_set(v___x_3598_, 3, v_r_3593_);
lean_ctor_set(v___x_3598_, 2, v_v_3562_);
lean_ctor_set(v___x_3598_, 1, v_k_3561_);
lean_ctor_set(v___x_3598_, 0, v___x_3606_);
v___x_3608_ = v___x_3598_;
goto v_reusejp_3607_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v___x_3606_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3612_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3612_, 3, v_r_3593_);
lean_ctor_set(v_reuseFailAlloc_3612_, 4, v_r_3564_);
v___x_3608_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3607_;
}
v_reusejp_3607_:
{
lean_object* v___x_3610_; 
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 4, v___x_3608_);
lean_ctor_set(v___x_3586_, 3, v___y_3604_);
lean_ctor_set(v___x_3586_, 2, v_v_3591_);
lean_ctor_set(v___x_3586_, 1, v_k_3590_);
lean_ctor_set(v___x_3586_, 0, v___x_3601_);
v___x_3610_ = v___x_3586_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v___x_3601_);
lean_ctor_set(v_reuseFailAlloc_3611_, 1, v_k_3590_);
lean_ctor_set(v_reuseFailAlloc_3611_, 2, v_v_3591_);
lean_ctor_set(v_reuseFailAlloc_3611_, 3, v___y_3604_);
lean_ctor_set(v_reuseFailAlloc_3611_, 4, v___x_3608_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
return v___x_3610_;
}
}
}
v___jp_3614_:
{
lean_object* v___x_3616_; lean_object* v___x_3618_; 
v___x_3616_ = lean_nat_add(v___x_3613_, v___y_3615_);
lean_dec(v___y_3615_);
lean_dec(v___x_3613_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_l_3592_);
lean_ctor_set(v___x_3566_, 3, v_l_3575_);
lean_ctor_set(v___x_3566_, 2, v_v_3574_);
lean_ctor_set(v___x_3566_, 1, v_k_3573_);
lean_ctor_set(v___x_3566_, 0, v___x_3616_);
v___x_3618_ = v___x_3566_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3622_; 
v_reuseFailAlloc_3622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3622_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3622_, 1, v_k_3573_);
lean_ctor_set(v_reuseFailAlloc_3622_, 2, v_v_3574_);
lean_ctor_set(v_reuseFailAlloc_3622_, 3, v_l_3575_);
lean_ctor_set(v_reuseFailAlloc_3622_, 4, v_l_3592_);
v___x_3618_ = v_reuseFailAlloc_3622_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
lean_object* v___x_3619_; 
v___x_3619_ = lean_nat_add(v___x_3570_, v_size_3571_);
if (lean_obj_tag(v_r_3593_) == 0)
{
lean_object* v_size_3620_; 
v_size_3620_ = lean_ctor_get(v_r_3593_, 0);
lean_inc(v_size_3620_);
v___y_3603_ = v___x_3619_;
v___y_3604_ = v___x_3618_;
v___y_3605_ = v_size_3620_;
goto v___jp_3602_;
}
else
{
lean_object* v___x_3621_; 
v___x_3621_ = lean_unsigned_to_nat(0u);
v___y_3603_ = v___x_3619_;
v___y_3604_ = v___x_3618_;
v___y_3605_ = v___x_3621_;
goto v___jp_3602_;
}
}
}
}
}
else
{
lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3636_; 
lean_del_object(v___x_3566_);
v___x_3631_ = lean_nat_add(v___x_3570_, v_size_3572_);
lean_dec(v_size_3572_);
v___x_3632_ = lean_nat_add(v___x_3631_, v_size_3571_);
lean_dec(v___x_3631_);
v___x_3633_ = lean_nat_add(v___x_3570_, v_size_3571_);
v___x_3634_ = lean_nat_add(v___x_3633_, v_size_3589_);
lean_dec(v___x_3633_);
lean_inc_ref(v_r_3564_);
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 4, v_r_3564_);
lean_ctor_set(v___x_3586_, 3, v_r_3576_);
lean_ctor_set(v___x_3586_, 2, v_v_3562_);
lean_ctor_set(v___x_3586_, 1, v_k_3561_);
lean_ctor_set(v___x_3586_, 0, v___x_3634_);
v___x_3636_ = v___x_3586_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v___x_3634_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3649_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3649_, 3, v_r_3576_);
lean_ctor_set(v_reuseFailAlloc_3649_, 4, v_r_3564_);
v___x_3636_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
lean_object* v___x_3638_; uint8_t v_isShared_3639_; uint8_t v_isSharedCheck_3643_; 
v_isSharedCheck_3643_ = !lean_is_exclusive(v_r_3564_);
if (v_isSharedCheck_3643_ == 0)
{
lean_object* v_unused_3644_; lean_object* v_unused_3645_; lean_object* v_unused_3646_; lean_object* v_unused_3647_; lean_object* v_unused_3648_; 
v_unused_3644_ = lean_ctor_get(v_r_3564_, 4);
lean_dec(v_unused_3644_);
v_unused_3645_ = lean_ctor_get(v_r_3564_, 3);
lean_dec(v_unused_3645_);
v_unused_3646_ = lean_ctor_get(v_r_3564_, 2);
lean_dec(v_unused_3646_);
v_unused_3647_ = lean_ctor_get(v_r_3564_, 1);
lean_dec(v_unused_3647_);
v_unused_3648_ = lean_ctor_get(v_r_3564_, 0);
lean_dec(v_unused_3648_);
v___x_3638_ = v_r_3564_;
v_isShared_3639_ = v_isSharedCheck_3643_;
goto v_resetjp_3637_;
}
else
{
lean_dec(v_r_3564_);
v___x_3638_ = lean_box(0);
v_isShared_3639_ = v_isSharedCheck_3643_;
goto v_resetjp_3637_;
}
v_resetjp_3637_:
{
lean_object* v___x_3641_; 
if (v_isShared_3639_ == 0)
{
lean_ctor_set(v___x_3638_, 4, v___x_3636_);
lean_ctor_set(v___x_3638_, 3, v_l_3575_);
lean_ctor_set(v___x_3638_, 2, v_v_3574_);
lean_ctor_set(v___x_3638_, 1, v_k_3573_);
lean_ctor_set(v___x_3638_, 0, v___x_3632_);
v___x_3641_ = v___x_3638_;
goto v_reusejp_3640_;
}
else
{
lean_object* v_reuseFailAlloc_3642_; 
v_reuseFailAlloc_3642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3642_, 0, v___x_3632_);
lean_ctor_set(v_reuseFailAlloc_3642_, 1, v_k_3573_);
lean_ctor_set(v_reuseFailAlloc_3642_, 2, v_v_3574_);
lean_ctor_set(v_reuseFailAlloc_3642_, 3, v_l_3575_);
lean_ctor_set(v_reuseFailAlloc_3642_, 4, v___x_3636_);
v___x_3641_ = v_reuseFailAlloc_3642_;
goto v_reusejp_3640_;
}
v_reusejp_3640_:
{
return v___x_3641_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3656_; 
v_l_3656_ = lean_ctor_get(v_impl_3569_, 3);
if (lean_obj_tag(v_l_3656_) == 0)
{
lean_object* v_r_3657_; lean_object* v_k_3658_; lean_object* v_v_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3670_; 
lean_inc_ref(v_l_3656_);
v_r_3657_ = lean_ctor_get(v_impl_3569_, 4);
v_k_3658_ = lean_ctor_get(v_impl_3569_, 1);
v_v_3659_ = lean_ctor_get(v_impl_3569_, 2);
v_isSharedCheck_3670_ = !lean_is_exclusive(v_impl_3569_);
if (v_isSharedCheck_3670_ == 0)
{
lean_object* v_unused_3671_; lean_object* v_unused_3672_; 
v_unused_3671_ = lean_ctor_get(v_impl_3569_, 3);
lean_dec(v_unused_3671_);
v_unused_3672_ = lean_ctor_get(v_impl_3569_, 0);
lean_dec(v_unused_3672_);
v___x_3661_ = v_impl_3569_;
v_isShared_3662_ = v_isSharedCheck_3670_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_r_3657_);
lean_inc(v_v_3659_);
lean_inc(v_k_3658_);
lean_dec(v_impl_3569_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3670_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3663_; lean_object* v___x_3665_; 
v___x_3663_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3657_);
if (v_isShared_3662_ == 0)
{
lean_ctor_set(v___x_3661_, 3, v_r_3657_);
lean_ctor_set(v___x_3661_, 2, v_v_3562_);
lean_ctor_set(v___x_3661_, 1, v_k_3561_);
lean_ctor_set(v___x_3661_, 0, v___x_3570_);
v___x_3665_ = v___x_3661_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3570_);
lean_ctor_set(v_reuseFailAlloc_3669_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3669_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3669_, 3, v_r_3657_);
lean_ctor_set(v_reuseFailAlloc_3669_, 4, v_r_3657_);
v___x_3665_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
lean_object* v___x_3667_; 
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v___x_3665_);
lean_ctor_set(v___x_3566_, 3, v_l_3656_);
lean_ctor_set(v___x_3566_, 2, v_v_3659_);
lean_ctor_set(v___x_3566_, 1, v_k_3658_);
lean_ctor_set(v___x_3566_, 0, v___x_3663_);
v___x_3667_ = v___x_3566_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3663_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v_k_3658_);
lean_ctor_set(v_reuseFailAlloc_3668_, 2, v_v_3659_);
lean_ctor_set(v_reuseFailAlloc_3668_, 3, v_l_3656_);
lean_ctor_set(v_reuseFailAlloc_3668_, 4, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
}
else
{
lean_object* v_r_3673_; 
v_r_3673_ = lean_ctor_get(v_impl_3569_, 4);
lean_inc(v_r_3673_);
if (lean_obj_tag(v_r_3673_) == 0)
{
lean_object* v_k_3674_; lean_object* v_v_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3698_; 
lean_inc(v_l_3656_);
v_k_3674_ = lean_ctor_get(v_impl_3569_, 1);
v_v_3675_ = lean_ctor_get(v_impl_3569_, 2);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_impl_3569_);
if (v_isSharedCheck_3698_ == 0)
{
lean_object* v_unused_3699_; lean_object* v_unused_3700_; lean_object* v_unused_3701_; 
v_unused_3699_ = lean_ctor_get(v_impl_3569_, 4);
lean_dec(v_unused_3699_);
v_unused_3700_ = lean_ctor_get(v_impl_3569_, 3);
lean_dec(v_unused_3700_);
v_unused_3701_ = lean_ctor_get(v_impl_3569_, 0);
lean_dec(v_unused_3701_);
v___x_3677_ = v_impl_3569_;
v_isShared_3678_ = v_isSharedCheck_3698_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_v_3675_);
lean_inc(v_k_3674_);
lean_dec(v_impl_3569_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3698_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v_k_3679_; lean_object* v_v_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3694_; 
v_k_3679_ = lean_ctor_get(v_r_3673_, 1);
v_v_3680_ = lean_ctor_get(v_r_3673_, 2);
v_isSharedCheck_3694_ = !lean_is_exclusive(v_r_3673_);
if (v_isSharedCheck_3694_ == 0)
{
lean_object* v_unused_3695_; lean_object* v_unused_3696_; lean_object* v_unused_3697_; 
v_unused_3695_ = lean_ctor_get(v_r_3673_, 4);
lean_dec(v_unused_3695_);
v_unused_3696_ = lean_ctor_get(v_r_3673_, 3);
lean_dec(v_unused_3696_);
v_unused_3697_ = lean_ctor_get(v_r_3673_, 0);
lean_dec(v_unused_3697_);
v___x_3682_ = v_r_3673_;
v_isShared_3683_ = v_isSharedCheck_3694_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_v_3680_);
lean_inc(v_k_3679_);
lean_dec(v_r_3673_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3694_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3684_; lean_object* v___x_3686_; 
v___x_3684_ = lean_unsigned_to_nat(3u);
if (v_isShared_3683_ == 0)
{
lean_ctor_set(v___x_3682_, 4, v_l_3656_);
lean_ctor_set(v___x_3682_, 3, v_l_3656_);
lean_ctor_set(v___x_3682_, 2, v_v_3675_);
lean_ctor_set(v___x_3682_, 1, v_k_3674_);
lean_ctor_set(v___x_3682_, 0, v___x_3570_);
v___x_3686_ = v___x_3682_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v___x_3570_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v_k_3674_);
lean_ctor_set(v_reuseFailAlloc_3693_, 2, v_v_3675_);
lean_ctor_set(v_reuseFailAlloc_3693_, 3, v_l_3656_);
lean_ctor_set(v_reuseFailAlloc_3693_, 4, v_l_3656_);
v___x_3686_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
lean_object* v___x_3688_; 
if (v_isShared_3678_ == 0)
{
lean_ctor_set(v___x_3677_, 4, v_l_3656_);
lean_ctor_set(v___x_3677_, 2, v_v_3562_);
lean_ctor_set(v___x_3677_, 1, v_k_3561_);
lean_ctor_set(v___x_3677_, 0, v___x_3570_);
v___x_3688_ = v___x_3677_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v___x_3570_);
lean_ctor_set(v_reuseFailAlloc_3692_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3692_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3692_, 3, v_l_3656_);
lean_ctor_set(v_reuseFailAlloc_3692_, 4, v_l_3656_);
v___x_3688_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
lean_object* v___x_3690_; 
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v___x_3688_);
lean_ctor_set(v___x_3566_, 3, v___x_3686_);
lean_ctor_set(v___x_3566_, 2, v_v_3680_);
lean_ctor_set(v___x_3566_, 1, v_k_3679_);
lean_ctor_set(v___x_3566_, 0, v___x_3684_);
v___x_3690_ = v___x_3566_;
goto v_reusejp_3689_;
}
else
{
lean_object* v_reuseFailAlloc_3691_; 
v_reuseFailAlloc_3691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3691_, 0, v___x_3684_);
lean_ctor_set(v_reuseFailAlloc_3691_, 1, v_k_3679_);
lean_ctor_set(v_reuseFailAlloc_3691_, 2, v_v_3680_);
lean_ctor_set(v_reuseFailAlloc_3691_, 3, v___x_3686_);
lean_ctor_set(v_reuseFailAlloc_3691_, 4, v___x_3688_);
v___x_3690_ = v_reuseFailAlloc_3691_;
goto v_reusejp_3689_;
}
v_reusejp_3689_:
{
return v___x_3690_;
}
}
}
}
}
}
else
{
lean_object* v___x_3702_; lean_object* v___x_3704_; 
v___x_3702_ = lean_unsigned_to_nat(2u);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_r_3673_);
lean_ctor_set(v___x_3566_, 3, v_impl_3569_);
lean_ctor_set(v___x_3566_, 0, v___x_3702_);
v___x_3704_ = v___x_3566_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3705_; 
v_reuseFailAlloc_3705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3705_, 0, v___x_3702_);
lean_ctor_set(v_reuseFailAlloc_3705_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3705_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3705_, 3, v_impl_3569_);
lean_ctor_set(v_reuseFailAlloc_3705_, 4, v_r_3673_);
v___x_3704_ = v_reuseFailAlloc_3705_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
return v___x_3704_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3707_; 
lean_dec(v_v_3562_);
lean_dec(v_k_3561_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 2, v_v_3558_);
lean_ctor_set(v___x_3566_, 1, v_k_3557_);
v___x_3707_ = v___x_3566_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v_size_3560_);
lean_ctor_set(v_reuseFailAlloc_3708_, 1, v_k_3557_);
lean_ctor_set(v_reuseFailAlloc_3708_, 2, v_v_3558_);
lean_ctor_set(v_reuseFailAlloc_3708_, 3, v_l_3563_);
lean_ctor_set(v_reuseFailAlloc_3708_, 4, v_r_3564_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
}
}
default: 
{
lean_object* v_impl_3709_; lean_object* v___x_3710_; 
lean_dec(v_size_3560_);
v_impl_3709_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_3557_, v_v_3558_, v_r_3564_);
v___x_3710_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_3563_) == 0)
{
lean_object* v_size_3711_; lean_object* v_size_3712_; lean_object* v_k_3713_; lean_object* v_v_3714_; lean_object* v_l_3715_; lean_object* v_r_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; uint8_t v___x_3719_; 
v_size_3711_ = lean_ctor_get(v_l_3563_, 0);
v_size_3712_ = lean_ctor_get(v_impl_3709_, 0);
v_k_3713_ = lean_ctor_get(v_impl_3709_, 1);
v_v_3714_ = lean_ctor_get(v_impl_3709_, 2);
v_l_3715_ = lean_ctor_get(v_impl_3709_, 3);
lean_inc(v_l_3715_);
v_r_3716_ = lean_ctor_get(v_impl_3709_, 4);
v___x_3717_ = lean_unsigned_to_nat(3u);
v___x_3718_ = lean_nat_mul(v___x_3717_, v_size_3711_);
v___x_3719_ = lean_nat_dec_lt(v___x_3718_, v_size_3712_);
lean_dec(v___x_3718_);
if (v___x_3719_ == 0)
{
lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3723_; 
lean_dec(v_l_3715_);
v___x_3720_ = lean_nat_add(v___x_3710_, v_size_3711_);
v___x_3721_ = lean_nat_add(v___x_3720_, v_size_3712_);
lean_dec(v___x_3720_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_impl_3709_);
lean_ctor_set(v___x_3566_, 0, v___x_3721_);
v___x_3723_ = v___x_3566_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3721_);
lean_ctor_set(v_reuseFailAlloc_3724_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3724_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3724_, 3, v_l_3563_);
lean_ctor_set(v_reuseFailAlloc_3724_, 4, v_impl_3709_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
else
{
lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3788_; 
lean_inc(v_r_3716_);
lean_inc(v_v_3714_);
lean_inc(v_k_3713_);
lean_inc(v_size_3712_);
v_isSharedCheck_3788_ = !lean_is_exclusive(v_impl_3709_);
if (v_isSharedCheck_3788_ == 0)
{
lean_object* v_unused_3789_; lean_object* v_unused_3790_; lean_object* v_unused_3791_; lean_object* v_unused_3792_; lean_object* v_unused_3793_; 
v_unused_3789_ = lean_ctor_get(v_impl_3709_, 4);
lean_dec(v_unused_3789_);
v_unused_3790_ = lean_ctor_get(v_impl_3709_, 3);
lean_dec(v_unused_3790_);
v_unused_3791_ = lean_ctor_get(v_impl_3709_, 2);
lean_dec(v_unused_3791_);
v_unused_3792_ = lean_ctor_get(v_impl_3709_, 1);
lean_dec(v_unused_3792_);
v_unused_3793_ = lean_ctor_get(v_impl_3709_, 0);
lean_dec(v_unused_3793_);
v___x_3726_ = v_impl_3709_;
v_isShared_3727_ = v_isSharedCheck_3788_;
goto v_resetjp_3725_;
}
else
{
lean_dec(v_impl_3709_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3788_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v_size_3728_; lean_object* v_k_3729_; lean_object* v_v_3730_; lean_object* v_l_3731_; lean_object* v_r_3732_; lean_object* v_size_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; uint8_t v___x_3736_; 
v_size_3728_ = lean_ctor_get(v_l_3715_, 0);
v_k_3729_ = lean_ctor_get(v_l_3715_, 1);
v_v_3730_ = lean_ctor_get(v_l_3715_, 2);
v_l_3731_ = lean_ctor_get(v_l_3715_, 3);
v_r_3732_ = lean_ctor_get(v_l_3715_, 4);
v_size_3733_ = lean_ctor_get(v_r_3716_, 0);
v___x_3734_ = lean_unsigned_to_nat(2u);
v___x_3735_ = lean_nat_mul(v___x_3734_, v_size_3733_);
v___x_3736_ = lean_nat_dec_lt(v_size_3728_, v___x_3735_);
lean_dec(v___x_3735_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3764_; 
lean_inc(v_r_3732_);
lean_inc(v_l_3731_);
lean_inc(v_v_3730_);
lean_inc(v_k_3729_);
v_isSharedCheck_3764_ = !lean_is_exclusive(v_l_3715_);
if (v_isSharedCheck_3764_ == 0)
{
lean_object* v_unused_3765_; lean_object* v_unused_3766_; lean_object* v_unused_3767_; lean_object* v_unused_3768_; lean_object* v_unused_3769_; 
v_unused_3765_ = lean_ctor_get(v_l_3715_, 4);
lean_dec(v_unused_3765_);
v_unused_3766_ = lean_ctor_get(v_l_3715_, 3);
lean_dec(v_unused_3766_);
v_unused_3767_ = lean_ctor_get(v_l_3715_, 2);
lean_dec(v_unused_3767_);
v_unused_3768_ = lean_ctor_get(v_l_3715_, 1);
lean_dec(v_unused_3768_);
v_unused_3769_ = lean_ctor_get(v_l_3715_, 0);
lean_dec(v_unused_3769_);
v___x_3738_ = v_l_3715_;
v_isShared_3739_ = v_isSharedCheck_3764_;
goto v_resetjp_3737_;
}
else
{
lean_dec(v_l_3715_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3764_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3754_; 
v___x_3740_ = lean_nat_add(v___x_3710_, v_size_3711_);
v___x_3741_ = lean_nat_add(v___x_3740_, v_size_3712_);
lean_dec(v_size_3712_);
if (lean_obj_tag(v_l_3731_) == 0)
{
lean_object* v_size_3762_; 
v_size_3762_ = lean_ctor_get(v_l_3731_, 0);
lean_inc(v_size_3762_);
v___y_3754_ = v_size_3762_;
goto v___jp_3753_;
}
else
{
lean_object* v___x_3763_; 
v___x_3763_ = lean_unsigned_to_nat(0u);
v___y_3754_ = v___x_3763_;
goto v___jp_3753_;
}
v___jp_3742_:
{
lean_object* v___x_3746_; lean_object* v___x_3748_; 
v___x_3746_ = lean_nat_add(v___y_3744_, v___y_3745_);
lean_dec(v___y_3745_);
lean_dec(v___y_3744_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 4, v_r_3716_);
lean_ctor_set(v___x_3738_, 3, v_r_3732_);
lean_ctor_set(v___x_3738_, 2, v_v_3714_);
lean_ctor_set(v___x_3738_, 1, v_k_3713_);
lean_ctor_set(v___x_3738_, 0, v___x_3746_);
v___x_3748_ = v___x_3738_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3752_; 
v_reuseFailAlloc_3752_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3752_, 0, v___x_3746_);
lean_ctor_set(v_reuseFailAlloc_3752_, 1, v_k_3713_);
lean_ctor_set(v_reuseFailAlloc_3752_, 2, v_v_3714_);
lean_ctor_set(v_reuseFailAlloc_3752_, 3, v_r_3732_);
lean_ctor_set(v_reuseFailAlloc_3752_, 4, v_r_3716_);
v___x_3748_ = v_reuseFailAlloc_3752_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
lean_object* v___x_3750_; 
if (v_isShared_3727_ == 0)
{
lean_ctor_set(v___x_3726_, 4, v___x_3748_);
lean_ctor_set(v___x_3726_, 3, v___y_3743_);
lean_ctor_set(v___x_3726_, 2, v_v_3730_);
lean_ctor_set(v___x_3726_, 1, v_k_3729_);
lean_ctor_set(v___x_3726_, 0, v___x_3741_);
v___x_3750_ = v___x_3726_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3741_);
lean_ctor_set(v_reuseFailAlloc_3751_, 1, v_k_3729_);
lean_ctor_set(v_reuseFailAlloc_3751_, 2, v_v_3730_);
lean_ctor_set(v_reuseFailAlloc_3751_, 3, v___y_3743_);
lean_ctor_set(v_reuseFailAlloc_3751_, 4, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
v___jp_3753_:
{
lean_object* v___x_3755_; lean_object* v___x_3757_; 
v___x_3755_ = lean_nat_add(v___x_3740_, v___y_3754_);
lean_dec(v___y_3754_);
lean_dec(v___x_3740_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_l_3731_);
lean_ctor_set(v___x_3566_, 0, v___x_3755_);
v___x_3757_ = v___x_3566_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3761_; 
v_reuseFailAlloc_3761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3761_, 0, v___x_3755_);
lean_ctor_set(v_reuseFailAlloc_3761_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3761_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3761_, 3, v_l_3563_);
lean_ctor_set(v_reuseFailAlloc_3761_, 4, v_l_3731_);
v___x_3757_ = v_reuseFailAlloc_3761_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_nat_add(v___x_3710_, v_size_3733_);
if (lean_obj_tag(v_r_3732_) == 0)
{
lean_object* v_size_3759_; 
v_size_3759_ = lean_ctor_get(v_r_3732_, 0);
lean_inc(v_size_3759_);
v___y_3743_ = v___x_3757_;
v___y_3744_ = v___x_3758_;
v___y_3745_ = v_size_3759_;
goto v___jp_3742_;
}
else
{
lean_object* v___x_3760_; 
v___x_3760_ = lean_unsigned_to_nat(0u);
v___y_3743_ = v___x_3757_;
v___y_3744_ = v___x_3758_;
v___y_3745_ = v___x_3760_;
goto v___jp_3742_;
}
}
}
}
}
else
{
lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3774_; 
lean_del_object(v___x_3566_);
v___x_3770_ = lean_nat_add(v___x_3710_, v_size_3711_);
v___x_3771_ = lean_nat_add(v___x_3770_, v_size_3712_);
lean_dec(v_size_3712_);
v___x_3772_ = lean_nat_add(v___x_3770_, v_size_3728_);
lean_dec(v___x_3770_);
lean_inc_ref(v_l_3563_);
if (v_isShared_3727_ == 0)
{
lean_ctor_set(v___x_3726_, 4, v_l_3715_);
lean_ctor_set(v___x_3726_, 3, v_l_3563_);
lean_ctor_set(v___x_3726_, 2, v_v_3562_);
lean_ctor_set(v___x_3726_, 1, v_k_3561_);
lean_ctor_set(v___x_3726_, 0, v___x_3772_);
v___x_3774_ = v___x_3726_;
goto v_reusejp_3773_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v___x_3772_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3787_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3787_, 3, v_l_3563_);
lean_ctor_set(v_reuseFailAlloc_3787_, 4, v_l_3715_);
v___x_3774_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3773_;
}
v_reusejp_3773_:
{
lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3781_; 
v_isSharedCheck_3781_ = !lean_is_exclusive(v_l_3563_);
if (v_isSharedCheck_3781_ == 0)
{
lean_object* v_unused_3782_; lean_object* v_unused_3783_; lean_object* v_unused_3784_; lean_object* v_unused_3785_; lean_object* v_unused_3786_; 
v_unused_3782_ = lean_ctor_get(v_l_3563_, 4);
lean_dec(v_unused_3782_);
v_unused_3783_ = lean_ctor_get(v_l_3563_, 3);
lean_dec(v_unused_3783_);
v_unused_3784_ = lean_ctor_get(v_l_3563_, 2);
lean_dec(v_unused_3784_);
v_unused_3785_ = lean_ctor_get(v_l_3563_, 1);
lean_dec(v_unused_3785_);
v_unused_3786_ = lean_ctor_get(v_l_3563_, 0);
lean_dec(v_unused_3786_);
v___x_3776_ = v_l_3563_;
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
else
{
lean_dec(v_l_3563_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v___x_3779_; 
if (v_isShared_3777_ == 0)
{
lean_ctor_set(v___x_3776_, 4, v_r_3716_);
lean_ctor_set(v___x_3776_, 3, v___x_3774_);
lean_ctor_set(v___x_3776_, 2, v_v_3714_);
lean_ctor_set(v___x_3776_, 1, v_k_3713_);
lean_ctor_set(v___x_3776_, 0, v___x_3771_);
v___x_3779_ = v___x_3776_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v___x_3771_);
lean_ctor_set(v_reuseFailAlloc_3780_, 1, v_k_3713_);
lean_ctor_set(v_reuseFailAlloc_3780_, 2, v_v_3714_);
lean_ctor_set(v_reuseFailAlloc_3780_, 3, v___x_3774_);
lean_ctor_set(v_reuseFailAlloc_3780_, 4, v_r_3716_);
v___x_3779_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
return v___x_3779_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3794_; 
v_l_3794_ = lean_ctor_get(v_impl_3709_, 3);
lean_inc(v_l_3794_);
if (lean_obj_tag(v_l_3794_) == 0)
{
lean_object* v_r_3795_; lean_object* v_k_3796_; lean_object* v_v_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3820_; 
v_r_3795_ = lean_ctor_get(v_impl_3709_, 4);
v_k_3796_ = lean_ctor_get(v_impl_3709_, 1);
v_v_3797_ = lean_ctor_get(v_impl_3709_, 2);
v_isSharedCheck_3820_ = !lean_is_exclusive(v_impl_3709_);
if (v_isSharedCheck_3820_ == 0)
{
lean_object* v_unused_3821_; lean_object* v_unused_3822_; 
v_unused_3821_ = lean_ctor_get(v_impl_3709_, 3);
lean_dec(v_unused_3821_);
v_unused_3822_ = lean_ctor_get(v_impl_3709_, 0);
lean_dec(v_unused_3822_);
v___x_3799_ = v_impl_3709_;
v_isShared_3800_ = v_isSharedCheck_3820_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_r_3795_);
lean_inc(v_v_3797_);
lean_inc(v_k_3796_);
lean_dec(v_impl_3709_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3820_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
lean_object* v_k_3801_; lean_object* v_v_3802_; lean_object* v___x_3804_; uint8_t v_isShared_3805_; uint8_t v_isSharedCheck_3816_; 
v_k_3801_ = lean_ctor_get(v_l_3794_, 1);
v_v_3802_ = lean_ctor_get(v_l_3794_, 2);
v_isSharedCheck_3816_ = !lean_is_exclusive(v_l_3794_);
if (v_isSharedCheck_3816_ == 0)
{
lean_object* v_unused_3817_; lean_object* v_unused_3818_; lean_object* v_unused_3819_; 
v_unused_3817_ = lean_ctor_get(v_l_3794_, 4);
lean_dec(v_unused_3817_);
v_unused_3818_ = lean_ctor_get(v_l_3794_, 3);
lean_dec(v_unused_3818_);
v_unused_3819_ = lean_ctor_get(v_l_3794_, 0);
lean_dec(v_unused_3819_);
v___x_3804_ = v_l_3794_;
v_isShared_3805_ = v_isSharedCheck_3816_;
goto v_resetjp_3803_;
}
else
{
lean_inc(v_v_3802_);
lean_inc(v_k_3801_);
lean_dec(v_l_3794_);
v___x_3804_ = lean_box(0);
v_isShared_3805_ = v_isSharedCheck_3816_;
goto v_resetjp_3803_;
}
v_resetjp_3803_:
{
lean_object* v___x_3806_; lean_object* v___x_3808_; 
v___x_3806_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3795_, 2);
if (v_isShared_3805_ == 0)
{
lean_ctor_set(v___x_3804_, 4, v_r_3795_);
lean_ctor_set(v___x_3804_, 3, v_r_3795_);
lean_ctor_set(v___x_3804_, 2, v_v_3562_);
lean_ctor_set(v___x_3804_, 1, v_k_3561_);
lean_ctor_set(v___x_3804_, 0, v___x_3710_);
v___x_3808_ = v___x_3804_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3815_; 
v_reuseFailAlloc_3815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3815_, 0, v___x_3710_);
lean_ctor_set(v_reuseFailAlloc_3815_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3815_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3815_, 3, v_r_3795_);
lean_ctor_set(v_reuseFailAlloc_3815_, 4, v_r_3795_);
v___x_3808_ = v_reuseFailAlloc_3815_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3810_; 
lean_inc(v_r_3795_);
if (v_isShared_3800_ == 0)
{
lean_ctor_set(v___x_3799_, 3, v_r_3795_);
lean_ctor_set(v___x_3799_, 0, v___x_3710_);
v___x_3810_ = v___x_3799_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3710_);
lean_ctor_set(v_reuseFailAlloc_3814_, 1, v_k_3796_);
lean_ctor_set(v_reuseFailAlloc_3814_, 2, v_v_3797_);
lean_ctor_set(v_reuseFailAlloc_3814_, 3, v_r_3795_);
lean_ctor_set(v_reuseFailAlloc_3814_, 4, v_r_3795_);
v___x_3810_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
lean_object* v___x_3812_; 
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v___x_3810_);
lean_ctor_set(v___x_3566_, 3, v___x_3808_);
lean_ctor_set(v___x_3566_, 2, v_v_3802_);
lean_ctor_set(v___x_3566_, 1, v_k_3801_);
lean_ctor_set(v___x_3566_, 0, v___x_3806_);
v___x_3812_ = v___x_3566_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v___x_3806_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v_k_3801_);
lean_ctor_set(v_reuseFailAlloc_3813_, 2, v_v_3802_);
lean_ctor_set(v_reuseFailAlloc_3813_, 3, v___x_3808_);
lean_ctor_set(v_reuseFailAlloc_3813_, 4, v___x_3810_);
v___x_3812_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
return v___x_3812_;
}
}
}
}
}
}
else
{
lean_object* v_r_3823_; 
v_r_3823_ = lean_ctor_get(v_impl_3709_, 4);
lean_inc(v_r_3823_);
if (lean_obj_tag(v_r_3823_) == 0)
{
lean_object* v_k_3824_; lean_object* v_v_3825_; lean_object* v___x_3827_; uint8_t v_isShared_3828_; uint8_t v_isSharedCheck_3836_; 
v_k_3824_ = lean_ctor_get(v_impl_3709_, 1);
v_v_3825_ = lean_ctor_get(v_impl_3709_, 2);
v_isSharedCheck_3836_ = !lean_is_exclusive(v_impl_3709_);
if (v_isSharedCheck_3836_ == 0)
{
lean_object* v_unused_3837_; lean_object* v_unused_3838_; lean_object* v_unused_3839_; 
v_unused_3837_ = lean_ctor_get(v_impl_3709_, 4);
lean_dec(v_unused_3837_);
v_unused_3838_ = lean_ctor_get(v_impl_3709_, 3);
lean_dec(v_unused_3838_);
v_unused_3839_ = lean_ctor_get(v_impl_3709_, 0);
lean_dec(v_unused_3839_);
v___x_3827_ = v_impl_3709_;
v_isShared_3828_ = v_isSharedCheck_3836_;
goto v_resetjp_3826_;
}
else
{
lean_inc(v_v_3825_);
lean_inc(v_k_3824_);
lean_dec(v_impl_3709_);
v___x_3827_ = lean_box(0);
v_isShared_3828_ = v_isSharedCheck_3836_;
goto v_resetjp_3826_;
}
v_resetjp_3826_:
{
lean_object* v___x_3829_; lean_object* v___x_3831_; 
v___x_3829_ = lean_unsigned_to_nat(3u);
if (v_isShared_3828_ == 0)
{
lean_ctor_set(v___x_3827_, 4, v_l_3794_);
lean_ctor_set(v___x_3827_, 2, v_v_3562_);
lean_ctor_set(v___x_3827_, 1, v_k_3561_);
lean_ctor_set(v___x_3827_, 0, v___x_3710_);
v___x_3831_ = v___x_3827_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v___x_3710_);
lean_ctor_set(v_reuseFailAlloc_3835_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3835_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3835_, 3, v_l_3794_);
lean_ctor_set(v_reuseFailAlloc_3835_, 4, v_l_3794_);
v___x_3831_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
lean_object* v___x_3833_; 
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_r_3823_);
lean_ctor_set(v___x_3566_, 3, v___x_3831_);
lean_ctor_set(v___x_3566_, 2, v_v_3825_);
lean_ctor_set(v___x_3566_, 1, v_k_3824_);
lean_ctor_set(v___x_3566_, 0, v___x_3829_);
v___x_3833_ = v___x_3566_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v___x_3829_);
lean_ctor_set(v_reuseFailAlloc_3834_, 1, v_k_3824_);
lean_ctor_set(v_reuseFailAlloc_3834_, 2, v_v_3825_);
lean_ctor_set(v_reuseFailAlloc_3834_, 3, v___x_3831_);
lean_ctor_set(v_reuseFailAlloc_3834_, 4, v_r_3823_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
return v___x_3833_;
}
}
}
}
else
{
lean_object* v___x_3840_; lean_object* v___x_3842_; 
v___x_3840_ = lean_unsigned_to_nat(2u);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 4, v_impl_3709_);
lean_ctor_set(v___x_3566_, 3, v_r_3823_);
lean_ctor_set(v___x_3566_, 0, v___x_3840_);
v___x_3842_ = v___x_3566_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3840_);
lean_ctor_set(v_reuseFailAlloc_3843_, 1, v_k_3561_);
lean_ctor_set(v_reuseFailAlloc_3843_, 2, v_v_3562_);
lean_ctor_set(v_reuseFailAlloc_3843_, 3, v_r_3823_);
lean_ctor_set(v_reuseFailAlloc_3843_, 4, v_impl_3709_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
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
lean_object* v___x_3845_; lean_object* v___x_3846_; 
v___x_3845_ = lean_unsigned_to_nat(1u);
v___x_3846_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3846_, 0, v___x_3845_);
lean_ctor_set(v___x_3846_, 1, v_k_3557_);
lean_ctor_set(v___x_3846_, 2, v_v_3558_);
lean_ctor_set(v___x_3846_, 3, v_t_3559_);
lean_ctor_set(v___x_3846_, 4, v_t_3559_);
return v___x_3846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_3847_, size_t v_sz_3848_, size_t v_i_3849_, lean_object* v_b_3850_){
_start:
{
uint8_t v___x_3851_; 
v___x_3851_ = lean_usize_dec_lt(v_i_3849_, v_sz_3848_);
if (v___x_3851_ == 0)
{
return v_b_3850_;
}
else
{
lean_object* v_a_3852_; lean_object* v_fst_3853_; lean_object* v_snd_3854_; lean_object* v_r_3855_; size_t v___x_3856_; size_t v___x_3857_; 
v_a_3852_ = lean_array_uget_borrowed(v_as_3847_, v_i_3849_);
v_fst_3853_ = lean_ctor_get(v_a_3852_, 0);
v_snd_3854_ = lean_ctor_get(v_a_3852_, 1);
lean_inc(v_snd_3854_);
lean_inc(v_fst_3853_);
v_r_3855_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_3853_, v_snd_3854_, v_b_3850_);
v___x_3856_ = ((size_t)1ULL);
v___x_3857_ = lean_usize_add(v_i_3849_, v___x_3856_);
v_i_3849_ = v___x_3857_;
v_b_3850_ = v_r_3855_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_3859_, lean_object* v_sz_3860_, lean_object* v_i_3861_, lean_object* v_b_3862_){
_start:
{
size_t v_sz_boxed_3863_; size_t v_i_boxed_3864_; lean_object* v_res_3865_; 
v_sz_boxed_3863_ = lean_unbox_usize(v_sz_3860_);
lean_dec(v_sz_3860_);
v_i_boxed_3864_ = lean_unbox_usize(v_i_3861_);
lean_dec(v_i_3861_);
v_res_3865_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_3859_, v_sz_boxed_3863_, v_i_boxed_3864_, v_b_3862_);
lean_dec_ref(v_as_3859_);
return v_res_3865_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_3868_, lean_object* v_x_3869_){
_start:
{
lean_object* v___y_3871_; 
if (lean_obj_tag(v_x_3869_) == 0)
{
lean_object* v___x_3874_; 
v___x_3874_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_3871_ = v___x_3874_;
goto v___jp_3870_;
}
else
{
lean_object* v_val_3875_; 
v_val_3875_ = lean_ctor_get(v_x_3869_, 0);
lean_inc(v_val_3875_);
lean_dec_ref_known(v_x_3869_, 1);
v___y_3871_ = v_val_3875_;
goto v___jp_3870_;
}
v___jp_3870_:
{
lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___x_3872_ = lean_array_push(v___y_3871_, v_a_3868_);
v___x_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3872_);
return v___x_3873_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_3876_, lean_object* v_a_3877_, lean_object* v_x_3878_){
_start:
{
if (lean_obj_tag(v_x_3878_) == 0)
{
lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v_val_3881_; lean_object* v___x_3882_; 
v___x_3879_ = lean_box(0);
v___x_3880_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_3876_, v___x_3879_);
v_val_3881_ = lean_ctor_get(v___x_3880_, 0);
lean_inc(v_val_3881_);
lean_dec(v___x_3880_);
v___x_3882_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3882_, 0, v_a_3877_);
lean_ctor_set(v___x_3882_, 1, v_val_3881_);
lean_ctor_set(v___x_3882_, 2, v_x_3878_);
return v___x_3882_;
}
else
{
lean_object* v_key_3883_; lean_object* v_value_3884_; lean_object* v_tail_3885_; lean_object* v___x_3887_; uint8_t v_isShared_3888_; uint8_t v_isSharedCheck_3900_; 
v_key_3883_ = lean_ctor_get(v_x_3878_, 0);
v_value_3884_ = lean_ctor_get(v_x_3878_, 1);
v_tail_3885_ = lean_ctor_get(v_x_3878_, 2);
v_isSharedCheck_3900_ = !lean_is_exclusive(v_x_3878_);
if (v_isSharedCheck_3900_ == 0)
{
v___x_3887_ = v_x_3878_;
v_isShared_3888_ = v_isSharedCheck_3900_;
goto v_resetjp_3886_;
}
else
{
lean_inc(v_tail_3885_);
lean_inc(v_value_3884_);
lean_inc(v_key_3883_);
lean_dec(v_x_3878_);
v___x_3887_ = lean_box(0);
v_isShared_3888_ = v_isSharedCheck_3900_;
goto v_resetjp_3886_;
}
v_resetjp_3886_:
{
uint8_t v___x_3889_; 
v___x_3889_ = lean_name_eq(v_key_3883_, v_a_3877_);
if (v___x_3889_ == 0)
{
lean_object* v_tail_3890_; lean_object* v___x_3892_; 
v_tail_3890_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_3876_, v_a_3877_, v_tail_3885_);
if (v_isShared_3888_ == 0)
{
lean_ctor_set(v___x_3887_, 2, v_tail_3890_);
v___x_3892_ = v___x_3887_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v_key_3883_);
lean_ctor_set(v_reuseFailAlloc_3893_, 1, v_value_3884_);
lean_ctor_set(v_reuseFailAlloc_3893_, 2, v_tail_3890_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
return v___x_3892_;
}
}
else
{
lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v_val_3896_; lean_object* v___x_3898_; 
lean_dec(v_key_3883_);
v___x_3894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3894_, 0, v_value_3884_);
v___x_3895_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_3876_, v___x_3894_);
v_val_3896_ = lean_ctor_get(v___x_3895_, 0);
lean_inc(v_val_3896_);
lean_dec(v___x_3895_);
if (v_isShared_3888_ == 0)
{
lean_ctor_set(v___x_3887_, 1, v_val_3896_);
lean_ctor_set(v___x_3887_, 0, v_a_3877_);
v___x_3898_ = v___x_3887_;
goto v_reusejp_3897_;
}
else
{
lean_object* v_reuseFailAlloc_3899_; 
v_reuseFailAlloc_3899_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3899_, 0, v_a_3877_);
lean_ctor_set(v_reuseFailAlloc_3899_, 1, v_val_3896_);
lean_ctor_set(v_reuseFailAlloc_3899_, 2, v_tail_3885_);
v___x_3898_ = v_reuseFailAlloc_3899_;
goto v_reusejp_3897_;
}
v_reusejp_3897_:
{
return v___x_3898_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_3901_, lean_object* v_x_3902_){
_start:
{
if (lean_obj_tag(v_x_3902_) == 0)
{
return v_x_3901_;
}
else
{
lean_object* v_key_3903_; lean_object* v_value_3904_; lean_object* v_tail_3905_; lean_object* v___x_3907_; uint8_t v_isShared_3908_; uint8_t v_isSharedCheck_3931_; 
v_key_3903_ = lean_ctor_get(v_x_3902_, 0);
v_value_3904_ = lean_ctor_get(v_x_3902_, 1);
v_tail_3905_ = lean_ctor_get(v_x_3902_, 2);
v_isSharedCheck_3931_ = !lean_is_exclusive(v_x_3902_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3907_ = v_x_3902_;
v_isShared_3908_ = v_isSharedCheck_3931_;
goto v_resetjp_3906_;
}
else
{
lean_inc(v_tail_3905_);
lean_inc(v_value_3904_);
lean_inc(v_key_3903_);
lean_dec(v_x_3902_);
v___x_3907_ = lean_box(0);
v_isShared_3908_ = v_isSharedCheck_3931_;
goto v_resetjp_3906_;
}
v_resetjp_3906_:
{
lean_object* v___x_3909_; uint64_t v___y_3911_; 
v___x_3909_ = lean_array_get_size(v_x_3901_);
if (lean_obj_tag(v_key_3903_) == 0)
{
uint64_t v___x_3929_; 
v___x_3929_ = 1723ULL;
v___y_3911_ = v___x_3929_;
goto v___jp_3910_;
}
else
{
uint64_t v_hash_3930_; 
v_hash_3930_ = lean_ctor_get_uint64(v_key_3903_, sizeof(void*)*2);
v___y_3911_ = v_hash_3930_;
goto v___jp_3910_;
}
v___jp_3910_:
{
uint64_t v___x_3912_; uint64_t v___x_3913_; uint64_t v_fold_3914_; uint64_t v___x_3915_; uint64_t v___x_3916_; uint64_t v___x_3917_; size_t v___x_3918_; size_t v___x_3919_; size_t v___x_3920_; size_t v___x_3921_; size_t v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3925_; 
v___x_3912_ = 32ULL;
v___x_3913_ = lean_uint64_shift_right(v___y_3911_, v___x_3912_);
v_fold_3914_ = lean_uint64_xor(v___y_3911_, v___x_3913_);
v___x_3915_ = 16ULL;
v___x_3916_ = lean_uint64_shift_right(v_fold_3914_, v___x_3915_);
v___x_3917_ = lean_uint64_xor(v_fold_3914_, v___x_3916_);
v___x_3918_ = lean_uint64_to_usize(v___x_3917_);
v___x_3919_ = lean_usize_of_nat(v___x_3909_);
v___x_3920_ = ((size_t)1ULL);
v___x_3921_ = lean_usize_sub(v___x_3919_, v___x_3920_);
v___x_3922_ = lean_usize_land(v___x_3918_, v___x_3921_);
v___x_3923_ = lean_array_uget_borrowed(v_x_3901_, v___x_3922_);
lean_inc(v___x_3923_);
if (v_isShared_3908_ == 0)
{
lean_ctor_set(v___x_3907_, 2, v___x_3923_);
v___x_3925_ = v___x_3907_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v_key_3903_);
lean_ctor_set(v_reuseFailAlloc_3928_, 1, v_value_3904_);
lean_ctor_set(v_reuseFailAlloc_3928_, 2, v___x_3923_);
v___x_3925_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3926_; 
v___x_3926_ = lean_array_uset(v_x_3901_, v___x_3922_, v___x_3925_);
v_x_3901_ = v___x_3926_;
v_x_3902_ = v_tail_3905_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_3932_, lean_object* v_source_3933_, lean_object* v_target_3934_){
_start:
{
lean_object* v___x_3935_; uint8_t v___x_3936_; 
v___x_3935_ = lean_array_get_size(v_source_3933_);
v___x_3936_ = lean_nat_dec_lt(v_i_3932_, v___x_3935_);
if (v___x_3936_ == 0)
{
lean_dec_ref(v_source_3933_);
lean_dec(v_i_3932_);
return v_target_3934_;
}
else
{
lean_object* v_es_3937_; lean_object* v___x_3938_; lean_object* v_source_3939_; lean_object* v_target_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; 
v_es_3937_ = lean_array_fget(v_source_3933_, v_i_3932_);
v___x_3938_ = lean_box(0);
v_source_3939_ = lean_array_fset(v_source_3933_, v_i_3932_, v___x_3938_);
v_target_3940_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_3934_, v_es_3937_);
v___x_3941_ = lean_unsigned_to_nat(1u);
v___x_3942_ = lean_nat_add(v_i_3932_, v___x_3941_);
lean_dec(v_i_3932_);
v_i_3932_ = v___x_3942_;
v_source_3933_ = v_source_3939_;
v_target_3934_ = v_target_3940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_3944_){
_start:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v_nbuckets_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3945_ = lean_array_get_size(v_data_3944_);
v___x_3946_ = lean_unsigned_to_nat(2u);
v_nbuckets_3947_ = lean_nat_mul(v___x_3945_, v___x_3946_);
v___x_3948_ = lean_unsigned_to_nat(0u);
v___x_3949_ = lean_box(0);
v___x_3950_ = lean_mk_array(v_nbuckets_3947_, v___x_3949_);
v___x_3951_ = lean_array_propagate_mark(v_data_3944_, v___x_3950_);
v___x_3952_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_3948_, v_data_3944_, v___x_3951_);
return v___x_3952_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_3953_, lean_object* v_x_3954_){
_start:
{
if (lean_obj_tag(v_x_3954_) == 0)
{
uint8_t v___x_3955_; 
v___x_3955_ = 0;
return v___x_3955_;
}
else
{
lean_object* v_key_3956_; lean_object* v_tail_3957_; uint8_t v___x_3958_; 
v_key_3956_ = lean_ctor_get(v_x_3954_, 0);
v_tail_3957_ = lean_ctor_get(v_x_3954_, 2);
v___x_3958_ = lean_name_eq(v_key_3956_, v_a_3953_);
if (v___x_3958_ == 0)
{
v_x_3954_ = v_tail_3957_;
goto _start;
}
else
{
return v___x_3958_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_3960_, lean_object* v_x_3961_){
_start:
{
uint8_t v_res_3962_; lean_object* v_r_3963_; 
v_res_3962_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3960_, v_x_3961_);
lean_dec(v_x_3961_);
lean_dec(v_a_3960_);
v_r_3963_ = lean_box(v_res_3962_);
return v_r_3963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_3964_, lean_object* v_m_3965_, lean_object* v_a_3966_){
_start:
{
size_t v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3971_; lean_object* v_size_3974_; lean_object* v_buckets_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_4022_; 
v_size_3974_ = lean_ctor_get(v_m_3965_, 0);
v_buckets_3975_ = lean_ctor_get(v_m_3965_, 1);
v_isSharedCheck_4022_ = !lean_is_exclusive(v_m_3965_);
if (v_isSharedCheck_4022_ == 0)
{
v___x_3977_ = v_m_3965_;
v_isShared_3978_ = v_isSharedCheck_4022_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_buckets_3975_);
lean_inc(v_size_3974_);
lean_dec(v_m_3965_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_4022_;
goto v_resetjp_3976_;
}
v___jp_3967_:
{
lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3972_ = lean_array_uset(v___y_3969_, v___y_3968_, v___y_3970_);
v___x_3973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3973_, 0, v___y_3971_);
lean_ctor_set(v___x_3973_, 1, v___x_3972_);
return v___x_3973_;
}
v_resetjp_3976_:
{
lean_object* v___x_3979_; uint64_t v___y_3981_; 
v___x_3979_ = lean_array_get_size(v_buckets_3975_);
if (lean_obj_tag(v_a_3966_) == 0)
{
uint64_t v___x_4020_; 
v___x_4020_ = 1723ULL;
v___y_3981_ = v___x_4020_;
goto v___jp_3980_;
}
else
{
uint64_t v_hash_4021_; 
v_hash_4021_ = lean_ctor_get_uint64(v_a_3966_, sizeof(void*)*2);
v___y_3981_ = v_hash_4021_;
goto v___jp_3980_;
}
v___jp_3980_:
{
uint64_t v___x_3982_; uint64_t v___x_3983_; uint64_t v_fold_3984_; uint64_t v___x_3985_; uint64_t v___x_3986_; uint64_t v___x_3987_; size_t v___x_3988_; size_t v___x_3989_; size_t v___x_3990_; size_t v___x_3991_; size_t v___x_3992_; lean_object* v_bkt_3993_; uint8_t v___x_3994_; 
v___x_3982_ = 32ULL;
v___x_3983_ = lean_uint64_shift_right(v___y_3981_, v___x_3982_);
v_fold_3984_ = lean_uint64_xor(v___y_3981_, v___x_3983_);
v___x_3985_ = 16ULL;
v___x_3986_ = lean_uint64_shift_right(v_fold_3984_, v___x_3985_);
v___x_3987_ = lean_uint64_xor(v_fold_3984_, v___x_3986_);
v___x_3988_ = lean_uint64_to_usize(v___x_3987_);
v___x_3989_ = lean_usize_of_nat(v___x_3979_);
v___x_3990_ = ((size_t)1ULL);
v___x_3991_ = lean_usize_sub(v___x_3989_, v___x_3990_);
v___x_3992_ = lean_usize_land(v___x_3988_, v___x_3991_);
v_bkt_3993_ = lean_array_uget_borrowed(v_buckets_3975_, v___x_3992_);
v___x_3994_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3966_, v_bkt_3993_);
if (v___x_3994_ == 0)
{
lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v_size_x27_3998_; lean_object* v___x_3999_; lean_object* v_buckets_x27_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; 
v___x_3995_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_3996_ = lean_array_push(v___x_3995_, v_a_3964_);
v___x_3997_ = lean_unsigned_to_nat(1u);
v_size_x27_3998_ = lean_nat_add(v_size_3974_, v___x_3997_);
lean_dec(v_size_3974_);
lean_inc(v_bkt_3993_);
v___x_3999_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3999_, 0, v_a_3966_);
lean_ctor_set(v___x_3999_, 1, v___x_3996_);
lean_ctor_set(v___x_3999_, 2, v_bkt_3993_);
v_buckets_x27_4000_ = lean_array_uset(v_buckets_3975_, v___x_3992_, v___x_3999_);
v___x_4001_ = lean_unsigned_to_nat(4u);
v___x_4002_ = lean_nat_mul(v_size_x27_3998_, v___x_4001_);
v___x_4003_ = lean_unsigned_to_nat(3u);
v___x_4004_ = lean_nat_div(v___x_4002_, v___x_4003_);
lean_dec(v___x_4002_);
v___x_4005_ = lean_array_get_size(v_buckets_x27_4000_);
v___x_4006_ = lean_nat_dec_le(v___x_4004_, v___x_4005_);
lean_dec(v___x_4004_);
if (v___x_4006_ == 0)
{
lean_object* v_val_4007_; lean_object* v___x_4009_; 
v_val_4007_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_4000_);
if (v_isShared_3978_ == 0)
{
lean_ctor_set(v___x_3977_, 1, v_val_4007_);
lean_ctor_set(v___x_3977_, 0, v_size_x27_3998_);
v___x_4009_ = v___x_3977_;
goto v_reusejp_4008_;
}
else
{
lean_object* v_reuseFailAlloc_4010_; 
v_reuseFailAlloc_4010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4010_, 0, v_size_x27_3998_);
lean_ctor_set(v_reuseFailAlloc_4010_, 1, v_val_4007_);
v___x_4009_ = v_reuseFailAlloc_4010_;
goto v_reusejp_4008_;
}
v_reusejp_4008_:
{
return v___x_4009_;
}
}
else
{
lean_object* v___x_4012_; 
if (v_isShared_3978_ == 0)
{
lean_ctor_set(v___x_3977_, 1, v_buckets_x27_4000_);
lean_ctor_set(v___x_3977_, 0, v_size_x27_3998_);
v___x_4012_ = v___x_3977_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v_size_x27_3998_);
lean_ctor_set(v_reuseFailAlloc_4013_, 1, v_buckets_x27_4000_);
v___x_4012_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
return v___x_4012_;
}
}
}
else
{
lean_object* v___x_4014_; lean_object* v_buckets_x27_4015_; lean_object* v_bkt_x27_4016_; uint8_t v___x_4017_; 
lean_inc(v_bkt_3993_);
lean_del_object(v___x_3977_);
v___x_4014_ = lean_box(0);
v_buckets_x27_4015_ = lean_array_uset(v_buckets_3975_, v___x_3992_, v___x_4014_);
lean_inc(v_a_3966_);
v_bkt_x27_4016_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_3964_, v_a_3966_, v_bkt_3993_);
v___x_4017_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3966_, v_bkt_x27_4016_);
lean_dec(v_a_3966_);
if (v___x_4017_ == 0)
{
lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4018_ = lean_unsigned_to_nat(1u);
v___x_4019_ = lean_nat_sub(v_size_3974_, v___x_4018_);
lean_dec(v_size_3974_);
v___y_3968_ = v___x_3992_;
v___y_3969_ = v_buckets_x27_4015_;
v___y_3970_ = v_bkt_x27_4016_;
v___y_3971_ = v___x_4019_;
goto v___jp_3967_;
}
else
{
v___y_3968_ = v___x_3992_;
v___y_3969_ = v_buckets_x27_4015_;
v___y_3970_ = v_bkt_x27_4016_;
v___y_3971_ = v_size_3974_;
goto v___jp_3967_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_4023_, lean_object* v_as_4024_, size_t v_sz_4025_, size_t v_i_4026_, lean_object* v_b_4027_){
_start:
{
uint8_t v___x_4028_; 
v___x_4028_ = lean_usize_dec_lt(v_i_4026_, v_sz_4025_);
if (v___x_4028_ == 0)
{
lean_dec_ref(v_key_4023_);
return v_b_4027_;
}
else
{
lean_object* v_a_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; size_t v___x_4032_; size_t v___x_4033_; 
v_a_4029_ = lean_array_uget_borrowed(v_as_4024_, v_i_4026_);
lean_inc_ref(v_key_4023_);
lean_inc_n(v_a_4029_, 2);
v___x_4030_ = lean_apply_1(v_key_4023_, v_a_4029_);
v___x_4031_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_4029_, v_b_4027_, v___x_4030_);
v___x_4032_ = ((size_t)1ULL);
v___x_4033_ = lean_usize_add(v_i_4026_, v___x_4032_);
v_i_4026_ = v___x_4033_;
v_b_4027_ = v___x_4031_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_4035_, lean_object* v_as_4036_, lean_object* v_sz_4037_, lean_object* v_i_4038_, lean_object* v_b_4039_){
_start:
{
size_t v_sz_boxed_4040_; size_t v_i_boxed_4041_; lean_object* v_res_4042_; 
v_sz_boxed_4040_ = lean_unbox_usize(v_sz_4037_);
lean_dec(v_sz_4037_);
v_i_boxed_4041_ = lean_unbox_usize(v_i_4038_);
lean_dec(v_i_4038_);
v_res_4042_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4035_, v_as_4036_, v_sz_boxed_4040_, v_i_boxed_4041_, v_b_4039_);
lean_dec_ref(v_as_4036_);
return v_res_4042_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v___x_4043_ = lean_box(0);
v___x_4044_ = lean_unsigned_to_nat(16u);
v___x_4045_ = lean_mk_array(v___x_4044_, v___x_4043_);
return v___x_4045_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v_groups_4048_; 
v___x_4046_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_4047_ = lean_unsigned_to_nat(0u);
v_groups_4048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_4048_, 0, v___x_4047_);
lean_ctor_set(v_groups_4048_, 1, v___x_4046_);
return v_groups_4048_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_4049_, lean_object* v_xs_4050_){
_start:
{
lean_object* v_groups_4051_; size_t v_sz_4052_; size_t v___x_4053_; lean_object* v___x_4054_; 
v_groups_4051_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_4052_ = lean_array_size(v_xs_4050_);
v___x_4053_ = ((size_t)0ULL);
v___x_4054_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4049_, v_xs_4050_, v_sz_4052_, v___x_4053_, v_groups_4051_);
return v___x_4054_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_4055_, lean_object* v_xs_4056_){
_start:
{
lean_object* v_res_4057_; 
v_res_4057_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_4055_, v_xs_4056_);
lean_dec_ref(v_xs_4056_);
return v_res_4057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_4059_){
_start:
{
lean_object* v___f_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; 
v___f_4061_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_4062_ = lean_unsigned_to_nat(0u);
v___x_4063_ = lean_array_get_size(v_infos_4059_);
v___x_4064_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_4059_, v___x_4062_, v___x_4063_);
if (lean_obj_tag(v___x_4064_) == 0)
{
lean_object* v_a_4065_; lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4088_; 
v_a_4065_ = lean_ctor_get(v___x_4064_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4064_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4067_ = v___x_4064_;
v_isShared_4068_ = v_isSharedCheck_4088_;
goto v_resetjp_4066_;
}
else
{
lean_inc(v_a_4065_);
lean_dec(v___x_4064_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4088_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v___y_4070_; lean_object* v___x_4079_; lean_object* v_size_4080_; lean_object* v_buckets_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; uint8_t v___x_4084_; 
v___x_4079_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_4061_, v_a_4065_);
v_size_4080_ = lean_ctor_get(v___x_4079_, 0);
lean_inc(v_size_4080_);
v_buckets_4081_ = lean_ctor_get(v___x_4079_, 1);
lean_inc_ref(v_buckets_4081_);
lean_dec_ref(v___x_4079_);
v___x_4082_ = lean_mk_empty_array_with_capacity(v_size_4080_);
lean_dec(v_size_4080_);
v___x_4083_ = lean_array_get_size(v_buckets_4081_);
v___x_4084_ = lean_nat_dec_lt(v___x_4062_, v___x_4083_);
if (v___x_4084_ == 0)
{
lean_dec_ref(v_buckets_4081_);
v___y_4070_ = v___x_4082_;
goto v___jp_4069_;
}
else
{
size_t v___x_4085_; size_t v___x_4086_; lean_object* v___x_4087_; 
v___x_4085_ = ((size_t)0ULL);
v___x_4086_ = lean_usize_of_nat(v___x_4083_);
v___x_4087_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_4081_, v___x_4085_, v___x_4086_, v___x_4082_);
lean_dec_ref(v_buckets_4081_);
v___y_4070_ = v___x_4087_;
goto v___jp_4069_;
}
v___jp_4069_:
{
lean_object* v_r_4071_; size_t v_sz_4072_; size_t v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4077_; 
v_r_4071_ = lean_box(1);
v_sz_4072_ = lean_array_size(v___y_4070_);
v___x_4073_ = ((size_t)0ULL);
v___x_4074_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_4070_, v_sz_4072_, v___x_4073_, v_r_4071_);
lean_dec_ref(v___y_4070_);
v___x_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4075_, 0, v_a_4065_);
lean_ctor_set(v___x_4075_, 1, v___x_4074_);
if (v_isShared_4068_ == 0)
{
lean_ctor_set(v___x_4067_, 0, v___x_4075_);
v___x_4077_ = v___x_4067_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4078_; 
v_reuseFailAlloc_4078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4078_, 0, v___x_4075_);
v___x_4077_ = v_reuseFailAlloc_4078_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
return v___x_4077_;
}
}
}
}
else
{
lean_object* v_a_4089_; lean_object* v___x_4091_; uint8_t v_isShared_4092_; uint8_t v_isSharedCheck_4096_; 
v_a_4089_ = lean_ctor_get(v___x_4064_, 0);
v_isSharedCheck_4096_ = !lean_is_exclusive(v___x_4064_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4091_ = v___x_4064_;
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
else
{
lean_inc(v_a_4089_);
lean_dec(v___x_4064_);
v___x_4091_ = lean_box(0);
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
v_resetjp_4090_:
{
lean_object* v___x_4094_; 
if (v_isShared_4092_ == 0)
{
v___x_4094_ = v___x_4091_;
goto v_reusejp_4093_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_a_4089_);
v___x_4094_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4093_;
}
v_reusejp_4093_:
{
return v___x_4094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_4097_, lean_object* v_a_4098_){
_start:
{
lean_object* v_res_4099_; 
v_res_4099_ = l_Lean_Server_DirectImports_convertImportInfos(v_infos_4097_);
lean_dec_ref(v_infos_4097_);
return v_res_4099_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_4100_, lean_object* v_k_4101_, lean_object* v_v_4102_, lean_object* v_t_4103_, lean_object* v_hl_4104_){
_start:
{
lean_object* v___x_4105_; 
v___x_4105_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4101_, v_v_4102_, v_t_4103_);
return v___x_4105_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_4106_, lean_object* v_key_4107_, lean_object* v_xs_4108_){
_start:
{
lean_object* v___x_4109_; 
v___x_4109_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_4107_, v_xs_4108_);
return v___x_4109_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_4110_, lean_object* v_key_4111_, lean_object* v_xs_4112_){
_start:
{
lean_object* v_res_4113_; 
v_res_4113_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_4110_, v_key_4111_, v_xs_4112_);
lean_dec_ref(v_xs_4112_);
return v_res_4113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_4114_, lean_object* v_a_4115_, lean_object* v_m_4116_, lean_object* v_a_4117_){
_start:
{
lean_object* v___x_4118_; 
v___x_4118_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_4115_, v_m_4116_, v_a_4117_);
return v___x_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_4119_, lean_object* v_key_4120_, lean_object* v_as_4121_, size_t v_sz_4122_, size_t v_i_4123_, lean_object* v_b_4124_){
_start:
{
lean_object* v___x_4125_; 
v___x_4125_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4120_, v_as_4121_, v_sz_4122_, v_i_4123_, v_b_4124_);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4126_, lean_object* v_key_4127_, lean_object* v_as_4128_, lean_object* v_sz_4129_, lean_object* v_i_4130_, lean_object* v_b_4131_){
_start:
{
size_t v_sz_boxed_4132_; size_t v_i_boxed_4133_; lean_object* v_res_4134_; 
v_sz_boxed_4132_ = lean_unbox_usize(v_sz_4129_);
lean_dec(v_sz_4129_);
v_i_boxed_4133_ = lean_unbox_usize(v_i_4130_);
lean_dec(v_i_4130_);
v_res_4134_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_4126_, v_key_4127_, v_as_4128_, v_sz_boxed_4132_, v_i_boxed_4133_, v_b_4131_);
lean_dec_ref(v_as_4128_);
return v_res_4134_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_4135_, lean_object* v_a_4136_, lean_object* v_x_4137_){
_start:
{
uint8_t v___x_4138_; 
v___x_4138_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_4136_, v_x_4137_);
return v___x_4138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_4139_, lean_object* v_a_4140_, lean_object* v_x_4141_){
_start:
{
uint8_t v_res_4142_; lean_object* v_r_4143_; 
v_res_4142_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_4139_, v_a_4140_, v_x_4141_);
lean_dec(v_x_4141_);
lean_dec(v_a_4140_);
v_r_4143_ = lean_box(v_res_4142_);
return v_r_4143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_4144_, lean_object* v_data_4145_){
_start:
{
lean_object* v___x_4146_; 
v___x_4146_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_4145_);
return v___x_4146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_4147_, lean_object* v_a_4148_, lean_object* v_a_4149_, lean_object* v_x_4150_){
_start:
{
lean_object* v___x_4151_; 
v___x_4151_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4148_, v_a_4149_, v_x_4150_);
return v___x_4151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_4152_, lean_object* v_i_4153_, lean_object* v_source_4154_, lean_object* v_target_4155_){
_start:
{
lean_object* v___x_4156_; 
v___x_4156_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_4153_, v_source_4154_, v_target_4155_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_4157_, lean_object* v_x_4158_, lean_object* v_x_4159_){
_start:
{
lean_object* v___x_4160_; 
v___x_4160_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_4158_, v_x_4159_);
return v___x_4160_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_4161_){
_start:
{
lean_object* v_isSetupFailure_x3f_4162_; 
v_isSetupFailure_x3f_4162_ = lean_ctor_get(v_i_4161_, 3);
if (lean_obj_tag(v_isSetupFailure_x3f_4162_) == 0)
{
uint8_t v___x_4163_; 
v___x_4163_ = 0;
return v___x_4163_;
}
else
{
lean_object* v_val_4164_; uint8_t v___x_4165_; 
v_val_4164_ = lean_ctor_get(v_isSetupFailure_x3f_4162_, 0);
v___x_4165_ = lean_unbox(v_val_4164_);
if (v___x_4165_ == 0)
{
uint8_t v___x_4166_; 
v___x_4166_ = 1;
return v___x_4166_;
}
else
{
uint8_t v___x_4167_; 
v___x_4167_ = 0;
return v___x_4167_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_4168_){
_start:
{
uint8_t v_res_4169_; lean_object* v_r_4170_; 
v_res_4169_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_4168_);
lean_dec_ref(v_i_4168_);
v_r_4170_ = lean_box(v_res_4169_);
return v_r_4170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object* v_self_4176_, lean_object* v_path_4177_, lean_object* v_ilean_4178_){
_start:
{
lean_object* v_module_4180_; lean_object* v_directImports_4181_; lean_object* v_references_4182_; lean_object* v_decls_4183_; lean_object* v___x_4184_; 
v_module_4180_ = lean_ctor_get(v_ilean_4178_, 0);
lean_inc_n(v_module_4180_, 2);
v_directImports_4181_ = lean_ctor_get(v_ilean_4178_, 1);
lean_inc_ref(v_directImports_4181_);
v_references_4182_ = lean_ctor_get(v_ilean_4178_, 2);
lean_inc(v_references_4182_);
v_decls_4183_ = lean_ctor_get(v_ilean_4178_, 3);
lean_inc(v_decls_4183_);
lean_dec_ref(v_ilean_4178_);
v___x_4184_ = l_Lean_Server_documentUriFromModule_x3f(v_module_4180_);
if (lean_obj_tag(v___x_4184_) == 0)
{
lean_object* v_a_4185_; lean_object* v___x_4187_; uint8_t v_isShared_4188_; uint8_t v_isSharedCheck_4221_; 
v_a_4185_ = lean_ctor_get(v___x_4184_, 0);
v_isSharedCheck_4221_ = !lean_is_exclusive(v___x_4184_);
if (v_isSharedCheck_4221_ == 0)
{
v___x_4187_ = v___x_4184_;
v_isShared_4188_ = v_isSharedCheck_4221_;
goto v_resetjp_4186_;
}
else
{
lean_inc(v_a_4185_);
lean_dec(v___x_4184_);
v___x_4187_ = lean_box(0);
v_isShared_4188_ = v_isSharedCheck_4221_;
goto v_resetjp_4186_;
}
v_resetjp_4186_:
{
if (lean_obj_tag(v_a_4185_) == 1)
{
lean_object* v_val_4189_; lean_object* v___x_4190_; 
lean_del_object(v___x_4187_);
v_val_4189_ = lean_ctor_get(v_a_4185_, 0);
lean_inc(v_val_4189_);
lean_dec_ref_known(v_a_4185_, 1);
v___x_4190_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_4181_);
lean_dec_ref(v_directImports_4181_);
if (lean_obj_tag(v___x_4190_) == 0)
{
lean_object* v_a_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4209_; 
v_a_4191_ = lean_ctor_get(v___x_4190_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v___x_4190_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4193_ = v___x_4190_;
v_isShared_4194_ = v_isSharedCheck_4209_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_a_4191_);
lean_dec(v___x_4190_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4209_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v_ileans_4195_; lean_object* v_workers_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4208_; 
v_ileans_4195_ = lean_ctor_get(v_self_4176_, 0);
v_workers_4196_ = lean_ctor_get(v_self_4176_, 1);
v_isSharedCheck_4208_ = !lean_is_exclusive(v_self_4176_);
if (v_isSharedCheck_4208_ == 0)
{
v___x_4198_ = v_self_4176_;
v_isShared_4199_ = v_isSharedCheck_4208_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_workers_4196_);
lean_inc(v_ileans_4195_);
lean_dec(v_self_4176_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4208_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4203_; 
v___x_4200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4200_, 0, v_val_4189_);
lean_ctor_set(v___x_4200_, 1, v_path_4177_);
lean_ctor_set(v___x_4200_, 2, v_a_4191_);
lean_ctor_set(v___x_4200_, 3, v_references_4182_);
lean_ctor_set(v___x_4200_, 4, v_decls_4183_);
v___x_4201_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_4180_, v___x_4200_, v_ileans_4195_);
if (v_isShared_4199_ == 0)
{
lean_ctor_set(v___x_4198_, 0, v___x_4201_);
v___x_4203_ = v___x_4198_;
goto v_reusejp_4202_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v___x_4201_);
lean_ctor_set(v_reuseFailAlloc_4207_, 1, v_workers_4196_);
v___x_4203_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4202_;
}
v_reusejp_4202_:
{
lean_object* v___x_4205_; 
if (v_isShared_4194_ == 0)
{
lean_ctor_set(v___x_4193_, 0, v___x_4203_);
v___x_4205_ = v___x_4193_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4206_; 
v_reuseFailAlloc_4206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4206_, 0, v___x_4203_);
v___x_4205_ = v_reuseFailAlloc_4206_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
return v___x_4205_;
}
}
}
}
}
else
{
lean_object* v_a_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4217_; 
lean_dec(v_val_4189_);
lean_dec(v_decls_4183_);
lean_dec(v_references_4182_);
lean_dec(v_module_4180_);
lean_dec_ref(v_path_4177_);
lean_dec_ref(v_self_4176_);
v_a_4210_ = lean_ctor_get(v___x_4190_, 0);
v_isSharedCheck_4217_ = !lean_is_exclusive(v___x_4190_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4212_ = v___x_4190_;
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_a_4210_);
lean_dec(v___x_4190_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v___x_4215_; 
if (v_isShared_4213_ == 0)
{
v___x_4215_ = v___x_4212_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v_a_4210_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
return v___x_4215_;
}
}
}
}
else
{
lean_object* v___x_4219_; 
lean_dec(v_a_4185_);
lean_dec(v_decls_4183_);
lean_dec(v_references_4182_);
lean_dec_ref(v_directImports_4181_);
lean_dec(v_module_4180_);
lean_dec_ref(v_path_4177_);
if (v_isShared_4188_ == 0)
{
lean_ctor_set(v___x_4187_, 0, v_self_4176_);
v___x_4219_ = v___x_4187_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v_self_4176_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
return v___x_4219_;
}
}
}
}
else
{
lean_object* v_a_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4229_; 
lean_dec(v_decls_4183_);
lean_dec(v_references_4182_);
lean_dec_ref(v_directImports_4181_);
lean_dec(v_module_4180_);
lean_dec_ref(v_path_4177_);
lean_dec_ref(v_self_4176_);
v_a_4222_ = lean_ctor_get(v___x_4184_, 0);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4184_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4224_ = v___x_4184_;
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_a_4222_);
lean_dec(v___x_4184_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
lean_object* v___x_4227_; 
if (v_isShared_4225_ == 0)
{
v___x_4227_ = v___x_4224_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v_a_4222_);
v___x_4227_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
return v___x_4227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_4230_, lean_object* v_path_4231_, lean_object* v_ilean_4232_, lean_object* v_a_4233_){
_start:
{
lean_object* v_res_4234_; 
v_res_4234_ = l_Lean_Server_References_addIlean(v_self_4230_, v_path_4231_, v_ilean_4232_);
return v_res_4234_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_4235_, lean_object* v_t_4236_){
_start:
{
if (lean_obj_tag(v_t_4236_) == 0)
{
lean_object* v_v_4237_; lean_object* v_k_4238_; lean_object* v_l_4239_; lean_object* v_r_4240_; lean_object* v_ileanPath_4241_; uint8_t v___x_4242_; 
v_v_4237_ = lean_ctor_get(v_t_4236_, 2);
lean_inc(v_v_4237_);
v_k_4238_ = lean_ctor_get(v_t_4236_, 1);
lean_inc(v_k_4238_);
v_l_4239_ = lean_ctor_get(v_t_4236_, 3);
lean_inc(v_l_4239_);
v_r_4240_ = lean_ctor_get(v_t_4236_, 4);
lean_inc(v_r_4240_);
lean_dec_ref_known(v_t_4236_, 5);
v_ileanPath_4241_ = lean_ctor_get(v_v_4237_, 1);
v___x_4242_ = lean_string_dec_eq(v_ileanPath_4241_, v_path_4235_);
if (v___x_4242_ == 0)
{
lean_object* v_impl_4243_; lean_object* v_impl_4244_; lean_object* v___x_4245_; 
lean_dec(v_k_4238_);
lean_dec(v_v_4237_);
v_impl_4243_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4235_, v_l_4239_);
v_impl_4244_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4235_, v_r_4240_);
v___x_4245_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_4243_, v_impl_4244_);
return v___x_4245_;
}
else
{
lean_object* v_impl_4246_; lean_object* v_impl_4247_; lean_object* v___x_4248_; 
v_impl_4246_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4235_, v_l_4239_);
v_impl_4247_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4235_, v_r_4240_);
v___x_4248_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_4238_, v_v_4237_, v_impl_4246_, v_impl_4247_);
return v___x_4248_;
}
}
else
{
return v_t_4236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_4249_, lean_object* v_t_4250_){
_start:
{
lean_object* v_res_4251_; 
v_res_4251_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4249_, v_t_4250_);
lean_dec_ref(v_path_4249_);
return v_res_4251_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_4252_, lean_object* v_t_4253_){
_start:
{
if (lean_obj_tag(v_t_4253_) == 0)
{
lean_object* v_k_4254_; lean_object* v_v_4255_; lean_object* v_l_4256_; lean_object* v_r_4257_; lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4911_; 
v_k_4254_ = lean_ctor_get(v_t_4253_, 1);
v_v_4255_ = lean_ctor_get(v_t_4253_, 2);
v_l_4256_ = lean_ctor_get(v_t_4253_, 3);
v_r_4257_ = lean_ctor_get(v_t_4253_, 4);
v_isSharedCheck_4911_ = !lean_is_exclusive(v_t_4253_);
if (v_isSharedCheck_4911_ == 0)
{
lean_object* v_unused_4912_; 
v_unused_4912_ = lean_ctor_get(v_t_4253_, 0);
lean_dec(v_unused_4912_);
v___x_4259_ = v_t_4253_;
v_isShared_4260_ = v_isSharedCheck_4911_;
goto v_resetjp_4258_;
}
else
{
lean_inc(v_r_4257_);
lean_inc(v_l_4256_);
lean_inc(v_v_4255_);
lean_inc(v_k_4254_);
lean_dec(v_t_4253_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4911_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
uint8_t v___x_4261_; 
v___x_4261_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4252_, v_k_4254_);
switch(v___x_4261_)
{
case 0:
{
lean_object* v_impl_4262_; lean_object* v___x_4263_; 
v_impl_4262_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4252_, v_l_4256_);
v___x_4263_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_4262_) == 0)
{
if (lean_obj_tag(v_r_4257_) == 0)
{
lean_object* v_size_4264_; lean_object* v_size_4265_; lean_object* v_k_4266_; lean_object* v_v_4267_; lean_object* v_l_4268_; lean_object* v_r_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; uint8_t v___x_4272_; 
v_size_4264_ = lean_ctor_get(v_impl_4262_, 0);
v_size_4265_ = lean_ctor_get(v_r_4257_, 0);
v_k_4266_ = lean_ctor_get(v_r_4257_, 1);
v_v_4267_ = lean_ctor_get(v_r_4257_, 2);
v_l_4268_ = lean_ctor_get(v_r_4257_, 3);
lean_inc(v_l_4268_);
v_r_4269_ = lean_ctor_get(v_r_4257_, 4);
v___x_4270_ = lean_unsigned_to_nat(3u);
v___x_4271_ = lean_nat_mul(v___x_4270_, v_size_4264_);
v___x_4272_ = lean_nat_dec_lt(v___x_4271_, v_size_4265_);
lean_dec(v___x_4271_);
if (v___x_4272_ == 0)
{
lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4276_; 
lean_dec(v_l_4268_);
v___x_4273_ = lean_nat_add(v___x_4263_, v_size_4264_);
v___x_4274_ = lean_nat_add(v___x_4273_, v_size_4265_);
lean_dec(v___x_4273_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 3, v_impl_4262_);
lean_ctor_set(v___x_4259_, 0, v___x_4274_);
v___x_4276_ = v___x_4259_;
goto v_reusejp_4275_;
}
else
{
lean_object* v_reuseFailAlloc_4277_; 
v_reuseFailAlloc_4277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4277_, 0, v___x_4274_);
lean_ctor_set(v_reuseFailAlloc_4277_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4277_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4277_, 3, v_impl_4262_);
lean_ctor_set(v_reuseFailAlloc_4277_, 4, v_r_4257_);
v___x_4276_ = v_reuseFailAlloc_4277_;
goto v_reusejp_4275_;
}
v_reusejp_4275_:
{
return v___x_4276_;
}
}
else
{
lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4341_; 
lean_inc(v_r_4269_);
lean_inc(v_v_4267_);
lean_inc(v_k_4266_);
lean_inc(v_size_4265_);
v_isSharedCheck_4341_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4341_ == 0)
{
lean_object* v_unused_4342_; lean_object* v_unused_4343_; lean_object* v_unused_4344_; lean_object* v_unused_4345_; lean_object* v_unused_4346_; 
v_unused_4342_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4342_);
v_unused_4343_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4343_);
v_unused_4344_ = lean_ctor_get(v_r_4257_, 2);
lean_dec(v_unused_4344_);
v_unused_4345_ = lean_ctor_get(v_r_4257_, 1);
lean_dec(v_unused_4345_);
v_unused_4346_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4346_);
v___x_4279_ = v_r_4257_;
v_isShared_4280_ = v_isSharedCheck_4341_;
goto v_resetjp_4278_;
}
else
{
lean_dec(v_r_4257_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4341_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v_size_4281_; lean_object* v_k_4282_; lean_object* v_v_4283_; lean_object* v_l_4284_; lean_object* v_r_4285_; lean_object* v_size_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; uint8_t v___x_4289_; 
v_size_4281_ = lean_ctor_get(v_l_4268_, 0);
v_k_4282_ = lean_ctor_get(v_l_4268_, 1);
v_v_4283_ = lean_ctor_get(v_l_4268_, 2);
v_l_4284_ = lean_ctor_get(v_l_4268_, 3);
v_r_4285_ = lean_ctor_get(v_l_4268_, 4);
v_size_4286_ = lean_ctor_get(v_r_4269_, 0);
v___x_4287_ = lean_unsigned_to_nat(2u);
v___x_4288_ = lean_nat_mul(v___x_4287_, v_size_4286_);
v___x_4289_ = lean_nat_dec_lt(v_size_4281_, v___x_4288_);
lean_dec(v___x_4288_);
if (v___x_4289_ == 0)
{
lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4317_; 
lean_inc(v_r_4285_);
lean_inc(v_l_4284_);
lean_inc(v_v_4283_);
lean_inc(v_k_4282_);
v_isSharedCheck_4317_ = !lean_is_exclusive(v_l_4268_);
if (v_isSharedCheck_4317_ == 0)
{
lean_object* v_unused_4318_; lean_object* v_unused_4319_; lean_object* v_unused_4320_; lean_object* v_unused_4321_; lean_object* v_unused_4322_; 
v_unused_4318_ = lean_ctor_get(v_l_4268_, 4);
lean_dec(v_unused_4318_);
v_unused_4319_ = lean_ctor_get(v_l_4268_, 3);
lean_dec(v_unused_4319_);
v_unused_4320_ = lean_ctor_get(v_l_4268_, 2);
lean_dec(v_unused_4320_);
v_unused_4321_ = lean_ctor_get(v_l_4268_, 1);
lean_dec(v_unused_4321_);
v_unused_4322_ = lean_ctor_get(v_l_4268_, 0);
lean_dec(v_unused_4322_);
v___x_4291_ = v_l_4268_;
v_isShared_4292_ = v_isSharedCheck_4317_;
goto v_resetjp_4290_;
}
else
{
lean_dec(v_l_4268_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4317_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___y_4296_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4307_; 
v___x_4293_ = lean_nat_add(v___x_4263_, v_size_4264_);
v___x_4294_ = lean_nat_add(v___x_4293_, v_size_4265_);
lean_dec(v_size_4265_);
if (lean_obj_tag(v_l_4284_) == 0)
{
lean_object* v_size_4315_; 
v_size_4315_ = lean_ctor_get(v_l_4284_, 0);
lean_inc(v_size_4315_);
v___y_4307_ = v_size_4315_;
goto v___jp_4306_;
}
else
{
lean_object* v___x_4316_; 
v___x_4316_ = lean_unsigned_to_nat(0u);
v___y_4307_ = v___x_4316_;
goto v___jp_4306_;
}
v___jp_4295_:
{
lean_object* v___x_4299_; lean_object* v___x_4301_; 
v___x_4299_ = lean_nat_add(v___y_4297_, v___y_4298_);
lean_dec(v___y_4298_);
lean_dec(v___y_4297_);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 4, v_r_4269_);
lean_ctor_set(v___x_4291_, 3, v_r_4285_);
lean_ctor_set(v___x_4291_, 2, v_v_4267_);
lean_ctor_set(v___x_4291_, 1, v_k_4266_);
lean_ctor_set(v___x_4291_, 0, v___x_4299_);
v___x_4301_ = v___x_4291_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4299_);
lean_ctor_set(v_reuseFailAlloc_4305_, 1, v_k_4266_);
lean_ctor_set(v_reuseFailAlloc_4305_, 2, v_v_4267_);
lean_ctor_set(v_reuseFailAlloc_4305_, 3, v_r_4285_);
lean_ctor_set(v_reuseFailAlloc_4305_, 4, v_r_4269_);
v___x_4301_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
lean_object* v___x_4303_; 
if (v_isShared_4280_ == 0)
{
lean_ctor_set(v___x_4279_, 4, v___x_4301_);
lean_ctor_set(v___x_4279_, 3, v___y_4296_);
lean_ctor_set(v___x_4279_, 2, v_v_4283_);
lean_ctor_set(v___x_4279_, 1, v_k_4282_);
lean_ctor_set(v___x_4279_, 0, v___x_4294_);
v___x_4303_ = v___x_4279_;
goto v_reusejp_4302_;
}
else
{
lean_object* v_reuseFailAlloc_4304_; 
v_reuseFailAlloc_4304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4304_, 0, v___x_4294_);
lean_ctor_set(v_reuseFailAlloc_4304_, 1, v_k_4282_);
lean_ctor_set(v_reuseFailAlloc_4304_, 2, v_v_4283_);
lean_ctor_set(v_reuseFailAlloc_4304_, 3, v___y_4296_);
lean_ctor_set(v_reuseFailAlloc_4304_, 4, v___x_4301_);
v___x_4303_ = v_reuseFailAlloc_4304_;
goto v_reusejp_4302_;
}
v_reusejp_4302_:
{
return v___x_4303_;
}
}
}
v___jp_4306_:
{
lean_object* v___x_4308_; lean_object* v___x_4310_; 
v___x_4308_ = lean_nat_add(v___x_4293_, v___y_4307_);
lean_dec(v___y_4307_);
lean_dec(v___x_4293_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_l_4284_);
lean_ctor_set(v___x_4259_, 3, v_impl_4262_);
lean_ctor_set(v___x_4259_, 0, v___x_4308_);
v___x_4310_ = v___x_4259_;
goto v_reusejp_4309_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v___x_4308_);
lean_ctor_set(v_reuseFailAlloc_4314_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4314_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4314_, 3, v_impl_4262_);
lean_ctor_set(v_reuseFailAlloc_4314_, 4, v_l_4284_);
v___x_4310_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4309_;
}
v_reusejp_4309_:
{
lean_object* v___x_4311_; 
v___x_4311_ = lean_nat_add(v___x_4263_, v_size_4286_);
if (lean_obj_tag(v_r_4285_) == 0)
{
lean_object* v_size_4312_; 
v_size_4312_ = lean_ctor_get(v_r_4285_, 0);
lean_inc(v_size_4312_);
v___y_4296_ = v___x_4310_;
v___y_4297_ = v___x_4311_;
v___y_4298_ = v_size_4312_;
goto v___jp_4295_;
}
else
{
lean_object* v___x_4313_; 
v___x_4313_ = lean_unsigned_to_nat(0u);
v___y_4296_ = v___x_4310_;
v___y_4297_ = v___x_4311_;
v___y_4298_ = v___x_4313_;
goto v___jp_4295_;
}
}
}
}
}
else
{
lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4327_; 
lean_del_object(v___x_4259_);
v___x_4323_ = lean_nat_add(v___x_4263_, v_size_4264_);
v___x_4324_ = lean_nat_add(v___x_4323_, v_size_4265_);
lean_dec(v_size_4265_);
v___x_4325_ = lean_nat_add(v___x_4323_, v_size_4281_);
lean_dec(v___x_4323_);
lean_inc_ref(v_impl_4262_);
if (v_isShared_4280_ == 0)
{
lean_ctor_set(v___x_4279_, 4, v_l_4268_);
lean_ctor_set(v___x_4279_, 3, v_impl_4262_);
lean_ctor_set(v___x_4279_, 2, v_v_4255_);
lean_ctor_set(v___x_4279_, 1, v_k_4254_);
lean_ctor_set(v___x_4279_, 0, v___x_4325_);
v___x_4327_ = v___x_4279_;
goto v_reusejp_4326_;
}
else
{
lean_object* v_reuseFailAlloc_4340_; 
v_reuseFailAlloc_4340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4340_, 0, v___x_4325_);
lean_ctor_set(v_reuseFailAlloc_4340_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4340_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4340_, 3, v_impl_4262_);
lean_ctor_set(v_reuseFailAlloc_4340_, 4, v_l_4268_);
v___x_4327_ = v_reuseFailAlloc_4340_;
goto v_reusejp_4326_;
}
v_reusejp_4326_:
{
lean_object* v___x_4329_; uint8_t v_isShared_4330_; uint8_t v_isSharedCheck_4334_; 
v_isSharedCheck_4334_ = !lean_is_exclusive(v_impl_4262_);
if (v_isSharedCheck_4334_ == 0)
{
lean_object* v_unused_4335_; lean_object* v_unused_4336_; lean_object* v_unused_4337_; lean_object* v_unused_4338_; lean_object* v_unused_4339_; 
v_unused_4335_ = lean_ctor_get(v_impl_4262_, 4);
lean_dec(v_unused_4335_);
v_unused_4336_ = lean_ctor_get(v_impl_4262_, 3);
lean_dec(v_unused_4336_);
v_unused_4337_ = lean_ctor_get(v_impl_4262_, 2);
lean_dec(v_unused_4337_);
v_unused_4338_ = lean_ctor_get(v_impl_4262_, 1);
lean_dec(v_unused_4338_);
v_unused_4339_ = lean_ctor_get(v_impl_4262_, 0);
lean_dec(v_unused_4339_);
v___x_4329_ = v_impl_4262_;
v_isShared_4330_ = v_isSharedCheck_4334_;
goto v_resetjp_4328_;
}
else
{
lean_dec(v_impl_4262_);
v___x_4329_ = lean_box(0);
v_isShared_4330_ = v_isSharedCheck_4334_;
goto v_resetjp_4328_;
}
v_resetjp_4328_:
{
lean_object* v___x_4332_; 
if (v_isShared_4330_ == 0)
{
lean_ctor_set(v___x_4329_, 4, v_r_4269_);
lean_ctor_set(v___x_4329_, 3, v___x_4327_);
lean_ctor_set(v___x_4329_, 2, v_v_4267_);
lean_ctor_set(v___x_4329_, 1, v_k_4266_);
lean_ctor_set(v___x_4329_, 0, v___x_4324_);
v___x_4332_ = v___x_4329_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4333_; 
v_reuseFailAlloc_4333_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4333_, 0, v___x_4324_);
lean_ctor_set(v_reuseFailAlloc_4333_, 1, v_k_4266_);
lean_ctor_set(v_reuseFailAlloc_4333_, 2, v_v_4267_);
lean_ctor_set(v_reuseFailAlloc_4333_, 3, v___x_4327_);
lean_ctor_set(v_reuseFailAlloc_4333_, 4, v_r_4269_);
v___x_4332_ = v_reuseFailAlloc_4333_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
return v___x_4332_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_4347_; lean_object* v___x_4348_; lean_object* v___x_4350_; 
v_size_4347_ = lean_ctor_get(v_impl_4262_, 0);
v___x_4348_ = lean_nat_add(v___x_4263_, v_size_4347_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 3, v_impl_4262_);
lean_ctor_set(v___x_4259_, 0, v___x_4348_);
v___x_4350_ = v___x_4259_;
goto v_reusejp_4349_;
}
else
{
lean_object* v_reuseFailAlloc_4351_; 
v_reuseFailAlloc_4351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4351_, 0, v___x_4348_);
lean_ctor_set(v_reuseFailAlloc_4351_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4351_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4351_, 3, v_impl_4262_);
lean_ctor_set(v_reuseFailAlloc_4351_, 4, v_r_4257_);
v___x_4350_ = v_reuseFailAlloc_4351_;
goto v_reusejp_4349_;
}
v_reusejp_4349_:
{
return v___x_4350_;
}
}
}
else
{
if (lean_obj_tag(v_r_4257_) == 0)
{
lean_object* v_l_4352_; 
v_l_4352_ = lean_ctor_get(v_r_4257_, 3);
lean_inc(v_l_4352_);
if (lean_obj_tag(v_l_4352_) == 0)
{
lean_object* v_r_4353_; 
v_r_4353_ = lean_ctor_get(v_r_4257_, 4);
lean_inc(v_r_4353_);
if (lean_obj_tag(v_r_4353_) == 0)
{
lean_object* v_size_4354_; lean_object* v_k_4355_; lean_object* v_v_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4369_; 
v_size_4354_ = lean_ctor_get(v_r_4257_, 0);
v_k_4355_ = lean_ctor_get(v_r_4257_, 1);
v_v_4356_ = lean_ctor_get(v_r_4257_, 2);
v_isSharedCheck_4369_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4369_ == 0)
{
lean_object* v_unused_4370_; lean_object* v_unused_4371_; 
v_unused_4370_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4370_);
v_unused_4371_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4371_);
v___x_4358_ = v_r_4257_;
v_isShared_4359_ = v_isSharedCheck_4369_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_v_4356_);
lean_inc(v_k_4355_);
lean_inc(v_size_4354_);
lean_dec(v_r_4257_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4369_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v_size_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4364_; 
v_size_4360_ = lean_ctor_get(v_l_4352_, 0);
v___x_4361_ = lean_nat_add(v___x_4263_, v_size_4354_);
lean_dec(v_size_4354_);
v___x_4362_ = lean_nat_add(v___x_4263_, v_size_4360_);
if (v_isShared_4359_ == 0)
{
lean_ctor_set(v___x_4358_, 4, v_l_4352_);
lean_ctor_set(v___x_4358_, 3, v_impl_4262_);
lean_ctor_set(v___x_4358_, 2, v_v_4255_);
lean_ctor_set(v___x_4358_, 1, v_k_4254_);
lean_ctor_set(v___x_4358_, 0, v___x_4362_);
v___x_4364_ = v___x_4358_;
goto v_reusejp_4363_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v___x_4362_);
lean_ctor_set(v_reuseFailAlloc_4368_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4368_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4368_, 3, v_impl_4262_);
lean_ctor_set(v_reuseFailAlloc_4368_, 4, v_l_4352_);
v___x_4364_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4363_;
}
v_reusejp_4363_:
{
lean_object* v___x_4366_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_r_4353_);
lean_ctor_set(v___x_4259_, 3, v___x_4364_);
lean_ctor_set(v___x_4259_, 2, v_v_4356_);
lean_ctor_set(v___x_4259_, 1, v_k_4355_);
lean_ctor_set(v___x_4259_, 0, v___x_4361_);
v___x_4366_ = v___x_4259_;
goto v_reusejp_4365_;
}
else
{
lean_object* v_reuseFailAlloc_4367_; 
v_reuseFailAlloc_4367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4367_, 0, v___x_4361_);
lean_ctor_set(v_reuseFailAlloc_4367_, 1, v_k_4355_);
lean_ctor_set(v_reuseFailAlloc_4367_, 2, v_v_4356_);
lean_ctor_set(v_reuseFailAlloc_4367_, 3, v___x_4364_);
lean_ctor_set(v_reuseFailAlloc_4367_, 4, v_r_4353_);
v___x_4366_ = v_reuseFailAlloc_4367_;
goto v_reusejp_4365_;
}
v_reusejp_4365_:
{
return v___x_4366_;
}
}
}
}
else
{
lean_object* v_k_4372_; lean_object* v_v_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4396_; 
v_k_4372_ = lean_ctor_get(v_r_4257_, 1);
v_v_4373_ = lean_ctor_get(v_r_4257_, 2);
v_isSharedCheck_4396_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4396_ == 0)
{
lean_object* v_unused_4397_; lean_object* v_unused_4398_; lean_object* v_unused_4399_; 
v_unused_4397_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4397_);
v_unused_4398_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4398_);
v_unused_4399_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4399_);
v___x_4375_ = v_r_4257_;
v_isShared_4376_ = v_isSharedCheck_4396_;
goto v_resetjp_4374_;
}
else
{
lean_inc(v_v_4373_);
lean_inc(v_k_4372_);
lean_dec(v_r_4257_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4396_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v_k_4377_; lean_object* v_v_4378_; lean_object* v___x_4380_; uint8_t v_isShared_4381_; uint8_t v_isSharedCheck_4392_; 
v_k_4377_ = lean_ctor_get(v_l_4352_, 1);
v_v_4378_ = lean_ctor_get(v_l_4352_, 2);
v_isSharedCheck_4392_ = !lean_is_exclusive(v_l_4352_);
if (v_isSharedCheck_4392_ == 0)
{
lean_object* v_unused_4393_; lean_object* v_unused_4394_; lean_object* v_unused_4395_; 
v_unused_4393_ = lean_ctor_get(v_l_4352_, 4);
lean_dec(v_unused_4393_);
v_unused_4394_ = lean_ctor_get(v_l_4352_, 3);
lean_dec(v_unused_4394_);
v_unused_4395_ = lean_ctor_get(v_l_4352_, 0);
lean_dec(v_unused_4395_);
v___x_4380_ = v_l_4352_;
v_isShared_4381_ = v_isSharedCheck_4392_;
goto v_resetjp_4379_;
}
else
{
lean_inc(v_v_4378_);
lean_inc(v_k_4377_);
lean_dec(v_l_4352_);
v___x_4380_ = lean_box(0);
v_isShared_4381_ = v_isSharedCheck_4392_;
goto v_resetjp_4379_;
}
v_resetjp_4379_:
{
lean_object* v___x_4382_; lean_object* v___x_4384_; 
v___x_4382_ = lean_unsigned_to_nat(3u);
if (v_isShared_4381_ == 0)
{
lean_ctor_set(v___x_4380_, 4, v_r_4353_);
lean_ctor_set(v___x_4380_, 3, v_r_4353_);
lean_ctor_set(v___x_4380_, 2, v_v_4255_);
lean_ctor_set(v___x_4380_, 1, v_k_4254_);
lean_ctor_set(v___x_4380_, 0, v___x_4263_);
v___x_4384_ = v___x_4380_;
goto v_reusejp_4383_;
}
else
{
lean_object* v_reuseFailAlloc_4391_; 
v_reuseFailAlloc_4391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4391_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4391_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4391_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4391_, 3, v_r_4353_);
lean_ctor_set(v_reuseFailAlloc_4391_, 4, v_r_4353_);
v___x_4384_ = v_reuseFailAlloc_4391_;
goto v_reusejp_4383_;
}
v_reusejp_4383_:
{
lean_object* v___x_4386_; 
if (v_isShared_4376_ == 0)
{
lean_ctor_set(v___x_4375_, 3, v_r_4353_);
lean_ctor_set(v___x_4375_, 0, v___x_4263_);
v___x_4386_ = v___x_4375_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4390_; 
v_reuseFailAlloc_4390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4390_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4390_, 1, v_k_4372_);
lean_ctor_set(v_reuseFailAlloc_4390_, 2, v_v_4373_);
lean_ctor_set(v_reuseFailAlloc_4390_, 3, v_r_4353_);
lean_ctor_set(v_reuseFailAlloc_4390_, 4, v_r_4353_);
v___x_4386_ = v_reuseFailAlloc_4390_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
lean_object* v___x_4388_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v___x_4386_);
lean_ctor_set(v___x_4259_, 3, v___x_4384_);
lean_ctor_set(v___x_4259_, 2, v_v_4378_);
lean_ctor_set(v___x_4259_, 1, v_k_4377_);
lean_ctor_set(v___x_4259_, 0, v___x_4382_);
v___x_4388_ = v___x_4259_;
goto v_reusejp_4387_;
}
else
{
lean_object* v_reuseFailAlloc_4389_; 
v_reuseFailAlloc_4389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4389_, 0, v___x_4382_);
lean_ctor_set(v_reuseFailAlloc_4389_, 1, v_k_4377_);
lean_ctor_set(v_reuseFailAlloc_4389_, 2, v_v_4378_);
lean_ctor_set(v_reuseFailAlloc_4389_, 3, v___x_4384_);
lean_ctor_set(v_reuseFailAlloc_4389_, 4, v___x_4386_);
v___x_4388_ = v_reuseFailAlloc_4389_;
goto v_reusejp_4387_;
}
v_reusejp_4387_:
{
return v___x_4388_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_4400_; 
v_r_4400_ = lean_ctor_get(v_r_4257_, 4);
lean_inc(v_r_4400_);
if (lean_obj_tag(v_r_4400_) == 0)
{
lean_object* v_k_4401_; lean_object* v_v_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4413_; 
v_k_4401_ = lean_ctor_get(v_r_4257_, 1);
v_v_4402_ = lean_ctor_get(v_r_4257_, 2);
v_isSharedCheck_4413_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4413_ == 0)
{
lean_object* v_unused_4414_; lean_object* v_unused_4415_; lean_object* v_unused_4416_; 
v_unused_4414_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4414_);
v_unused_4415_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4415_);
v_unused_4416_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4416_);
v___x_4404_ = v_r_4257_;
v_isShared_4405_ = v_isSharedCheck_4413_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_v_4402_);
lean_inc(v_k_4401_);
lean_dec(v_r_4257_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4413_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4406_; lean_object* v___x_4408_; 
v___x_4406_ = lean_unsigned_to_nat(3u);
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 4, v_l_4352_);
lean_ctor_set(v___x_4404_, 2, v_v_4255_);
lean_ctor_set(v___x_4404_, 1, v_k_4254_);
lean_ctor_set(v___x_4404_, 0, v___x_4263_);
v___x_4408_ = v___x_4404_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4412_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4412_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4412_, 3, v_l_4352_);
lean_ctor_set(v_reuseFailAlloc_4412_, 4, v_l_4352_);
v___x_4408_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
lean_object* v___x_4410_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_r_4400_);
lean_ctor_set(v___x_4259_, 3, v___x_4408_);
lean_ctor_set(v___x_4259_, 2, v_v_4402_);
lean_ctor_set(v___x_4259_, 1, v_k_4401_);
lean_ctor_set(v___x_4259_, 0, v___x_4406_);
v___x_4410_ = v___x_4259_;
goto v_reusejp_4409_;
}
else
{
lean_object* v_reuseFailAlloc_4411_; 
v_reuseFailAlloc_4411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4411_, 0, v___x_4406_);
lean_ctor_set(v_reuseFailAlloc_4411_, 1, v_k_4401_);
lean_ctor_set(v_reuseFailAlloc_4411_, 2, v_v_4402_);
lean_ctor_set(v_reuseFailAlloc_4411_, 3, v___x_4408_);
lean_ctor_set(v_reuseFailAlloc_4411_, 4, v_r_4400_);
v___x_4410_ = v_reuseFailAlloc_4411_;
goto v_reusejp_4409_;
}
v_reusejp_4409_:
{
return v___x_4410_;
}
}
}
}
else
{
lean_object* v_size_4417_; lean_object* v_k_4418_; lean_object* v_v_4419_; lean_object* v___x_4421_; uint8_t v_isShared_4422_; uint8_t v_isSharedCheck_4430_; 
v_size_4417_ = lean_ctor_get(v_r_4257_, 0);
v_k_4418_ = lean_ctor_get(v_r_4257_, 1);
v_v_4419_ = lean_ctor_get(v_r_4257_, 2);
v_isSharedCheck_4430_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4430_ == 0)
{
lean_object* v_unused_4431_; lean_object* v_unused_4432_; 
v_unused_4431_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4431_);
v_unused_4432_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4432_);
v___x_4421_ = v_r_4257_;
v_isShared_4422_ = v_isSharedCheck_4430_;
goto v_resetjp_4420_;
}
else
{
lean_inc(v_v_4419_);
lean_inc(v_k_4418_);
lean_inc(v_size_4417_);
lean_dec(v_r_4257_);
v___x_4421_ = lean_box(0);
v_isShared_4422_ = v_isSharedCheck_4430_;
goto v_resetjp_4420_;
}
v_resetjp_4420_:
{
lean_object* v___x_4424_; 
if (v_isShared_4422_ == 0)
{
lean_ctor_set(v___x_4421_, 3, v_r_4400_);
v___x_4424_ = v___x_4421_;
goto v_reusejp_4423_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_size_4417_);
lean_ctor_set(v_reuseFailAlloc_4429_, 1, v_k_4418_);
lean_ctor_set(v_reuseFailAlloc_4429_, 2, v_v_4419_);
lean_ctor_set(v_reuseFailAlloc_4429_, 3, v_r_4400_);
lean_ctor_set(v_reuseFailAlloc_4429_, 4, v_r_4400_);
v___x_4424_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4423_;
}
v_reusejp_4423_:
{
lean_object* v___x_4425_; lean_object* v___x_4427_; 
v___x_4425_ = lean_unsigned_to_nat(2u);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v___x_4424_);
lean_ctor_set(v___x_4259_, 3, v_r_4400_);
lean_ctor_set(v___x_4259_, 0, v___x_4425_);
v___x_4427_ = v___x_4259_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v___x_4425_);
lean_ctor_set(v_reuseFailAlloc_4428_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4428_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4428_, 3, v_r_4400_);
lean_ctor_set(v_reuseFailAlloc_4428_, 4, v___x_4424_);
v___x_4427_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
return v___x_4427_;
}
}
}
}
}
}
else
{
lean_object* v___x_4434_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 3, v_r_4257_);
lean_ctor_set(v___x_4259_, 0, v___x_4263_);
v___x_4434_ = v___x_4259_;
goto v_reusejp_4433_;
}
else
{
lean_object* v_reuseFailAlloc_4435_; 
v_reuseFailAlloc_4435_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4435_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4435_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4435_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4435_, 3, v_r_4257_);
lean_ctor_set(v_reuseFailAlloc_4435_, 4, v_r_4257_);
v___x_4434_ = v_reuseFailAlloc_4435_;
goto v_reusejp_4433_;
}
v_reusejp_4433_:
{
return v___x_4434_;
}
}
}
}
case 1:
{
lean_del_object(v___x_4259_);
lean_dec(v_v_4255_);
lean_dec(v_k_4254_);
if (lean_obj_tag(v_l_4256_) == 0)
{
if (lean_obj_tag(v_r_4257_) == 0)
{
lean_object* v_size_4436_; lean_object* v_k_4437_; lean_object* v_v_4438_; lean_object* v_l_4439_; lean_object* v_r_4440_; lean_object* v_size_4441_; lean_object* v_k_4442_; lean_object* v_v_4443_; lean_object* v_l_4444_; lean_object* v_r_4445_; lean_object* v___x_4446_; uint8_t v___x_4447_; 
v_size_4436_ = lean_ctor_get(v_l_4256_, 0);
v_k_4437_ = lean_ctor_get(v_l_4256_, 1);
v_v_4438_ = lean_ctor_get(v_l_4256_, 2);
v_l_4439_ = lean_ctor_get(v_l_4256_, 3);
v_r_4440_ = lean_ctor_get(v_l_4256_, 4);
lean_inc(v_r_4440_);
v_size_4441_ = lean_ctor_get(v_r_4257_, 0);
v_k_4442_ = lean_ctor_get(v_r_4257_, 1);
v_v_4443_ = lean_ctor_get(v_r_4257_, 2);
v_l_4444_ = lean_ctor_get(v_r_4257_, 3);
lean_inc(v_l_4444_);
v_r_4445_ = lean_ctor_get(v_r_4257_, 4);
v___x_4446_ = lean_unsigned_to_nat(1u);
v___x_4447_ = lean_nat_dec_lt(v_size_4436_, v_size_4441_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4449_; uint8_t v_isShared_4450_; uint8_t v_isSharedCheck_4583_; 
lean_inc(v_l_4439_);
lean_inc(v_v_4438_);
lean_inc(v_k_4437_);
v_isSharedCheck_4583_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4583_ == 0)
{
lean_object* v_unused_4584_; lean_object* v_unused_4585_; lean_object* v_unused_4586_; lean_object* v_unused_4587_; lean_object* v_unused_4588_; 
v_unused_4584_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4584_);
v_unused_4585_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4585_);
v_unused_4586_ = lean_ctor_get(v_l_4256_, 2);
lean_dec(v_unused_4586_);
v_unused_4587_ = lean_ctor_get(v_l_4256_, 1);
lean_dec(v_unused_4587_);
v_unused_4588_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4588_);
v___x_4449_ = v_l_4256_;
v_isShared_4450_ = v_isSharedCheck_4583_;
goto v_resetjp_4448_;
}
else
{
lean_dec(v_l_4256_);
v___x_4449_ = lean_box(0);
v_isShared_4450_ = v_isSharedCheck_4583_;
goto v_resetjp_4448_;
}
v_resetjp_4448_:
{
lean_object* v___x_4451_; lean_object* v_tree_4452_; 
v___x_4451_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_4437_, v_v_4438_, v_l_4439_, v_r_4440_);
v_tree_4452_ = lean_ctor_get(v___x_4451_, 2);
if (lean_obj_tag(v_tree_4452_) == 0)
{
lean_object* v_k_4453_; lean_object* v_v_4454_; lean_object* v_size_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; uint8_t v___x_4458_; 
lean_inc_ref(v_tree_4452_);
v_k_4453_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_k_4453_);
v_v_4454_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_v_4454_);
lean_dec_ref(v___x_4451_);
v_size_4455_ = lean_ctor_get(v_tree_4452_, 0);
v___x_4456_ = lean_unsigned_to_nat(3u);
v___x_4457_ = lean_nat_mul(v___x_4456_, v_size_4455_);
v___x_4458_ = lean_nat_dec_lt(v___x_4457_, v_size_4441_);
lean_dec(v___x_4457_);
if (v___x_4458_ == 0)
{
lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4462_; 
lean_dec(v_l_4444_);
v___x_4459_ = lean_nat_add(v___x_4446_, v_size_4455_);
v___x_4460_ = lean_nat_add(v___x_4459_, v_size_4441_);
lean_dec(v___x_4459_);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v_r_4257_);
lean_ctor_set(v___x_4449_, 3, v_tree_4452_);
lean_ctor_set(v___x_4449_, 2, v_v_4454_);
lean_ctor_set(v___x_4449_, 1, v_k_4453_);
lean_ctor_set(v___x_4449_, 0, v___x_4460_);
v___x_4462_ = v___x_4449_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v___x_4460_);
lean_ctor_set(v_reuseFailAlloc_4463_, 1, v_k_4453_);
lean_ctor_set(v_reuseFailAlloc_4463_, 2, v_v_4454_);
lean_ctor_set(v_reuseFailAlloc_4463_, 3, v_tree_4452_);
lean_ctor_set(v_reuseFailAlloc_4463_, 4, v_r_4257_);
v___x_4462_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
return v___x_4462_;
}
}
else
{
lean_object* v___x_4465_; uint8_t v_isShared_4466_; uint8_t v_isSharedCheck_4518_; 
lean_inc(v_r_4445_);
lean_inc(v_v_4443_);
lean_inc(v_k_4442_);
lean_inc(v_size_4441_);
v_isSharedCheck_4518_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4518_ == 0)
{
lean_object* v_unused_4519_; lean_object* v_unused_4520_; lean_object* v_unused_4521_; lean_object* v_unused_4522_; lean_object* v_unused_4523_; 
v_unused_4519_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4519_);
v_unused_4520_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4520_);
v_unused_4521_ = lean_ctor_get(v_r_4257_, 2);
lean_dec(v_unused_4521_);
v_unused_4522_ = lean_ctor_get(v_r_4257_, 1);
lean_dec(v_unused_4522_);
v_unused_4523_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4523_);
v___x_4465_ = v_r_4257_;
v_isShared_4466_ = v_isSharedCheck_4518_;
goto v_resetjp_4464_;
}
else
{
lean_dec(v_r_4257_);
v___x_4465_ = lean_box(0);
v_isShared_4466_ = v_isSharedCheck_4518_;
goto v_resetjp_4464_;
}
v_resetjp_4464_:
{
lean_object* v_size_4467_; lean_object* v_k_4468_; lean_object* v_v_4469_; lean_object* v_l_4470_; lean_object* v_r_4471_; lean_object* v_size_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; uint8_t v___x_4475_; 
v_size_4467_ = lean_ctor_get(v_l_4444_, 0);
v_k_4468_ = lean_ctor_get(v_l_4444_, 1);
v_v_4469_ = lean_ctor_get(v_l_4444_, 2);
v_l_4470_ = lean_ctor_get(v_l_4444_, 3);
v_r_4471_ = lean_ctor_get(v_l_4444_, 4);
v_size_4472_ = lean_ctor_get(v_r_4445_, 0);
v___x_4473_ = lean_unsigned_to_nat(2u);
v___x_4474_ = lean_nat_mul(v___x_4473_, v_size_4472_);
v___x_4475_ = lean_nat_dec_lt(v_size_4467_, v___x_4474_);
lean_dec(v___x_4474_);
if (v___x_4475_ == 0)
{
lean_object* v___x_4477_; uint8_t v_isShared_4478_; uint8_t v_isSharedCheck_4503_; 
lean_inc(v_r_4471_);
lean_inc(v_l_4470_);
lean_inc(v_v_4469_);
lean_inc(v_k_4468_);
v_isSharedCheck_4503_ = !lean_is_exclusive(v_l_4444_);
if (v_isSharedCheck_4503_ == 0)
{
lean_object* v_unused_4504_; lean_object* v_unused_4505_; lean_object* v_unused_4506_; lean_object* v_unused_4507_; lean_object* v_unused_4508_; 
v_unused_4504_ = lean_ctor_get(v_l_4444_, 4);
lean_dec(v_unused_4504_);
v_unused_4505_ = lean_ctor_get(v_l_4444_, 3);
lean_dec(v_unused_4505_);
v_unused_4506_ = lean_ctor_get(v_l_4444_, 2);
lean_dec(v_unused_4506_);
v_unused_4507_ = lean_ctor_get(v_l_4444_, 1);
lean_dec(v_unused_4507_);
v_unused_4508_ = lean_ctor_get(v_l_4444_, 0);
lean_dec(v_unused_4508_);
v___x_4477_ = v_l_4444_;
v_isShared_4478_ = v_isSharedCheck_4503_;
goto v_resetjp_4476_;
}
else
{
lean_dec(v_l_4444_);
v___x_4477_ = lean_box(0);
v_isShared_4478_ = v_isSharedCheck_4503_;
goto v_resetjp_4476_;
}
v_resetjp_4476_:
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___y_4482_; lean_object* v___y_4483_; lean_object* v___y_4484_; lean_object* v___y_4493_; 
v___x_4479_ = lean_nat_add(v___x_4446_, v_size_4455_);
v___x_4480_ = lean_nat_add(v___x_4479_, v_size_4441_);
lean_dec(v_size_4441_);
if (lean_obj_tag(v_l_4470_) == 0)
{
lean_object* v_size_4501_; 
v_size_4501_ = lean_ctor_get(v_l_4470_, 0);
lean_inc(v_size_4501_);
v___y_4493_ = v_size_4501_;
goto v___jp_4492_;
}
else
{
lean_object* v___x_4502_; 
v___x_4502_ = lean_unsigned_to_nat(0u);
v___y_4493_ = v___x_4502_;
goto v___jp_4492_;
}
v___jp_4481_:
{
lean_object* v___x_4485_; lean_object* v___x_4487_; 
v___x_4485_ = lean_nat_add(v___y_4482_, v___y_4484_);
lean_dec(v___y_4484_);
lean_dec(v___y_4482_);
if (v_isShared_4478_ == 0)
{
lean_ctor_set(v___x_4477_, 4, v_r_4445_);
lean_ctor_set(v___x_4477_, 3, v_r_4471_);
lean_ctor_set(v___x_4477_, 2, v_v_4443_);
lean_ctor_set(v___x_4477_, 1, v_k_4442_);
lean_ctor_set(v___x_4477_, 0, v___x_4485_);
v___x_4487_ = v___x_4477_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4491_; 
v_reuseFailAlloc_4491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4491_, 0, v___x_4485_);
lean_ctor_set(v_reuseFailAlloc_4491_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4491_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4491_, 3, v_r_4471_);
lean_ctor_set(v_reuseFailAlloc_4491_, 4, v_r_4445_);
v___x_4487_ = v_reuseFailAlloc_4491_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
lean_object* v___x_4489_; 
if (v_isShared_4466_ == 0)
{
lean_ctor_set(v___x_4465_, 4, v___x_4487_);
lean_ctor_set(v___x_4465_, 3, v___y_4483_);
lean_ctor_set(v___x_4465_, 2, v_v_4469_);
lean_ctor_set(v___x_4465_, 1, v_k_4468_);
lean_ctor_set(v___x_4465_, 0, v___x_4480_);
v___x_4489_ = v___x_4465_;
goto v_reusejp_4488_;
}
else
{
lean_object* v_reuseFailAlloc_4490_; 
v_reuseFailAlloc_4490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4490_, 0, v___x_4480_);
lean_ctor_set(v_reuseFailAlloc_4490_, 1, v_k_4468_);
lean_ctor_set(v_reuseFailAlloc_4490_, 2, v_v_4469_);
lean_ctor_set(v_reuseFailAlloc_4490_, 3, v___y_4483_);
lean_ctor_set(v_reuseFailAlloc_4490_, 4, v___x_4487_);
v___x_4489_ = v_reuseFailAlloc_4490_;
goto v_reusejp_4488_;
}
v_reusejp_4488_:
{
return v___x_4489_;
}
}
}
v___jp_4492_:
{
lean_object* v___x_4494_; lean_object* v___x_4496_; 
v___x_4494_ = lean_nat_add(v___x_4479_, v___y_4493_);
lean_dec(v___y_4493_);
lean_dec(v___x_4479_);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v_l_4470_);
lean_ctor_set(v___x_4449_, 3, v_tree_4452_);
lean_ctor_set(v___x_4449_, 2, v_v_4454_);
lean_ctor_set(v___x_4449_, 1, v_k_4453_);
lean_ctor_set(v___x_4449_, 0, v___x_4494_);
v___x_4496_ = v___x_4449_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4500_; 
v_reuseFailAlloc_4500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4500_, 0, v___x_4494_);
lean_ctor_set(v_reuseFailAlloc_4500_, 1, v_k_4453_);
lean_ctor_set(v_reuseFailAlloc_4500_, 2, v_v_4454_);
lean_ctor_set(v_reuseFailAlloc_4500_, 3, v_tree_4452_);
lean_ctor_set(v_reuseFailAlloc_4500_, 4, v_l_4470_);
v___x_4496_ = v_reuseFailAlloc_4500_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_nat_add(v___x_4446_, v_size_4472_);
if (lean_obj_tag(v_r_4471_) == 0)
{
lean_object* v_size_4498_; 
v_size_4498_ = lean_ctor_get(v_r_4471_, 0);
lean_inc(v_size_4498_);
v___y_4482_ = v___x_4497_;
v___y_4483_ = v___x_4496_;
v___y_4484_ = v_size_4498_;
goto v___jp_4481_;
}
else
{
lean_object* v___x_4499_; 
v___x_4499_ = lean_unsigned_to_nat(0u);
v___y_4482_ = v___x_4497_;
v___y_4483_ = v___x_4496_;
v___y_4484_ = v___x_4499_;
goto v___jp_4481_;
}
}
}
}
}
else
{
lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4513_; 
v___x_4509_ = lean_nat_add(v___x_4446_, v_size_4455_);
v___x_4510_ = lean_nat_add(v___x_4509_, v_size_4441_);
lean_dec(v_size_4441_);
v___x_4511_ = lean_nat_add(v___x_4509_, v_size_4467_);
lean_dec(v___x_4509_);
if (v_isShared_4466_ == 0)
{
lean_ctor_set(v___x_4465_, 4, v_l_4444_);
lean_ctor_set(v___x_4465_, 3, v_tree_4452_);
lean_ctor_set(v___x_4465_, 2, v_v_4454_);
lean_ctor_set(v___x_4465_, 1, v_k_4453_);
lean_ctor_set(v___x_4465_, 0, v___x_4511_);
v___x_4513_ = v___x_4465_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4517_; 
v_reuseFailAlloc_4517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4517_, 0, v___x_4511_);
lean_ctor_set(v_reuseFailAlloc_4517_, 1, v_k_4453_);
lean_ctor_set(v_reuseFailAlloc_4517_, 2, v_v_4454_);
lean_ctor_set(v_reuseFailAlloc_4517_, 3, v_tree_4452_);
lean_ctor_set(v_reuseFailAlloc_4517_, 4, v_l_4444_);
v___x_4513_ = v_reuseFailAlloc_4517_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
lean_object* v___x_4515_; 
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v_r_4445_);
lean_ctor_set(v___x_4449_, 3, v___x_4513_);
lean_ctor_set(v___x_4449_, 2, v_v_4443_);
lean_ctor_set(v___x_4449_, 1, v_k_4442_);
lean_ctor_set(v___x_4449_, 0, v___x_4510_);
v___x_4515_ = v___x_4449_;
goto v_reusejp_4514_;
}
else
{
lean_object* v_reuseFailAlloc_4516_; 
v_reuseFailAlloc_4516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4516_, 0, v___x_4510_);
lean_ctor_set(v_reuseFailAlloc_4516_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4516_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4516_, 3, v___x_4513_);
lean_ctor_set(v_reuseFailAlloc_4516_, 4, v_r_4445_);
v___x_4515_ = v_reuseFailAlloc_4516_;
goto v_reusejp_4514_;
}
v_reusejp_4514_:
{
return v___x_4515_;
}
}
}
}
}
}
else
{
lean_object* v___x_4525_; uint8_t v_isShared_4526_; uint8_t v_isSharedCheck_4577_; 
lean_inc(v_r_4445_);
lean_inc(v_v_4443_);
lean_inc(v_k_4442_);
lean_inc(v_size_4441_);
v_isSharedCheck_4577_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4577_ == 0)
{
lean_object* v_unused_4578_; lean_object* v_unused_4579_; lean_object* v_unused_4580_; lean_object* v_unused_4581_; lean_object* v_unused_4582_; 
v_unused_4578_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4578_);
v_unused_4579_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4579_);
v_unused_4580_ = lean_ctor_get(v_r_4257_, 2);
lean_dec(v_unused_4580_);
v_unused_4581_ = lean_ctor_get(v_r_4257_, 1);
lean_dec(v_unused_4581_);
v_unused_4582_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4582_);
v___x_4525_ = v_r_4257_;
v_isShared_4526_ = v_isSharedCheck_4577_;
goto v_resetjp_4524_;
}
else
{
lean_dec(v_r_4257_);
v___x_4525_ = lean_box(0);
v_isShared_4526_ = v_isSharedCheck_4577_;
goto v_resetjp_4524_;
}
v_resetjp_4524_:
{
if (lean_obj_tag(v_l_4444_) == 0)
{
if (lean_obj_tag(v_r_4445_) == 0)
{
lean_object* v_k_4527_; lean_object* v_v_4528_; lean_object* v_size_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4533_; 
lean_inc(v_tree_4452_);
v_k_4527_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_k_4527_);
v_v_4528_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_v_4528_);
lean_dec_ref(v___x_4451_);
v_size_4529_ = lean_ctor_get(v_l_4444_, 0);
v___x_4530_ = lean_nat_add(v___x_4446_, v_size_4441_);
lean_dec(v_size_4441_);
v___x_4531_ = lean_nat_add(v___x_4446_, v_size_4529_);
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 4, v_l_4444_);
lean_ctor_set(v___x_4525_, 3, v_tree_4452_);
lean_ctor_set(v___x_4525_, 2, v_v_4528_);
lean_ctor_set(v___x_4525_, 1, v_k_4527_);
lean_ctor_set(v___x_4525_, 0, v___x_4531_);
v___x_4533_ = v___x_4525_;
goto v_reusejp_4532_;
}
else
{
lean_object* v_reuseFailAlloc_4537_; 
v_reuseFailAlloc_4537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4537_, 0, v___x_4531_);
lean_ctor_set(v_reuseFailAlloc_4537_, 1, v_k_4527_);
lean_ctor_set(v_reuseFailAlloc_4537_, 2, v_v_4528_);
lean_ctor_set(v_reuseFailAlloc_4537_, 3, v_tree_4452_);
lean_ctor_set(v_reuseFailAlloc_4537_, 4, v_l_4444_);
v___x_4533_ = v_reuseFailAlloc_4537_;
goto v_reusejp_4532_;
}
v_reusejp_4532_:
{
lean_object* v___x_4535_; 
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v_r_4445_);
lean_ctor_set(v___x_4449_, 3, v___x_4533_);
lean_ctor_set(v___x_4449_, 2, v_v_4443_);
lean_ctor_set(v___x_4449_, 1, v_k_4442_);
lean_ctor_set(v___x_4449_, 0, v___x_4530_);
v___x_4535_ = v___x_4449_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v___x_4530_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4536_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4536_, 3, v___x_4533_);
lean_ctor_set(v_reuseFailAlloc_4536_, 4, v_r_4445_);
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
lean_object* v_k_4538_; lean_object* v_v_4539_; lean_object* v_k_4540_; lean_object* v_v_4541_; lean_object* v___x_4543_; uint8_t v_isShared_4544_; uint8_t v_isSharedCheck_4555_; 
lean_dec(v_size_4441_);
v_k_4538_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_k_4538_);
v_v_4539_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_v_4539_);
lean_dec_ref(v___x_4451_);
v_k_4540_ = lean_ctor_get(v_l_4444_, 1);
v_v_4541_ = lean_ctor_get(v_l_4444_, 2);
v_isSharedCheck_4555_ = !lean_is_exclusive(v_l_4444_);
if (v_isSharedCheck_4555_ == 0)
{
lean_object* v_unused_4556_; lean_object* v_unused_4557_; lean_object* v_unused_4558_; 
v_unused_4556_ = lean_ctor_get(v_l_4444_, 4);
lean_dec(v_unused_4556_);
v_unused_4557_ = lean_ctor_get(v_l_4444_, 3);
lean_dec(v_unused_4557_);
v_unused_4558_ = lean_ctor_get(v_l_4444_, 0);
lean_dec(v_unused_4558_);
v___x_4543_ = v_l_4444_;
v_isShared_4544_ = v_isSharedCheck_4555_;
goto v_resetjp_4542_;
}
else
{
lean_inc(v_v_4541_);
lean_inc(v_k_4540_);
lean_dec(v_l_4444_);
v___x_4543_ = lean_box(0);
v_isShared_4544_ = v_isSharedCheck_4555_;
goto v_resetjp_4542_;
}
v_resetjp_4542_:
{
lean_object* v___x_4545_; lean_object* v___x_4547_; 
v___x_4545_ = lean_unsigned_to_nat(3u);
if (v_isShared_4544_ == 0)
{
lean_ctor_set(v___x_4543_, 4, v_r_4445_);
lean_ctor_set(v___x_4543_, 3, v_r_4445_);
lean_ctor_set(v___x_4543_, 2, v_v_4539_);
lean_ctor_set(v___x_4543_, 1, v_k_4538_);
lean_ctor_set(v___x_4543_, 0, v___x_4446_);
v___x_4547_ = v___x_4543_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4554_, 1, v_k_4538_);
lean_ctor_set(v_reuseFailAlloc_4554_, 2, v_v_4539_);
lean_ctor_set(v_reuseFailAlloc_4554_, 3, v_r_4445_);
lean_ctor_set(v_reuseFailAlloc_4554_, 4, v_r_4445_);
v___x_4547_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
lean_object* v___x_4549_; 
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 3, v_r_4445_);
lean_ctor_set(v___x_4525_, 0, v___x_4446_);
v___x_4549_ = v___x_4525_;
goto v_reusejp_4548_;
}
else
{
lean_object* v_reuseFailAlloc_4553_; 
v_reuseFailAlloc_4553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4553_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4553_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4553_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4553_, 3, v_r_4445_);
lean_ctor_set(v_reuseFailAlloc_4553_, 4, v_r_4445_);
v___x_4549_ = v_reuseFailAlloc_4553_;
goto v_reusejp_4548_;
}
v_reusejp_4548_:
{
lean_object* v___x_4551_; 
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v___x_4549_);
lean_ctor_set(v___x_4449_, 3, v___x_4547_);
lean_ctor_set(v___x_4449_, 2, v_v_4541_);
lean_ctor_set(v___x_4449_, 1, v_k_4540_);
lean_ctor_set(v___x_4449_, 0, v___x_4545_);
v___x_4551_ = v___x_4449_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v___x_4545_);
lean_ctor_set(v_reuseFailAlloc_4552_, 1, v_k_4540_);
lean_ctor_set(v_reuseFailAlloc_4552_, 2, v_v_4541_);
lean_ctor_set(v_reuseFailAlloc_4552_, 3, v___x_4547_);
lean_ctor_set(v_reuseFailAlloc_4552_, 4, v___x_4549_);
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
}
}
else
{
if (lean_obj_tag(v_r_4445_) == 0)
{
lean_object* v_k_4559_; lean_object* v_v_4560_; lean_object* v___x_4561_; lean_object* v___x_4563_; 
lean_dec(v_size_4441_);
v_k_4559_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_k_4559_);
v_v_4560_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_v_4560_);
lean_dec_ref(v___x_4451_);
v___x_4561_ = lean_unsigned_to_nat(3u);
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 4, v_l_4444_);
lean_ctor_set(v___x_4525_, 2, v_v_4560_);
lean_ctor_set(v___x_4525_, 1, v_k_4559_);
lean_ctor_set(v___x_4525_, 0, v___x_4446_);
v___x_4563_ = v___x_4525_;
goto v_reusejp_4562_;
}
else
{
lean_object* v_reuseFailAlloc_4567_; 
v_reuseFailAlloc_4567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4567_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4567_, 1, v_k_4559_);
lean_ctor_set(v_reuseFailAlloc_4567_, 2, v_v_4560_);
lean_ctor_set(v_reuseFailAlloc_4567_, 3, v_l_4444_);
lean_ctor_set(v_reuseFailAlloc_4567_, 4, v_l_4444_);
v___x_4563_ = v_reuseFailAlloc_4567_;
goto v_reusejp_4562_;
}
v_reusejp_4562_:
{
lean_object* v___x_4565_; 
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v_r_4445_);
lean_ctor_set(v___x_4449_, 3, v___x_4563_);
lean_ctor_set(v___x_4449_, 2, v_v_4443_);
lean_ctor_set(v___x_4449_, 1, v_k_4442_);
lean_ctor_set(v___x_4449_, 0, v___x_4561_);
v___x_4565_ = v___x_4449_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4566_; 
v_reuseFailAlloc_4566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4566_, 0, v___x_4561_);
lean_ctor_set(v_reuseFailAlloc_4566_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4566_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4566_, 3, v___x_4563_);
lean_ctor_set(v_reuseFailAlloc_4566_, 4, v_r_4445_);
v___x_4565_ = v_reuseFailAlloc_4566_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
return v___x_4565_;
}
}
}
else
{
lean_object* v_k_4568_; lean_object* v_v_4569_; lean_object* v___x_4571_; 
v_k_4568_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_k_4568_);
v_v_4569_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_v_4569_);
lean_dec_ref(v___x_4451_);
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 3, v_r_4445_);
v___x_4571_ = v___x_4525_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4576_; 
v_reuseFailAlloc_4576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4576_, 0, v_size_4441_);
lean_ctor_set(v_reuseFailAlloc_4576_, 1, v_k_4442_);
lean_ctor_set(v_reuseFailAlloc_4576_, 2, v_v_4443_);
lean_ctor_set(v_reuseFailAlloc_4576_, 3, v_r_4445_);
lean_ctor_set(v_reuseFailAlloc_4576_, 4, v_r_4445_);
v___x_4571_ = v_reuseFailAlloc_4576_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
lean_object* v___x_4572_; lean_object* v___x_4574_; 
v___x_4572_ = lean_unsigned_to_nat(2u);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v___x_4571_);
lean_ctor_set(v___x_4449_, 3, v_r_4445_);
lean_ctor_set(v___x_4449_, 2, v_v_4569_);
lean_ctor_set(v___x_4449_, 1, v_k_4568_);
lean_ctor_set(v___x_4449_, 0, v___x_4572_);
v___x_4574_ = v___x_4449_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v___x_4572_);
lean_ctor_set(v_reuseFailAlloc_4575_, 1, v_k_4568_);
lean_ctor_set(v_reuseFailAlloc_4575_, 2, v_v_4569_);
lean_ctor_set(v_reuseFailAlloc_4575_, 3, v_r_4445_);
lean_ctor_set(v_reuseFailAlloc_4575_, 4, v___x_4571_);
v___x_4574_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
return v___x_4574_;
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
lean_object* v___x_4590_; uint8_t v_isShared_4591_; uint8_t v_isSharedCheck_4741_; 
lean_inc(v_r_4445_);
lean_inc(v_v_4443_);
lean_inc(v_k_4442_);
v_isSharedCheck_4741_ = !lean_is_exclusive(v_r_4257_);
if (v_isSharedCheck_4741_ == 0)
{
lean_object* v_unused_4742_; lean_object* v_unused_4743_; lean_object* v_unused_4744_; lean_object* v_unused_4745_; lean_object* v_unused_4746_; 
v_unused_4742_ = lean_ctor_get(v_r_4257_, 4);
lean_dec(v_unused_4742_);
v_unused_4743_ = lean_ctor_get(v_r_4257_, 3);
lean_dec(v_unused_4743_);
v_unused_4744_ = lean_ctor_get(v_r_4257_, 2);
lean_dec(v_unused_4744_);
v_unused_4745_ = lean_ctor_get(v_r_4257_, 1);
lean_dec(v_unused_4745_);
v_unused_4746_ = lean_ctor_get(v_r_4257_, 0);
lean_dec(v_unused_4746_);
v___x_4590_ = v_r_4257_;
v_isShared_4591_ = v_isSharedCheck_4741_;
goto v_resetjp_4589_;
}
else
{
lean_dec(v_r_4257_);
v___x_4590_ = lean_box(0);
v_isShared_4591_ = v_isSharedCheck_4741_;
goto v_resetjp_4589_;
}
v_resetjp_4589_:
{
lean_object* v___x_4592_; lean_object* v_tree_4593_; 
v___x_4592_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_4442_, v_v_4443_, v_l_4444_, v_r_4445_);
v_tree_4593_ = lean_ctor_get(v___x_4592_, 2);
lean_inc(v_tree_4593_);
if (lean_obj_tag(v_tree_4593_) == 0)
{
lean_object* v_k_4594_; lean_object* v_v_4595_; lean_object* v_size_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; uint8_t v___x_4599_; 
v_k_4594_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_k_4594_);
v_v_4595_ = lean_ctor_get(v___x_4592_, 1);
lean_inc(v_v_4595_);
lean_dec_ref(v___x_4592_);
v_size_4596_ = lean_ctor_get(v_tree_4593_, 0);
v___x_4597_ = lean_unsigned_to_nat(3u);
v___x_4598_ = lean_nat_mul(v___x_4597_, v_size_4596_);
v___x_4599_ = lean_nat_dec_lt(v___x_4598_, v_size_4436_);
lean_dec(v___x_4598_);
if (v___x_4599_ == 0)
{
lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4603_; 
lean_dec(v_r_4440_);
v___x_4600_ = lean_nat_add(v___x_4446_, v_size_4436_);
v___x_4601_ = lean_nat_add(v___x_4600_, v_size_4596_);
lean_dec(v___x_4600_);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_tree_4593_);
lean_ctor_set(v___x_4590_, 3, v_l_4256_);
lean_ctor_set(v___x_4590_, 2, v_v_4595_);
lean_ctor_set(v___x_4590_, 1, v_k_4594_);
lean_ctor_set(v___x_4590_, 0, v___x_4601_);
v___x_4603_ = v___x_4590_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4604_; 
v_reuseFailAlloc_4604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4604_, 0, v___x_4601_);
lean_ctor_set(v_reuseFailAlloc_4604_, 1, v_k_4594_);
lean_ctor_set(v_reuseFailAlloc_4604_, 2, v_v_4595_);
lean_ctor_set(v_reuseFailAlloc_4604_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4604_, 4, v_tree_4593_);
v___x_4603_ = v_reuseFailAlloc_4604_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
return v___x_4603_;
}
}
else
{
lean_object* v___x_4606_; uint8_t v_isShared_4607_; uint8_t v_isSharedCheck_4670_; 
lean_inc(v_l_4439_);
lean_inc(v_v_4438_);
lean_inc(v_k_4437_);
lean_inc(v_size_4436_);
v_isSharedCheck_4670_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4670_ == 0)
{
lean_object* v_unused_4671_; lean_object* v_unused_4672_; lean_object* v_unused_4673_; lean_object* v_unused_4674_; lean_object* v_unused_4675_; 
v_unused_4671_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4672_);
v_unused_4673_ = lean_ctor_get(v_l_4256_, 2);
lean_dec(v_unused_4673_);
v_unused_4674_ = lean_ctor_get(v_l_4256_, 1);
lean_dec(v_unused_4674_);
v_unused_4675_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4675_);
v___x_4606_ = v_l_4256_;
v_isShared_4607_ = v_isSharedCheck_4670_;
goto v_resetjp_4605_;
}
else
{
lean_dec(v_l_4256_);
v___x_4606_ = lean_box(0);
v_isShared_4607_ = v_isSharedCheck_4670_;
goto v_resetjp_4605_;
}
v_resetjp_4605_:
{
lean_object* v_size_4608_; lean_object* v_size_4609_; lean_object* v_k_4610_; lean_object* v_v_4611_; lean_object* v_l_4612_; lean_object* v_r_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; uint8_t v___x_4616_; 
v_size_4608_ = lean_ctor_get(v_l_4439_, 0);
v_size_4609_ = lean_ctor_get(v_r_4440_, 0);
v_k_4610_ = lean_ctor_get(v_r_4440_, 1);
v_v_4611_ = lean_ctor_get(v_r_4440_, 2);
v_l_4612_ = lean_ctor_get(v_r_4440_, 3);
v_r_4613_ = lean_ctor_get(v_r_4440_, 4);
v___x_4614_ = lean_unsigned_to_nat(2u);
v___x_4615_ = lean_nat_mul(v___x_4614_, v_size_4608_);
v___x_4616_ = lean_nat_dec_lt(v_size_4609_, v___x_4615_);
lean_dec(v___x_4615_);
if (v___x_4616_ == 0)
{
lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4654_; 
lean_inc(v_r_4613_);
lean_inc(v_l_4612_);
lean_inc(v_v_4611_);
lean_inc(v_k_4610_);
lean_del_object(v___x_4606_);
v_isSharedCheck_4654_ = !lean_is_exclusive(v_r_4440_);
if (v_isSharedCheck_4654_ == 0)
{
lean_object* v_unused_4655_; lean_object* v_unused_4656_; lean_object* v_unused_4657_; lean_object* v_unused_4658_; lean_object* v_unused_4659_; 
v_unused_4655_ = lean_ctor_get(v_r_4440_, 4);
lean_dec(v_unused_4655_);
v_unused_4656_ = lean_ctor_get(v_r_4440_, 3);
lean_dec(v_unused_4656_);
v_unused_4657_ = lean_ctor_get(v_r_4440_, 2);
lean_dec(v_unused_4657_);
v_unused_4658_ = lean_ctor_get(v_r_4440_, 1);
lean_dec(v_unused_4658_);
v_unused_4659_ = lean_ctor_get(v_r_4440_, 0);
lean_dec(v_unused_4659_);
v___x_4618_ = v_r_4440_;
v_isShared_4619_ = v_isSharedCheck_4654_;
goto v_resetjp_4617_;
}
else
{
lean_dec(v_r_4440_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4654_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___y_4623_; lean_object* v___y_4624_; lean_object* v___y_4625_; lean_object* v___x_4642_; lean_object* v___y_4644_; 
v___x_4620_ = lean_nat_add(v___x_4446_, v_size_4436_);
lean_dec(v_size_4436_);
v___x_4621_ = lean_nat_add(v___x_4620_, v_size_4596_);
lean_dec(v___x_4620_);
v___x_4642_ = lean_nat_add(v___x_4446_, v_size_4608_);
if (lean_obj_tag(v_l_4612_) == 0)
{
lean_object* v_size_4652_; 
v_size_4652_ = lean_ctor_get(v_l_4612_, 0);
lean_inc(v_size_4652_);
v___y_4644_ = v_size_4652_;
goto v___jp_4643_;
}
else
{
lean_object* v___x_4653_; 
v___x_4653_ = lean_unsigned_to_nat(0u);
v___y_4644_ = v___x_4653_;
goto v___jp_4643_;
}
v___jp_4622_:
{
lean_object* v___x_4626_; lean_object* v___x_4628_; 
v___x_4626_ = lean_nat_add(v___y_4624_, v___y_4625_);
lean_dec(v___y_4625_);
lean_dec(v___y_4624_);
lean_inc_ref(v_tree_4593_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_tree_4593_);
lean_ctor_set(v___x_4618_, 3, v_r_4613_);
lean_ctor_set(v___x_4618_, 2, v_v_4595_);
lean_ctor_set(v___x_4618_, 1, v_k_4594_);
lean_ctor_set(v___x_4618_, 0, v___x_4626_);
v___x_4628_ = v___x_4618_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4626_);
lean_ctor_set(v_reuseFailAlloc_4641_, 1, v_k_4594_);
lean_ctor_set(v_reuseFailAlloc_4641_, 2, v_v_4595_);
lean_ctor_set(v_reuseFailAlloc_4641_, 3, v_r_4613_);
lean_ctor_set(v_reuseFailAlloc_4641_, 4, v_tree_4593_);
v___x_4628_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_4635_; 
v_isSharedCheck_4635_ = !lean_is_exclusive(v_tree_4593_);
if (v_isSharedCheck_4635_ == 0)
{
lean_object* v_unused_4636_; lean_object* v_unused_4637_; lean_object* v_unused_4638_; lean_object* v_unused_4639_; lean_object* v_unused_4640_; 
v_unused_4636_ = lean_ctor_get(v_tree_4593_, 4);
lean_dec(v_unused_4636_);
v_unused_4637_ = lean_ctor_get(v_tree_4593_, 3);
lean_dec(v_unused_4637_);
v_unused_4638_ = lean_ctor_get(v_tree_4593_, 2);
lean_dec(v_unused_4638_);
v_unused_4639_ = lean_ctor_get(v_tree_4593_, 1);
lean_dec(v_unused_4639_);
v_unused_4640_ = lean_ctor_get(v_tree_4593_, 0);
lean_dec(v_unused_4640_);
v___x_4630_ = v_tree_4593_;
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
else
{
lean_dec(v_tree_4593_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
lean_object* v___x_4633_; 
if (v_isShared_4631_ == 0)
{
lean_ctor_set(v___x_4630_, 4, v___x_4628_);
lean_ctor_set(v___x_4630_, 3, v___y_4623_);
lean_ctor_set(v___x_4630_, 2, v_v_4611_);
lean_ctor_set(v___x_4630_, 1, v_k_4610_);
lean_ctor_set(v___x_4630_, 0, v___x_4621_);
v___x_4633_ = v___x_4630_;
goto v_reusejp_4632_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v___x_4621_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_k_4610_);
lean_ctor_set(v_reuseFailAlloc_4634_, 2, v_v_4611_);
lean_ctor_set(v_reuseFailAlloc_4634_, 3, v___y_4623_);
lean_ctor_set(v_reuseFailAlloc_4634_, 4, v___x_4628_);
v___x_4633_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4632_;
}
v_reusejp_4632_:
{
return v___x_4633_;
}
}
}
}
v___jp_4643_:
{
lean_object* v___x_4645_; lean_object* v___x_4647_; 
v___x_4645_ = lean_nat_add(v___x_4642_, v___y_4644_);
lean_dec(v___y_4644_);
lean_dec(v___x_4642_);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_l_4612_);
lean_ctor_set(v___x_4590_, 3, v_l_4439_);
lean_ctor_set(v___x_4590_, 2, v_v_4438_);
lean_ctor_set(v___x_4590_, 1, v_k_4437_);
lean_ctor_set(v___x_4590_, 0, v___x_4645_);
v___x_4647_ = v___x_4590_;
goto v_reusejp_4646_;
}
else
{
lean_object* v_reuseFailAlloc_4651_; 
v_reuseFailAlloc_4651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4651_, 0, v___x_4645_);
lean_ctor_set(v_reuseFailAlloc_4651_, 1, v_k_4437_);
lean_ctor_set(v_reuseFailAlloc_4651_, 2, v_v_4438_);
lean_ctor_set(v_reuseFailAlloc_4651_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4651_, 4, v_l_4612_);
v___x_4647_ = v_reuseFailAlloc_4651_;
goto v_reusejp_4646_;
}
v_reusejp_4646_:
{
lean_object* v___x_4648_; 
v___x_4648_ = lean_nat_add(v___x_4446_, v_size_4596_);
if (lean_obj_tag(v_r_4613_) == 0)
{
lean_object* v_size_4649_; 
v_size_4649_ = lean_ctor_get(v_r_4613_, 0);
lean_inc(v_size_4649_);
v___y_4623_ = v___x_4647_;
v___y_4624_ = v___x_4648_;
v___y_4625_ = v_size_4649_;
goto v___jp_4622_;
}
else
{
lean_object* v___x_4650_; 
v___x_4650_ = lean_unsigned_to_nat(0u);
v___y_4623_ = v___x_4647_;
v___y_4624_ = v___x_4648_;
v___y_4625_ = v___x_4650_;
goto v___jp_4622_;
}
}
}
}
}
else
{
lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4665_; 
v___x_4660_ = lean_nat_add(v___x_4446_, v_size_4436_);
lean_dec(v_size_4436_);
v___x_4661_ = lean_nat_add(v___x_4660_, v_size_4596_);
lean_dec(v___x_4660_);
v___x_4662_ = lean_nat_add(v___x_4446_, v_size_4596_);
v___x_4663_ = lean_nat_add(v___x_4662_, v_size_4609_);
lean_dec(v___x_4662_);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_tree_4593_);
lean_ctor_set(v___x_4590_, 3, v_r_4440_);
lean_ctor_set(v___x_4590_, 2, v_v_4595_);
lean_ctor_set(v___x_4590_, 1, v_k_4594_);
lean_ctor_set(v___x_4590_, 0, v___x_4663_);
v___x_4665_ = v___x_4590_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4669_; 
v_reuseFailAlloc_4669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4669_, 0, v___x_4663_);
lean_ctor_set(v_reuseFailAlloc_4669_, 1, v_k_4594_);
lean_ctor_set(v_reuseFailAlloc_4669_, 2, v_v_4595_);
lean_ctor_set(v_reuseFailAlloc_4669_, 3, v_r_4440_);
lean_ctor_set(v_reuseFailAlloc_4669_, 4, v_tree_4593_);
v___x_4665_ = v_reuseFailAlloc_4669_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
lean_object* v___x_4667_; 
if (v_isShared_4607_ == 0)
{
lean_ctor_set(v___x_4606_, 4, v___x_4665_);
lean_ctor_set(v___x_4606_, 0, v___x_4661_);
v___x_4667_ = v___x_4606_;
goto v_reusejp_4666_;
}
else
{
lean_object* v_reuseFailAlloc_4668_; 
v_reuseFailAlloc_4668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4668_, 0, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4668_, 1, v_k_4437_);
lean_ctor_set(v_reuseFailAlloc_4668_, 2, v_v_4438_);
lean_ctor_set(v_reuseFailAlloc_4668_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4668_, 4, v___x_4665_);
v___x_4667_ = v_reuseFailAlloc_4668_;
goto v_reusejp_4666_;
}
v_reusejp_4666_:
{
return v___x_4667_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_4439_) == 0)
{
lean_object* v___x_4677_; uint8_t v_isShared_4678_; uint8_t v_isSharedCheck_4699_; 
lean_inc_ref(v_l_4439_);
lean_inc(v_v_4438_);
lean_inc(v_k_4437_);
lean_inc(v_size_4436_);
v_isSharedCheck_4699_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4699_ == 0)
{
lean_object* v_unused_4700_; lean_object* v_unused_4701_; lean_object* v_unused_4702_; lean_object* v_unused_4703_; lean_object* v_unused_4704_; 
v_unused_4700_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4700_);
v_unused_4701_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4701_);
v_unused_4702_ = lean_ctor_get(v_l_4256_, 2);
lean_dec(v_unused_4702_);
v_unused_4703_ = lean_ctor_get(v_l_4256_, 1);
lean_dec(v_unused_4703_);
v_unused_4704_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4704_);
v___x_4677_ = v_l_4256_;
v_isShared_4678_ = v_isSharedCheck_4699_;
goto v_resetjp_4676_;
}
else
{
lean_dec(v_l_4256_);
v___x_4677_ = lean_box(0);
v_isShared_4678_ = v_isSharedCheck_4699_;
goto v_resetjp_4676_;
}
v_resetjp_4676_:
{
if (lean_obj_tag(v_r_4440_) == 0)
{
lean_object* v_k_4679_; lean_object* v_v_4680_; lean_object* v_size_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4685_; 
v_k_4679_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_k_4679_);
v_v_4680_ = lean_ctor_get(v___x_4592_, 1);
lean_inc(v_v_4680_);
lean_dec_ref(v___x_4592_);
v_size_4681_ = lean_ctor_get(v_r_4440_, 0);
v___x_4682_ = lean_nat_add(v___x_4446_, v_size_4436_);
lean_dec(v_size_4436_);
v___x_4683_ = lean_nat_add(v___x_4446_, v_size_4681_);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_tree_4593_);
lean_ctor_set(v___x_4590_, 3, v_r_4440_);
lean_ctor_set(v___x_4590_, 2, v_v_4680_);
lean_ctor_set(v___x_4590_, 1, v_k_4679_);
lean_ctor_set(v___x_4590_, 0, v___x_4683_);
v___x_4685_ = v___x_4590_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4689_; 
v_reuseFailAlloc_4689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4689_, 0, v___x_4683_);
lean_ctor_set(v_reuseFailAlloc_4689_, 1, v_k_4679_);
lean_ctor_set(v_reuseFailAlloc_4689_, 2, v_v_4680_);
lean_ctor_set(v_reuseFailAlloc_4689_, 3, v_r_4440_);
lean_ctor_set(v_reuseFailAlloc_4689_, 4, v_tree_4593_);
v___x_4685_ = v_reuseFailAlloc_4689_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
lean_object* v___x_4687_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v___x_4685_);
lean_ctor_set(v___x_4677_, 0, v___x_4682_);
v___x_4687_ = v___x_4677_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___x_4682_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v_k_4437_);
lean_ctor_set(v_reuseFailAlloc_4688_, 2, v_v_4438_);
lean_ctor_set(v_reuseFailAlloc_4688_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4688_, 4, v___x_4685_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
return v___x_4687_;
}
}
}
else
{
lean_object* v_k_4690_; lean_object* v_v_4691_; lean_object* v___x_4692_; lean_object* v___x_4694_; 
lean_dec(v_size_4436_);
v_k_4690_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_k_4690_);
v_v_4691_ = lean_ctor_get(v___x_4592_, 1);
lean_inc(v_v_4691_);
lean_dec_ref(v___x_4592_);
v___x_4692_ = lean_unsigned_to_nat(3u);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_r_4440_);
lean_ctor_set(v___x_4590_, 3, v_r_4440_);
lean_ctor_set(v___x_4590_, 2, v_v_4691_);
lean_ctor_set(v___x_4590_, 1, v_k_4690_);
lean_ctor_set(v___x_4590_, 0, v___x_4446_);
v___x_4694_ = v___x_4590_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4698_; 
v_reuseFailAlloc_4698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4698_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4698_, 1, v_k_4690_);
lean_ctor_set(v_reuseFailAlloc_4698_, 2, v_v_4691_);
lean_ctor_set(v_reuseFailAlloc_4698_, 3, v_r_4440_);
lean_ctor_set(v_reuseFailAlloc_4698_, 4, v_r_4440_);
v___x_4694_ = v_reuseFailAlloc_4698_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
lean_object* v___x_4696_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v___x_4694_);
lean_ctor_set(v___x_4677_, 0, v___x_4692_);
v___x_4696_ = v___x_4677_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4697_; 
v_reuseFailAlloc_4697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4697_, 0, v___x_4692_);
lean_ctor_set(v_reuseFailAlloc_4697_, 1, v_k_4437_);
lean_ctor_set(v_reuseFailAlloc_4697_, 2, v_v_4438_);
lean_ctor_set(v_reuseFailAlloc_4697_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4697_, 4, v___x_4694_);
v___x_4696_ = v_reuseFailAlloc_4697_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
return v___x_4696_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_4440_) == 0)
{
lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4729_; 
lean_inc(v_l_4439_);
lean_inc(v_v_4438_);
lean_inc(v_k_4437_);
v_isSharedCheck_4729_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4729_ == 0)
{
lean_object* v_unused_4730_; lean_object* v_unused_4731_; lean_object* v_unused_4732_; lean_object* v_unused_4733_; lean_object* v_unused_4734_; 
v_unused_4730_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4730_);
v_unused_4731_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4731_);
v_unused_4732_ = lean_ctor_get(v_l_4256_, 2);
lean_dec(v_unused_4732_);
v_unused_4733_ = lean_ctor_get(v_l_4256_, 1);
lean_dec(v_unused_4733_);
v_unused_4734_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4734_);
v___x_4706_ = v_l_4256_;
v_isShared_4707_ = v_isSharedCheck_4729_;
goto v_resetjp_4705_;
}
else
{
lean_dec(v_l_4256_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4729_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v_k_4708_; lean_object* v_v_4709_; lean_object* v_k_4710_; lean_object* v_v_4711_; lean_object* v___x_4713_; uint8_t v_isShared_4714_; uint8_t v_isSharedCheck_4725_; 
v_k_4708_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_k_4708_);
v_v_4709_ = lean_ctor_get(v___x_4592_, 1);
lean_inc(v_v_4709_);
lean_dec_ref(v___x_4592_);
v_k_4710_ = lean_ctor_get(v_r_4440_, 1);
v_v_4711_ = lean_ctor_get(v_r_4440_, 2);
v_isSharedCheck_4725_ = !lean_is_exclusive(v_r_4440_);
if (v_isSharedCheck_4725_ == 0)
{
lean_object* v_unused_4726_; lean_object* v_unused_4727_; lean_object* v_unused_4728_; 
v_unused_4726_ = lean_ctor_get(v_r_4440_, 4);
lean_dec(v_unused_4726_);
v_unused_4727_ = lean_ctor_get(v_r_4440_, 3);
lean_dec(v_unused_4727_);
v_unused_4728_ = lean_ctor_get(v_r_4440_, 0);
lean_dec(v_unused_4728_);
v___x_4713_ = v_r_4440_;
v_isShared_4714_ = v_isSharedCheck_4725_;
goto v_resetjp_4712_;
}
else
{
lean_inc(v_v_4711_);
lean_inc(v_k_4710_);
lean_dec(v_r_4440_);
v___x_4713_ = lean_box(0);
v_isShared_4714_ = v_isSharedCheck_4725_;
goto v_resetjp_4712_;
}
v_resetjp_4712_:
{
lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4715_ = lean_unsigned_to_nat(3u);
if (v_isShared_4714_ == 0)
{
lean_ctor_set(v___x_4713_, 4, v_l_4439_);
lean_ctor_set(v___x_4713_, 3, v_l_4439_);
lean_ctor_set(v___x_4713_, 2, v_v_4438_);
lean_ctor_set(v___x_4713_, 1, v_k_4437_);
lean_ctor_set(v___x_4713_, 0, v___x_4446_);
v___x_4717_ = v___x_4713_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4724_; 
v_reuseFailAlloc_4724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4724_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4724_, 1, v_k_4437_);
lean_ctor_set(v_reuseFailAlloc_4724_, 2, v_v_4438_);
lean_ctor_set(v_reuseFailAlloc_4724_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4724_, 4, v_l_4439_);
v___x_4717_ = v_reuseFailAlloc_4724_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4719_; 
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_l_4439_);
lean_ctor_set(v___x_4590_, 3, v_l_4439_);
lean_ctor_set(v___x_4590_, 2, v_v_4709_);
lean_ctor_set(v___x_4590_, 1, v_k_4708_);
lean_ctor_set(v___x_4590_, 0, v___x_4446_);
v___x_4719_ = v___x_4590_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4723_, 1, v_k_4708_);
lean_ctor_set(v_reuseFailAlloc_4723_, 2, v_v_4709_);
lean_ctor_set(v_reuseFailAlloc_4723_, 3, v_l_4439_);
lean_ctor_set(v_reuseFailAlloc_4723_, 4, v_l_4439_);
v___x_4719_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
lean_object* v___x_4721_; 
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 4, v___x_4719_);
lean_ctor_set(v___x_4706_, 3, v___x_4717_);
lean_ctor_set(v___x_4706_, 2, v_v_4711_);
lean_ctor_set(v___x_4706_, 1, v_k_4710_);
lean_ctor_set(v___x_4706_, 0, v___x_4715_);
v___x_4721_ = v___x_4706_;
goto v_reusejp_4720_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4722_, 1, v_k_4710_);
lean_ctor_set(v_reuseFailAlloc_4722_, 2, v_v_4711_);
lean_ctor_set(v_reuseFailAlloc_4722_, 3, v___x_4717_);
lean_ctor_set(v_reuseFailAlloc_4722_, 4, v___x_4719_);
v___x_4721_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4720_;
}
v_reusejp_4720_:
{
return v___x_4721_;
}
}
}
}
}
}
else
{
lean_object* v_k_4735_; lean_object* v_v_4736_; lean_object* v___x_4737_; lean_object* v___x_4739_; 
v_k_4735_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_k_4735_);
v_v_4736_ = lean_ctor_get(v___x_4592_, 1);
lean_inc(v_v_4736_);
lean_dec_ref(v___x_4592_);
v___x_4737_ = lean_unsigned_to_nat(2u);
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 4, v_r_4440_);
lean_ctor_set(v___x_4590_, 3, v_l_4256_);
lean_ctor_set(v___x_4590_, 2, v_v_4736_);
lean_ctor_set(v___x_4590_, 1, v_k_4735_);
lean_ctor_set(v___x_4590_, 0, v___x_4737_);
v___x_4739_ = v___x_4590_;
goto v_reusejp_4738_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v___x_4737_);
lean_ctor_set(v_reuseFailAlloc_4740_, 1, v_k_4735_);
lean_ctor_set(v_reuseFailAlloc_4740_, 2, v_v_4736_);
lean_ctor_set(v_reuseFailAlloc_4740_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4740_, 4, v_r_4440_);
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
}
}
else
{
return v_l_4256_;
}
}
else
{
return v_r_4257_;
}
}
default: 
{
lean_object* v_impl_4747_; lean_object* v___x_4748_; 
v_impl_4747_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4252_, v_r_4257_);
v___x_4748_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_4747_) == 0)
{
if (lean_obj_tag(v_l_4256_) == 0)
{
lean_object* v_size_4749_; lean_object* v_size_4750_; lean_object* v_k_4751_; lean_object* v_v_4752_; lean_object* v_l_4753_; lean_object* v_r_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; uint8_t v___x_4757_; 
v_size_4749_ = lean_ctor_get(v_impl_4747_, 0);
v_size_4750_ = lean_ctor_get(v_l_4256_, 0);
v_k_4751_ = lean_ctor_get(v_l_4256_, 1);
v_v_4752_ = lean_ctor_get(v_l_4256_, 2);
v_l_4753_ = lean_ctor_get(v_l_4256_, 3);
v_r_4754_ = lean_ctor_get(v_l_4256_, 4);
lean_inc(v_r_4754_);
v___x_4755_ = lean_unsigned_to_nat(3u);
v___x_4756_ = lean_nat_mul(v___x_4755_, v_size_4749_);
v___x_4757_ = lean_nat_dec_lt(v___x_4756_, v_size_4750_);
lean_dec(v___x_4756_);
if (v___x_4757_ == 0)
{
lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4761_; 
lean_dec(v_r_4754_);
v___x_4758_ = lean_nat_add(v___x_4748_, v_size_4750_);
v___x_4759_ = lean_nat_add(v___x_4758_, v_size_4749_);
lean_dec(v___x_4758_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_impl_4747_);
lean_ctor_set(v___x_4259_, 0, v___x_4759_);
v___x_4761_ = v___x_4259_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v___x_4759_);
lean_ctor_set(v_reuseFailAlloc_4762_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4762_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4762_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4762_, 4, v_impl_4747_);
v___x_4761_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
return v___x_4761_;
}
}
else
{
lean_object* v___x_4764_; uint8_t v_isShared_4765_; uint8_t v_isSharedCheck_4828_; 
lean_inc(v_l_4753_);
lean_inc(v_v_4752_);
lean_inc(v_k_4751_);
lean_inc(v_size_4750_);
v_isSharedCheck_4828_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4828_ == 0)
{
lean_object* v_unused_4829_; lean_object* v_unused_4830_; lean_object* v_unused_4831_; lean_object* v_unused_4832_; lean_object* v_unused_4833_; 
v_unused_4829_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4829_);
v_unused_4830_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4830_);
v_unused_4831_ = lean_ctor_get(v_l_4256_, 2);
lean_dec(v_unused_4831_);
v_unused_4832_ = lean_ctor_get(v_l_4256_, 1);
lean_dec(v_unused_4832_);
v_unused_4833_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4833_);
v___x_4764_ = v_l_4256_;
v_isShared_4765_ = v_isSharedCheck_4828_;
goto v_resetjp_4763_;
}
else
{
lean_dec(v_l_4256_);
v___x_4764_ = lean_box(0);
v_isShared_4765_ = v_isSharedCheck_4828_;
goto v_resetjp_4763_;
}
v_resetjp_4763_:
{
lean_object* v_size_4766_; lean_object* v_size_4767_; lean_object* v_k_4768_; lean_object* v_v_4769_; lean_object* v_l_4770_; lean_object* v_r_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; uint8_t v___x_4774_; 
v_size_4766_ = lean_ctor_get(v_l_4753_, 0);
v_size_4767_ = lean_ctor_get(v_r_4754_, 0);
v_k_4768_ = lean_ctor_get(v_r_4754_, 1);
v_v_4769_ = lean_ctor_get(v_r_4754_, 2);
v_l_4770_ = lean_ctor_get(v_r_4754_, 3);
v_r_4771_ = lean_ctor_get(v_r_4754_, 4);
v___x_4772_ = lean_unsigned_to_nat(2u);
v___x_4773_ = lean_nat_mul(v___x_4772_, v_size_4766_);
v___x_4774_ = lean_nat_dec_lt(v_size_4767_, v___x_4773_);
lean_dec(v___x_4773_);
if (v___x_4774_ == 0)
{
lean_object* v___x_4776_; uint8_t v_isShared_4777_; uint8_t v_isSharedCheck_4803_; 
lean_inc(v_r_4771_);
lean_inc(v_l_4770_);
lean_inc(v_v_4769_);
lean_inc(v_k_4768_);
v_isSharedCheck_4803_ = !lean_is_exclusive(v_r_4754_);
if (v_isSharedCheck_4803_ == 0)
{
lean_object* v_unused_4804_; lean_object* v_unused_4805_; lean_object* v_unused_4806_; lean_object* v_unused_4807_; lean_object* v_unused_4808_; 
v_unused_4804_ = lean_ctor_get(v_r_4754_, 4);
lean_dec(v_unused_4804_);
v_unused_4805_ = lean_ctor_get(v_r_4754_, 3);
lean_dec(v_unused_4805_);
v_unused_4806_ = lean_ctor_get(v_r_4754_, 2);
lean_dec(v_unused_4806_);
v_unused_4807_ = lean_ctor_get(v_r_4754_, 1);
lean_dec(v_unused_4807_);
v_unused_4808_ = lean_ctor_get(v_r_4754_, 0);
lean_dec(v_unused_4808_);
v___x_4776_ = v_r_4754_;
v_isShared_4777_ = v_isSharedCheck_4803_;
goto v_resetjp_4775_;
}
else
{
lean_dec(v_r_4754_);
v___x_4776_ = lean_box(0);
v_isShared_4777_ = v_isSharedCheck_4803_;
goto v_resetjp_4775_;
}
v_resetjp_4775_:
{
lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___y_4781_; lean_object* v___y_4782_; lean_object* v___y_4783_; lean_object* v___x_4791_; lean_object* v___y_4793_; 
v___x_4778_ = lean_nat_add(v___x_4748_, v_size_4750_);
lean_dec(v_size_4750_);
v___x_4779_ = lean_nat_add(v___x_4778_, v_size_4749_);
lean_dec(v___x_4778_);
v___x_4791_ = lean_nat_add(v___x_4748_, v_size_4766_);
if (lean_obj_tag(v_l_4770_) == 0)
{
lean_object* v_size_4801_; 
v_size_4801_ = lean_ctor_get(v_l_4770_, 0);
lean_inc(v_size_4801_);
v___y_4793_ = v_size_4801_;
goto v___jp_4792_;
}
else
{
lean_object* v___x_4802_; 
v___x_4802_ = lean_unsigned_to_nat(0u);
v___y_4793_ = v___x_4802_;
goto v___jp_4792_;
}
v___jp_4780_:
{
lean_object* v___x_4784_; lean_object* v___x_4786_; 
v___x_4784_ = lean_nat_add(v___y_4782_, v___y_4783_);
lean_dec(v___y_4783_);
lean_dec(v___y_4782_);
if (v_isShared_4777_ == 0)
{
lean_ctor_set(v___x_4776_, 4, v_impl_4747_);
lean_ctor_set(v___x_4776_, 3, v_r_4771_);
lean_ctor_set(v___x_4776_, 2, v_v_4255_);
lean_ctor_set(v___x_4776_, 1, v_k_4254_);
lean_ctor_set(v___x_4776_, 0, v___x_4784_);
v___x_4786_ = v___x_4776_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v___x_4784_);
lean_ctor_set(v_reuseFailAlloc_4790_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4790_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4790_, 3, v_r_4771_);
lean_ctor_set(v_reuseFailAlloc_4790_, 4, v_impl_4747_);
v___x_4786_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
lean_object* v___x_4788_; 
if (v_isShared_4765_ == 0)
{
lean_ctor_set(v___x_4764_, 4, v___x_4786_);
lean_ctor_set(v___x_4764_, 3, v___y_4781_);
lean_ctor_set(v___x_4764_, 2, v_v_4769_);
lean_ctor_set(v___x_4764_, 1, v_k_4768_);
lean_ctor_set(v___x_4764_, 0, v___x_4779_);
v___x_4788_ = v___x_4764_;
goto v_reusejp_4787_;
}
else
{
lean_object* v_reuseFailAlloc_4789_; 
v_reuseFailAlloc_4789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4789_, 0, v___x_4779_);
lean_ctor_set(v_reuseFailAlloc_4789_, 1, v_k_4768_);
lean_ctor_set(v_reuseFailAlloc_4789_, 2, v_v_4769_);
lean_ctor_set(v_reuseFailAlloc_4789_, 3, v___y_4781_);
lean_ctor_set(v_reuseFailAlloc_4789_, 4, v___x_4786_);
v___x_4788_ = v_reuseFailAlloc_4789_;
goto v_reusejp_4787_;
}
v_reusejp_4787_:
{
return v___x_4788_;
}
}
}
v___jp_4792_:
{
lean_object* v___x_4794_; lean_object* v___x_4796_; 
v___x_4794_ = lean_nat_add(v___x_4791_, v___y_4793_);
lean_dec(v___y_4793_);
lean_dec(v___x_4791_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_l_4770_);
lean_ctor_set(v___x_4259_, 3, v_l_4753_);
lean_ctor_set(v___x_4259_, 2, v_v_4752_);
lean_ctor_set(v___x_4259_, 1, v_k_4751_);
lean_ctor_set(v___x_4259_, 0, v___x_4794_);
v___x_4796_ = v___x_4259_;
goto v_reusejp_4795_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v___x_4794_);
lean_ctor_set(v_reuseFailAlloc_4800_, 1, v_k_4751_);
lean_ctor_set(v_reuseFailAlloc_4800_, 2, v_v_4752_);
lean_ctor_set(v_reuseFailAlloc_4800_, 3, v_l_4753_);
lean_ctor_set(v_reuseFailAlloc_4800_, 4, v_l_4770_);
v___x_4796_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4795_;
}
v_reusejp_4795_:
{
lean_object* v___x_4797_; 
v___x_4797_ = lean_nat_add(v___x_4748_, v_size_4749_);
if (lean_obj_tag(v_r_4771_) == 0)
{
lean_object* v_size_4798_; 
v_size_4798_ = lean_ctor_get(v_r_4771_, 0);
lean_inc(v_size_4798_);
v___y_4781_ = v___x_4796_;
v___y_4782_ = v___x_4797_;
v___y_4783_ = v_size_4798_;
goto v___jp_4780_;
}
else
{
lean_object* v___x_4799_; 
v___x_4799_ = lean_unsigned_to_nat(0u);
v___y_4781_ = v___x_4796_;
v___y_4782_ = v___x_4797_;
v___y_4783_ = v___x_4799_;
goto v___jp_4780_;
}
}
}
}
}
else
{
lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4814_; 
lean_del_object(v___x_4259_);
v___x_4809_ = lean_nat_add(v___x_4748_, v_size_4750_);
lean_dec(v_size_4750_);
v___x_4810_ = lean_nat_add(v___x_4809_, v_size_4749_);
lean_dec(v___x_4809_);
v___x_4811_ = lean_nat_add(v___x_4748_, v_size_4749_);
v___x_4812_ = lean_nat_add(v___x_4811_, v_size_4767_);
lean_dec(v___x_4811_);
lean_inc_ref(v_impl_4747_);
if (v_isShared_4765_ == 0)
{
lean_ctor_set(v___x_4764_, 4, v_impl_4747_);
lean_ctor_set(v___x_4764_, 3, v_r_4754_);
lean_ctor_set(v___x_4764_, 2, v_v_4255_);
lean_ctor_set(v___x_4764_, 1, v_k_4254_);
lean_ctor_set(v___x_4764_, 0, v___x_4812_);
v___x_4814_ = v___x_4764_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4827_; 
v_reuseFailAlloc_4827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4827_, 0, v___x_4812_);
lean_ctor_set(v_reuseFailAlloc_4827_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4827_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4827_, 3, v_r_4754_);
lean_ctor_set(v_reuseFailAlloc_4827_, 4, v_impl_4747_);
v___x_4814_ = v_reuseFailAlloc_4827_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
lean_object* v___x_4816_; uint8_t v_isShared_4817_; uint8_t v_isSharedCheck_4821_; 
v_isSharedCheck_4821_ = !lean_is_exclusive(v_impl_4747_);
if (v_isSharedCheck_4821_ == 0)
{
lean_object* v_unused_4822_; lean_object* v_unused_4823_; lean_object* v_unused_4824_; lean_object* v_unused_4825_; lean_object* v_unused_4826_; 
v_unused_4822_ = lean_ctor_get(v_impl_4747_, 4);
lean_dec(v_unused_4822_);
v_unused_4823_ = lean_ctor_get(v_impl_4747_, 3);
lean_dec(v_unused_4823_);
v_unused_4824_ = lean_ctor_get(v_impl_4747_, 2);
lean_dec(v_unused_4824_);
v_unused_4825_ = lean_ctor_get(v_impl_4747_, 1);
lean_dec(v_unused_4825_);
v_unused_4826_ = lean_ctor_get(v_impl_4747_, 0);
lean_dec(v_unused_4826_);
v___x_4816_ = v_impl_4747_;
v_isShared_4817_ = v_isSharedCheck_4821_;
goto v_resetjp_4815_;
}
else
{
lean_dec(v_impl_4747_);
v___x_4816_ = lean_box(0);
v_isShared_4817_ = v_isSharedCheck_4821_;
goto v_resetjp_4815_;
}
v_resetjp_4815_:
{
lean_object* v___x_4819_; 
if (v_isShared_4817_ == 0)
{
lean_ctor_set(v___x_4816_, 4, v___x_4814_);
lean_ctor_set(v___x_4816_, 3, v_l_4753_);
lean_ctor_set(v___x_4816_, 2, v_v_4752_);
lean_ctor_set(v___x_4816_, 1, v_k_4751_);
lean_ctor_set(v___x_4816_, 0, v___x_4810_);
v___x_4819_ = v___x_4816_;
goto v_reusejp_4818_;
}
else
{
lean_object* v_reuseFailAlloc_4820_; 
v_reuseFailAlloc_4820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4820_, 0, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4820_, 1, v_k_4751_);
lean_ctor_set(v_reuseFailAlloc_4820_, 2, v_v_4752_);
lean_ctor_set(v_reuseFailAlloc_4820_, 3, v_l_4753_);
lean_ctor_set(v_reuseFailAlloc_4820_, 4, v___x_4814_);
v___x_4819_ = v_reuseFailAlloc_4820_;
goto v_reusejp_4818_;
}
v_reusejp_4818_:
{
return v___x_4819_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_4834_; lean_object* v___x_4835_; lean_object* v___x_4837_; 
v_size_4834_ = lean_ctor_get(v_impl_4747_, 0);
v___x_4835_ = lean_nat_add(v___x_4748_, v_size_4834_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_impl_4747_);
lean_ctor_set(v___x_4259_, 0, v___x_4835_);
v___x_4837_ = v___x_4259_;
goto v_reusejp_4836_;
}
else
{
lean_object* v_reuseFailAlloc_4838_; 
v_reuseFailAlloc_4838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4838_, 0, v___x_4835_);
lean_ctor_set(v_reuseFailAlloc_4838_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4838_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4838_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4838_, 4, v_impl_4747_);
v___x_4837_ = v_reuseFailAlloc_4838_;
goto v_reusejp_4836_;
}
v_reusejp_4836_:
{
return v___x_4837_;
}
}
}
else
{
if (lean_obj_tag(v_l_4256_) == 0)
{
lean_object* v_l_4839_; 
v_l_4839_ = lean_ctor_get(v_l_4256_, 3);
if (lean_obj_tag(v_l_4839_) == 0)
{
lean_object* v_r_4840_; 
lean_inc_ref(v_l_4839_);
v_r_4840_ = lean_ctor_get(v_l_4256_, 4);
lean_inc(v_r_4840_);
if (lean_obj_tag(v_r_4840_) == 0)
{
lean_object* v_size_4841_; lean_object* v_k_4842_; lean_object* v_v_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4856_; 
v_size_4841_ = lean_ctor_get(v_l_4256_, 0);
v_k_4842_ = lean_ctor_get(v_l_4256_, 1);
v_v_4843_ = lean_ctor_get(v_l_4256_, 2);
v_isSharedCheck_4856_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4856_ == 0)
{
lean_object* v_unused_4857_; lean_object* v_unused_4858_; 
v_unused_4857_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4857_);
v_unused_4858_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4858_);
v___x_4845_ = v_l_4256_;
v_isShared_4846_ = v_isSharedCheck_4856_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_v_4843_);
lean_inc(v_k_4842_);
lean_inc(v_size_4841_);
lean_dec(v_l_4256_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4856_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v_size_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4851_; 
v_size_4847_ = lean_ctor_get(v_r_4840_, 0);
v___x_4848_ = lean_nat_add(v___x_4748_, v_size_4841_);
lean_dec(v_size_4841_);
v___x_4849_ = lean_nat_add(v___x_4748_, v_size_4847_);
if (v_isShared_4846_ == 0)
{
lean_ctor_set(v___x_4845_, 4, v_impl_4747_);
lean_ctor_set(v___x_4845_, 3, v_r_4840_);
lean_ctor_set(v___x_4845_, 2, v_v_4255_);
lean_ctor_set(v___x_4845_, 1, v_k_4254_);
lean_ctor_set(v___x_4845_, 0, v___x_4849_);
v___x_4851_ = v___x_4845_;
goto v_reusejp_4850_;
}
else
{
lean_object* v_reuseFailAlloc_4855_; 
v_reuseFailAlloc_4855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4855_, 0, v___x_4849_);
lean_ctor_set(v_reuseFailAlloc_4855_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4855_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4855_, 3, v_r_4840_);
lean_ctor_set(v_reuseFailAlloc_4855_, 4, v_impl_4747_);
v___x_4851_ = v_reuseFailAlloc_4855_;
goto v_reusejp_4850_;
}
v_reusejp_4850_:
{
lean_object* v___x_4853_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v___x_4851_);
lean_ctor_set(v___x_4259_, 3, v_l_4839_);
lean_ctor_set(v___x_4259_, 2, v_v_4843_);
lean_ctor_set(v___x_4259_, 1, v_k_4842_);
lean_ctor_set(v___x_4259_, 0, v___x_4848_);
v___x_4853_ = v___x_4259_;
goto v_reusejp_4852_;
}
else
{
lean_object* v_reuseFailAlloc_4854_; 
v_reuseFailAlloc_4854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4854_, 0, v___x_4848_);
lean_ctor_set(v_reuseFailAlloc_4854_, 1, v_k_4842_);
lean_ctor_set(v_reuseFailAlloc_4854_, 2, v_v_4843_);
lean_ctor_set(v_reuseFailAlloc_4854_, 3, v_l_4839_);
lean_ctor_set(v_reuseFailAlloc_4854_, 4, v___x_4851_);
v___x_4853_ = v_reuseFailAlloc_4854_;
goto v_reusejp_4852_;
}
v_reusejp_4852_:
{
return v___x_4853_;
}
}
}
}
else
{
lean_object* v_k_4859_; lean_object* v_v_4860_; lean_object* v___x_4862_; uint8_t v_isShared_4863_; uint8_t v_isSharedCheck_4871_; 
v_k_4859_ = lean_ctor_get(v_l_4256_, 1);
v_v_4860_ = lean_ctor_get(v_l_4256_, 2);
v_isSharedCheck_4871_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4871_ == 0)
{
lean_object* v_unused_4872_; lean_object* v_unused_4873_; lean_object* v_unused_4874_; 
v_unused_4872_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4872_);
v_unused_4873_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4873_);
v_unused_4874_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4874_);
v___x_4862_ = v_l_4256_;
v_isShared_4863_ = v_isSharedCheck_4871_;
goto v_resetjp_4861_;
}
else
{
lean_inc(v_v_4860_);
lean_inc(v_k_4859_);
lean_dec(v_l_4256_);
v___x_4862_ = lean_box(0);
v_isShared_4863_ = v_isSharedCheck_4871_;
goto v_resetjp_4861_;
}
v_resetjp_4861_:
{
lean_object* v___x_4864_; lean_object* v___x_4866_; 
v___x_4864_ = lean_unsigned_to_nat(3u);
if (v_isShared_4863_ == 0)
{
lean_ctor_set(v___x_4862_, 3, v_r_4840_);
lean_ctor_set(v___x_4862_, 2, v_v_4255_);
lean_ctor_set(v___x_4862_, 1, v_k_4254_);
lean_ctor_set(v___x_4862_, 0, v___x_4748_);
v___x_4866_ = v___x_4862_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v___x_4748_);
lean_ctor_set(v_reuseFailAlloc_4870_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4870_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4870_, 3, v_r_4840_);
lean_ctor_set(v_reuseFailAlloc_4870_, 4, v_r_4840_);
v___x_4866_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
lean_object* v___x_4868_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v___x_4866_);
lean_ctor_set(v___x_4259_, 3, v_l_4839_);
lean_ctor_set(v___x_4259_, 2, v_v_4860_);
lean_ctor_set(v___x_4259_, 1, v_k_4859_);
lean_ctor_set(v___x_4259_, 0, v___x_4864_);
v___x_4868_ = v___x_4259_;
goto v_reusejp_4867_;
}
else
{
lean_object* v_reuseFailAlloc_4869_; 
v_reuseFailAlloc_4869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4869_, 0, v___x_4864_);
lean_ctor_set(v_reuseFailAlloc_4869_, 1, v_k_4859_);
lean_ctor_set(v_reuseFailAlloc_4869_, 2, v_v_4860_);
lean_ctor_set(v_reuseFailAlloc_4869_, 3, v_l_4839_);
lean_ctor_set(v_reuseFailAlloc_4869_, 4, v___x_4866_);
v___x_4868_ = v_reuseFailAlloc_4869_;
goto v_reusejp_4867_;
}
v_reusejp_4867_:
{
return v___x_4868_;
}
}
}
}
}
else
{
lean_object* v_r_4875_; 
v_r_4875_ = lean_ctor_get(v_l_4256_, 4);
lean_inc(v_r_4875_);
if (lean_obj_tag(v_r_4875_) == 0)
{
lean_object* v_k_4876_; lean_object* v_v_4877_; lean_object* v___x_4879_; uint8_t v_isShared_4880_; uint8_t v_isSharedCheck_4900_; 
lean_inc(v_l_4839_);
v_k_4876_ = lean_ctor_get(v_l_4256_, 1);
v_v_4877_ = lean_ctor_get(v_l_4256_, 2);
v_isSharedCheck_4900_ = !lean_is_exclusive(v_l_4256_);
if (v_isSharedCheck_4900_ == 0)
{
lean_object* v_unused_4901_; lean_object* v_unused_4902_; lean_object* v_unused_4903_; 
v_unused_4901_ = lean_ctor_get(v_l_4256_, 4);
lean_dec(v_unused_4901_);
v_unused_4902_ = lean_ctor_get(v_l_4256_, 3);
lean_dec(v_unused_4902_);
v_unused_4903_ = lean_ctor_get(v_l_4256_, 0);
lean_dec(v_unused_4903_);
v___x_4879_ = v_l_4256_;
v_isShared_4880_ = v_isSharedCheck_4900_;
goto v_resetjp_4878_;
}
else
{
lean_inc(v_v_4877_);
lean_inc(v_k_4876_);
lean_dec(v_l_4256_);
v___x_4879_ = lean_box(0);
v_isShared_4880_ = v_isSharedCheck_4900_;
goto v_resetjp_4878_;
}
v_resetjp_4878_:
{
lean_object* v_k_4881_; lean_object* v_v_4882_; lean_object* v___x_4884_; uint8_t v_isShared_4885_; uint8_t v_isSharedCheck_4896_; 
v_k_4881_ = lean_ctor_get(v_r_4875_, 1);
v_v_4882_ = lean_ctor_get(v_r_4875_, 2);
v_isSharedCheck_4896_ = !lean_is_exclusive(v_r_4875_);
if (v_isSharedCheck_4896_ == 0)
{
lean_object* v_unused_4897_; lean_object* v_unused_4898_; lean_object* v_unused_4899_; 
v_unused_4897_ = lean_ctor_get(v_r_4875_, 4);
lean_dec(v_unused_4897_);
v_unused_4898_ = lean_ctor_get(v_r_4875_, 3);
lean_dec(v_unused_4898_);
v_unused_4899_ = lean_ctor_get(v_r_4875_, 0);
lean_dec(v_unused_4899_);
v___x_4884_ = v_r_4875_;
v_isShared_4885_ = v_isSharedCheck_4896_;
goto v_resetjp_4883_;
}
else
{
lean_inc(v_v_4882_);
lean_inc(v_k_4881_);
lean_dec(v_r_4875_);
v___x_4884_ = lean_box(0);
v_isShared_4885_ = v_isSharedCheck_4896_;
goto v_resetjp_4883_;
}
v_resetjp_4883_:
{
lean_object* v___x_4886_; lean_object* v___x_4888_; 
v___x_4886_ = lean_unsigned_to_nat(3u);
if (v_isShared_4885_ == 0)
{
lean_ctor_set(v___x_4884_, 4, v_l_4839_);
lean_ctor_set(v___x_4884_, 3, v_l_4839_);
lean_ctor_set(v___x_4884_, 2, v_v_4877_);
lean_ctor_set(v___x_4884_, 1, v_k_4876_);
lean_ctor_set(v___x_4884_, 0, v___x_4748_);
v___x_4888_ = v___x_4884_;
goto v_reusejp_4887_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v___x_4748_);
lean_ctor_set(v_reuseFailAlloc_4895_, 1, v_k_4876_);
lean_ctor_set(v_reuseFailAlloc_4895_, 2, v_v_4877_);
lean_ctor_set(v_reuseFailAlloc_4895_, 3, v_l_4839_);
lean_ctor_set(v_reuseFailAlloc_4895_, 4, v_l_4839_);
v___x_4888_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4887_;
}
v_reusejp_4887_:
{
lean_object* v___x_4890_; 
if (v_isShared_4880_ == 0)
{
lean_ctor_set(v___x_4879_, 4, v_l_4839_);
lean_ctor_set(v___x_4879_, 2, v_v_4255_);
lean_ctor_set(v___x_4879_, 1, v_k_4254_);
lean_ctor_set(v___x_4879_, 0, v___x_4748_);
v___x_4890_ = v___x_4879_;
goto v_reusejp_4889_;
}
else
{
lean_object* v_reuseFailAlloc_4894_; 
v_reuseFailAlloc_4894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4894_, 0, v___x_4748_);
lean_ctor_set(v_reuseFailAlloc_4894_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4894_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4894_, 3, v_l_4839_);
lean_ctor_set(v_reuseFailAlloc_4894_, 4, v_l_4839_);
v___x_4890_ = v_reuseFailAlloc_4894_;
goto v_reusejp_4889_;
}
v_reusejp_4889_:
{
lean_object* v___x_4892_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v___x_4890_);
lean_ctor_set(v___x_4259_, 3, v___x_4888_);
lean_ctor_set(v___x_4259_, 2, v_v_4882_);
lean_ctor_set(v___x_4259_, 1, v_k_4881_);
lean_ctor_set(v___x_4259_, 0, v___x_4886_);
v___x_4892_ = v___x_4259_;
goto v_reusejp_4891_;
}
else
{
lean_object* v_reuseFailAlloc_4893_; 
v_reuseFailAlloc_4893_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4893_, 0, v___x_4886_);
lean_ctor_set(v_reuseFailAlloc_4893_, 1, v_k_4881_);
lean_ctor_set(v_reuseFailAlloc_4893_, 2, v_v_4882_);
lean_ctor_set(v_reuseFailAlloc_4893_, 3, v___x_4888_);
lean_ctor_set(v_reuseFailAlloc_4893_, 4, v___x_4890_);
v___x_4892_ = v_reuseFailAlloc_4893_;
goto v_reusejp_4891_;
}
v_reusejp_4891_:
{
return v___x_4892_;
}
}
}
}
}
}
else
{
lean_object* v___x_4904_; lean_object* v___x_4906_; 
v___x_4904_ = lean_unsigned_to_nat(2u);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_r_4875_);
lean_ctor_set(v___x_4259_, 0, v___x_4904_);
v___x_4906_ = v___x_4259_;
goto v_reusejp_4905_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v___x_4904_);
lean_ctor_set(v_reuseFailAlloc_4907_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4907_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4907_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4907_, 4, v_r_4875_);
v___x_4906_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4905_;
}
v_reusejp_4905_:
{
return v___x_4906_;
}
}
}
}
else
{
lean_object* v___x_4909_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 4, v_l_4256_);
lean_ctor_set(v___x_4259_, 0, v___x_4748_);
v___x_4909_ = v___x_4259_;
goto v_reusejp_4908_;
}
else
{
lean_object* v_reuseFailAlloc_4910_; 
v_reuseFailAlloc_4910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4910_, 0, v___x_4748_);
lean_ctor_set(v_reuseFailAlloc_4910_, 1, v_k_4254_);
lean_ctor_set(v_reuseFailAlloc_4910_, 2, v_v_4255_);
lean_ctor_set(v_reuseFailAlloc_4910_, 3, v_l_4256_);
lean_ctor_set(v_reuseFailAlloc_4910_, 4, v_l_4256_);
v___x_4909_ = v_reuseFailAlloc_4910_;
goto v_reusejp_4908_;
}
v_reusejp_4908_:
{
return v___x_4909_;
}
}
}
}
}
}
}
else
{
return v_t_4253_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_4913_, lean_object* v_t_4914_){
_start:
{
lean_object* v_res_4915_; 
v_res_4915_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4913_, v_t_4914_);
lean_dec(v_k_4913_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_4916_, lean_object* v_x_4917_){
_start:
{
if (lean_obj_tag(v_x_4917_) == 0)
{
lean_object* v_k_4918_; lean_object* v_l_4919_; lean_object* v_r_4920_; lean_object* v___x_4921_; lean_object* v_ileans_4922_; lean_object* v_workers_4923_; lean_object* v___x_4925_; uint8_t v_isShared_4926_; uint8_t v_isSharedCheck_4932_; 
v_k_4918_ = lean_ctor_get(v_x_4917_, 1);
v_l_4919_ = lean_ctor_get(v_x_4917_, 3);
v_r_4920_ = lean_ctor_get(v_x_4917_, 4);
v___x_4921_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4916_, v_l_4919_);
v_ileans_4922_ = lean_ctor_get(v___x_4921_, 0);
v_workers_4923_ = lean_ctor_get(v___x_4921_, 1);
v_isSharedCheck_4932_ = !lean_is_exclusive(v___x_4921_);
if (v_isSharedCheck_4932_ == 0)
{
v___x_4925_ = v___x_4921_;
v_isShared_4926_ = v_isSharedCheck_4932_;
goto v_resetjp_4924_;
}
else
{
lean_inc(v_workers_4923_);
lean_inc(v_ileans_4922_);
lean_dec(v___x_4921_);
v___x_4925_ = lean_box(0);
v_isShared_4926_ = v_isSharedCheck_4932_;
goto v_resetjp_4924_;
}
v_resetjp_4924_:
{
lean_object* v___x_4927_; lean_object* v___x_4929_; 
v___x_4927_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4918_, v_ileans_4922_);
if (v_isShared_4926_ == 0)
{
lean_ctor_set(v___x_4925_, 0, v___x_4927_);
v___x_4929_ = v___x_4925_;
goto v_reusejp_4928_;
}
else
{
lean_object* v_reuseFailAlloc_4931_; 
v_reuseFailAlloc_4931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4931_, 0, v___x_4927_);
lean_ctor_set(v_reuseFailAlloc_4931_, 1, v_workers_4923_);
v___x_4929_ = v_reuseFailAlloc_4931_;
goto v_reusejp_4928_;
}
v_reusejp_4928_:
{
v_init_4916_ = v___x_4929_;
v_x_4917_ = v_r_4920_;
goto _start;
}
}
}
else
{
return v_init_4916_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_4933_, lean_object* v_x_4934_){
_start:
{
lean_object* v_res_4935_; 
v_res_4935_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4933_, v_x_4934_);
lean_dec(v_x_4934_);
return v_res_4935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_4936_, lean_object* v_path_4937_){
_start:
{
lean_object* v_ileans_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; 
v_ileans_4938_ = lean_ctor_get(v_self_4936_, 0);
lean_inc(v_ileans_4938_);
v___x_4939_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4937_, v_ileans_4938_);
v___x_4940_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_4936_, v___x_4939_);
lean_dec(v___x_4939_);
return v___x_4940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_4941_, lean_object* v_path_4942_){
_start:
{
lean_object* v_res_4943_; 
v_res_4943_ = l_Lean_Server_References_removeIlean(v_self_4941_, v_path_4942_);
lean_dec_ref(v_path_4942_);
return v_res_4943_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_4944_, lean_object* v_k_4945_, lean_object* v_t_4946_, lean_object* v_h_4947_){
_start:
{
lean_object* v___x_4948_; 
v___x_4948_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4945_, v_t_4946_);
return v___x_4948_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_4949_, lean_object* v_k_4950_, lean_object* v_t_4951_, lean_object* v_h_4952_){
_start:
{
lean_object* v_res_4953_; 
v_res_4953_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_4949_, v_k_4950_, v_t_4951_, v_h_4952_);
lean_dec(v_k_4950_);
return v_res_4953_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_4954_, lean_object* v_t_4955_, lean_object* v_hl_4956_){
_start:
{
lean_object* v___x_4957_; 
v___x_4957_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4954_, v_t_4955_);
return v___x_4957_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_4958_, lean_object* v_t_4959_, lean_object* v_hl_4960_){
_start:
{
lean_object* v_res_4961_; 
v_res_4961_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_4958_, v_t_4959_, v_hl_4960_);
lean_dec_ref(v_path_4958_);
return v_res_4961_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_4962_, lean_object* v_t_4963_){
_start:
{
lean_object* v___x_4964_; 
v___x_4964_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4962_, v_t_4963_);
return v___x_4964_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_4965_, lean_object* v_t_4966_){
_start:
{
lean_object* v_res_4967_; 
v_res_4967_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_4965_, v_t_4966_);
lean_dec(v_t_4966_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_4968_, lean_object* v_k_4969_){
_start:
{
if (lean_obj_tag(v_t_4968_) == 0)
{
lean_object* v_k_4970_; lean_object* v_v_4971_; lean_object* v_l_4972_; lean_object* v_r_4973_; uint8_t v___x_4974_; 
v_k_4970_ = lean_ctor_get(v_t_4968_, 1);
v_v_4971_ = lean_ctor_get(v_t_4968_, 2);
v_l_4972_ = lean_ctor_get(v_t_4968_, 3);
v_r_4973_ = lean_ctor_get(v_t_4968_, 4);
v___x_4974_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4969_, v_k_4970_);
switch(v___x_4974_)
{
case 0:
{
v_t_4968_ = v_l_4972_;
goto _start;
}
case 1:
{
lean_object* v___x_4976_; 
lean_inc(v_v_4971_);
v___x_4976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4976_, 0, v_v_4971_);
return v___x_4976_;
}
default: 
{
v_t_4968_ = v_r_4973_;
goto _start;
}
}
}
else
{
lean_object* v___x_4978_; 
v___x_4978_ = lean_box(0);
return v___x_4978_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_4979_, lean_object* v_k_4980_){
_start:
{
lean_object* v_res_4981_; 
v_res_4981_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_4979_, v_k_4980_);
lean_dec(v_k_4980_);
lean_dec(v_t_4979_);
return v_res_4981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_4982_, lean_object* v_name_4983_, lean_object* v_moduleUri_4984_, lean_object* v_version_4985_, lean_object* v_directImports_4986_, uint8_t v_isSetupFailure_4987_){
_start:
{
lean_object* v___x_4989_; lean_object* v___x_4990_; 
v___x_4989_ = lean_box(1);
v___x_4990_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_4986_);
if (lean_obj_tag(v___x_4990_) == 0)
{
lean_object* v_a_4991_; lean_object* v___x_4993_; uint8_t v_isShared_4994_; uint8_t v_isSharedCheck_5056_; 
v_a_4991_ = lean_ctor_get(v___x_4990_, 0);
v_isSharedCheck_5056_ = !lean_is_exclusive(v___x_4990_);
if (v_isSharedCheck_5056_ == 0)
{
v___x_4993_ = v___x_4990_;
v_isShared_4994_ = v_isSharedCheck_5056_;
goto v_resetjp_4992_;
}
else
{
lean_inc(v_a_4991_);
lean_dec(v___x_4990_);
v___x_4993_ = lean_box(0);
v_isShared_4994_ = v_isSharedCheck_5056_;
goto v_resetjp_4992_;
}
v_resetjp_4992_:
{
lean_object* v_ileans_4995_; lean_object* v_workers_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
v_ileans_4995_ = lean_ctor_get(v_self_4982_, 0);
v_workers_4996_ = lean_ctor_get(v_self_4982_, 1);
v___x_4997_ = lean_box(v_isSetupFailure_4987_);
v___x_4998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4998_, 0, v___x_4997_);
v___x_4999_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_4996_, v_name_4983_);
if (lean_obj_tag(v___x_4999_) == 1)
{
lean_object* v_val_5000_; lean_object* v_version_5001_; lean_object* v_refs_5002_; lean_object* v_decls_5003_; lean_object* v___x_5005_; uint8_t v_isShared_5006_; uint8_t v_isSharedCheck_5038_; 
v_val_5000_ = lean_ctor_get(v___x_4999_, 0);
lean_inc(v_val_5000_);
lean_dec_ref_known(v___x_4999_, 1);
v_version_5001_ = lean_ctor_get(v_val_5000_, 1);
v_refs_5002_ = lean_ctor_get(v_val_5000_, 4);
v_decls_5003_ = lean_ctor_get(v_val_5000_, 5);
v_isSharedCheck_5038_ = !lean_is_exclusive(v_val_5000_);
if (v_isSharedCheck_5038_ == 0)
{
lean_object* v_unused_5039_; lean_object* v_unused_5040_; lean_object* v_unused_5041_; 
v_unused_5039_ = lean_ctor_get(v_val_5000_, 3);
lean_dec(v_unused_5039_);
v_unused_5040_ = lean_ctor_get(v_val_5000_, 2);
lean_dec(v_unused_5040_);
v_unused_5041_ = lean_ctor_get(v_val_5000_, 0);
lean_dec(v_unused_5041_);
v___x_5005_ = v_val_5000_;
v_isShared_5006_ = v_isSharedCheck_5038_;
goto v_resetjp_5004_;
}
else
{
lean_inc(v_decls_5003_);
lean_inc(v_refs_5002_);
lean_inc(v_version_5001_);
lean_dec(v_val_5000_);
v___x_5005_ = lean_box(0);
v_isShared_5006_ = v_isSharedCheck_5038_;
goto v_resetjp_5004_;
}
v_resetjp_5004_:
{
uint8_t v___x_5007_; 
v___x_5007_ = lean_nat_dec_lt(v_version_4985_, v_version_5001_);
if (v___x_5007_ == 0)
{
lean_object* v___x_5009_; uint8_t v_isShared_5010_; uint8_t v_isSharedCheck_5032_; 
lean_inc(v_workers_4996_);
lean_inc(v_ileans_4995_);
v_isSharedCheck_5032_ = !lean_is_exclusive(v_self_4982_);
if (v_isSharedCheck_5032_ == 0)
{
lean_object* v_unused_5033_; lean_object* v_unused_5034_; 
v_unused_5033_ = lean_ctor_get(v_self_4982_, 1);
lean_dec(v_unused_5033_);
v_unused_5034_ = lean_ctor_get(v_self_4982_, 0);
lean_dec(v_unused_5034_);
v___x_5009_ = v_self_4982_;
v_isShared_5010_ = v_isSharedCheck_5032_;
goto v_resetjp_5008_;
}
else
{
lean_dec(v_self_4982_);
v___x_5009_ = lean_box(0);
v_isShared_5010_ = v_isSharedCheck_5032_;
goto v_resetjp_5008_;
}
v_resetjp_5008_:
{
uint8_t v___x_5011_; 
v___x_5011_ = lean_nat_dec_eq(v_version_4985_, v_version_5001_);
lean_dec(v_version_5001_);
if (v___x_5011_ == 0)
{
lean_object* v___x_5013_; 
lean_dec(v_decls_5003_);
lean_dec(v_refs_5002_);
if (v_isShared_5006_ == 0)
{
lean_ctor_set(v___x_5005_, 5, v___x_4989_);
lean_ctor_set(v___x_5005_, 4, v___x_4989_);
lean_ctor_set(v___x_5005_, 3, v___x_4998_);
lean_ctor_set(v___x_5005_, 2, v_a_4991_);
lean_ctor_set(v___x_5005_, 1, v_version_4985_);
lean_ctor_set(v___x_5005_, 0, v_moduleUri_4984_);
v___x_5013_ = v___x_5005_;
goto v_reusejp_5012_;
}
else
{
lean_object* v_reuseFailAlloc_5021_; 
v_reuseFailAlloc_5021_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5021_, 0, v_moduleUri_4984_);
lean_ctor_set(v_reuseFailAlloc_5021_, 1, v_version_4985_);
lean_ctor_set(v_reuseFailAlloc_5021_, 2, v_a_4991_);
lean_ctor_set(v_reuseFailAlloc_5021_, 3, v___x_4998_);
lean_ctor_set(v_reuseFailAlloc_5021_, 4, v___x_4989_);
lean_ctor_set(v_reuseFailAlloc_5021_, 5, v___x_4989_);
v___x_5013_ = v_reuseFailAlloc_5021_;
goto v_reusejp_5012_;
}
v_reusejp_5012_:
{
lean_object* v___x_5014_; lean_object* v___x_5016_; 
v___x_5014_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4983_, v___x_5013_, v_workers_4996_);
if (v_isShared_5010_ == 0)
{
lean_ctor_set(v___x_5009_, 1, v___x_5014_);
v___x_5016_ = v___x_5009_;
goto v_reusejp_5015_;
}
else
{
lean_object* v_reuseFailAlloc_5020_; 
v_reuseFailAlloc_5020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5020_, 0, v_ileans_4995_);
lean_ctor_set(v_reuseFailAlloc_5020_, 1, v___x_5014_);
v___x_5016_ = v_reuseFailAlloc_5020_;
goto v_reusejp_5015_;
}
v_reusejp_5015_:
{
lean_object* v___x_5018_; 
if (v_isShared_4994_ == 0)
{
lean_ctor_set(v___x_4993_, 0, v___x_5016_);
v___x_5018_ = v___x_4993_;
goto v_reusejp_5017_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v___x_5016_);
v___x_5018_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5017_;
}
v_reusejp_5017_:
{
return v___x_5018_;
}
}
}
}
else
{
lean_object* v___x_5023_; 
if (v_isShared_5006_ == 0)
{
lean_ctor_set(v___x_5005_, 3, v___x_4998_);
lean_ctor_set(v___x_5005_, 2, v_a_4991_);
lean_ctor_set(v___x_5005_, 1, v_version_4985_);
lean_ctor_set(v___x_5005_, 0, v_moduleUri_4984_);
v___x_5023_ = v___x_5005_;
goto v_reusejp_5022_;
}
else
{
lean_object* v_reuseFailAlloc_5031_; 
v_reuseFailAlloc_5031_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5031_, 0, v_moduleUri_4984_);
lean_ctor_set(v_reuseFailAlloc_5031_, 1, v_version_4985_);
lean_ctor_set(v_reuseFailAlloc_5031_, 2, v_a_4991_);
lean_ctor_set(v_reuseFailAlloc_5031_, 3, v___x_4998_);
lean_ctor_set(v_reuseFailAlloc_5031_, 4, v_refs_5002_);
lean_ctor_set(v_reuseFailAlloc_5031_, 5, v_decls_5003_);
v___x_5023_ = v_reuseFailAlloc_5031_;
goto v_reusejp_5022_;
}
v_reusejp_5022_:
{
lean_object* v___x_5024_; lean_object* v___x_5026_; 
v___x_5024_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4983_, v___x_5023_, v_workers_4996_);
if (v_isShared_5010_ == 0)
{
lean_ctor_set(v___x_5009_, 1, v___x_5024_);
v___x_5026_ = v___x_5009_;
goto v_reusejp_5025_;
}
else
{
lean_object* v_reuseFailAlloc_5030_; 
v_reuseFailAlloc_5030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5030_, 0, v_ileans_4995_);
lean_ctor_set(v_reuseFailAlloc_5030_, 1, v___x_5024_);
v___x_5026_ = v_reuseFailAlloc_5030_;
goto v_reusejp_5025_;
}
v_reusejp_5025_:
{
lean_object* v___x_5028_; 
if (v_isShared_4994_ == 0)
{
lean_ctor_set(v___x_4993_, 0, v___x_5026_);
v___x_5028_ = v___x_4993_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v___x_5026_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
return v___x_5028_;
}
}
}
}
}
}
else
{
lean_object* v___x_5036_; 
lean_del_object(v___x_5005_);
lean_dec(v_decls_5003_);
lean_dec(v_refs_5002_);
lean_dec(v_version_5001_);
lean_dec_ref_known(v___x_4998_, 1);
lean_dec(v_a_4991_);
lean_dec(v_version_4985_);
lean_dec_ref(v_moduleUri_4984_);
lean_dec(v_name_4983_);
if (v_isShared_4994_ == 0)
{
lean_ctor_set(v___x_4993_, 0, v_self_4982_);
v___x_5036_ = v___x_4993_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_self_4982_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
}
else
{
lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5053_; 
lean_inc(v_workers_4996_);
lean_inc(v_ileans_4995_);
lean_dec(v___x_4999_);
v_isSharedCheck_5053_ = !lean_is_exclusive(v_self_4982_);
if (v_isSharedCheck_5053_ == 0)
{
lean_object* v_unused_5054_; lean_object* v_unused_5055_; 
v_unused_5054_ = lean_ctor_get(v_self_4982_, 1);
lean_dec(v_unused_5054_);
v_unused_5055_ = lean_ctor_get(v_self_4982_, 0);
lean_dec(v_unused_5055_);
v___x_5043_ = v_self_4982_;
v_isShared_5044_ = v_isSharedCheck_5053_;
goto v_resetjp_5042_;
}
else
{
lean_dec(v_self_4982_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5053_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5048_; 
v___x_5045_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5045_, 0, v_moduleUri_4984_);
lean_ctor_set(v___x_5045_, 1, v_version_4985_);
lean_ctor_set(v___x_5045_, 2, v_a_4991_);
lean_ctor_set(v___x_5045_, 3, v___x_4998_);
lean_ctor_set(v___x_5045_, 4, v___x_4989_);
lean_ctor_set(v___x_5045_, 5, v___x_4989_);
v___x_5046_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4983_, v___x_5045_, v_workers_4996_);
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5046_);
v___x_5048_ = v___x_5043_;
goto v_reusejp_5047_;
}
else
{
lean_object* v_reuseFailAlloc_5052_; 
v_reuseFailAlloc_5052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5052_, 0, v_ileans_4995_);
lean_ctor_set(v_reuseFailAlloc_5052_, 1, v___x_5046_);
v___x_5048_ = v_reuseFailAlloc_5052_;
goto v_reusejp_5047_;
}
v_reusejp_5047_:
{
lean_object* v___x_5050_; 
if (v_isShared_4994_ == 0)
{
lean_ctor_set(v___x_4993_, 0, v___x_5048_);
v___x_5050_ = v___x_4993_;
goto v_reusejp_5049_;
}
else
{
lean_object* v_reuseFailAlloc_5051_; 
v_reuseFailAlloc_5051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5051_, 0, v___x_5048_);
v___x_5050_ = v_reuseFailAlloc_5051_;
goto v_reusejp_5049_;
}
v_reusejp_5049_:
{
return v___x_5050_;
}
}
}
}
}
}
else
{
lean_object* v_a_5057_; lean_object* v___x_5059_; uint8_t v_isShared_5060_; uint8_t v_isSharedCheck_5064_; 
lean_dec(v_version_4985_);
lean_dec_ref(v_moduleUri_4984_);
lean_dec(v_name_4983_);
lean_dec_ref(v_self_4982_);
v_a_5057_ = lean_ctor_get(v___x_4990_, 0);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_4990_);
if (v_isSharedCheck_5064_ == 0)
{
v___x_5059_ = v___x_4990_;
v_isShared_5060_ = v_isSharedCheck_5064_;
goto v_resetjp_5058_;
}
else
{
lean_inc(v_a_5057_);
lean_dec(v___x_4990_);
v___x_5059_ = lean_box(0);
v_isShared_5060_ = v_isSharedCheck_5064_;
goto v_resetjp_5058_;
}
v_resetjp_5058_:
{
lean_object* v___x_5062_; 
if (v_isShared_5060_ == 0)
{
v___x_5062_ = v___x_5059_;
goto v_reusejp_5061_;
}
else
{
lean_object* v_reuseFailAlloc_5063_; 
v_reuseFailAlloc_5063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5063_, 0, v_a_5057_);
v___x_5062_ = v_reuseFailAlloc_5063_;
goto v_reusejp_5061_;
}
v_reusejp_5061_:
{
return v___x_5062_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_5065_, lean_object* v_name_5066_, lean_object* v_moduleUri_5067_, lean_object* v_version_5068_, lean_object* v_directImports_5069_, lean_object* v_isSetupFailure_5070_, lean_object* v_a_5071_){
_start:
{
uint8_t v_isSetupFailure_boxed_5072_; lean_object* v_res_5073_; 
v_isSetupFailure_boxed_5072_ = lean_unbox(v_isSetupFailure_5070_);
v_res_5073_ = l_Lean_Server_References_updateWorkerSetupInfo(v_self_5065_, v_name_5066_, v_moduleUri_5067_, v_version_5068_, v_directImports_5069_, v_isSetupFailure_boxed_5072_);
lean_dec_ref(v_directImports_5069_);
return v_res_5073_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_5074_, lean_object* v_t_5075_, lean_object* v_k_5076_){
_start:
{
lean_object* v___x_5077_; 
v___x_5077_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_5075_, v_k_5076_);
return v___x_5077_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_5078_, lean_object* v_t_5079_, lean_object* v_k_5080_){
_start:
{
lean_object* v_res_5081_; 
v_res_5081_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_5078_, v_t_5079_, v_k_5080_);
lean_dec(v_k_5080_);
lean_dec(v_t_5079_);
return v_res_5081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_5082_, lean_object* v_____s_5083_){
_start:
{
lean_object* v_fst_5084_; lean_object* v_snd_5085_; lean_object* v_r_5086_; lean_object* v___x_5087_; 
v_fst_5084_ = lean_ctor_get(v_x_5082_, 0);
lean_inc(v_fst_5084_);
v_snd_5085_ = lean_ctor_get(v_x_5082_, 1);
lean_inc(v_snd_5085_);
lean_dec_ref(v_x_5082_);
v_r_5086_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_5084_, v_snd_5085_, v_____s_5083_);
v___x_5087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5087_, 0, v_r_5086_);
return v___x_5087_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_5088_, lean_object* v_k_5089_, lean_object* v_fallback_5090_){
_start:
{
if (lean_obj_tag(v_t_5088_) == 0)
{
lean_object* v_k_5091_; lean_object* v_v_5092_; lean_object* v_l_5093_; lean_object* v_r_5094_; uint8_t v___x_5095_; 
v_k_5091_ = lean_ctor_get(v_t_5088_, 1);
v_v_5092_ = lean_ctor_get(v_t_5088_, 2);
v_l_5093_ = lean_ctor_get(v_t_5088_, 3);
v_r_5094_ = lean_ctor_get(v_t_5088_, 4);
v___x_5095_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_5089_, v_k_5091_);
switch(v___x_5095_)
{
case 0:
{
v_t_5088_ = v_l_5093_;
goto _start;
}
case 1:
{
lean_inc(v_v_5092_);
return v_v_5092_;
}
default: 
{
v_t_5088_ = v_r_5094_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_5090_);
return v_fallback_5090_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_5098_, lean_object* v_k_5099_, lean_object* v_fallback_5100_){
_start:
{
lean_object* v_res_5101_; 
v_res_5101_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_5098_, v_k_5099_, v_fallback_5100_);
lean_dec(v_fallback_5100_);
lean_dec_ref(v_k_5099_);
lean_dec(v_t_5098_);
return v_res_5101_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_5102_, lean_object* v_x_5103_){
_start:
{
if (lean_obj_tag(v_x_5103_) == 0)
{
lean_object* v_k_5104_; lean_object* v_v_5105_; lean_object* v_l_5106_; lean_object* v_r_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; 
v_k_5104_ = lean_ctor_get(v_x_5103_, 1);
lean_inc(v_k_5104_);
v_v_5105_ = lean_ctor_get(v_x_5103_, 2);
lean_inc(v_v_5105_);
v_l_5106_ = lean_ctor_get(v_x_5103_, 3);
lean_inc(v_l_5106_);
v_r_5107_ = lean_ctor_get(v_x_5103_, 4);
lean_inc(v_r_5107_);
lean_dec_ref_known(v_x_5103_, 5);
v___x_5108_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_5102_, v_l_5106_);
v___x_5109_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_5110_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_5108_, v_k_5104_, v___x_5109_);
v___x_5111_ = l_Lean_Lsp_RefInfo_merge(v___x_5110_, v_v_5105_);
v___x_5112_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_5104_, v___x_5111_, v___x_5108_);
v_init_5102_ = v___x_5112_;
v_x_5103_ = v_r_5107_;
goto _start;
}
else
{
return v_init_5102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_5115_, lean_object* v_name_5116_, lean_object* v_moduleUri_5117_, lean_object* v_version_5118_, lean_object* v_refs_5119_, lean_object* v_decls_5120_){
_start:
{
lean_object* v_ileans_5122_; lean_object* v_workers_5123_; lean_object* v___x_5124_; 
v_ileans_5122_ = lean_ctor_get(v_self_5115_, 0);
v_workers_5123_ = lean_ctor_get(v_self_5115_, 1);
v___x_5124_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5123_, v_name_5116_);
if (lean_obj_tag(v___x_5124_) == 1)
{
lean_object* v_val_5125_; lean_object* v___x_5127_; uint8_t v_isShared_5128_; uint8_t v_isSharedCheck_5173_; 
v_val_5125_ = lean_ctor_get(v___x_5124_, 0);
v_isSharedCheck_5173_ = !lean_is_exclusive(v___x_5124_);
if (v_isSharedCheck_5173_ == 0)
{
v___x_5127_ = v___x_5124_;
v_isShared_5128_ = v_isSharedCheck_5173_;
goto v_resetjp_5126_;
}
else
{
lean_inc(v_val_5125_);
lean_dec(v___x_5124_);
v___x_5127_ = lean_box(0);
v_isShared_5128_ = v_isSharedCheck_5173_;
goto v_resetjp_5126_;
}
v_resetjp_5126_:
{
lean_object* v_version_5129_; lean_object* v_directImports_5130_; lean_object* v_isSetupFailure_x3f_5131_; lean_object* v_refs_5132_; lean_object* v_decls_5133_; lean_object* v___x_5135_; uint8_t v_isShared_5136_; uint8_t v_isSharedCheck_5171_; 
v_version_5129_ = lean_ctor_get(v_val_5125_, 1);
v_directImports_5130_ = lean_ctor_get(v_val_5125_, 2);
v_isSetupFailure_x3f_5131_ = lean_ctor_get(v_val_5125_, 3);
v_refs_5132_ = lean_ctor_get(v_val_5125_, 4);
v_decls_5133_ = lean_ctor_get(v_val_5125_, 5);
v_isSharedCheck_5171_ = !lean_is_exclusive(v_val_5125_);
if (v_isSharedCheck_5171_ == 0)
{
lean_object* v_unused_5172_; 
v_unused_5172_ = lean_ctor_get(v_val_5125_, 0);
lean_dec(v_unused_5172_);
v___x_5135_ = v_val_5125_;
v_isShared_5136_ = v_isSharedCheck_5171_;
goto v_resetjp_5134_;
}
else
{
lean_inc(v_decls_5133_);
lean_inc(v_refs_5132_);
lean_inc(v_isSetupFailure_x3f_5131_);
lean_inc(v_directImports_5130_);
lean_inc(v_version_5129_);
lean_dec(v_val_5125_);
v___x_5135_ = lean_box(0);
v_isShared_5136_ = v_isSharedCheck_5171_;
goto v_resetjp_5134_;
}
v_resetjp_5134_:
{
uint8_t v___x_5137_; 
v___x_5137_ = lean_nat_dec_lt(v_version_5118_, v_version_5129_);
if (v___x_5137_ == 0)
{
lean_object* v___x_5139_; uint8_t v_isShared_5140_; uint8_t v_isSharedCheck_5165_; 
lean_inc(v_workers_5123_);
lean_inc(v_ileans_5122_);
v_isSharedCheck_5165_ = !lean_is_exclusive(v_self_5115_);
if (v_isSharedCheck_5165_ == 0)
{
lean_object* v_unused_5166_; lean_object* v_unused_5167_; 
v_unused_5166_ = lean_ctor_get(v_self_5115_, 1);
lean_dec(v_unused_5166_);
v_unused_5167_ = lean_ctor_get(v_self_5115_, 0);
lean_dec(v_unused_5167_);
v___x_5139_ = v_self_5115_;
v_isShared_5140_ = v_isSharedCheck_5165_;
goto v_resetjp_5138_;
}
else
{
lean_dec(v_self_5115_);
v___x_5139_ = lean_box(0);
v_isShared_5140_ = v_isSharedCheck_5165_;
goto v_resetjp_5138_;
}
v_resetjp_5138_:
{
uint8_t v___x_5141_; 
v___x_5141_ = lean_nat_dec_eq(v_version_5118_, v_version_5129_);
lean_dec(v_version_5129_);
if (v___x_5141_ == 0)
{
lean_object* v___x_5143_; 
lean_dec(v_decls_5133_);
lean_dec(v_refs_5132_);
if (v_isShared_5136_ == 0)
{
lean_ctor_set(v___x_5135_, 5, v_decls_5120_);
lean_ctor_set(v___x_5135_, 4, v_refs_5119_);
lean_ctor_set(v___x_5135_, 1, v_version_5118_);
lean_ctor_set(v___x_5135_, 0, v_moduleUri_5117_);
v___x_5143_ = v___x_5135_;
goto v_reusejp_5142_;
}
else
{
lean_object* v_reuseFailAlloc_5151_; 
v_reuseFailAlloc_5151_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5151_, 0, v_moduleUri_5117_);
lean_ctor_set(v_reuseFailAlloc_5151_, 1, v_version_5118_);
lean_ctor_set(v_reuseFailAlloc_5151_, 2, v_directImports_5130_);
lean_ctor_set(v_reuseFailAlloc_5151_, 3, v_isSetupFailure_x3f_5131_);
lean_ctor_set(v_reuseFailAlloc_5151_, 4, v_refs_5119_);
lean_ctor_set(v_reuseFailAlloc_5151_, 5, v_decls_5120_);
v___x_5143_ = v_reuseFailAlloc_5151_;
goto v_reusejp_5142_;
}
v_reusejp_5142_:
{
lean_object* v___x_5144_; lean_object* v___x_5146_; 
v___x_5144_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5116_, v___x_5143_, v_workers_5123_);
if (v_isShared_5140_ == 0)
{
lean_ctor_set(v___x_5139_, 1, v___x_5144_);
v___x_5146_ = v___x_5139_;
goto v_reusejp_5145_;
}
else
{
lean_object* v_reuseFailAlloc_5150_; 
v_reuseFailAlloc_5150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5150_, 0, v_ileans_5122_);
lean_ctor_set(v_reuseFailAlloc_5150_, 1, v___x_5144_);
v___x_5146_ = v_reuseFailAlloc_5150_;
goto v_reusejp_5145_;
}
v_reusejp_5145_:
{
lean_object* v___x_5148_; 
if (v_isShared_5128_ == 0)
{
lean_ctor_set_tag(v___x_5127_, 0);
lean_ctor_set(v___x_5127_, 0, v___x_5146_);
v___x_5148_ = v___x_5127_;
goto v_reusejp_5147_;
}
else
{
lean_object* v_reuseFailAlloc_5149_; 
v_reuseFailAlloc_5149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5149_, 0, v___x_5146_);
v___x_5148_ = v_reuseFailAlloc_5149_;
goto v_reusejp_5147_;
}
v_reusejp_5147_:
{
return v___x_5148_;
}
}
}
}
else
{
lean_object* v___f_5152_; lean_object* v_mergedRefs_5153_; lean_object* v_mergedDecls_5154_; lean_object* v___x_5156_; 
v___f_5152_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_5153_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_5132_, v_refs_5119_);
v_mergedDecls_5154_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_5120_, v_decls_5133_, v___f_5152_);
lean_dec(v_decls_5120_);
if (v_isShared_5136_ == 0)
{
lean_ctor_set(v___x_5135_, 5, v_mergedDecls_5154_);
lean_ctor_set(v___x_5135_, 4, v_mergedRefs_5153_);
lean_ctor_set(v___x_5135_, 1, v_version_5118_);
lean_ctor_set(v___x_5135_, 0, v_moduleUri_5117_);
v___x_5156_ = v___x_5135_;
goto v_reusejp_5155_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v_moduleUri_5117_);
lean_ctor_set(v_reuseFailAlloc_5164_, 1, v_version_5118_);
lean_ctor_set(v_reuseFailAlloc_5164_, 2, v_directImports_5130_);
lean_ctor_set(v_reuseFailAlloc_5164_, 3, v_isSetupFailure_x3f_5131_);
lean_ctor_set(v_reuseFailAlloc_5164_, 4, v_mergedRefs_5153_);
lean_ctor_set(v_reuseFailAlloc_5164_, 5, v_mergedDecls_5154_);
v___x_5156_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5155_;
}
v_reusejp_5155_:
{
lean_object* v___x_5157_; lean_object* v___x_5159_; 
v___x_5157_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5116_, v___x_5156_, v_workers_5123_);
if (v_isShared_5140_ == 0)
{
lean_ctor_set(v___x_5139_, 1, v___x_5157_);
v___x_5159_ = v___x_5139_;
goto v_reusejp_5158_;
}
else
{
lean_object* v_reuseFailAlloc_5163_; 
v_reuseFailAlloc_5163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5163_, 0, v_ileans_5122_);
lean_ctor_set(v_reuseFailAlloc_5163_, 1, v___x_5157_);
v___x_5159_ = v_reuseFailAlloc_5163_;
goto v_reusejp_5158_;
}
v_reusejp_5158_:
{
lean_object* v___x_5161_; 
if (v_isShared_5128_ == 0)
{
lean_ctor_set_tag(v___x_5127_, 0);
lean_ctor_set(v___x_5127_, 0, v___x_5159_);
v___x_5161_ = v___x_5127_;
goto v_reusejp_5160_;
}
else
{
lean_object* v_reuseFailAlloc_5162_; 
v_reuseFailAlloc_5162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5162_, 0, v___x_5159_);
v___x_5161_ = v_reuseFailAlloc_5162_;
goto v_reusejp_5160_;
}
v_reusejp_5160_:
{
return v___x_5161_;
}
}
}
}
}
}
else
{
lean_object* v___x_5169_; 
lean_del_object(v___x_5135_);
lean_dec(v_decls_5133_);
lean_dec(v_refs_5132_);
lean_dec(v_isSetupFailure_x3f_5131_);
lean_dec_ref(v_directImports_5130_);
lean_dec(v_version_5129_);
lean_dec(v_decls_5120_);
lean_dec(v_refs_5119_);
lean_dec(v_version_5118_);
lean_dec_ref(v_moduleUri_5117_);
lean_dec(v_name_5116_);
if (v_isShared_5128_ == 0)
{
lean_ctor_set_tag(v___x_5127_, 0);
lean_ctor_set(v___x_5127_, 0, v_self_5115_);
v___x_5169_ = v___x_5127_;
goto v_reusejp_5168_;
}
else
{
lean_object* v_reuseFailAlloc_5170_; 
v_reuseFailAlloc_5170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5170_, 0, v_self_5115_);
v___x_5169_ = v_reuseFailAlloc_5170_;
goto v_reusejp_5168_;
}
v_reusejp_5168_:
{
return v___x_5169_;
}
}
}
}
}
else
{
lean_object* v___x_5175_; uint8_t v_isShared_5176_; uint8_t v_isSharedCheck_5185_; 
lean_inc(v_workers_5123_);
lean_inc(v_ileans_5122_);
lean_dec(v___x_5124_);
v_isSharedCheck_5185_ = !lean_is_exclusive(v_self_5115_);
if (v_isSharedCheck_5185_ == 0)
{
lean_object* v_unused_5186_; lean_object* v_unused_5187_; 
v_unused_5186_ = lean_ctor_get(v_self_5115_, 1);
lean_dec(v_unused_5186_);
v_unused_5187_ = lean_ctor_get(v_self_5115_, 0);
lean_dec(v_unused_5187_);
v___x_5175_ = v_self_5115_;
v_isShared_5176_ = v_isSharedCheck_5185_;
goto v_resetjp_5174_;
}
else
{
lean_dec(v_self_5115_);
v___x_5175_ = lean_box(0);
v_isShared_5176_ = v_isSharedCheck_5185_;
goto v_resetjp_5174_;
}
v_resetjp_5174_:
{
lean_object* v___x_5177_; lean_object* v___x_5178_; lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5182_; 
v___x_5177_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_5178_ = lean_box(0);
v___x_5179_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5179_, 0, v_moduleUri_5117_);
lean_ctor_set(v___x_5179_, 1, v_version_5118_);
lean_ctor_set(v___x_5179_, 2, v___x_5177_);
lean_ctor_set(v___x_5179_, 3, v___x_5178_);
lean_ctor_set(v___x_5179_, 4, v_refs_5119_);
lean_ctor_set(v___x_5179_, 5, v_decls_5120_);
v___x_5180_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5116_, v___x_5179_, v_workers_5123_);
if (v_isShared_5176_ == 0)
{
lean_ctor_set(v___x_5175_, 1, v___x_5180_);
v___x_5182_ = v___x_5175_;
goto v_reusejp_5181_;
}
else
{
lean_object* v_reuseFailAlloc_5184_; 
v_reuseFailAlloc_5184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5184_, 0, v_ileans_5122_);
lean_ctor_set(v_reuseFailAlloc_5184_, 1, v___x_5180_);
v___x_5182_ = v_reuseFailAlloc_5184_;
goto v_reusejp_5181_;
}
v_reusejp_5181_:
{
lean_object* v___x_5183_; 
v___x_5183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5183_, 0, v___x_5182_);
return v___x_5183_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_5188_, lean_object* v_name_5189_, lean_object* v_moduleUri_5190_, lean_object* v_version_5191_, lean_object* v_refs_5192_, lean_object* v_decls_5193_, lean_object* v_a_5194_){
_start:
{
lean_object* v_res_5195_; 
v_res_5195_ = l_Lean_Server_References_updateWorkerRefs(v_self_5188_, v_name_5189_, v_moduleUri_5190_, v_version_5191_, v_refs_5192_, v_decls_5193_);
return v_res_5195_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_5196_, lean_object* v_t_5197_, lean_object* v_k_5198_, lean_object* v_fallback_5199_){
_start:
{
lean_object* v___x_5200_; 
v___x_5200_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_5197_, v_k_5198_, v_fallback_5199_);
return v___x_5200_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_5201_, lean_object* v_t_5202_, lean_object* v_k_5203_, lean_object* v_fallback_5204_){
_start:
{
lean_object* v_res_5205_; 
v_res_5205_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_5201_, v_t_5202_, v_k_5203_, v_fallback_5204_);
lean_dec(v_fallback_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_t_5202_);
return v_res_5205_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_5206_, lean_object* v_t_5207_){
_start:
{
lean_object* v___x_5208_; 
v___x_5208_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_5206_, v_t_5207_);
return v___x_5208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_5209_, lean_object* v_name_5210_, lean_object* v_moduleUri_5211_, lean_object* v_version_5212_, lean_object* v_refs_5213_, lean_object* v_decls_5214_){
_start:
{
lean_object* v_ileans_5216_; lean_object* v_workers_5217_; lean_object* v___x_5218_; 
v_ileans_5216_ = lean_ctor_get(v_self_5209_, 0);
v_workers_5217_ = lean_ctor_get(v_self_5209_, 1);
v___x_5218_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5217_, v_name_5210_);
if (lean_obj_tag(v___x_5218_) == 1)
{
lean_object* v_val_5219_; lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5253_; 
v_val_5219_ = lean_ctor_get(v___x_5218_, 0);
v_isSharedCheck_5253_ = !lean_is_exclusive(v___x_5218_);
if (v_isSharedCheck_5253_ == 0)
{
v___x_5221_ = v___x_5218_;
v_isShared_5222_ = v_isSharedCheck_5253_;
goto v_resetjp_5220_;
}
else
{
lean_inc(v_val_5219_);
lean_dec(v___x_5218_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5253_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
lean_object* v_version_5223_; lean_object* v_directImports_5224_; lean_object* v_isSetupFailure_x3f_5225_; lean_object* v___x_5227_; uint8_t v_isShared_5228_; uint8_t v_isSharedCheck_5249_; 
v_version_5223_ = lean_ctor_get(v_val_5219_, 1);
v_directImports_5224_ = lean_ctor_get(v_val_5219_, 2);
v_isSetupFailure_x3f_5225_ = lean_ctor_get(v_val_5219_, 3);
v_isSharedCheck_5249_ = !lean_is_exclusive(v_val_5219_);
if (v_isSharedCheck_5249_ == 0)
{
lean_object* v_unused_5250_; lean_object* v_unused_5251_; lean_object* v_unused_5252_; 
v_unused_5250_ = lean_ctor_get(v_val_5219_, 5);
lean_dec(v_unused_5250_);
v_unused_5251_ = lean_ctor_get(v_val_5219_, 4);
lean_dec(v_unused_5251_);
v_unused_5252_ = lean_ctor_get(v_val_5219_, 0);
lean_dec(v_unused_5252_);
v___x_5227_ = v_val_5219_;
v_isShared_5228_ = v_isSharedCheck_5249_;
goto v_resetjp_5226_;
}
else
{
lean_inc(v_isSetupFailure_x3f_5225_);
lean_inc(v_directImports_5224_);
lean_inc(v_version_5223_);
lean_dec(v_val_5219_);
v___x_5227_ = lean_box(0);
v_isShared_5228_ = v_isSharedCheck_5249_;
goto v_resetjp_5226_;
}
v_resetjp_5226_:
{
uint8_t v___x_5229_; 
v___x_5229_ = lean_nat_dec_lt(v_version_5212_, v_version_5223_);
lean_dec(v_version_5223_);
if (v___x_5229_ == 0)
{
lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5243_; 
lean_inc(v_workers_5217_);
lean_inc(v_ileans_5216_);
v_isSharedCheck_5243_ = !lean_is_exclusive(v_self_5209_);
if (v_isSharedCheck_5243_ == 0)
{
lean_object* v_unused_5244_; lean_object* v_unused_5245_; 
v_unused_5244_ = lean_ctor_get(v_self_5209_, 1);
lean_dec(v_unused_5244_);
v_unused_5245_ = lean_ctor_get(v_self_5209_, 0);
lean_dec(v_unused_5245_);
v___x_5231_ = v_self_5209_;
v_isShared_5232_ = v_isSharedCheck_5243_;
goto v_resetjp_5230_;
}
else
{
lean_dec(v_self_5209_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5243_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
lean_object* v___x_5234_; 
if (v_isShared_5228_ == 0)
{
lean_ctor_set(v___x_5227_, 5, v_decls_5214_);
lean_ctor_set(v___x_5227_, 4, v_refs_5213_);
lean_ctor_set(v___x_5227_, 1, v_version_5212_);
lean_ctor_set(v___x_5227_, 0, v_moduleUri_5211_);
v___x_5234_ = v___x_5227_;
goto v_reusejp_5233_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v_moduleUri_5211_);
lean_ctor_set(v_reuseFailAlloc_5242_, 1, v_version_5212_);
lean_ctor_set(v_reuseFailAlloc_5242_, 2, v_directImports_5224_);
lean_ctor_set(v_reuseFailAlloc_5242_, 3, v_isSetupFailure_x3f_5225_);
lean_ctor_set(v_reuseFailAlloc_5242_, 4, v_refs_5213_);
lean_ctor_set(v_reuseFailAlloc_5242_, 5, v_decls_5214_);
v___x_5234_ = v_reuseFailAlloc_5242_;
goto v_reusejp_5233_;
}
v_reusejp_5233_:
{
lean_object* v___x_5235_; lean_object* v___x_5237_; 
v___x_5235_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5210_, v___x_5234_, v_workers_5217_);
if (v_isShared_5232_ == 0)
{
lean_ctor_set(v___x_5231_, 1, v___x_5235_);
v___x_5237_ = v___x_5231_;
goto v_reusejp_5236_;
}
else
{
lean_object* v_reuseFailAlloc_5241_; 
v_reuseFailAlloc_5241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5241_, 0, v_ileans_5216_);
lean_ctor_set(v_reuseFailAlloc_5241_, 1, v___x_5235_);
v___x_5237_ = v_reuseFailAlloc_5241_;
goto v_reusejp_5236_;
}
v_reusejp_5236_:
{
lean_object* v___x_5239_; 
if (v_isShared_5222_ == 0)
{
lean_ctor_set_tag(v___x_5221_, 0);
lean_ctor_set(v___x_5221_, 0, v___x_5237_);
v___x_5239_ = v___x_5221_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5240_; 
v_reuseFailAlloc_5240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5240_, 0, v___x_5237_);
v___x_5239_ = v_reuseFailAlloc_5240_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
return v___x_5239_;
}
}
}
}
}
else
{
lean_object* v___x_5247_; 
lean_del_object(v___x_5227_);
lean_dec(v_isSetupFailure_x3f_5225_);
lean_dec_ref(v_directImports_5224_);
lean_dec(v_decls_5214_);
lean_dec(v_refs_5213_);
lean_dec(v_version_5212_);
lean_dec_ref(v_moduleUri_5211_);
lean_dec(v_name_5210_);
if (v_isShared_5222_ == 0)
{
lean_ctor_set_tag(v___x_5221_, 0);
lean_ctor_set(v___x_5221_, 0, v_self_5209_);
v___x_5247_ = v___x_5221_;
goto v_reusejp_5246_;
}
else
{
lean_object* v_reuseFailAlloc_5248_; 
v_reuseFailAlloc_5248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5248_, 0, v_self_5209_);
v___x_5247_ = v_reuseFailAlloc_5248_;
goto v_reusejp_5246_;
}
v_reusejp_5246_:
{
return v___x_5247_;
}
}
}
}
}
else
{
lean_object* v___x_5255_; uint8_t v_isShared_5256_; uint8_t v_isSharedCheck_5265_; 
lean_inc(v_workers_5217_);
lean_inc(v_ileans_5216_);
lean_dec(v___x_5218_);
v_isSharedCheck_5265_ = !lean_is_exclusive(v_self_5209_);
if (v_isSharedCheck_5265_ == 0)
{
lean_object* v_unused_5266_; lean_object* v_unused_5267_; 
v_unused_5266_ = lean_ctor_get(v_self_5209_, 1);
lean_dec(v_unused_5266_);
v_unused_5267_ = lean_ctor_get(v_self_5209_, 0);
lean_dec(v_unused_5267_);
v___x_5255_ = v_self_5209_;
v_isShared_5256_ = v_isSharedCheck_5265_;
goto v_resetjp_5254_;
}
else
{
lean_dec(v_self_5209_);
v___x_5255_ = lean_box(0);
v_isShared_5256_ = v_isSharedCheck_5265_;
goto v_resetjp_5254_;
}
v_resetjp_5254_:
{
lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5262_; 
v___x_5257_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_5258_ = lean_box(0);
v___x_5259_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5259_, 0, v_moduleUri_5211_);
lean_ctor_set(v___x_5259_, 1, v_version_5212_);
lean_ctor_set(v___x_5259_, 2, v___x_5257_);
lean_ctor_set(v___x_5259_, 3, v___x_5258_);
lean_ctor_set(v___x_5259_, 4, v_refs_5213_);
lean_ctor_set(v___x_5259_, 5, v_decls_5214_);
v___x_5260_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5210_, v___x_5259_, v_workers_5217_);
if (v_isShared_5256_ == 0)
{
lean_ctor_set(v___x_5255_, 1, v___x_5260_);
v___x_5262_ = v___x_5255_;
goto v_reusejp_5261_;
}
else
{
lean_object* v_reuseFailAlloc_5264_; 
v_reuseFailAlloc_5264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5264_, 0, v_ileans_5216_);
lean_ctor_set(v_reuseFailAlloc_5264_, 1, v___x_5260_);
v___x_5262_ = v_reuseFailAlloc_5264_;
goto v_reusejp_5261_;
}
v_reusejp_5261_:
{
lean_object* v___x_5263_; 
v___x_5263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5263_, 0, v___x_5262_);
return v___x_5263_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_5268_, lean_object* v_name_5269_, lean_object* v_moduleUri_5270_, lean_object* v_version_5271_, lean_object* v_refs_5272_, lean_object* v_decls_5273_, lean_object* v_a_5274_){
_start:
{
lean_object* v_res_5275_; 
v_res_5275_ = l_Lean_Server_References_finalizeWorkerRefs(v_self_5268_, v_name_5269_, v_moduleUri_5270_, v_version_5271_, v_refs_5272_, v_decls_5273_);
return v_res_5275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_5276_, lean_object* v_name_5277_){
_start:
{
lean_object* v_ileans_5278_; lean_object* v_workers_5279_; lean_object* v___x_5281_; uint8_t v_isShared_5282_; uint8_t v_isSharedCheck_5287_; 
v_ileans_5278_ = lean_ctor_get(v_self_5276_, 0);
v_workers_5279_ = lean_ctor_get(v_self_5276_, 1);
v_isSharedCheck_5287_ = !lean_is_exclusive(v_self_5276_);
if (v_isSharedCheck_5287_ == 0)
{
v___x_5281_ = v_self_5276_;
v_isShared_5282_ = v_isSharedCheck_5287_;
goto v_resetjp_5280_;
}
else
{
lean_inc(v_workers_5279_);
lean_inc(v_ileans_5278_);
lean_dec(v_self_5276_);
v___x_5281_ = lean_box(0);
v_isShared_5282_ = v_isSharedCheck_5287_;
goto v_resetjp_5280_;
}
v_resetjp_5280_:
{
lean_object* v___x_5283_; lean_object* v___x_5285_; 
v___x_5283_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_5277_, v_workers_5279_);
if (v_isShared_5282_ == 0)
{
lean_ctor_set(v___x_5281_, 1, v___x_5283_);
v___x_5285_ = v___x_5281_;
goto v_reusejp_5284_;
}
else
{
lean_object* v_reuseFailAlloc_5286_; 
v_reuseFailAlloc_5286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5286_, 0, v_ileans_5278_);
lean_ctor_set(v_reuseFailAlloc_5286_, 1, v___x_5283_);
v___x_5285_ = v_reuseFailAlloc_5286_;
goto v_reusejp_5284_;
}
v_reusejp_5284_:
{
return v___x_5285_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_5288_, lean_object* v_name_5289_){
_start:
{
lean_object* v_res_5290_; 
v_res_5290_ = l_Lean_Server_References_removeWorkerRefs(v_self_5288_, v_name_5289_);
lean_dec(v_name_5289_);
return v_res_5290_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_5291_, lean_object* v_x_5292_){
_start:
{
if (lean_obj_tag(v_x_5292_) == 0)
{
lean_object* v_v_5293_; lean_object* v_k_5294_; lean_object* v_l_5295_; lean_object* v_r_5296_; lean_object* v_moduleUri_5297_; lean_object* v_refs_5298_; lean_object* v_decls_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; 
v_v_5293_ = lean_ctor_get(v_x_5292_, 2);
lean_inc(v_v_5293_);
v_k_5294_ = lean_ctor_get(v_x_5292_, 1);
lean_inc(v_k_5294_);
v_l_5295_ = lean_ctor_get(v_x_5292_, 3);
lean_inc(v_l_5295_);
v_r_5296_ = lean_ctor_get(v_x_5292_, 4);
lean_inc(v_r_5296_);
lean_dec_ref_known(v_x_5292_, 5);
v_moduleUri_5297_ = lean_ctor_get(v_v_5293_, 0);
lean_inc_ref(v_moduleUri_5297_);
v_refs_5298_ = lean_ctor_get(v_v_5293_, 3);
lean_inc(v_refs_5298_);
v_decls_5299_ = lean_ctor_get(v_v_5293_, 4);
lean_inc(v_decls_5299_);
lean_dec(v_v_5293_);
v___x_5300_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_5291_, v_l_5295_);
v___x_5301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5301_, 0, v_refs_5298_);
lean_ctor_set(v___x_5301_, 1, v_decls_5299_);
v___x_5302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5302_, 0, v_moduleUri_5297_);
lean_ctor_set(v___x_5302_, 1, v___x_5301_);
v___x_5303_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5294_, v___x_5302_, v___x_5300_);
v_init_5291_ = v___x_5303_;
v_x_5292_ = v_r_5296_;
goto _start;
}
else
{
return v_init_5291_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_5305_, lean_object* v_x_5306_){
_start:
{
if (lean_obj_tag(v_x_5306_) == 0)
{
lean_object* v_v_5307_; lean_object* v_k_5308_; lean_object* v_l_5309_; lean_object* v_r_5310_; lean_object* v_moduleUri_5311_; lean_object* v_refs_5312_; lean_object* v_decls_5313_; lean_object* v___x_5314_; uint8_t v___x_5315_; 
v_v_5307_ = lean_ctor_get(v_x_5306_, 2);
lean_inc(v_v_5307_);
v_k_5308_ = lean_ctor_get(v_x_5306_, 1);
lean_inc(v_k_5308_);
v_l_5309_ = lean_ctor_get(v_x_5306_, 3);
lean_inc(v_l_5309_);
v_r_5310_ = lean_ctor_get(v_x_5306_, 4);
lean_inc(v_r_5310_);
lean_dec_ref_known(v_x_5306_, 5);
v_moduleUri_5311_ = lean_ctor_get(v_v_5307_, 0);
lean_inc_ref(v_moduleUri_5311_);
v_refs_5312_ = lean_ctor_get(v_v_5307_, 4);
lean_inc(v_refs_5312_);
v_decls_5313_ = lean_ctor_get(v_v_5307_, 5);
lean_inc(v_decls_5313_);
v___x_5314_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_5305_, v_l_5309_);
v___x_5315_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_5307_);
lean_dec(v_v_5307_);
if (v___x_5315_ == 0)
{
lean_dec(v_decls_5313_);
lean_dec(v_refs_5312_);
lean_dec_ref(v_moduleUri_5311_);
lean_dec(v_k_5308_);
v_init_5305_ = v___x_5314_;
v_x_5306_ = v_r_5310_;
goto _start;
}
else
{
lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; 
v___x_5317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5317_, 0, v_refs_5312_);
lean_ctor_set(v___x_5317_, 1, v_decls_5313_);
v___x_5318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5318_, 0, v_moduleUri_5311_);
lean_ctor_set(v___x_5318_, 1, v___x_5317_);
v___x_5319_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5308_, v___x_5318_, v___x_5314_);
v_init_5305_ = v___x_5319_;
v_x_5306_ = v_r_5310_;
goto _start;
}
}
else
{
return v_init_5305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_5321_){
_start:
{
lean_object* v_ileans_5322_; lean_object* v_workers_5323_; lean_object* v___x_5324_; lean_object* v_ileanRefs_5325_; lean_object* v___x_5326_; 
v_ileans_5322_ = lean_ctor_get(v_self_5321_, 0);
lean_inc(v_ileans_5322_);
v_workers_5323_ = lean_ctor_get(v_self_5321_, 1);
lean_inc(v_workers_5323_);
lean_dec_ref(v_self_5321_);
v___x_5324_ = lean_box(1);
v_ileanRefs_5325_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_5324_, v_ileans_5322_);
v___x_5326_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_5325_, v_workers_5323_);
return v___x_5326_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_5327_, lean_object* v_t_5328_){
_start:
{
lean_object* v___x_5329_; 
v___x_5329_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_5327_, v_t_5328_);
return v___x_5329_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_5330_, lean_object* v_t_5331_){
_start:
{
lean_object* v___x_5332_; 
v___x_5332_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_5330_, v_t_5331_);
return v___x_5332_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_5333_, lean_object* v_x_5334_){
_start:
{
if (lean_obj_tag(v_x_5334_) == 0)
{
lean_object* v_k_5335_; lean_object* v_v_5336_; lean_object* v_l_5337_; lean_object* v_r_5338_; lean_object* v___x_5339_; lean_object* v_a_5340_; uint8_t v___x_5341_; 
v_k_5335_ = lean_ctor_get(v_x_5334_, 1);
lean_inc(v_k_5335_);
v_v_5336_ = lean_ctor_get(v_x_5334_, 2);
lean_inc(v_v_5336_);
v_l_5337_ = lean_ctor_get(v_x_5334_, 3);
lean_inc(v_l_5337_);
v_r_5338_ = lean_ctor_get(v_x_5334_, 4);
lean_inc(v_r_5338_);
lean_dec_ref_known(v_x_5334_, 5);
v___x_5339_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_5333_, v_l_5337_);
v_a_5340_ = lean_ctor_get(v___x_5339_, 0);
lean_inc(v_a_5340_);
lean_dec_ref(v___x_5339_);
v___x_5341_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_5336_);
if (v___x_5341_ == 0)
{
lean_dec(v_v_5336_);
lean_dec(v_k_5335_);
v_init_5333_ = v_a_5340_;
v_x_5334_ = v_r_5338_;
goto _start;
}
else
{
lean_object* v_moduleUri_5343_; lean_object* v_directImports_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v_moduleUri_5343_ = lean_ctor_get(v_v_5336_, 0);
lean_inc_ref(v_moduleUri_5343_);
v_directImports_5344_ = lean_ctor_get(v_v_5336_, 2);
lean_inc_ref(v_directImports_5344_);
lean_dec(v_v_5336_);
v___x_5345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5345_, 0, v_moduleUri_5343_);
lean_ctor_set(v___x_5345_, 1, v_directImports_5344_);
v___x_5346_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5335_, v___x_5345_, v_a_5340_);
v_init_5333_ = v___x_5346_;
v_x_5334_ = v_r_5338_;
goto _start;
}
}
else
{
lean_object* v___x_5348_; 
v___x_5348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5348_, 0, v_init_5333_);
return v___x_5348_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_5349_, lean_object* v_x_5350_){
_start:
{
if (lean_obj_tag(v_x_5350_) == 0)
{
lean_object* v_k_5351_; lean_object* v_v_5352_; lean_object* v_l_5353_; lean_object* v_r_5354_; lean_object* v___x_5355_; lean_object* v_a_5356_; lean_object* v_moduleUri_5357_; lean_object* v_directImports_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; 
v_k_5351_ = lean_ctor_get(v_x_5350_, 1);
lean_inc(v_k_5351_);
v_v_5352_ = lean_ctor_get(v_x_5350_, 2);
lean_inc(v_v_5352_);
v_l_5353_ = lean_ctor_get(v_x_5350_, 3);
lean_inc(v_l_5353_);
v_r_5354_ = lean_ctor_get(v_x_5350_, 4);
lean_inc(v_r_5354_);
lean_dec_ref_known(v_x_5350_, 5);
v___x_5355_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_5349_, v_l_5353_);
v_a_5356_ = lean_ctor_get(v___x_5355_, 0);
lean_inc(v_a_5356_);
lean_dec_ref(v___x_5355_);
v_moduleUri_5357_ = lean_ctor_get(v_v_5352_, 0);
lean_inc_ref(v_moduleUri_5357_);
v_directImports_5358_ = lean_ctor_get(v_v_5352_, 2);
lean_inc_ref(v_directImports_5358_);
lean_dec(v_v_5352_);
v___x_5359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5359_, 0, v_moduleUri_5357_);
lean_ctor_set(v___x_5359_, 1, v_directImports_5358_);
v___x_5360_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5351_, v___x_5359_, v_a_5356_);
v_init_5349_ = v___x_5360_;
v_x_5350_ = v_r_5354_;
goto _start;
}
else
{
lean_object* v___x_5362_; 
v___x_5362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5362_, 0, v_init_5349_);
return v___x_5362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_5363_){
_start:
{
lean_object* v_ileans_5364_; lean_object* v_workers_5365_; lean_object* v___y_5367_; lean_object* v_allDirectImports_5370_; lean_object* v___x_5371_; lean_object* v_a_5372_; 
v_ileans_5364_ = lean_ctor_get(v_self_5363_, 0);
lean_inc(v_ileans_5364_);
v_workers_5365_ = lean_ctor_get(v_self_5363_, 1);
lean_inc(v_workers_5365_);
lean_dec_ref(v_self_5363_);
v_allDirectImports_5370_ = lean_box(1);
v___x_5371_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_5370_, v_ileans_5364_);
v_a_5372_ = lean_ctor_get(v___x_5371_, 0);
lean_inc(v_a_5372_);
lean_dec_ref(v___x_5371_);
v___y_5367_ = v_a_5372_;
goto v___jp_5366_;
v___jp_5366_:
{
lean_object* v___x_5368_; lean_object* v_a_5369_; 
v___x_5368_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_5367_, v_workers_5365_);
v_a_5369_ = lean_ctor_get(v___x_5368_, 0);
lean_inc(v_a_5369_);
lean_dec_ref(v___x_5368_);
return v_a_5369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_5373_, lean_object* v_mod_5374_){
_start:
{
lean_object* v_ileans_5375_; lean_object* v_workers_5376_; lean_object* v___x_5378_; uint8_t v_isShared_5379_; uint8_t v_isSharedCheck_5413_; 
v_ileans_5375_ = lean_ctor_get(v_self_5373_, 0);
v_workers_5376_ = lean_ctor_get(v_self_5373_, 1);
v_isSharedCheck_5413_ = !lean_is_exclusive(v_self_5373_);
if (v_isSharedCheck_5413_ == 0)
{
v___x_5378_ = v_self_5373_;
v_isShared_5379_ = v_isSharedCheck_5413_;
goto v_resetjp_5377_;
}
else
{
lean_inc(v_workers_5376_);
lean_inc(v_ileans_5375_);
lean_dec(v_self_5373_);
v___x_5378_ = lean_box(0);
v_isShared_5379_ = v_isSharedCheck_5413_;
goto v_resetjp_5377_;
}
v_resetjp_5377_:
{
lean_object* v___x_5398_; 
v___x_5398_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5376_, v_mod_5374_);
lean_dec(v_workers_5376_);
if (lean_obj_tag(v___x_5398_) == 1)
{
lean_object* v_val_5399_; lean_object* v___x_5401_; uint8_t v_isShared_5402_; uint8_t v_isSharedCheck_5412_; 
v_val_5399_ = lean_ctor_get(v___x_5398_, 0);
v_isSharedCheck_5412_ = !lean_is_exclusive(v___x_5398_);
if (v_isSharedCheck_5412_ == 0)
{
v___x_5401_ = v___x_5398_;
v_isShared_5402_ = v_isSharedCheck_5412_;
goto v_resetjp_5400_;
}
else
{
lean_inc(v_val_5399_);
lean_dec(v___x_5398_);
v___x_5401_ = lean_box(0);
v_isShared_5402_ = v_isSharedCheck_5412_;
goto v_resetjp_5400_;
}
v_resetjp_5400_:
{
uint8_t v___x_5403_; 
v___x_5403_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5399_);
if (v___x_5403_ == 0)
{
lean_del_object(v___x_5401_);
lean_dec(v_val_5399_);
goto v___jp_5380_;
}
else
{
lean_object* v_moduleUri_5404_; lean_object* v_refs_5405_; lean_object* v_decls_5406_; lean_object* v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5410_; 
lean_del_object(v___x_5378_);
lean_dec(v_ileans_5375_);
v_moduleUri_5404_ = lean_ctor_get(v_val_5399_, 0);
lean_inc_ref(v_moduleUri_5404_);
v_refs_5405_ = lean_ctor_get(v_val_5399_, 4);
lean_inc(v_refs_5405_);
v_decls_5406_ = lean_ctor_get(v_val_5399_, 5);
lean_inc(v_decls_5406_);
lean_dec(v_val_5399_);
v___x_5407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5407_, 0, v_refs_5405_);
lean_ctor_set(v___x_5407_, 1, v_decls_5406_);
v___x_5408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5408_, 0, v_moduleUri_5404_);
lean_ctor_set(v___x_5408_, 1, v___x_5407_);
if (v_isShared_5402_ == 0)
{
lean_ctor_set(v___x_5401_, 0, v___x_5408_);
v___x_5410_ = v___x_5401_;
goto v_reusejp_5409_;
}
else
{
lean_object* v_reuseFailAlloc_5411_; 
v_reuseFailAlloc_5411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5411_, 0, v___x_5408_);
v___x_5410_ = v_reuseFailAlloc_5411_;
goto v_reusejp_5409_;
}
v_reusejp_5409_:
{
return v___x_5410_;
}
}
}
}
else
{
lean_dec(v___x_5398_);
goto v___jp_5380_;
}
v___jp_5380_:
{
lean_object* v___x_5381_; 
v___x_5381_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5375_, v_mod_5374_);
lean_dec(v_ileans_5375_);
if (lean_obj_tag(v___x_5381_) == 1)
{
lean_object* v_val_5382_; lean_object* v___x_5384_; uint8_t v_isShared_5385_; uint8_t v_isSharedCheck_5396_; 
v_val_5382_ = lean_ctor_get(v___x_5381_, 0);
v_isSharedCheck_5396_ = !lean_is_exclusive(v___x_5381_);
if (v_isSharedCheck_5396_ == 0)
{
v___x_5384_ = v___x_5381_;
v_isShared_5385_ = v_isSharedCheck_5396_;
goto v_resetjp_5383_;
}
else
{
lean_inc(v_val_5382_);
lean_dec(v___x_5381_);
v___x_5384_ = lean_box(0);
v_isShared_5385_ = v_isSharedCheck_5396_;
goto v_resetjp_5383_;
}
v_resetjp_5383_:
{
lean_object* v_moduleUri_5386_; lean_object* v_refs_5387_; lean_object* v_decls_5388_; lean_object* v___x_5390_; 
v_moduleUri_5386_ = lean_ctor_get(v_val_5382_, 0);
lean_inc_ref(v_moduleUri_5386_);
v_refs_5387_ = lean_ctor_get(v_val_5382_, 3);
lean_inc(v_refs_5387_);
v_decls_5388_ = lean_ctor_get(v_val_5382_, 4);
lean_inc(v_decls_5388_);
lean_dec(v_val_5382_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 1, v_decls_5388_);
lean_ctor_set(v___x_5378_, 0, v_refs_5387_);
v___x_5390_ = v___x_5378_;
goto v_reusejp_5389_;
}
else
{
lean_object* v_reuseFailAlloc_5395_; 
v_reuseFailAlloc_5395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5395_, 0, v_refs_5387_);
lean_ctor_set(v_reuseFailAlloc_5395_, 1, v_decls_5388_);
v___x_5390_ = v_reuseFailAlloc_5395_;
goto v_reusejp_5389_;
}
v_reusejp_5389_:
{
lean_object* v___x_5391_; lean_object* v___x_5393_; 
v___x_5391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5391_, 0, v_moduleUri_5386_);
lean_ctor_set(v___x_5391_, 1, v___x_5390_);
if (v_isShared_5385_ == 0)
{
lean_ctor_set(v___x_5384_, 0, v___x_5391_);
v___x_5393_ = v___x_5384_;
goto v_reusejp_5392_;
}
else
{
lean_object* v_reuseFailAlloc_5394_; 
v_reuseFailAlloc_5394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5394_, 0, v___x_5391_);
v___x_5393_ = v_reuseFailAlloc_5394_;
goto v_reusejp_5392_;
}
v_reusejp_5392_:
{
return v___x_5393_;
}
}
}
}
else
{
lean_object* v___x_5397_; 
lean_dec(v___x_5381_);
lean_del_object(v___x_5378_);
v___x_5397_ = lean_box(0);
return v___x_5397_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_5414_, lean_object* v_mod_5415_){
_start:
{
lean_object* v_res_5416_; 
v_res_5416_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5414_, v_mod_5415_);
lean_dec(v_mod_5415_);
return v_res_5416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_5417_, lean_object* v_mod_5418_){
_start:
{
lean_object* v_ileans_5419_; lean_object* v_workers_5420_; lean_object* v___x_5433_; 
v_ileans_5419_ = lean_ctor_get(v_self_5417_, 0);
v_workers_5420_ = lean_ctor_get(v_self_5417_, 1);
v___x_5433_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5420_, v_mod_5418_);
if (lean_obj_tag(v___x_5433_) == 1)
{
lean_object* v_val_5434_; lean_object* v___x_5436_; uint8_t v_isShared_5437_; uint8_t v_isSharedCheck_5443_; 
v_val_5434_ = lean_ctor_get(v___x_5433_, 0);
v_isSharedCheck_5443_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5443_ == 0)
{
v___x_5436_ = v___x_5433_;
v_isShared_5437_ = v_isSharedCheck_5443_;
goto v_resetjp_5435_;
}
else
{
lean_inc(v_val_5434_);
lean_dec(v___x_5433_);
v___x_5436_ = lean_box(0);
v_isShared_5437_ = v_isSharedCheck_5443_;
goto v_resetjp_5435_;
}
v_resetjp_5435_:
{
uint8_t v___x_5438_; 
v___x_5438_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5434_);
if (v___x_5438_ == 0)
{
lean_del_object(v___x_5436_);
lean_dec(v_val_5434_);
goto v___jp_5421_;
}
else
{
lean_object* v_directImports_5439_; lean_object* v___x_5441_; 
v_directImports_5439_ = lean_ctor_get(v_val_5434_, 2);
lean_inc_ref(v_directImports_5439_);
lean_dec(v_val_5434_);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 0, v_directImports_5439_);
v___x_5441_ = v___x_5436_;
goto v_reusejp_5440_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v_directImports_5439_);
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
else
{
lean_dec(v___x_5433_);
goto v___jp_5421_;
}
v___jp_5421_:
{
lean_object* v___x_5422_; 
v___x_5422_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5419_, v_mod_5418_);
if (lean_obj_tag(v___x_5422_) == 1)
{
lean_object* v_val_5423_; lean_object* v___x_5425_; uint8_t v_isShared_5426_; uint8_t v_isSharedCheck_5431_; 
v_val_5423_ = lean_ctor_get(v___x_5422_, 0);
v_isSharedCheck_5431_ = !lean_is_exclusive(v___x_5422_);
if (v_isSharedCheck_5431_ == 0)
{
v___x_5425_ = v___x_5422_;
v_isShared_5426_ = v_isSharedCheck_5431_;
goto v_resetjp_5424_;
}
else
{
lean_inc(v_val_5423_);
lean_dec(v___x_5422_);
v___x_5425_ = lean_box(0);
v_isShared_5426_ = v_isSharedCheck_5431_;
goto v_resetjp_5424_;
}
v_resetjp_5424_:
{
lean_object* v_directImports_5427_; lean_object* v___x_5429_; 
v_directImports_5427_ = lean_ctor_get(v_val_5423_, 2);
lean_inc_ref(v_directImports_5427_);
lean_dec(v_val_5423_);
if (v_isShared_5426_ == 0)
{
lean_ctor_set(v___x_5425_, 0, v_directImports_5427_);
v___x_5429_ = v___x_5425_;
goto v_reusejp_5428_;
}
else
{
lean_object* v_reuseFailAlloc_5430_; 
v_reuseFailAlloc_5430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5430_, 0, v_directImports_5427_);
v___x_5429_ = v_reuseFailAlloc_5430_;
goto v_reusejp_5428_;
}
v_reusejp_5428_:
{
return v___x_5429_;
}
}
}
else
{
lean_object* v___x_5432_; 
lean_dec(v___x_5422_);
v___x_5432_ = lean_box(0);
return v___x_5432_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_5444_, lean_object* v_mod_5445_){
_start:
{
lean_object* v_res_5446_; 
v_res_5446_ = l_Lean_Server_References_getDirectImports_x3f(v_self_5444_, v_mod_5445_);
lean_dec(v_mod_5445_);
lean_dec_ref(v_self_5444_);
return v_res_5446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_5447_, lean_object* v_mod_5448_){
_start:
{
lean_object* v_ileans_5449_; lean_object* v_workers_5450_; lean_object* v___x_5463_; 
v_ileans_5449_ = lean_ctor_get(v_self_5447_, 0);
v_workers_5450_ = lean_ctor_get(v_self_5447_, 1);
v___x_5463_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5450_, v_mod_5448_);
if (lean_obj_tag(v___x_5463_) == 1)
{
lean_object* v_val_5464_; lean_object* v___x_5466_; uint8_t v_isShared_5467_; uint8_t v_isSharedCheck_5473_; 
v_val_5464_ = lean_ctor_get(v___x_5463_, 0);
v_isSharedCheck_5473_ = !lean_is_exclusive(v___x_5463_);
if (v_isSharedCheck_5473_ == 0)
{
v___x_5466_ = v___x_5463_;
v_isShared_5467_ = v_isSharedCheck_5473_;
goto v_resetjp_5465_;
}
else
{
lean_inc(v_val_5464_);
lean_dec(v___x_5463_);
v___x_5466_ = lean_box(0);
v_isShared_5467_ = v_isSharedCheck_5473_;
goto v_resetjp_5465_;
}
v_resetjp_5465_:
{
uint8_t v___x_5468_; 
v___x_5468_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5464_);
if (v___x_5468_ == 0)
{
lean_del_object(v___x_5466_);
lean_dec(v_val_5464_);
goto v___jp_5451_;
}
else
{
lean_object* v_decls_5469_; lean_object* v___x_5471_; 
v_decls_5469_ = lean_ctor_get(v_val_5464_, 5);
lean_inc(v_decls_5469_);
lean_dec(v_val_5464_);
if (v_isShared_5467_ == 0)
{
lean_ctor_set(v___x_5466_, 0, v_decls_5469_);
v___x_5471_ = v___x_5466_;
goto v_reusejp_5470_;
}
else
{
lean_object* v_reuseFailAlloc_5472_; 
v_reuseFailAlloc_5472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5472_, 0, v_decls_5469_);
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
else
{
lean_dec(v___x_5463_);
goto v___jp_5451_;
}
v___jp_5451_:
{
lean_object* v___x_5452_; 
v___x_5452_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5449_, v_mod_5448_);
if (lean_obj_tag(v___x_5452_) == 1)
{
lean_object* v_val_5453_; lean_object* v___x_5455_; uint8_t v_isShared_5456_; uint8_t v_isSharedCheck_5461_; 
v_val_5453_ = lean_ctor_get(v___x_5452_, 0);
v_isSharedCheck_5461_ = !lean_is_exclusive(v___x_5452_);
if (v_isSharedCheck_5461_ == 0)
{
v___x_5455_ = v___x_5452_;
v_isShared_5456_ = v_isSharedCheck_5461_;
goto v_resetjp_5454_;
}
else
{
lean_inc(v_val_5453_);
lean_dec(v___x_5452_);
v___x_5455_ = lean_box(0);
v_isShared_5456_ = v_isSharedCheck_5461_;
goto v_resetjp_5454_;
}
v_resetjp_5454_:
{
lean_object* v_decls_5457_; lean_object* v___x_5459_; 
v_decls_5457_ = lean_ctor_get(v_val_5453_, 4);
lean_inc(v_decls_5457_);
lean_dec(v_val_5453_);
if (v_isShared_5456_ == 0)
{
lean_ctor_set(v___x_5455_, 0, v_decls_5457_);
v___x_5459_ = v___x_5455_;
goto v_reusejp_5458_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v_decls_5457_);
v___x_5459_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5458_;
}
v_reusejp_5458_:
{
return v___x_5459_;
}
}
}
else
{
lean_object* v___x_5462_; 
lean_dec(v___x_5452_);
v___x_5462_ = lean_box(0);
return v___x_5462_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_5474_, lean_object* v_mod_5475_){
_start:
{
lean_object* v_res_5476_; 
v_res_5476_ = l_Lean_Server_References_getDecls_x3f(v_self_5474_, v_mod_5475_);
lean_dec(v_mod_5475_);
lean_dec_ref(v_self_5474_);
return v_res_5476_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_5477_, lean_object* v_x_5478_){
_start:
{
if (lean_obj_tag(v_x_5478_) == 0)
{
lean_object* v_k_5479_; lean_object* v_v_5480_; lean_object* v_l_5481_; lean_object* v_r_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; 
v_k_5479_ = lean_ctor_get(v_x_5478_, 1);
v_v_5480_ = lean_ctor_get(v_x_5478_, 2);
v_l_5481_ = lean_ctor_get(v_x_5478_, 3);
v_r_5482_ = lean_ctor_get(v_x_5478_, 4);
v___x_5483_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5477_, v_l_5481_);
lean_inc(v_v_5480_);
lean_inc(v_k_5479_);
v___x_5484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5484_, 0, v_k_5479_);
lean_ctor_set(v___x_5484_, 1, v_v_5480_);
v___x_5485_ = lean_array_push(v___x_5483_, v___x_5484_);
v_init_5477_ = v___x_5485_;
v_x_5478_ = v_r_5482_;
goto _start;
}
else
{
return v_init_5477_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_5487_, lean_object* v_x_5488_){
_start:
{
lean_object* v_res_5489_; 
v_res_5489_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5487_, v_x_5488_);
lean_dec(v_x_5488_);
return v_res_5489_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_5490_, lean_object* v_k_5491_){
_start:
{
if (lean_obj_tag(v_t_5490_) == 0)
{
lean_object* v_k_5492_; lean_object* v_v_5493_; lean_object* v_l_5494_; lean_object* v_r_5495_; uint8_t v___x_5496_; 
v_k_5492_ = lean_ctor_get(v_t_5490_, 1);
v_v_5493_ = lean_ctor_get(v_t_5490_, 2);
v_l_5494_ = lean_ctor_get(v_t_5490_, 3);
v_r_5495_ = lean_ctor_get(v_t_5490_, 4);
v___x_5496_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_5491_, v_k_5492_);
switch(v___x_5496_)
{
case 0:
{
v_t_5490_ = v_l_5494_;
goto _start;
}
case 1:
{
lean_object* v___x_5498_; 
lean_inc(v_v_5493_);
v___x_5498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5498_, 0, v_v_5493_);
return v___x_5498_;
}
default: 
{
v_t_5490_ = v_r_5495_;
goto _start;
}
}
}
else
{
lean_object* v___x_5500_; 
v___x_5500_ = lean_box(0);
return v___x_5500_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_5501_, lean_object* v_k_5502_){
_start:
{
lean_object* v_res_5503_; 
v_res_5503_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_5501_, v_k_5502_);
lean_dec_ref(v_k_5502_);
lean_dec(v_t_5501_);
return v_res_5503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_5504_, lean_object* v_as_5505_, size_t v_sz_5506_, size_t v_i_5507_, lean_object* v_b_5508_){
_start:
{
lean_object* v_a_5510_; uint8_t v___x_5514_; 
v___x_5514_ = lean_usize_dec_lt(v_i_5507_, v_sz_5506_);
if (v___x_5514_ == 0)
{
return v_b_5508_;
}
else
{
lean_object* v_a_5515_; lean_object* v_snd_5516_; lean_object* v_snd_5517_; lean_object* v_fst_5518_; lean_object* v___x_5520_; uint8_t v_isShared_5521_; uint8_t v_isSharedCheck_5546_; 
v_a_5515_ = lean_array_uget(v_as_5505_, v_i_5507_);
v_snd_5516_ = lean_ctor_get(v_a_5515_, 1);
lean_inc(v_snd_5516_);
v_snd_5517_ = lean_ctor_get(v_snd_5516_, 1);
lean_inc(v_snd_5517_);
v_fst_5518_ = lean_ctor_get(v_a_5515_, 0);
v_isSharedCheck_5546_ = !lean_is_exclusive(v_a_5515_);
if (v_isSharedCheck_5546_ == 0)
{
lean_object* v_unused_5547_; 
v_unused_5547_ = lean_ctor_get(v_a_5515_, 1);
lean_dec(v_unused_5547_);
v___x_5520_ = v_a_5515_;
v_isShared_5521_ = v_isSharedCheck_5546_;
goto v_resetjp_5519_;
}
else
{
lean_inc(v_fst_5518_);
lean_dec(v_a_5515_);
v___x_5520_ = lean_box(0);
v_isShared_5521_ = v_isSharedCheck_5546_;
goto v_resetjp_5519_;
}
v_resetjp_5519_:
{
lean_object* v_fst_5522_; lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5544_; 
v_fst_5522_ = lean_ctor_get(v_snd_5516_, 0);
v_isSharedCheck_5544_ = !lean_is_exclusive(v_snd_5516_);
if (v_isSharedCheck_5544_ == 0)
{
lean_object* v_unused_5545_; 
v_unused_5545_ = lean_ctor_get(v_snd_5516_, 1);
lean_dec(v_unused_5545_);
v___x_5524_ = v_snd_5516_;
v_isShared_5525_ = v_isSharedCheck_5544_;
goto v_resetjp_5523_;
}
else
{
lean_inc(v_fst_5522_);
lean_dec(v_snd_5516_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5544_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v_fst_5526_; lean_object* v_snd_5527_; lean_object* v___x_5529_; uint8_t v_isShared_5530_; uint8_t v_isSharedCheck_5543_; 
v_fst_5526_ = lean_ctor_get(v_snd_5517_, 0);
v_snd_5527_ = lean_ctor_get(v_snd_5517_, 1);
v_isSharedCheck_5543_ = !lean_is_exclusive(v_snd_5517_);
if (v_isSharedCheck_5543_ == 0)
{
v___x_5529_ = v_snd_5517_;
v_isShared_5530_ = v_isSharedCheck_5543_;
goto v_resetjp_5528_;
}
else
{
lean_inc(v_snd_5527_);
lean_inc(v_fst_5526_);
lean_dec(v_snd_5517_);
v___x_5529_ = lean_box(0);
v_isShared_5530_ = v_isSharedCheck_5543_;
goto v_resetjp_5528_;
}
v_resetjp_5528_:
{
lean_object* v___x_5531_; 
v___x_5531_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_5526_, v_ident_5504_);
lean_dec(v_fst_5526_);
if (lean_obj_tag(v___x_5531_) == 1)
{
lean_object* v_val_5532_; lean_object* v___x_5534_; 
v_val_5532_ = lean_ctor_get(v___x_5531_, 0);
lean_inc(v_val_5532_);
lean_dec_ref_known(v___x_5531_, 1);
if (v_isShared_5530_ == 0)
{
lean_ctor_set(v___x_5529_, 0, v_val_5532_);
v___x_5534_ = v___x_5529_;
goto v_reusejp_5533_;
}
else
{
lean_object* v_reuseFailAlloc_5542_; 
v_reuseFailAlloc_5542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5542_, 0, v_val_5532_);
lean_ctor_set(v_reuseFailAlloc_5542_, 1, v_snd_5527_);
v___x_5534_ = v_reuseFailAlloc_5542_;
goto v_reusejp_5533_;
}
v_reusejp_5533_:
{
lean_object* v___x_5536_; 
if (v_isShared_5525_ == 0)
{
lean_ctor_set(v___x_5524_, 1, v___x_5534_);
lean_ctor_set(v___x_5524_, 0, v_fst_5518_);
v___x_5536_ = v___x_5524_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5541_; 
v_reuseFailAlloc_5541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5541_, 0, v_fst_5518_);
lean_ctor_set(v_reuseFailAlloc_5541_, 1, v___x_5534_);
v___x_5536_ = v_reuseFailAlloc_5541_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
lean_object* v___x_5538_; 
if (v_isShared_5521_ == 0)
{
lean_ctor_set(v___x_5520_, 1, v___x_5536_);
lean_ctor_set(v___x_5520_, 0, v_fst_5522_);
v___x_5538_ = v___x_5520_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_fst_5522_);
lean_ctor_set(v_reuseFailAlloc_5540_, 1, v___x_5536_);
v___x_5538_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_array_push(v_b_5508_, v___x_5538_);
v_a_5510_ = v___x_5539_;
goto v___jp_5509_;
}
}
}
}
else
{
lean_dec(v___x_5531_);
lean_del_object(v___x_5529_);
lean_dec(v_snd_5527_);
lean_del_object(v___x_5524_);
lean_dec(v_fst_5522_);
lean_del_object(v___x_5520_);
lean_dec(v_fst_5518_);
v_a_5510_ = v_b_5508_;
goto v___jp_5509_;
}
}
}
}
}
v___jp_5509_:
{
size_t v___x_5511_; size_t v___x_5512_; 
v___x_5511_ = ((size_t)1ULL);
v___x_5512_ = lean_usize_add(v_i_5507_, v___x_5511_);
v_i_5507_ = v___x_5512_;
v_b_5508_ = v_a_5510_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_5548_, lean_object* v_as_5549_, lean_object* v_sz_5550_, lean_object* v_i_5551_, lean_object* v_b_5552_){
_start:
{
size_t v_sz_boxed_5553_; size_t v_i_boxed_5554_; lean_object* v_res_5555_; 
v_sz_boxed_5553_ = lean_unbox_usize(v_sz_5550_);
lean_dec(v_sz_5550_);
v_i_boxed_5554_ = lean_unbox_usize(v_i_5551_);
lean_dec(v_i_5551_);
v_res_5555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_5548_, v_as_5549_, v_sz_boxed_5553_, v_i_boxed_5554_, v_b_5552_);
lean_dec_ref(v_as_5549_);
lean_dec_ref(v_ident_5548_);
return v_res_5555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_5562_, lean_object* v_ident_5563_){
_start:
{
lean_object* v___y_5565_; 
if (lean_obj_tag(v_ident_5563_) == 0)
{
lean_object* v___x_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; 
v___x_5570_ = l_Lean_Server_References_allRefs(v_self_5562_);
v___x_5571_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_5572_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_5571_, v___x_5570_);
lean_dec(v___x_5570_);
v___y_5565_ = v___x_5572_;
goto v___jp_5564_;
}
else
{
lean_object* v_moduleName_5573_; lean_object* v_identModuleName_5574_; lean_object* v___x_5575_; 
v_moduleName_5573_ = lean_ctor_get(v_ident_5563_, 0);
lean_inc_ref(v_moduleName_5573_);
v_identModuleName_5574_ = l_String_toName(v_moduleName_5573_);
v___x_5575_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5562_, v_identModuleName_5574_);
if (lean_obj_tag(v___x_5575_) == 0)
{
lean_object* v___x_5576_; 
lean_dec(v_identModuleName_5574_);
v___x_5576_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_5565_ = v___x_5576_;
goto v___jp_5564_;
}
else
{
lean_object* v_val_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; 
v_val_5577_ = lean_ctor_get(v___x_5575_, 0);
lean_inc(v_val_5577_);
lean_dec_ref_known(v___x_5575_, 1);
v___x_5578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5578_, 0, v_identModuleName_5574_);
lean_ctor_set(v___x_5578_, 1, v_val_5577_);
v___x_5579_ = lean_unsigned_to_nat(1u);
v___x_5580_ = lean_mk_empty_array_with_capacity(v___x_5579_);
v___x_5581_ = lean_array_push(v___x_5580_, v___x_5578_);
v___y_5565_ = v___x_5581_;
goto v___jp_5564_;
}
}
v___jp_5564_:
{
lean_object* v_result_5566_; size_t v_sz_5567_; size_t v___x_5568_; lean_object* v___x_5569_; 
v_result_5566_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_5567_ = lean_array_size(v___y_5565_);
v___x_5568_ = ((size_t)0ULL);
v___x_5569_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_5563_, v___y_5565_, v_sz_5567_, v___x_5568_, v_result_5566_);
lean_dec_ref(v___y_5565_);
lean_dec_ref(v_ident_5563_);
return v___x_5569_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_5582_, lean_object* v_t_5583_, lean_object* v_k_5584_){
_start:
{
lean_object* v___x_5585_; 
v___x_5585_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_5583_, v_k_5584_);
return v___x_5585_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_5586_, lean_object* v_t_5587_, lean_object* v_k_5588_){
_start:
{
lean_object* v_res_5589_; 
v_res_5589_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_5586_, v_t_5587_, v_k_5588_);
lean_dec_ref(v_k_5588_);
lean_dec(v_t_5587_);
return v_res_5589_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_5590_, lean_object* v_t_5591_){
_start:
{
lean_object* v___x_5592_; 
v___x_5592_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5590_, v_t_5591_);
return v___x_5592_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_5593_, lean_object* v_t_5594_){
_start:
{
lean_object* v_res_5595_; 
v_res_5595_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_5593_, v_t_5594_);
lean_dec(v_t_5594_);
return v_res_5595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_5596_, lean_object* v_module_5597_, lean_object* v_pos_5598_, uint8_t v_includeStop_5599_){
_start:
{
lean_object* v___x_5600_; 
v___x_5600_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5596_, v_module_5597_);
if (lean_obj_tag(v___x_5600_) == 1)
{
lean_object* v_val_5601_; lean_object* v_snd_5602_; lean_object* v_fst_5603_; lean_object* v___x_5604_; 
v_val_5601_ = lean_ctor_get(v___x_5600_, 0);
lean_inc(v_val_5601_);
lean_dec_ref_known(v___x_5600_, 1);
v_snd_5602_ = lean_ctor_get(v_val_5601_, 1);
lean_inc(v_snd_5602_);
lean_dec(v_val_5601_);
v_fst_5603_ = lean_ctor_get(v_snd_5602_, 0);
lean_inc(v_fst_5603_);
lean_dec(v_snd_5602_);
v___x_5604_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_5603_, v_pos_5598_, v_includeStop_5599_);
return v___x_5604_;
}
else
{
lean_object* v___x_5605_; 
lean_dec(v___x_5600_);
v___x_5605_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_5605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_5606_, lean_object* v_module_5607_, lean_object* v_pos_5608_, lean_object* v_includeStop_5609_){
_start:
{
uint8_t v_includeStop_boxed_5610_; lean_object* v_res_5611_; 
v_includeStop_boxed_5610_ = lean_unbox(v_includeStop_5609_);
v_res_5611_ = l_Lean_Server_References_findAt(v_self_5606_, v_module_5607_, v_pos_5608_, v_includeStop_boxed_5610_);
lean_dec_ref(v_pos_5608_);
lean_dec(v_module_5607_);
return v_res_5611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_5612_, lean_object* v_module_5613_, lean_object* v_pos_5614_, uint8_t v_includeStop_5615_){
_start:
{
lean_object* v___x_5616_; 
v___x_5616_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5612_, v_module_5613_);
if (lean_obj_tag(v___x_5616_) == 0)
{
lean_object* v___x_5617_; 
v___x_5617_ = lean_box(0);
return v___x_5617_;
}
else
{
lean_object* v_val_5618_; lean_object* v_snd_5619_; lean_object* v_fst_5620_; lean_object* v___x_5621_; 
v_val_5618_ = lean_ctor_get(v___x_5616_, 0);
lean_inc(v_val_5618_);
lean_dec_ref_known(v___x_5616_, 1);
v_snd_5619_ = lean_ctor_get(v_val_5618_, 1);
lean_inc(v_snd_5619_);
lean_dec(v_val_5618_);
v_fst_5620_ = lean_ctor_get(v_snd_5619_, 0);
lean_inc(v_fst_5620_);
lean_dec(v_snd_5619_);
v___x_5621_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_5620_, v_pos_5614_, v_includeStop_5615_);
lean_dec(v_fst_5620_);
return v___x_5621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_5622_, lean_object* v_module_5623_, lean_object* v_pos_5624_, lean_object* v_includeStop_5625_){
_start:
{
uint8_t v_includeStop_boxed_5626_; lean_object* v_res_5627_; 
v_includeStop_boxed_5626_ = lean_unbox(v_includeStop_5625_);
v_res_5627_ = l_Lean_Server_References_findRange_x3f(v_self_5622_, v_module_5623_, v_pos_5624_, v_includeStop_boxed_5626_);
lean_dec_ref(v_pos_5624_);
lean_dec(v_module_5623_);
return v_res_5627_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_5628_, lean_object* v_k_5629_){
_start:
{
if (lean_obj_tag(v_t_5628_) == 0)
{
lean_object* v_k_5630_; lean_object* v_v_5631_; lean_object* v_l_5632_; lean_object* v_r_5633_; uint8_t v___x_5634_; 
v_k_5630_ = lean_ctor_get(v_t_5628_, 1);
v_v_5631_ = lean_ctor_get(v_t_5628_, 2);
v_l_5632_ = lean_ctor_get(v_t_5628_, 3);
v_r_5633_ = lean_ctor_get(v_t_5628_, 4);
v___x_5634_ = lean_string_compare(v_k_5629_, v_k_5630_);
switch(v___x_5634_)
{
case 0:
{
v_t_5628_ = v_l_5632_;
goto _start;
}
case 1:
{
lean_object* v___x_5636_; 
lean_inc(v_v_5631_);
v___x_5636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5636_, 0, v_v_5631_);
return v___x_5636_;
}
default: 
{
v_t_5628_ = v_r_5633_;
goto _start;
}
}
}
else
{
lean_object* v___x_5638_; 
v___x_5638_ = lean_box(0);
return v___x_5638_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_5639_, lean_object* v_k_5640_){
_start:
{
lean_object* v_res_5641_; 
v_res_5641_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_5639_, v_k_5640_);
lean_dec_ref(v_k_5640_);
lean_dec(v_t_5639_);
return v_res_5641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_5642_, lean_object* v_name_5643_){
_start:
{
lean_object* v___x_5644_; 
v___x_5644_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_5642_, v_name_5643_);
if (lean_obj_tag(v___x_5644_) == 0)
{
lean_object* v___x_5645_; 
lean_dec_ref(v_name_5643_);
v___x_5645_ = lean_box(0);
return v___x_5645_;
}
else
{
lean_object* v_val_5646_; lean_object* v___x_5648_; uint8_t v_isShared_5649_; uint8_t v_isSharedCheck_5656_; 
v_val_5646_ = lean_ctor_get(v___x_5644_, 0);
v_isSharedCheck_5656_ = !lean_is_exclusive(v___x_5644_);
if (v_isSharedCheck_5656_ == 0)
{
v___x_5648_ = v___x_5644_;
v_isShared_5649_ = v_isSharedCheck_5656_;
goto v_resetjp_5647_;
}
else
{
lean_inc(v_val_5646_);
lean_dec(v___x_5644_);
v___x_5648_ = lean_box(0);
v_isShared_5649_ = v_isSharedCheck_5656_;
goto v_resetjp_5647_;
}
v_resetjp_5647_:
{
lean_object* v___x_5650_; lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5654_; 
v___x_5650_ = l_Lean_Lsp_DeclInfo_range(v_val_5646_);
v___x_5651_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_5646_);
lean_dec(v_val_5646_);
v___x_5652_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5652_, 0, v_name_5643_);
lean_ctor_set(v___x_5652_, 1, v___x_5650_);
lean_ctor_set(v___x_5652_, 2, v___x_5651_);
if (v_isShared_5649_ == 0)
{
lean_ctor_set(v___x_5648_, 0, v___x_5652_);
v___x_5654_ = v___x_5648_;
goto v_reusejp_5653_;
}
else
{
lean_object* v_reuseFailAlloc_5655_; 
v_reuseFailAlloc_5655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5655_, 0, v___x_5652_);
v___x_5654_ = v_reuseFailAlloc_5655_;
goto v_reusejp_5653_;
}
v_reusejp_5653_:
{
return v___x_5654_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_5657_, lean_object* v_name_5658_){
_start:
{
lean_object* v_res_5659_; 
v_res_5659_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_5657_, v_name_5658_);
lean_dec(v_ds_5657_);
return v_res_5659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_5660_, lean_object* v_t_5661_, lean_object* v_k_5662_){
_start:
{
lean_object* v___x_5663_; 
v___x_5663_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_5661_, v_k_5662_);
return v___x_5663_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_5664_, lean_object* v_t_5665_, lean_object* v_k_5666_){
_start:
{
lean_object* v_res_5667_; 
v_res_5667_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_5664_, v_t_5665_, v_k_5666_);
lean_dec_ref(v_k_5666_);
lean_dec(v_t_5665_);
return v_res_5667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_5668_, lean_object* v_fst_5669_, lean_object* v_snd_5670_, lean_object* v_as_5671_, size_t v_sz_5672_, size_t v_i_5673_, lean_object* v_b_5674_){
_start:
{
uint8_t v___x_5675_; 
v___x_5675_ = lean_usize_dec_lt(v_i_5673_, v_sz_5672_);
if (v___x_5675_ == 0)
{
lean_dec(v_fst_5669_);
lean_dec_ref(v_fst_5668_);
return v_b_5674_;
}
else
{
lean_object* v_a_5676_; lean_object* v___y_5678_; lean_object* v___x_5686_; 
v_a_5676_ = lean_array_uget_borrowed(v_as_5671_, v_i_5673_);
v___x_5686_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_5676_);
if (lean_obj_tag(v___x_5686_) == 0)
{
lean_object* v___x_5687_; 
v___x_5687_ = lean_box(0);
v___y_5678_ = v___x_5687_;
goto v___jp_5677_;
}
else
{
lean_object* v_val_5688_; lean_object* v___x_5689_; 
v_val_5688_ = lean_ctor_get(v___x_5686_, 0);
lean_inc(v_val_5688_);
lean_dec_ref_known(v___x_5686_, 1);
v___x_5689_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5670_, v_val_5688_);
v___y_5678_ = v___x_5689_;
goto v___jp_5677_;
}
v___jp_5677_:
{
lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; size_t v___x_5683_; size_t v___x_5684_; 
v___x_5679_ = l_Lean_Lsp_RefInfo_Location_range(v_a_5676_);
lean_inc_ref(v_fst_5668_);
v___x_5680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5680_, 0, v_fst_5668_);
lean_ctor_set(v___x_5680_, 1, v___x_5679_);
lean_inc(v_fst_5669_);
v___x_5681_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5681_, 0, v___x_5680_);
lean_ctor_set(v___x_5681_, 1, v_fst_5669_);
lean_ctor_set(v___x_5681_, 2, v___y_5678_);
v___x_5682_ = lean_array_push(v_b_5674_, v___x_5681_);
v___x_5683_ = ((size_t)1ULL);
v___x_5684_ = lean_usize_add(v_i_5673_, v___x_5683_);
v_i_5673_ = v___x_5684_;
v_b_5674_ = v___x_5682_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_5690_, lean_object* v_fst_5691_, lean_object* v_snd_5692_, lean_object* v_as_5693_, lean_object* v_sz_5694_, lean_object* v_i_5695_, lean_object* v_b_5696_){
_start:
{
size_t v_sz_boxed_5697_; size_t v_i_boxed_5698_; lean_object* v_res_5699_; 
v_sz_boxed_5697_ = lean_unbox_usize(v_sz_5694_);
lean_dec(v_sz_5694_);
v_i_boxed_5698_ = lean_unbox_usize(v_i_5695_);
lean_dec(v_i_5695_);
v_res_5699_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_5690_, v_fst_5691_, v_snd_5692_, v_as_5693_, v_sz_boxed_5697_, v_i_boxed_5698_, v_b_5696_);
lean_dec_ref(v_as_5693_);
lean_dec(v_snd_5692_);
return v_res_5699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_5700_, lean_object* v_as_5701_, size_t v_sz_5702_, size_t v_i_5703_, lean_object* v_b_5704_){
_start:
{
uint8_t v___x_5705_; 
v___x_5705_ = lean_usize_dec_lt(v_i_5703_, v_sz_5702_);
if (v___x_5705_ == 0)
{
return v_b_5704_;
}
else
{
lean_object* v_a_5706_; lean_object* v_snd_5707_; lean_object* v_snd_5708_; lean_object* v_fst_5709_; lean_object* v_fst_5710_; lean_object* v_fst_5711_; lean_object* v_snd_5712_; lean_object* v___x_5714_; uint8_t v_isShared_5715_; uint8_t v_isSharedCheck_5739_; 
v_a_5706_ = lean_array_uget_borrowed(v_as_5701_, v_i_5703_);
v_snd_5707_ = lean_ctor_get(v_a_5706_, 1);
v_snd_5708_ = lean_ctor_get(v_snd_5707_, 1);
lean_inc(v_snd_5708_);
v_fst_5709_ = lean_ctor_get(v_a_5706_, 0);
v_fst_5710_ = lean_ctor_get(v_snd_5707_, 0);
v_fst_5711_ = lean_ctor_get(v_snd_5708_, 0);
v_snd_5712_ = lean_ctor_get(v_snd_5708_, 1);
v_isSharedCheck_5739_ = !lean_is_exclusive(v_snd_5708_);
if (v_isSharedCheck_5739_ == 0)
{
v___x_5714_ = v_snd_5708_;
v_isShared_5715_ = v_isSharedCheck_5739_;
goto v_resetjp_5713_;
}
else
{
lean_inc(v_snd_5712_);
lean_inc(v_fst_5711_);
lean_dec(v_snd_5708_);
v___x_5714_ = lean_box(0);
v_isShared_5715_ = v_isSharedCheck_5739_;
goto v_resetjp_5713_;
}
v_resetjp_5713_:
{
lean_object* v_result_5717_; 
if (v_includeDefinition_5700_ == 0)
{
lean_del_object(v___x_5714_);
v_result_5717_ = v_b_5704_;
goto v___jp_5716_;
}
else
{
lean_object* v_definition_x3f_5725_; 
v_definition_x3f_5725_ = lean_ctor_get(v_fst_5711_, 0);
if (lean_obj_tag(v_definition_x3f_5725_) == 1)
{
lean_object* v_val_5726_; lean_object* v___y_5728_; lean_object* v___x_5735_; 
v_val_5726_ = lean_ctor_get(v_definition_x3f_5725_, 0);
v___x_5735_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_5726_);
if (lean_obj_tag(v___x_5735_) == 0)
{
lean_object* v___x_5736_; 
v___x_5736_ = lean_box(0);
v___y_5728_ = v___x_5736_;
goto v___jp_5727_;
}
else
{
lean_object* v_val_5737_; lean_object* v___x_5738_; 
v_val_5737_ = lean_ctor_get(v___x_5735_, 0);
lean_inc(v_val_5737_);
lean_dec_ref_known(v___x_5735_, 1);
v___x_5738_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5712_, v_val_5737_);
v___y_5728_ = v___x_5738_;
goto v___jp_5727_;
}
v___jp_5727_:
{
lean_object* v___x_5729_; lean_object* v___x_5731_; 
v___x_5729_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5726_);
lean_inc(v_fst_5709_);
if (v_isShared_5715_ == 0)
{
lean_ctor_set(v___x_5714_, 1, v___x_5729_);
lean_ctor_set(v___x_5714_, 0, v_fst_5709_);
v___x_5731_ = v___x_5714_;
goto v_reusejp_5730_;
}
else
{
lean_object* v_reuseFailAlloc_5734_; 
v_reuseFailAlloc_5734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5734_, 0, v_fst_5709_);
lean_ctor_set(v_reuseFailAlloc_5734_, 1, v___x_5729_);
v___x_5731_ = v_reuseFailAlloc_5734_;
goto v_reusejp_5730_;
}
v_reusejp_5730_:
{
lean_object* v___x_5732_; lean_object* v___x_5733_; 
lean_inc(v_fst_5710_);
v___x_5732_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5732_, 0, v___x_5731_);
lean_ctor_set(v___x_5732_, 1, v_fst_5710_);
lean_ctor_set(v___x_5732_, 2, v___y_5728_);
v___x_5733_ = lean_array_push(v_b_5704_, v___x_5732_);
v_result_5717_ = v___x_5733_;
goto v___jp_5716_;
}
}
}
else
{
lean_del_object(v___x_5714_);
v_result_5717_ = v_b_5704_;
goto v___jp_5716_;
}
}
v___jp_5716_:
{
lean_object* v_usages_5718_; size_t v_sz_5719_; size_t v___x_5720_; lean_object* v___x_5721_; size_t v___x_5722_; size_t v___x_5723_; 
v_usages_5718_ = lean_ctor_get(v_fst_5711_, 1);
lean_inc_ref(v_usages_5718_);
lean_dec(v_fst_5711_);
v_sz_5719_ = lean_array_size(v_usages_5718_);
v___x_5720_ = ((size_t)0ULL);
lean_inc(v_fst_5710_);
lean_inc(v_fst_5709_);
v___x_5721_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_5709_, v_fst_5710_, v_snd_5712_, v_usages_5718_, v_sz_5719_, v___x_5720_, v_result_5717_);
lean_dec_ref(v_usages_5718_);
lean_dec(v_snd_5712_);
v___x_5722_ = ((size_t)1ULL);
v___x_5723_ = lean_usize_add(v_i_5703_, v___x_5722_);
v_i_5703_ = v___x_5723_;
v_b_5704_ = v___x_5721_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_5740_, lean_object* v_as_5741_, lean_object* v_sz_5742_, lean_object* v_i_5743_, lean_object* v_b_5744_){
_start:
{
uint8_t v_includeDefinition_boxed_5745_; size_t v_sz_boxed_5746_; size_t v_i_boxed_5747_; lean_object* v_res_5748_; 
v_includeDefinition_boxed_5745_ = lean_unbox(v_includeDefinition_5740_);
v_sz_boxed_5746_ = lean_unbox_usize(v_sz_5742_);
lean_dec(v_sz_5742_);
v_i_boxed_5747_ = lean_unbox_usize(v_i_5743_);
lean_dec(v_i_5743_);
v_res_5748_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_5745_, v_as_5741_, v_sz_boxed_5746_, v_i_boxed_5747_, v_b_5744_);
lean_dec_ref(v_as_5741_);
return v_res_5748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_5751_, lean_object* v_ident_5752_, uint8_t v_includeDefinition_5753_){
_start:
{
lean_object* v_result_5754_; lean_object* v___x_5755_; size_t v_sz_5756_; size_t v___x_5757_; lean_object* v___x_5758_; 
v_result_5754_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_5755_ = l_Lean_Server_References_allRefsFor(v_self_5751_, v_ident_5752_);
v_sz_5756_ = lean_array_size(v___x_5755_);
v___x_5757_ = ((size_t)0ULL);
v___x_5758_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_5753_, v___x_5755_, v_sz_5756_, v___x_5757_, v_result_5754_);
lean_dec_ref(v___x_5755_);
return v___x_5758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_5759_, lean_object* v_ident_5760_, lean_object* v_includeDefinition_5761_){
_start:
{
uint8_t v_includeDefinition_boxed_5762_; lean_object* v_res_5763_; 
v_includeDefinition_boxed_5762_ = lean_unbox(v_includeDefinition_5761_);
v_res_5763_ = l_Lean_Server_References_referringTo(v_self_5759_, v_ident_5760_, v_includeDefinition_boxed_5762_);
return v_res_5763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_5767_, size_t v_sz_5768_, size_t v_i_5769_, lean_object* v_b_5770_){
_start:
{
uint8_t v___x_5771_; 
v___x_5771_ = lean_usize_dec_lt(v_i_5769_, v_sz_5768_);
if (v___x_5771_ == 0)
{
lean_inc_ref(v_b_5770_);
return v_b_5770_;
}
else
{
lean_object* v_a_5772_; lean_object* v_snd_5773_; lean_object* v_snd_5774_; lean_object* v_fst_5775_; lean_object* v_fst_5776_; lean_object* v_fst_5777_; lean_object* v_snd_5778_; lean_object* v___x_5780_; uint8_t v_isShared_5781_; uint8_t v_isSharedCheck_5816_; 
v_a_5772_ = lean_array_uget_borrowed(v_as_5767_, v_i_5769_);
v_snd_5773_ = lean_ctor_get(v_a_5772_, 1);
v_snd_5774_ = lean_ctor_get(v_snd_5773_, 1);
lean_inc(v_snd_5774_);
v_fst_5775_ = lean_ctor_get(v_snd_5774_, 0);
lean_inc(v_fst_5775_);
v_fst_5776_ = lean_ctor_get(v_a_5772_, 0);
v_fst_5777_ = lean_ctor_get(v_snd_5773_, 0);
v_snd_5778_ = lean_ctor_get(v_snd_5774_, 1);
v_isSharedCheck_5816_ = !lean_is_exclusive(v_snd_5774_);
if (v_isSharedCheck_5816_ == 0)
{
lean_object* v_unused_5817_; 
v_unused_5817_ = lean_ctor_get(v_snd_5774_, 0);
lean_dec(v_unused_5817_);
v___x_5780_ = v_snd_5774_;
v_isShared_5781_ = v_isSharedCheck_5816_;
goto v_resetjp_5779_;
}
else
{
lean_inc(v_snd_5778_);
lean_dec(v_snd_5774_);
v___x_5780_ = lean_box(0);
v_isShared_5781_ = v_isSharedCheck_5816_;
goto v_resetjp_5779_;
}
v_resetjp_5779_:
{
lean_object* v_definition_x3f_5782_; lean_object* v___x_5784_; uint8_t v_isShared_5785_; uint8_t v_isSharedCheck_5814_; 
v_definition_x3f_5782_ = lean_ctor_get(v_fst_5775_, 0);
v_isSharedCheck_5814_ = !lean_is_exclusive(v_fst_5775_);
if (v_isSharedCheck_5814_ == 0)
{
lean_object* v_unused_5815_; 
v_unused_5815_ = lean_ctor_get(v_fst_5775_, 1);
lean_dec(v_unused_5815_);
v___x_5784_ = v_fst_5775_;
v_isShared_5785_ = v_isSharedCheck_5814_;
goto v_resetjp_5783_;
}
else
{
lean_inc(v_definition_x3f_5782_);
lean_dec(v_fst_5775_);
v___x_5784_ = lean_box(0);
v_isShared_5785_ = v_isSharedCheck_5814_;
goto v_resetjp_5783_;
}
v_resetjp_5783_:
{
lean_object* v___x_5786_; 
v___x_5786_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_5782_) == 1)
{
lean_object* v_val_5787_; lean_object* v___x_5789_; uint8_t v_isShared_5790_; uint8_t v_isSharedCheck_5809_; 
v_val_5787_ = lean_ctor_get(v_definition_x3f_5782_, 0);
v_isSharedCheck_5809_ = !lean_is_exclusive(v_definition_x3f_5782_);
if (v_isSharedCheck_5809_ == 0)
{
v___x_5789_ = v_definition_x3f_5782_;
v_isShared_5790_ = v_isSharedCheck_5809_;
goto v_resetjp_5788_;
}
else
{
lean_inc(v_val_5787_);
lean_dec(v_definition_x3f_5782_);
v___x_5789_ = lean_box(0);
v_isShared_5790_ = v_isSharedCheck_5809_;
goto v_resetjp_5788_;
}
v_resetjp_5788_:
{
lean_object* v___y_5792_; lean_object* v___x_5805_; 
v___x_5805_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_5787_);
if (lean_obj_tag(v___x_5805_) == 0)
{
lean_object* v___x_5806_; 
lean_dec(v_snd_5778_);
v___x_5806_ = lean_box(0);
v___y_5792_ = v___x_5806_;
goto v___jp_5791_;
}
else
{
lean_object* v_val_5807_; lean_object* v___x_5808_; 
v_val_5807_ = lean_ctor_get(v___x_5805_, 0);
lean_inc(v_val_5807_);
lean_dec_ref_known(v___x_5805_, 1);
v___x_5808_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5778_, v_val_5807_);
lean_dec(v_snd_5778_);
v___y_5792_ = v___x_5808_;
goto v___jp_5791_;
}
v___jp_5791_:
{
lean_object* v___x_5793_; lean_object* v___x_5795_; 
v___x_5793_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5787_);
lean_dec(v_val_5787_);
lean_inc(v_fst_5776_);
if (v_isShared_5785_ == 0)
{
lean_ctor_set(v___x_5784_, 1, v___x_5793_);
lean_ctor_set(v___x_5784_, 0, v_fst_5776_);
v___x_5795_ = v___x_5784_;
goto v_reusejp_5794_;
}
else
{
lean_object* v_reuseFailAlloc_5804_; 
v_reuseFailAlloc_5804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5804_, 0, v_fst_5776_);
lean_ctor_set(v_reuseFailAlloc_5804_, 1, v___x_5793_);
v___x_5795_ = v_reuseFailAlloc_5804_;
goto v_reusejp_5794_;
}
v_reusejp_5794_:
{
lean_object* v___x_5796_; lean_object* v___x_5798_; 
lean_inc(v_fst_5777_);
v___x_5796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5796_, 0, v___x_5795_);
lean_ctor_set(v___x_5796_, 1, v_fst_5777_);
lean_ctor_set(v___x_5796_, 2, v___y_5792_);
if (v_isShared_5790_ == 0)
{
lean_ctor_set(v___x_5789_, 0, v___x_5796_);
v___x_5798_ = v___x_5789_;
goto v_reusejp_5797_;
}
else
{
lean_object* v_reuseFailAlloc_5803_; 
v_reuseFailAlloc_5803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5803_, 0, v___x_5796_);
v___x_5798_ = v_reuseFailAlloc_5803_;
goto v_reusejp_5797_;
}
v_reusejp_5797_:
{
lean_object* v___x_5799_; lean_object* v___x_5801_; 
v___x_5799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5799_, 0, v___x_5798_);
if (v_isShared_5781_ == 0)
{
lean_ctor_set(v___x_5780_, 1, v___x_5786_);
lean_ctor_set(v___x_5780_, 0, v___x_5799_);
v___x_5801_ = v___x_5780_;
goto v_reusejp_5800_;
}
else
{
lean_object* v_reuseFailAlloc_5802_; 
v_reuseFailAlloc_5802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5802_, 0, v___x_5799_);
lean_ctor_set(v_reuseFailAlloc_5802_, 1, v___x_5786_);
v___x_5801_ = v_reuseFailAlloc_5802_;
goto v_reusejp_5800_;
}
v_reusejp_5800_:
{
return v___x_5801_;
}
}
}
}
}
}
else
{
lean_object* v___x_5810_; size_t v___x_5811_; size_t v___x_5812_; 
lean_del_object(v___x_5784_);
lean_dec(v_definition_x3f_5782_);
lean_del_object(v___x_5780_);
lean_dec(v_snd_5778_);
v___x_5810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_5811_ = ((size_t)1ULL);
v___x_5812_ = lean_usize_add(v_i_5769_, v___x_5811_);
v_i_5769_ = v___x_5812_;
v_b_5770_ = v___x_5810_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_5818_, lean_object* v_sz_5819_, lean_object* v_i_5820_, lean_object* v_b_5821_){
_start:
{
size_t v_sz_boxed_5822_; size_t v_i_boxed_5823_; lean_object* v_res_5824_; 
v_sz_boxed_5822_ = lean_unbox_usize(v_sz_5819_);
lean_dec(v_sz_5819_);
v_i_boxed_5823_ = lean_unbox_usize(v_i_5820_);
lean_dec(v_i_5820_);
v_res_5824_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_5818_, v_sz_boxed_5822_, v_i_boxed_5823_, v_b_5821_);
lean_dec_ref(v_b_5821_);
lean_dec_ref(v_as_5818_);
return v_res_5824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_5825_, lean_object* v_ident_5826_){
_start:
{
lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; size_t v_sz_5830_; size_t v___x_5831_; lean_object* v___x_5832_; lean_object* v_fst_5833_; 
v___x_5827_ = l_Lean_Server_References_allRefsFor(v_self_5825_, v_ident_5826_);
v___x_5828_ = lean_box(0);
v___x_5829_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_5830_ = lean_array_size(v___x_5827_);
v___x_5831_ = ((size_t)0ULL);
v___x_5832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_5827_, v_sz_5830_, v___x_5831_, v___x_5829_);
lean_dec_ref(v___x_5827_);
v_fst_5833_ = lean_ctor_get(v___x_5832_, 0);
lean_inc(v_fst_5833_);
lean_dec_ref(v___x_5832_);
if (lean_obj_tag(v_fst_5833_) == 0)
{
return v___x_5828_;
}
else
{
lean_object* v_val_5834_; 
v_val_5834_ = lean_ctor_get(v_fst_5833_, 0);
lean_inc(v_val_5834_);
lean_dec_ref_known(v_fst_5833_, 1);
return v_val_5834_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_5835_, lean_object* v_a_5836_, lean_object* v_fst_5837_, lean_object* v_init_5838_, lean_object* v_x_5839_){
_start:
{
if (lean_obj_tag(v_x_5839_) == 0)
{
lean_object* v_k_5841_; lean_object* v_v_5842_; lean_object* v_l_5843_; lean_object* v_r_5844_; lean_object* v___x_5845_; 
v_k_5841_ = lean_ctor_get(v_x_5839_, 1);
lean_inc(v_k_5841_);
v_v_5842_ = lean_ctor_get(v_x_5839_, 2);
lean_inc(v_v_5842_);
v_l_5843_ = lean_ctor_get(v_x_5839_, 3);
lean_inc(v_l_5843_);
v_r_5844_ = lean_ctor_get(v_x_5839_, 4);
lean_inc(v_r_5844_);
lean_dec_ref_known(v_x_5839_, 5);
lean_inc_ref(v_fst_5837_);
lean_inc(v_a_5836_);
lean_inc_ref(v_filterMapIdent_5835_);
v___x_5845_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5835_, v_a_5836_, v_fst_5837_, v_init_5838_, v_l_5843_);
if (lean_obj_tag(v_k_5841_) == 0)
{
lean_object* v_definition_x3f_5846_; 
v_definition_x3f_5846_ = lean_ctor_get(v_v_5842_, 0);
lean_inc(v_definition_x3f_5846_);
lean_dec(v_v_5842_);
if (lean_obj_tag(v_definition_x3f_5846_) == 1)
{
lean_object* v_a_5847_; lean_object* v_identName_5848_; lean_object* v_val_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; 
v_a_5847_ = lean_ctor_get(v___x_5845_, 0);
lean_inc(v_a_5847_);
lean_dec_ref(v___x_5845_);
v_identName_5848_ = lean_ctor_get(v_k_5841_, 1);
lean_inc_ref(v_identName_5848_);
lean_dec_ref_known(v_k_5841_, 2);
v_val_5849_ = lean_ctor_get(v_definition_x3f_5846_, 0);
lean_inc(v_val_5849_);
lean_dec_ref_known(v_definition_x3f_5846_, 1);
v___x_5850_ = l_String_toName(v_identName_5848_);
lean_inc_ref(v_filterMapIdent_5835_);
v___x_5851_ = lean_apply_1(v_filterMapIdent_5835_, v___x_5850_);
if (lean_obj_tag(v___x_5851_) == 1)
{
lean_object* v_val_5852_; lean_object* v___x_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; 
v_val_5852_ = lean_ctor_get(v___x_5851_, 0);
lean_inc(v_val_5852_);
lean_dec_ref_known(v___x_5851_, 1);
v___x_5853_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5849_);
lean_dec(v_val_5849_);
lean_inc_ref(v_fst_5837_);
lean_inc(v_a_5836_);
v___x_5854_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5854_, 0, v_a_5836_);
lean_ctor_set(v___x_5854_, 1, v_fst_5837_);
lean_ctor_set(v___x_5854_, 2, v_val_5852_);
lean_ctor_set(v___x_5854_, 3, v___x_5853_);
v___x_5855_ = lean_array_push(v_a_5847_, v___x_5854_);
v_init_5838_ = v___x_5855_;
v_x_5839_ = v_r_5844_;
goto _start;
}
else
{
lean_dec(v___x_5851_);
lean_dec(v_val_5849_);
v_init_5838_ = v_a_5847_;
v_x_5839_ = v_r_5844_;
goto _start;
}
}
else
{
lean_object* v_a_5858_; 
lean_dec(v_definition_x3f_5846_);
lean_dec_ref_known(v_k_5841_, 2);
v_a_5858_ = lean_ctor_get(v___x_5845_, 0);
lean_inc(v_a_5858_);
lean_dec_ref(v___x_5845_);
v_init_5838_ = v_a_5858_;
v_x_5839_ = v_r_5844_;
goto _start;
}
}
else
{
lean_object* v_a_5860_; 
lean_dec(v_v_5842_);
lean_dec(v_k_5841_);
v_a_5860_ = lean_ctor_get(v___x_5845_, 0);
lean_inc(v_a_5860_);
lean_dec_ref(v___x_5845_);
v_init_5838_ = v_a_5860_;
v_x_5839_ = v_r_5844_;
goto _start;
}
}
else
{
lean_object* v___x_5862_; 
lean_dec_ref(v_fst_5837_);
lean_dec(v_a_5836_);
lean_dec_ref(v_filterMapIdent_5835_);
v___x_5862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5862_, 0, v_init_5838_);
return v___x_5862_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_5863_, lean_object* v_a_5864_, lean_object* v_fst_5865_, lean_object* v_init_5866_, lean_object* v_x_5867_, lean_object* v___y_5868_){
_start:
{
lean_object* v_res_5869_; 
v_res_5869_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5863_, v_a_5864_, v_fst_5865_, v_init_5866_, v_x_5867_);
return v_res_5869_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_5870_, lean_object* v_cancelTk_x3f_5871_, lean_object* v_init_5872_, lean_object* v_x_5873_){
_start:
{
lean_object* v_d_5876_; 
if (lean_obj_tag(v_x_5873_) == 0)
{
lean_object* v_k_5878_; lean_object* v_v_5879_; lean_object* v_l_5880_; lean_object* v_r_5881_; lean_object* v___x_5882_; lean_object* v_val_5884_; lean_object* v___x_5887_; 
v_k_5878_ = lean_ctor_get(v_x_5873_, 1);
lean_inc(v_k_5878_);
v_v_5879_ = lean_ctor_get(v_x_5873_, 2);
lean_inc(v_v_5879_);
v_l_5880_ = lean_ctor_get(v_x_5873_, 3);
lean_inc(v_l_5880_);
v_r_5881_ = lean_ctor_get(v_x_5873_, 4);
lean_inc(v_r_5881_);
lean_dec_ref_known(v_x_5873_, 5);
v___x_5882_ = lean_box(0);
lean_inc(v_cancelTk_x3f_5871_);
lean_inc_ref(v_filterMapIdent_5870_);
v___x_5887_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5870_, v_cancelTk_x3f_5871_, v_init_5872_, v_l_5880_);
if (lean_obj_tag(v___x_5887_) == 0)
{
lean_object* v_a_5888_; 
lean_dec(v_r_5881_);
lean_dec(v_v_5879_);
lean_dec(v_k_5878_);
lean_dec(v_cancelTk_x3f_5871_);
lean_dec_ref(v_filterMapIdent_5870_);
v_a_5888_ = lean_ctor_get(v___x_5887_, 0);
lean_inc(v_a_5888_);
lean_dec_ref_known(v___x_5887_, 1);
v_d_5876_ = v_a_5888_;
goto v___jp_5875_;
}
else
{
lean_object* v_snd_5889_; lean_object* v_a_5890_; lean_object* v_fst_5891_; lean_object* v_fst_5892_; lean_object* v_snd_5893_; lean_object* v___x_5895_; uint8_t v_isShared_5896_; uint8_t v_isSharedCheck_5913_; 
v_snd_5889_ = lean_ctor_get(v_v_5879_, 1);
lean_inc(v_snd_5889_);
v_a_5890_ = lean_ctor_get(v___x_5887_, 0);
lean_inc(v_a_5890_);
lean_dec_ref_known(v___x_5887_, 1);
v_fst_5891_ = lean_ctor_get(v_v_5879_, 0);
lean_inc(v_fst_5891_);
lean_dec(v_v_5879_);
v_fst_5892_ = lean_ctor_get(v_snd_5889_, 0);
lean_inc(v_fst_5892_);
lean_dec(v_snd_5889_);
v_snd_5893_ = lean_ctor_get(v_a_5890_, 1);
v_isSharedCheck_5913_ = !lean_is_exclusive(v_a_5890_);
if (v_isSharedCheck_5913_ == 0)
{
lean_object* v_unused_5914_; 
v_unused_5914_ = lean_ctor_get(v_a_5890_, 0);
lean_dec(v_unused_5914_);
v___x_5895_ = v_a_5890_;
v_isShared_5896_ = v_isSharedCheck_5913_;
goto v_resetjp_5894_;
}
else
{
lean_inc(v_snd_5893_);
lean_dec(v_a_5890_);
v___x_5895_ = lean_box(0);
v_isShared_5896_ = v_isSharedCheck_5913_;
goto v_resetjp_5894_;
}
v_resetjp_5894_:
{
if (lean_obj_tag(v_cancelTk_x3f_5871_) == 1)
{
lean_object* v_val_5900_; uint8_t v___x_5901_; 
v_val_5900_ = lean_ctor_get(v_cancelTk_x3f_5871_, 0);
v___x_5901_ = l_IO_CancelToken_isSet(v_val_5900_);
if (v___x_5901_ == 0)
{
lean_del_object(v___x_5895_);
goto v___jp_5897_;
}
else
{
lean_object* v___x_5903_; uint8_t v_isShared_5904_; uint8_t v_isSharedCheck_5911_; 
lean_dec(v_fst_5892_);
lean_dec(v_fst_5891_);
lean_dec(v_r_5881_);
lean_dec(v_k_5878_);
lean_dec_ref(v_filterMapIdent_5870_);
v_isSharedCheck_5911_ = !lean_is_exclusive(v_cancelTk_x3f_5871_);
if (v_isSharedCheck_5911_ == 0)
{
lean_object* v_unused_5912_; 
v_unused_5912_ = lean_ctor_get(v_cancelTk_x3f_5871_, 0);
lean_dec(v_unused_5912_);
v___x_5903_ = v_cancelTk_x3f_5871_;
v_isShared_5904_ = v_isSharedCheck_5911_;
goto v_resetjp_5902_;
}
else
{
lean_dec(v_cancelTk_x3f_5871_);
v___x_5903_ = lean_box(0);
v_isShared_5904_ = v_isSharedCheck_5911_;
goto v_resetjp_5902_;
}
v_resetjp_5902_:
{
lean_object* v___x_5906_; 
lean_inc(v_snd_5893_);
if (v_isShared_5904_ == 0)
{
lean_ctor_set(v___x_5903_, 0, v_snd_5893_);
v___x_5906_ = v___x_5903_;
goto v_reusejp_5905_;
}
else
{
lean_object* v_reuseFailAlloc_5910_; 
v_reuseFailAlloc_5910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5910_, 0, v_snd_5893_);
v___x_5906_ = v_reuseFailAlloc_5910_;
goto v_reusejp_5905_;
}
v_reusejp_5905_:
{
lean_object* v___x_5908_; 
if (v_isShared_5896_ == 0)
{
lean_ctor_set(v___x_5895_, 0, v___x_5906_);
v___x_5908_ = v___x_5895_;
goto v_reusejp_5907_;
}
else
{
lean_object* v_reuseFailAlloc_5909_; 
v_reuseFailAlloc_5909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5909_, 0, v___x_5906_);
lean_ctor_set(v_reuseFailAlloc_5909_, 1, v_snd_5893_);
v___x_5908_ = v_reuseFailAlloc_5909_;
goto v_reusejp_5907_;
}
v_reusejp_5907_:
{
v_d_5876_ = v___x_5908_;
goto v___jp_5875_;
}
}
}
}
}
else
{
lean_del_object(v___x_5895_);
goto v___jp_5897_;
}
v___jp_5897_:
{
lean_object* v___x_5898_; lean_object* v_a_5899_; 
lean_inc_ref(v_filterMapIdent_5870_);
v___x_5898_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5870_, v_k_5878_, v_fst_5891_, v_snd_5893_, v_fst_5892_);
v_a_5899_ = lean_ctor_get(v___x_5898_, 0);
lean_inc(v_a_5899_);
lean_dec_ref(v___x_5898_);
v_val_5884_ = v_a_5899_;
goto v___jp_5883_;
}
}
}
v___jp_5883_:
{
lean_object* v___x_5885_; 
v___x_5885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5885_, 0, v___x_5882_);
lean_ctor_set(v___x_5885_, 1, v_val_5884_);
v_init_5872_ = v___x_5885_;
v_x_5873_ = v_r_5881_;
goto _start;
}
}
else
{
lean_object* v___x_5915_; 
lean_dec(v_cancelTk_x3f_5871_);
lean_dec_ref(v_filterMapIdent_5870_);
v___x_5915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5915_, 0, v_init_5872_);
return v___x_5915_;
}
v___jp_5875_:
{
lean_object* v___x_5877_; 
v___x_5877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5877_, 0, v_d_5876_);
return v___x_5877_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_5916_, lean_object* v_cancelTk_x3f_5917_, lean_object* v_init_5918_, lean_object* v_x_5919_, lean_object* v___y_5920_){
_start:
{
lean_object* v_res_5921_; 
v_res_5921_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5916_, v_cancelTk_x3f_5917_, v_init_5918_, v_x_5919_);
return v_res_5921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_5927_, lean_object* v_filterMapIdent_5928_, lean_object* v_cancelTk_x3f_5929_){
_start:
{
lean_object* v_val_5932_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v_a_5939_; 
v___x_5936_ = l_Lean_Server_References_allRefs(v_self_5927_);
v___x_5937_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_5938_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5928_, v_cancelTk_x3f_5929_, v___x_5937_, v___x_5936_);
v_a_5939_ = lean_ctor_get(v___x_5938_, 0);
lean_inc(v_a_5939_);
lean_dec_ref(v___x_5938_);
v_val_5932_ = v_a_5939_;
goto v___jp_5931_;
v___jp_5931_:
{
lean_object* v_fst_5933_; 
v_fst_5933_ = lean_ctor_get(v_val_5932_, 0);
if (lean_obj_tag(v_fst_5933_) == 0)
{
lean_object* v_snd_5934_; 
v_snd_5934_ = lean_ctor_get(v_val_5932_, 1);
lean_inc(v_snd_5934_);
lean_dec_ref(v_val_5932_);
return v_snd_5934_;
}
else
{
lean_object* v_val_5935_; 
lean_inc_ref(v_fst_5933_);
lean_dec_ref(v_val_5932_);
v_val_5935_ = lean_ctor_get(v_fst_5933_, 0);
lean_inc(v_val_5935_);
lean_dec_ref_known(v_fst_5933_, 1);
return v_val_5935_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_5940_, lean_object* v_filterMapIdent_5941_, lean_object* v_cancelTk_x3f_5942_, lean_object* v_a_5943_){
_start:
{
lean_object* v_res_5944_; 
v_res_5944_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_5940_, v_filterMapIdent_5941_, v_cancelTk_x3f_5942_);
return v_res_5944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_5945_, lean_object* v_self_5946_, lean_object* v_filterMapIdent_5947_, lean_object* v_cancelTk_x3f_5948_){
_start:
{
lean_object* v___x_5950_; 
v___x_5950_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_5946_, v_filterMapIdent_5947_, v_cancelTk_x3f_5948_);
return v___x_5950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_5951_, lean_object* v_self_5952_, lean_object* v_filterMapIdent_5953_, lean_object* v_cancelTk_x3f_5954_, lean_object* v_a_5955_){
_start:
{
lean_object* v_res_5956_; 
v_res_5956_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_5951_, v_self_5952_, v_filterMapIdent_5953_, v_cancelTk_x3f_5954_);
return v_res_5956_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_5957_, lean_object* v_filterMapIdent_5958_, lean_object* v_a_5959_, lean_object* v_fst_5960_, lean_object* v_init_5961_, lean_object* v_x_5962_){
_start:
{
lean_object* v___x_5964_; 
v___x_5964_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5958_, v_a_5959_, v_fst_5960_, v_init_5961_, v_x_5962_);
return v___x_5964_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_5965_, lean_object* v_filterMapIdent_5966_, lean_object* v_a_5967_, lean_object* v_fst_5968_, lean_object* v_init_5969_, lean_object* v_x_5970_, lean_object* v___y_5971_){
_start:
{
lean_object* v_res_5972_; 
v_res_5972_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_5965_, v_filterMapIdent_5966_, v_a_5967_, v_fst_5968_, v_init_5969_, v_x_5970_);
return v_res_5972_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_5973_, lean_object* v_filterMapIdent_5974_, lean_object* v_cancelTk_x3f_5975_, lean_object* v_init_5976_, lean_object* v_x_5977_){
_start:
{
lean_object* v___x_5979_; 
v___x_5979_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5974_, v_cancelTk_x3f_5975_, v_init_5976_, v_x_5977_);
return v___x_5979_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_5980_, lean_object* v_filterMapIdent_5981_, lean_object* v_cancelTk_x3f_5982_, lean_object* v_init_5983_, lean_object* v_x_5984_, lean_object* v___y_5985_){
_start:
{
lean_object* v_res_5986_; 
v_res_5986_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_5980_, v_filterMapIdent_5981_, v_cancelTk_x3f_5982_, v_init_5983_, v_x_5984_);
return v_res_5986_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_5987_){
_start:
{
lean_object* v___x_5988_; lean_object* v___x_5989_; 
v___x_5988_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_5989_ = lean_panic_fn_borrowed(v___x_5988_, v_msg_5987_);
return v___x_5989_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; 
v___x_5993_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_5994_ = lean_unsigned_to_nat(14u);
v___x_5995_ = lean_unsigned_to_nat(22u);
v___x_5996_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_5997_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_5998_ = l_mkPanicMessageWithDecl(v___x_5997_, v___x_5996_, v___x_5995_, v___x_5994_, v___x_5993_);
return v___x_5998_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_5999_, lean_object* v_init_6000_, lean_object* v_x_6001_){
_start:
{
if (lean_obj_tag(v_x_6001_) == 0)
{
lean_object* v_k_6002_; lean_object* v_v_6003_; lean_object* v_l_6004_; lean_object* v_r_6005_; lean_object* v___x_6006_; lean_object* v_a_6007_; lean_object* v_fst_6008_; lean_object* v_snd_6009_; lean_object* v___y_6011_; lean_object* v_index_6026_; lean_object* v___x_6027_; 
v_k_6002_ = lean_ctor_get(v_x_6001_, 1);
v_v_6003_ = lean_ctor_get(v_x_6001_, 2);
v_l_6004_ = lean_ctor_get(v_x_6001_, 3);
v_r_6005_ = lean_ctor_get(v_x_6001_, 4);
v___x_6006_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_5999_, v_init_6000_, v_l_6004_);
v_a_6007_ = lean_ctor_get(v___x_6006_, 0);
lean_inc(v_a_6007_);
lean_dec_ref(v___x_6006_);
v_fst_6008_ = lean_ctor_get(v_v_6003_, 0);
v_snd_6009_ = lean_ctor_get(v_v_6003_, 1);
v_index_6026_ = lean_ctor_get(v_snd_6009_, 1);
v___x_6027_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_6026_, v_requestedMod_5999_);
if (lean_obj_tag(v___x_6027_) == 1)
{
lean_object* v_val_6028_; lean_object* v___x_6029_; 
v_val_6028_ = lean_ctor_get(v___x_6027_, 0);
lean_inc(v_val_6028_);
lean_dec_ref_known(v___x_6027_, 1);
v___x_6029_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_6028_);
lean_dec(v_val_6028_);
if (lean_obj_tag(v___x_6029_) == 0)
{
lean_object* v___x_6030_; lean_object* v___x_6031_; 
v___x_6030_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_6031_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_6030_);
v___y_6011_ = v___x_6031_;
goto v___jp_6010_;
}
else
{
lean_object* v_val_6032_; 
v_val_6032_ = lean_ctor_get(v___x_6029_, 0);
lean_inc(v_val_6032_);
lean_dec_ref_known(v___x_6029_, 1);
v___y_6011_ = v_val_6032_;
goto v___jp_6010_;
}
}
else
{
lean_dec(v___x_6027_);
v_init_6000_ = v_a_6007_;
v_x_6001_ = v_r_6005_;
goto _start;
}
v___jp_6010_:
{
uint8_t v_isAll_6012_; uint8_t v_isPrivate_6013_; uint8_t v_metaKind_6014_; lean_object* v___x_6016_; uint8_t v_isShared_6017_; uint8_t v_isSharedCheck_6023_; 
v_isAll_6012_ = lean_ctor_get_uint8(v___y_6011_, sizeof(void*)*2);
v_isPrivate_6013_ = lean_ctor_get_uint8(v___y_6011_, sizeof(void*)*2 + 1);
v_metaKind_6014_ = lean_ctor_get_uint8(v___y_6011_, sizeof(void*)*2 + 2);
v_isSharedCheck_6023_ = !lean_is_exclusive(v___y_6011_);
if (v_isSharedCheck_6023_ == 0)
{
lean_object* v_unused_6024_; lean_object* v_unused_6025_; 
v_unused_6024_ = lean_ctor_get(v___y_6011_, 1);
lean_dec(v_unused_6024_);
v_unused_6025_ = lean_ctor_get(v___y_6011_, 0);
lean_dec(v_unused_6025_);
v___x_6016_ = v___y_6011_;
v_isShared_6017_ = v_isSharedCheck_6023_;
goto v_resetjp_6015_;
}
else
{
lean_dec(v___y_6011_);
v___x_6016_ = lean_box(0);
v_isShared_6017_ = v_isSharedCheck_6023_;
goto v_resetjp_6015_;
}
v_resetjp_6015_:
{
lean_object* v___x_6019_; 
lean_inc(v_fst_6008_);
lean_inc(v_k_6002_);
if (v_isShared_6017_ == 0)
{
lean_ctor_set(v___x_6016_, 1, v_fst_6008_);
lean_ctor_set(v___x_6016_, 0, v_k_6002_);
v___x_6019_ = v___x_6016_;
goto v_reusejp_6018_;
}
else
{
lean_object* v_reuseFailAlloc_6022_; 
v_reuseFailAlloc_6022_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_6022_, 0, v_k_6002_);
lean_ctor_set(v_reuseFailAlloc_6022_, 1, v_fst_6008_);
lean_ctor_set_uint8(v_reuseFailAlloc_6022_, sizeof(void*)*2, v_isAll_6012_);
lean_ctor_set_uint8(v_reuseFailAlloc_6022_, sizeof(void*)*2 + 1, v_isPrivate_6013_);
lean_ctor_set_uint8(v_reuseFailAlloc_6022_, sizeof(void*)*2 + 2, v_metaKind_6014_);
v___x_6019_ = v_reuseFailAlloc_6022_;
goto v_reusejp_6018_;
}
v_reusejp_6018_:
{
lean_object* v___x_6020_; 
v___x_6020_ = lean_array_push(v_a_6007_, v___x_6019_);
v_init_6000_ = v___x_6020_;
v_x_6001_ = v_r_6005_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6034_; 
v___x_6034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6034_, 0, v_init_6000_);
return v___x_6034_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_6035_, lean_object* v_init_6036_, lean_object* v_x_6037_){
_start:
{
lean_object* v_res_6038_; 
v_res_6038_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6035_, v_init_6036_, v_x_6037_);
lean_dec(v_x_6037_);
lean_dec(v_requestedMod_6035_);
return v_res_6038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_6039_, lean_object* v_requestedMod_6040_){
_start:
{
lean_object* v_result_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v_a_6044_; 
v_result_6041_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_6042_ = l_Lean_Server_References_allDirectImports(v_self_6039_);
v___x_6043_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6040_, v_result_6041_, v___x_6042_);
lean_dec(v___x_6042_);
v_a_6044_ = lean_ctor_get(v___x_6043_, 0);
lean_inc(v_a_6044_);
lean_dec_ref(v___x_6043_);
return v_a_6044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_6045_, lean_object* v_requestedMod_6046_){
_start:
{
lean_object* v_res_6047_; 
v_res_6047_ = l_Lean_Server_References_importedBy(v_self_6045_, v_requestedMod_6046_);
lean_dec(v_requestedMod_6046_);
return v_res_6047_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Ilean(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Import(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* initialize_Lean_Server_Ilean(uint8_t builtin);
lean_object* initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* initialize_Lean_Elab_Import(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_References(builtin);
}
#ifdef __cplusplus
}
#endif
