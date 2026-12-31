// Lean compiler output
// Module: Lean.Server.References
// Imports: public import Lean.Data.Lsp.Internal public import Lean.Server.Utils public import Lean.Elab.Import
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
uint8_t l_Lean_Lsp_instOrdRange_ord(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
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
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instBEqRefIdent_beq(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instBEqRange_beq(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
uint8_t l_Lean_Lsp_instOrdPosition_ord(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Lsp_instHashableRange_hash(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link2___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Lsp_instHashableRefIdent_hash(lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
struct lean_results_1 l_Lean_IO_throwServerError___redArg(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
extern lean_object* l_Lean_declRangeExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges(lean_object*);
lean_object* l_Lean_Lsp_RefIdent_toJson(lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected list of length 8, not length "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected list"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Expected list of length 4 or 5, not "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usages"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected even-length array"};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected array, got other JSON type"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__1 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__2 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Ilean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__3 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 170, 53, 225, 48, 57, 13, 173)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__4 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__5;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__6 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__7;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 68, 50, 73, 160, 48, 142, 108)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__8 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__9;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__10;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__11 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__12;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__13 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 181, 135, 119, 7, 66, 71)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__14 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__15;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__16;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__17;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "directImports"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__18 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(113, 107, 65, 139, 239, 150, 173, 242)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__19 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__20;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__21;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__22;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "references"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__23 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value),LEAN_SCALAR_PTR_LITERAL(52, 234, 189, 66, 81, 216, 208, 197)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__24 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__25;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__26;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__27;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decls"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__28 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__28_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__28_value),LEAN_SCALAR_PTR_LITERAL(44, 160, 58, 0, 137, 124, 237, 95)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__29 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__29_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__30;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__31;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__32;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instFromJsonIlean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instFromJsonIlean_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instFromJsonIlean___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instFromJsonIlean = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_instToJsonIlean_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_instToJsonIlean_toJson___closed__0 = (const lean_object*)&l_Lean_Server_instToJsonIlean_toJson___closed__0_value;
static const lean_array_object l_Lean_Server_instToJsonIlean_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_instToJsonIlean_toJson___closed__1 = (const lean_object*)&l_Lean_Server_instToJsonIlean_toJson___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object*);
static const lean_closure_object l_Lean_Server_instToJsonIlean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instToJsonIlean_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instToJsonIlean___closed__0 = (const lean_object*)&l_Lean_Server_instToJsonIlean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instToJsonIlean = (const lean_object*)&l_Lean_Server_instToJsonIlean___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_compactedExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ilean.mmap"};
static const lean_object* l_Lean_Server_Ilean_compactedExt___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_compactedExt = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
static const lean_array_object l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Ilean.loadCompacted\?: '"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "' not an .ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Ilean_loadCompacted_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Failed to load ilean at "};
static const lean_object* l_Lean_Server_Ilean_load___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Ilean_load(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_Server_dedupReferences___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object*);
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
static const lean_closure_object l_Lean_Server_dedupReferences___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_dedupReferences___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_dedupReferences___closed__2 = (const lean_object*)&l_Lean_Server_dedupReferences___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_instInhabitedModuleImport_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_instInhabitedModuleImport_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport_default = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value;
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_DirectImports_convertImportInfos(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_addIlean(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_updateWorkerSetupInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_References_updateWorkerRefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_References_updateWorkerRefs___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_References_updateWorkerRefs___closed__0 = (const lean_object*)&l_Lean_Server_References_updateWorkerRefs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_updateWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_finalizeWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (!lean_is_scalar(v_definition_51_))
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
else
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
if (!lean_is_scalar(v_t_70_))
{
lean_object* v_size_71_; lean_object* v_k_72_; lean_object* v_v_73_; lean_object* v_l_74_; lean_object* v_r_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_337_; 
v_size_71_ = lean_ctor_get(v_t_70_, 0);
v_k_72_ = lean_ctor_get(v_t_70_, 1);
v_v_73_ = lean_ctor_get(v_t_70_, 2);
v_l_74_ = lean_ctor_get(v_t_70_, 3);
v_r_75_ = lean_ctor_get(v_t_70_, 4);
v_isSharedCheck_337_ = !lean_is_exclusive(v_t_70_);
if (v_isSharedCheck_337_ == 0)
{
v___x_77_ = v_t_70_;
v_isShared_78_ = v_isSharedCheck_337_;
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
v_isShared_78_ = v_isSharedCheck_337_;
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
if (!lean_is_scalar(v_r_75_))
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
lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_152_; 
lean_inc(v_l_86_);
lean_inc(v_v_85_);
lean_inc(v_k_84_);
lean_inc(v_size_83_);
v_isSharedCheck_152_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_152_ == 0)
{
lean_object* v_unused_153_; lean_object* v_unused_154_; lean_object* v_unused_155_; lean_object* v_unused_156_; lean_object* v_unused_157_; 
v_unused_153_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_153_);
v_unused_154_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_154_);
v_unused_155_ = lean_ctor_get(v_impl_80_, 2);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_impl_80_, 1);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_157_);
v___x_97_ = v_impl_80_;
v_isShared_98_ = v_isSharedCheck_152_;
goto v_resetjp_96_;
}
else
{
lean_dec(v_impl_80_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_152_;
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
if (!lean_is_scalar(v_l_103_))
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
v___x_117_ = lean_nat_add(v___y_114_, v___y_116_);
lean_dec(v___y_116_);
lean_dec(v___y_114_);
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
lean_ctor_set(v___x_97_, 3, v___y_115_);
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
lean_ctor_set(v_reuseFailAlloc_122_, 3, v___y_115_);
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
if (!lean_is_scalar(v_r_104_))
{
lean_object* v_size_131_; 
v_size_131_ = lean_ctor_get(v_r_104_, 0);
lean_inc(v_size_131_);
v___y_114_ = v___x_130_;
v___y_115_ = v___x_129_;
v___y_116_ = v_size_131_;
goto v___jp_113_;
}
else
{
lean_object* v___x_132_; 
v___x_132_ = lean_unsigned_to_nat(0u);
v___y_114_ = v___x_130_;
v___y_115_ = v___x_129_;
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
v___x_142_ = lean_nat_add(v___x_81_, v_size_83_);
lean_dec(v_size_83_);
v___x_143_ = lean_nat_add(v___x_142_, v_size_82_);
lean_dec(v___x_142_);
v___x_144_ = lean_nat_add(v___x_81_, v_size_82_);
v___x_145_ = lean_nat_add(v___x_144_, v_size_100_);
lean_dec(v___x_144_);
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
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_151_, 3, v_r_87_);
lean_ctor_set(v_reuseFailAlloc_151_, 4, v_r_75_);
v___x_147_ = v_reuseFailAlloc_151_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_149_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_147_);
lean_ctor_set(v___x_77_, 3, v_l_86_);
lean_ctor_set(v___x_77_, 2, v_v_85_);
lean_ctor_set(v___x_77_, 1, v_k_84_);
lean_ctor_set(v___x_77_, 0, v___x_143_);
v___x_149_ = v___x_77_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v___x_143_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_150_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_150_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_150_, 4, v___x_147_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
return v___x_149_;
}
}
}
}
}
}
else
{
lean_object* v_l_158_; 
v_l_158_ = lean_ctor_get(v_impl_80_, 3);
if (!lean_is_scalar(v_l_158_))
{
lean_object* v_r_159_; lean_object* v_k_160_; lean_object* v_v_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_172_; 
lean_inc_ref(v_l_158_);
v_r_159_ = lean_ctor_get(v_impl_80_, 4);
v_k_160_ = lean_ctor_get(v_impl_80_, 1);
v_v_161_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_172_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_172_ == 0)
{
lean_object* v_unused_173_; lean_object* v_unused_174_; 
v_unused_173_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_174_);
v___x_163_ = v_impl_80_;
v_isShared_164_ = v_isSharedCheck_172_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_r_159_);
lean_inc(v_v_161_);
lean_inc(v_k_160_);
lean_dec(v_impl_80_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_172_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_165_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_159_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 3, v_r_159_);
lean_ctor_set(v___x_163_, 2, v_v_73_);
lean_ctor_set(v___x_163_, 1, v_k_72_);
lean_ctor_set(v___x_163_, 0, v___x_81_);
v___x_167_ = v___x_163_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_171_, 3, v_r_159_);
lean_ctor_set(v_reuseFailAlloc_171_, 4, v_r_159_);
v___x_167_ = v_reuseFailAlloc_171_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
lean_object* v___x_169_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_167_);
lean_ctor_set(v___x_77_, 3, v_l_158_);
lean_ctor_set(v___x_77_, 2, v_v_161_);
lean_ctor_set(v___x_77_, 1, v_k_160_);
lean_ctor_set(v___x_77_, 0, v___x_165_);
v___x_169_ = v___x_77_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_k_160_);
lean_ctor_set(v_reuseFailAlloc_170_, 2, v_v_161_);
lean_ctor_set(v_reuseFailAlloc_170_, 3, v_l_158_);
lean_ctor_set(v_reuseFailAlloc_170_, 4, v___x_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
else
{
lean_object* v_r_175_; 
v_r_175_ = lean_ctor_get(v_impl_80_, 4);
lean_inc(v_r_175_);
if (!lean_is_scalar(v_r_175_))
{
lean_object* v_k_176_; lean_object* v_v_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_200_; 
lean_inc(v_l_158_);
v_k_176_ = lean_ctor_get(v_impl_80_, 1);
v_v_177_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_200_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_200_ == 0)
{
lean_object* v_unused_201_; lean_object* v_unused_202_; lean_object* v_unused_203_; 
v_unused_201_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_201_);
v_unused_202_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_202_);
v_unused_203_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_203_);
v___x_179_ = v_impl_80_;
v_isShared_180_ = v_isSharedCheck_200_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_v_177_);
lean_inc(v_k_176_);
lean_dec(v_impl_80_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_200_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v_k_181_; lean_object* v_v_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_196_; 
v_k_181_ = lean_ctor_get(v_r_175_, 1);
v_v_182_ = lean_ctor_get(v_r_175_, 2);
v_isSharedCheck_196_ = !lean_is_exclusive(v_r_175_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; lean_object* v_unused_198_; lean_object* v_unused_199_; 
v_unused_197_ = lean_ctor_get(v_r_175_, 4);
lean_dec(v_unused_197_);
v_unused_198_ = lean_ctor_get(v_r_175_, 3);
lean_dec(v_unused_198_);
v_unused_199_ = lean_ctor_get(v_r_175_, 0);
lean_dec(v_unused_199_);
v___x_184_ = v_r_175_;
v_isShared_185_ = v_isSharedCheck_196_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_v_182_);
lean_inc(v_k_181_);
lean_dec(v_r_175_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_196_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = lean_unsigned_to_nat(3u);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 4, v_l_158_);
lean_ctor_set(v___x_184_, 3, v_l_158_);
lean_ctor_set(v___x_184_, 2, v_v_177_);
lean_ctor_set(v___x_184_, 1, v_k_176_);
lean_ctor_set(v___x_184_, 0, v___x_81_);
v___x_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_k_176_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_v_177_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_l_158_);
lean_ctor_set(v_reuseFailAlloc_195_, 4, v_l_158_);
v___x_188_ = v_reuseFailAlloc_195_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_190_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 4, v_l_158_);
lean_ctor_set(v___x_179_, 2, v_v_73_);
lean_ctor_set(v___x_179_, 1, v_k_72_);
lean_ctor_set(v___x_179_, 0, v___x_81_);
v___x_190_ = v___x_179_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v_l_158_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v_l_158_);
v___x_190_ = v_reuseFailAlloc_194_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_192_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_190_);
lean_ctor_set(v___x_77_, 3, v___x_188_);
lean_ctor_set(v___x_77_, 2, v_v_182_);
lean_ctor_set(v___x_77_, 1, v_k_181_);
lean_ctor_set(v___x_77_, 0, v___x_186_);
v___x_192_ = v___x_77_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_k_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_v_182_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_175_);
lean_ctor_set(v___x_77_, 3, v_impl_80_);
lean_ctor_set(v___x_77_, 0, v___x_204_);
v___x_206_ = v___x_77_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_207_, 3, v_impl_80_);
lean_ctor_set(v_reuseFailAlloc_207_, 4, v_r_175_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
}
}
case 1:
{
lean_object* v___x_209_; 
lean_dec(v_v_73_);
lean_dec(v_k_72_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 2, v_v_69_);
lean_ctor_set(v___x_77_, 1, v_k_68_);
v___x_209_ = v___x_77_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_size_71_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_k_68_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_v_69_);
lean_ctor_set(v_reuseFailAlloc_210_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_210_, 4, v_r_75_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
case 2:
{
lean_object* v_impl_211_; lean_object* v___x_212_; 
lean_dec(v_size_71_);
v_impl_211_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_68_, v_v_69_, v_r_75_);
v___x_212_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_74_))
{
lean_object* v_size_213_; lean_object* v_size_214_; lean_object* v_k_215_; lean_object* v_v_216_; lean_object* v_l_217_; lean_object* v_r_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v_size_213_ = lean_ctor_get(v_l_74_, 0);
v_size_214_ = lean_ctor_get(v_impl_211_, 0);
v_k_215_ = lean_ctor_get(v_impl_211_, 1);
v_v_216_ = lean_ctor_get(v_impl_211_, 2);
v_l_217_ = lean_ctor_get(v_impl_211_, 3);
lean_inc(v_l_217_);
v_r_218_ = lean_ctor_get(v_impl_211_, 4);
v___x_219_ = lean_unsigned_to_nat(3u);
v___x_220_ = lean_nat_mul(v___x_219_, v_size_213_);
v___x_221_ = lean_nat_dec_lt(v___x_220_, v_size_214_);
lean_dec(v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
lean_dec(v_l_217_);
v___x_222_ = lean_nat_add(v___x_212_, v_size_213_);
v___x_223_ = lean_nat_add(v___x_222_, v_size_214_);
lean_dec(v___x_222_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_211_);
lean_ctor_set(v___x_77_, 0, v___x_223_);
v___x_225_ = v___x_77_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_226_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_226_, 4, v_impl_211_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
else
{
lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_281_; 
lean_inc(v_r_218_);
lean_inc(v_v_216_);
lean_inc(v_k_215_);
lean_inc(v_size_214_);
v_isSharedCheck_281_ = !lean_is_exclusive(v_impl_211_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; lean_object* v_unused_283_; lean_object* v_unused_284_; lean_object* v_unused_285_; lean_object* v_unused_286_; 
v_unused_282_ = lean_ctor_get(v_impl_211_, 4);
lean_dec(v_unused_282_);
v_unused_283_ = lean_ctor_get(v_impl_211_, 3);
lean_dec(v_unused_283_);
v_unused_284_ = lean_ctor_get(v_impl_211_, 2);
lean_dec(v_unused_284_);
v_unused_285_ = lean_ctor_get(v_impl_211_, 1);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_impl_211_, 0);
lean_dec(v_unused_286_);
v___x_228_ = v_impl_211_;
v_isShared_229_ = v_isSharedCheck_281_;
goto v_resetjp_227_;
}
else
{
lean_dec(v_impl_211_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_281_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v_size_230_; lean_object* v_k_231_; lean_object* v_v_232_; lean_object* v_l_233_; lean_object* v_r_234_; lean_object* v_size_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v_size_230_ = lean_ctor_get(v_l_217_, 0);
v_k_231_ = lean_ctor_get(v_l_217_, 1);
v_v_232_ = lean_ctor_get(v_l_217_, 2);
v_l_233_ = lean_ctor_get(v_l_217_, 3);
v_r_234_ = lean_ctor_get(v_l_217_, 4);
v_size_235_ = lean_ctor_get(v_r_218_, 0);
v___x_236_ = lean_unsigned_to_nat(2u);
v___x_237_ = lean_nat_mul(v___x_236_, v_size_235_);
v___x_238_ = lean_nat_dec_lt(v_size_230_, v___x_237_);
lean_dec(v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_266_; 
lean_inc(v_r_234_);
lean_inc(v_l_233_);
lean_inc(v_v_232_);
lean_inc(v_k_231_);
v_isSharedCheck_266_ = !lean_is_exclusive(v_l_217_);
if (v_isSharedCheck_266_ == 0)
{
lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; 
v_unused_267_ = lean_ctor_get(v_l_217_, 4);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_l_217_, 3);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_l_217_, 2);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_l_217_, 1);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_l_217_, 0);
lean_dec(v_unused_271_);
v___x_240_ = v_l_217_;
v_isShared_241_ = v_isSharedCheck_266_;
goto v_resetjp_239_;
}
else
{
lean_dec(v_l_217_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_266_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_256_; 
v___x_242_ = lean_nat_add(v___x_212_, v_size_213_);
v___x_243_ = lean_nat_add(v___x_242_, v_size_214_);
lean_dec(v_size_214_);
if (!lean_is_scalar(v_l_233_))
{
lean_object* v_size_264_; 
v_size_264_ = lean_ctor_get(v_l_233_, 0);
lean_inc(v_size_264_);
v___y_256_ = v_size_264_;
goto v___jp_255_;
}
else
{
lean_object* v___x_265_; 
v___x_265_ = lean_unsigned_to_nat(0u);
v___y_256_ = v___x_265_;
goto v___jp_255_;
}
v___jp_244_:
{
lean_object* v___x_248_; lean_object* v___x_250_; 
v___x_248_ = lean_nat_add(v___y_245_, v___y_247_);
lean_dec(v___y_247_);
lean_dec(v___y_245_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 4, v_r_218_);
lean_ctor_set(v___x_240_, 3, v_r_234_);
lean_ctor_set(v___x_240_, 2, v_v_216_);
lean_ctor_set(v___x_240_, 1, v_k_215_);
lean_ctor_set(v___x_240_, 0, v___x_248_);
v___x_250_ = v___x_240_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_k_215_);
lean_ctor_set(v_reuseFailAlloc_254_, 2, v_v_216_);
lean_ctor_set(v_reuseFailAlloc_254_, 3, v_r_234_);
lean_ctor_set(v_reuseFailAlloc_254_, 4, v_r_218_);
v___x_250_ = v_reuseFailAlloc_254_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___x_252_; 
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 4, v___x_250_);
lean_ctor_set(v___x_228_, 3, v___y_246_);
lean_ctor_set(v___x_228_, 2, v_v_232_);
lean_ctor_set(v___x_228_, 1, v_k_231_);
lean_ctor_set(v___x_228_, 0, v___x_243_);
v___x_252_ = v___x_228_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_k_231_);
lean_ctor_set(v_reuseFailAlloc_253_, 2, v_v_232_);
lean_ctor_set(v_reuseFailAlloc_253_, 3, v___y_246_);
lean_ctor_set(v_reuseFailAlloc_253_, 4, v___x_250_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
v___jp_255_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = lean_nat_add(v___x_242_, v___y_256_);
lean_dec(v___y_256_);
lean_dec(v___x_242_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_l_233_);
lean_ctor_set(v___x_77_, 0, v___x_257_);
v___x_259_ = v___x_77_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_263_, 4, v_l_233_);
v___x_259_ = v_reuseFailAlloc_263_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; 
v___x_260_ = lean_nat_add(v___x_212_, v_size_235_);
if (!lean_is_scalar(v_r_234_))
{
lean_object* v_size_261_; 
v_size_261_ = lean_ctor_get(v_r_234_, 0);
lean_inc(v_size_261_);
v___y_245_ = v___x_260_;
v___y_246_ = v___x_259_;
v___y_247_ = v_size_261_;
goto v___jp_244_;
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v___y_245_ = v___x_260_;
v___y_246_ = v___x_259_;
v___y_247_ = v___x_262_;
goto v___jp_244_;
}
}
}
}
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_272_ = lean_nat_add(v___x_212_, v_size_213_);
v___x_273_ = lean_nat_add(v___x_272_, v_size_214_);
lean_dec(v_size_214_);
v___x_274_ = lean_nat_add(v___x_272_, v_size_230_);
lean_dec(v___x_272_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 4, v_l_217_);
lean_ctor_set(v___x_228_, 3, v_l_74_);
lean_ctor_set(v___x_228_, 2, v_v_73_);
lean_ctor_set(v___x_228_, 1, v_k_72_);
lean_ctor_set(v___x_228_, 0, v___x_274_);
v___x_276_ = v___x_228_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_280_, 4, v_l_217_);
v___x_276_ = v_reuseFailAlloc_280_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_278_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_218_);
lean_ctor_set(v___x_77_, 3, v___x_276_);
lean_ctor_set(v___x_77_, 2, v_v_216_);
lean_ctor_set(v___x_77_, 1, v_k_215_);
lean_ctor_set(v___x_77_, 0, v___x_273_);
v___x_278_ = v___x_77_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_k_215_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_v_216_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_279_, 4, v_r_218_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
}
}
else
{
lean_object* v_l_287_; 
v_l_287_ = lean_ctor_get(v_impl_211_, 3);
lean_inc(v_l_287_);
if (!lean_is_scalar(v_l_287_))
{
lean_object* v_r_288_; lean_object* v_k_289_; lean_object* v_v_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_313_; 
v_r_288_ = lean_ctor_get(v_impl_211_, 4);
v_k_289_ = lean_ctor_get(v_impl_211_, 1);
v_v_290_ = lean_ctor_get(v_impl_211_, 2);
v_isSharedCheck_313_ = !lean_is_exclusive(v_impl_211_);
if (v_isSharedCheck_313_ == 0)
{
lean_object* v_unused_314_; lean_object* v_unused_315_; 
v_unused_314_ = lean_ctor_get(v_impl_211_, 3);
lean_dec(v_unused_314_);
v_unused_315_ = lean_ctor_get(v_impl_211_, 0);
lean_dec(v_unused_315_);
v___x_292_ = v_impl_211_;
v_isShared_293_ = v_isSharedCheck_313_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_r_288_);
lean_inc(v_v_290_);
lean_inc(v_k_289_);
lean_dec(v_impl_211_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_313_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_k_294_; lean_object* v_v_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_309_; 
v_k_294_ = lean_ctor_get(v_l_287_, 1);
v_v_295_ = lean_ctor_get(v_l_287_, 2);
v_isSharedCheck_309_ = !lean_is_exclusive(v_l_287_);
if (v_isSharedCheck_309_ == 0)
{
lean_object* v_unused_310_; lean_object* v_unused_311_; lean_object* v_unused_312_; 
v_unused_310_ = lean_ctor_get(v_l_287_, 4);
lean_dec(v_unused_310_);
v_unused_311_ = lean_ctor_get(v_l_287_, 3);
lean_dec(v_unused_311_);
v_unused_312_ = lean_ctor_get(v_l_287_, 0);
lean_dec(v_unused_312_);
v___x_297_ = v_l_287_;
v_isShared_298_ = v_isSharedCheck_309_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_v_295_);
lean_inc(v_k_294_);
lean_dec(v_l_287_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_309_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_288_, 2);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 4, v_r_288_);
lean_ctor_set(v___x_297_, 3, v_r_288_);
lean_ctor_set(v___x_297_, 2, v_v_73_);
lean_ctor_set(v___x_297_, 1, v_k_72_);
lean_ctor_set(v___x_297_, 0, v___x_212_);
v___x_301_ = v___x_297_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_308_, 3, v_r_288_);
lean_ctor_set(v_reuseFailAlloc_308_, 4, v_r_288_);
v___x_301_ = v_reuseFailAlloc_308_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_303_; 
lean_inc(v_r_288_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 3, v_r_288_);
lean_ctor_set(v___x_292_, 0, v___x_212_);
v___x_303_ = v___x_292_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_k_289_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_v_290_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_r_288_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v_r_288_);
v___x_303_ = v_reuseFailAlloc_307_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v___x_305_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_303_);
lean_ctor_set(v___x_77_, 3, v___x_301_);
lean_ctor_set(v___x_77_, 2, v_v_295_);
lean_ctor_set(v___x_77_, 1, v_k_294_);
lean_ctor_set(v___x_77_, 0, v___x_299_);
v___x_305_ = v___x_77_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_k_294_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_v_295_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_306_, 4, v___x_303_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
}
}
else
{
lean_object* v_r_316_; 
v_r_316_ = lean_ctor_get(v_impl_211_, 4);
lean_inc(v_r_316_);
if (!lean_is_scalar(v_r_316_))
{
lean_object* v_k_317_; lean_object* v_v_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_329_; 
v_k_317_ = lean_ctor_get(v_impl_211_, 1);
v_v_318_ = lean_ctor_get(v_impl_211_, 2);
v_isSharedCheck_329_ = !lean_is_exclusive(v_impl_211_);
if (v_isSharedCheck_329_ == 0)
{
lean_object* v_unused_330_; lean_object* v_unused_331_; lean_object* v_unused_332_; 
v_unused_330_ = lean_ctor_get(v_impl_211_, 4);
lean_dec(v_unused_330_);
v_unused_331_ = lean_ctor_get(v_impl_211_, 3);
lean_dec(v_unused_331_);
v_unused_332_ = lean_ctor_get(v_impl_211_, 0);
lean_dec(v_unused_332_);
v___x_320_ = v_impl_211_;
v_isShared_321_ = v_isSharedCheck_329_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_v_318_);
lean_inc(v_k_317_);
lean_dec(v_impl_211_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_329_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; lean_object* v___x_324_; 
v___x_322_ = lean_unsigned_to_nat(3u);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 4, v_l_287_);
lean_ctor_set(v___x_320_, 2, v_v_73_);
lean_ctor_set(v___x_320_, 1, v_k_72_);
lean_ctor_set(v___x_320_, 0, v___x_212_);
v___x_324_ = v___x_320_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_328_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_328_, 3, v_l_287_);
lean_ctor_set(v_reuseFailAlloc_328_, 4, v_l_287_);
v___x_324_ = v_reuseFailAlloc_328_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_316_);
lean_ctor_set(v___x_77_, 3, v___x_324_);
lean_ctor_set(v___x_77_, 2, v_v_318_);
lean_ctor_set(v___x_77_, 1, v_k_317_);
lean_ctor_set(v___x_77_, 0, v___x_322_);
v___x_326_ = v___x_77_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_k_317_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v_v_318_);
lean_ctor_set(v_reuseFailAlloc_327_, 3, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_327_, 4, v_r_316_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
return v___x_326_;
}
}
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_333_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_211_);
lean_ctor_set(v___x_77_, 3, v_r_316_);
lean_ctor_set(v___x_77_, 0, v___x_333_);
v___x_335_ = v___x_77_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_336_, 3, v_r_316_);
lean_ctor_set(v_reuseFailAlloc_336_, 4, v_impl_211_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = lean_unsigned_to_nat(1u);
v___x_339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v_k_68_);
lean_ctor_set(v___x_339_, 2, v_v_69_);
lean_ctor_set(v___x_339_, 3, v_t_70_);
lean_ctor_set(v___x_339_, 4, v_t_70_);
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(size_t v_sz_340_, size_t v_i_341_, lean_object* v_bs_342_, lean_object* v___y_343_){
_start:
{
uint8_t v___x_345_; 
v___x_345_ = lean_usize_dec_lt(v_i_341_, v_sz_340_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; 
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_bs_342_);
lean_ctor_set(v___x_346_, 1, v___y_343_);
return v___x_346_;
}
else
{
lean_object* v_v_347_; lean_object* v_ci_348_; lean_object* v_range_349_; lean_object* v_toCommandContextInfo_350_; lean_object* v_parentDecl_x3f_351_; lean_object* v___x_352_; lean_object* v_bs_x27_353_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_363_; lean_object* v___y_364_; lean_object* v___y_369_; 
v_v_347_ = lean_array_uget_borrowed(v_bs_342_, v_i_341_);
v_ci_348_ = lean_ctor_get(v_v_347_, 4);
v_range_349_ = lean_ctor_get(v_v_347_, 2);
lean_inc_ref(v_range_349_);
v_toCommandContextInfo_350_ = lean_ctor_get(v_ci_348_, 0);
lean_inc_ref(v_toCommandContextInfo_350_);
v_parentDecl_x3f_351_ = lean_ctor_get(v_ci_348_, 1);
lean_inc(v_parentDecl_x3f_351_);
v___x_352_ = lean_unsigned_to_nat(0u);
v_bs_x27_353_ = lean_array_uset(v_bs_342_, v_i_341_, v___x_352_);
if (!lean_is_scalar(v_parentDecl_x3f_351_))
{
lean_object* v_val_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_val_390_ = lean_ctor_get(v_parentDecl_x3f_351_, 0);
lean_inc(v_val_390_);
v___x_391_ = l_Lean_Name_toString(v_val_390_, v___x_345_);
v___x_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
v___y_369_ = v___x_392_;
goto v___jp_368_;
}
else
{
lean_object* v___x_389_; 
v___x_389_ = lean_box(0);
v___y_369_ = v___x_389_;
goto v___jp_368_;
}
v___jp_354_:
{
lean_object* v___x_357_; size_t v___x_358_; size_t v___x_359_; lean_object* v___x_360_; 
v___x_357_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_349_, v___y_355_);
lean_dec(v___y_355_);
lean_dec_ref(v_range_349_);
v___x_358_ = ((size_t)1ULL);
v___x_359_ = lean_usize_add(v_i_341_, v___x_358_);
v___x_360_ = lean_array_uset(v_bs_x27_353_, v_i_341_, v___x_357_);
v_i_341_ = v___x_359_;
v_bs_342_ = v___x_360_;
v___y_343_ = v___y_356_;
goto _start;
}
v___jp_362_:
{
if (lean_obj_tag(v___y_363_) == 1)
{
if (lean_obj_tag(v___y_364_) == 1)
{
lean_object* v_val_365_; lean_object* v_val_366_; lean_object* v___x_367_; 
v_val_365_ = lean_ctor_get(v___y_363_, 0);
v_val_366_ = lean_ctor_get(v___y_364_, 0);
lean_inc(v_val_366_);
lean_dec_ref_known(v___y_364_, 1);
lean_inc(v_val_365_);
v___x_367_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_365_, v_val_366_, v___y_343_);
v___y_355_ = v___y_363_;
v___y_356_ = v___x_367_;
goto v___jp_354_;
}
else
{
lean_dec(v___y_364_);
v___y_355_ = v___y_363_;
v___y_356_ = v___y_343_;
goto v___jp_354_;
}
}
else
{
lean_dec(v___y_364_);
v___y_355_ = v___y_363_;
v___y_356_ = v___y_343_;
goto v___jp_354_;
}
}
v___jp_368_:
{
lean_object* v_cmdEnv_x3f_370_; 
v_cmdEnv_x3f_370_ = lean_ctor_get(v_toCommandContextInfo_350_, 1);
lean_inc(v_cmdEnv_x3f_370_);
lean_dec_ref(v_toCommandContextInfo_350_);
if (!lean_is_scalar(v_cmdEnv_x3f_370_))
{
if (!lean_is_scalar(v_parentDecl_x3f_351_))
{
lean_object* v_val_373_; lean_object* v_val_374_; lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v___x_377_; lean_object* v___x_378_; 
v_val_373_ = lean_ctor_get(v_cmdEnv_x3f_370_, 0);
lean_inc(v_val_373_);
lean_dec_ref_known(v_cmdEnv_x3f_370_, 1);
v_val_374_ = lean_ctor_get(v_parentDecl_x3f_351_, 0);
lean_inc(v_val_374_);
lean_dec_ref_known(v_parentDecl_x3f_351_, 1);
v___x_375_ = l_Lean_declRangeExt;
v___x_376_ = lean_box(1);
v___x_377_ = 0;
v___x_378_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_375_, v_val_373_, v_val_374_, v___x_376_, v___x_377_);
lean_dec(v_val_373_);
if (!lean_is_scalar(v___x_378_))
{
lean_object* v_val_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_388_; 
v_val_380_ = lean_ctor_get(v___x_378_, 0);
v_isSharedCheck_388_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_388_ == 0)
{
v___x_382_ = v___x_378_;
v_isShared_383_ = v_isSharedCheck_388_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_val_380_);
lean_dec(v___x_378_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_388_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_384_; lean_object* v___x_386_; 
v___x_384_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_380_);
lean_dec(v_val_380_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 0, v___x_384_);
v___x_386_ = v___x_382_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_384_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
v___y_363_ = v___y_369_;
v___y_364_ = v___x_386_;
goto v___jp_362_;
}
}
}
else
{
lean_object* v___x_379_; 
v___x_379_ = lean_box(0);
v___y_363_ = v___y_369_;
v___y_364_ = v___x_379_;
goto v___jp_362_;
}
}
else
{
lean_object* v___x_372_; 
lean_dec_ref_known(v_cmdEnv_x3f_370_, 1);
v___x_372_ = lean_box(0);
v___y_363_ = v___y_369_;
v___y_364_ = v___x_372_;
goto v___jp_362_;
}
}
else
{
lean_object* v___x_371_; 
lean_dec(v_parentDecl_x3f_351_);
v___x_371_ = lean_box(0);
v___y_363_ = v___y_369_;
v___y_364_ = v___x_371_;
goto v___jp_362_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1___boxed(lean_object* v_sz_393_, lean_object* v_i_394_, lean_object* v_bs_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
size_t v_sz_boxed_398_; size_t v_i_boxed_399_; lean_object* v_res_400_; 
v_sz_boxed_398_ = lean_unbox_usize(v_sz_393_);
lean_dec(v_sz_393_);
v_i_boxed_399_ = lean_unbox_usize(v_i_394_);
lean_dec(v_i_394_);
v_res_400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_boxed_398_, v_i_boxed_399_, v_bs_395_, v___y_396_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo(lean_object* v_i_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_definition_404_; lean_object* v_usages_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_476_; 
v_definition_404_ = lean_ctor_get(v_i_401_, 0);
v_usages_405_ = lean_ctor_get(v_i_401_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v_i_401_);
if (v_isSharedCheck_476_ == 0)
{
v___x_407_ = v_i_401_;
v_isShared_408_ = v_isSharedCheck_476_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_usages_405_);
lean_inc(v_definition_404_);
lean_dec(v_i_401_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_476_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v_fst_410_; lean_object* v_snd_411_; 
if (!lean_is_scalar(v_definition_404_))
{
lean_object* v_val_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_475_; 
v_val_428_ = lean_ctor_get(v_definition_404_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v_definition_404_);
if (v_isSharedCheck_475_ == 0)
{
v___x_430_ = v_definition_404_;
v_isShared_431_ = v_isSharedCheck_475_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_val_428_);
lean_dec(v_definition_404_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_475_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v_range_432_; lean_object* v_ci_433_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v_toCommandContextInfo_447_; lean_object* v_parentDecl_x3f_448_; lean_object* v___y_450_; 
v_range_432_ = lean_ctor_get(v_val_428_, 2);
lean_inc_ref(v_range_432_);
v_ci_433_ = lean_ctor_get(v_val_428_, 4);
lean_inc_ref(v_ci_433_);
lean_dec(v_val_428_);
v_toCommandContextInfo_447_ = lean_ctor_get(v_ci_433_, 0);
lean_inc_ref(v_toCommandContextInfo_447_);
v_parentDecl_x3f_448_ = lean_ctor_get(v_ci_433_, 1);
lean_inc(v_parentDecl_x3f_448_);
lean_dec_ref(v_ci_433_);
if (!lean_is_scalar(v_parentDecl_x3f_448_))
{
lean_object* v_val_471_; uint8_t v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v_val_471_ = lean_ctor_get(v_parentDecl_x3f_448_, 0);
v___x_472_ = 1;
lean_inc(v_val_471_);
v___x_473_ = l_Lean_Name_toString(v_val_471_, v___x_472_);
v___x_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
v___y_450_ = v___x_474_;
goto v___jp_449_;
}
else
{
lean_object* v___x_470_; 
v___x_470_ = lean_box(0);
v___y_450_ = v___x_470_;
goto v___jp_449_;
}
v___jp_434_:
{
lean_object* v___x_437_; lean_object* v___x_439_; 
v___x_437_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_432_, v___y_435_);
lean_dec(v___y_435_);
lean_dec_ref(v_range_432_);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 0, v___x_437_);
v___x_439_ = v___x_430_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_437_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
v_fst_410_ = v___x_439_;
v_snd_411_ = v___y_436_;
goto v___jp_409_;
}
}
v___jp_441_:
{
if (lean_obj_tag(v___y_442_) == 1)
{
if (lean_obj_tag(v___y_443_) == 1)
{
lean_object* v_val_444_; lean_object* v_val_445_; lean_object* v___x_446_; 
v_val_444_ = lean_ctor_get(v___y_442_, 0);
v_val_445_ = lean_ctor_get(v___y_443_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___y_443_, 1);
lean_inc(v_val_444_);
v___x_446_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_444_, v_val_445_, v_a_402_);
v___y_435_ = v___y_442_;
v___y_436_ = v___x_446_;
goto v___jp_434_;
}
else
{
lean_dec(v___y_443_);
v___y_435_ = v___y_442_;
v___y_436_ = v_a_402_;
goto v___jp_434_;
}
}
else
{
lean_dec(v___y_443_);
v___y_435_ = v___y_442_;
v___y_436_ = v_a_402_;
goto v___jp_434_;
}
}
v___jp_449_:
{
lean_object* v_cmdEnv_x3f_451_; 
v_cmdEnv_x3f_451_ = lean_ctor_get(v_toCommandContextInfo_447_, 1);
lean_inc(v_cmdEnv_x3f_451_);
lean_dec_ref(v_toCommandContextInfo_447_);
if (!lean_is_scalar(v_cmdEnv_x3f_451_))
{
if (!lean_is_scalar(v_parentDecl_x3f_448_))
{
lean_object* v_val_454_; lean_object* v_val_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; lean_object* v___x_459_; 
v_val_454_ = lean_ctor_get(v_cmdEnv_x3f_451_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v_cmdEnv_x3f_451_, 1);
v_val_455_ = lean_ctor_get(v_parentDecl_x3f_448_, 0);
lean_inc(v_val_455_);
lean_dec_ref_known(v_parentDecl_x3f_448_, 1);
v___x_456_ = l_Lean_declRangeExt;
v___x_457_ = lean_box(1);
v___x_458_ = 0;
v___x_459_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_456_, v_val_454_, v_val_455_, v___x_457_, v___x_458_);
lean_dec(v_val_454_);
if (!lean_is_scalar(v___x_459_))
{
lean_object* v_val_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_469_; 
v_val_461_ = lean_ctor_get(v___x_459_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_459_);
if (v_isSharedCheck_469_ == 0)
{
v___x_463_ = v___x_459_;
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_val_461_);
lean_dec(v___x_459_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_465_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_461_);
lean_dec(v_val_461_);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 0, v___x_465_);
v___x_467_ = v___x_463_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
v___y_442_ = v___y_450_;
v___y_443_ = v___x_467_;
goto v___jp_441_;
}
}
}
else
{
lean_object* v___x_460_; 
v___x_460_ = lean_box(0);
v___y_442_ = v___y_450_;
v___y_443_ = v___x_460_;
goto v___jp_441_;
}
}
else
{
lean_object* v___x_453_; 
lean_dec_ref_known(v_cmdEnv_x3f_451_, 1);
v___x_453_ = lean_box(0);
v___y_442_ = v___y_450_;
v___y_443_ = v___x_453_;
goto v___jp_441_;
}
}
else
{
lean_object* v___x_452_; 
lean_dec(v_parentDecl_x3f_448_);
v___x_452_ = lean_box(0);
v___y_442_ = v___y_450_;
v___y_443_ = v___x_452_;
goto v___jp_441_;
}
}
}
}
else
{
lean_object* v___x_427_; 
v___x_427_ = lean_box(0);
v_fst_410_ = v___x_427_;
v_snd_411_ = v_a_402_;
goto v___jp_409_;
}
v___jp_409_:
{
size_t v_sz_412_; size_t v___x_413_; lean_object* v___x_414_; lean_object* v_fst_415_; lean_object* v_snd_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_426_; 
v_sz_412_ = lean_array_size(v_usages_405_);
v___x_413_ = ((size_t)0ULL);
v___x_414_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_412_, v___x_413_, v_usages_405_, v_snd_411_);
v_fst_415_ = lean_ctor_get(v___x_414_, 0);
v_snd_416_ = lean_ctor_get(v___x_414_, 1);
v_isSharedCheck_426_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_426_ == 0)
{
v___x_418_ = v___x_414_;
v_isShared_419_ = v_isSharedCheck_426_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_snd_416_);
lean_inc(v_fst_415_);
lean_dec(v___x_414_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_426_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_421_; 
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 1, v_fst_415_);
lean_ctor_set(v___x_407_, 0, v_fst_410_);
v___x_421_ = v___x_407_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_fst_410_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_fst_415_);
v___x_421_ = v_reuseFailAlloc_425_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
lean_object* v___x_423_; 
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 0, v___x_421_);
v___x_423_ = v___x_418_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_snd_416_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo___boxed(lean_object* v_i_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_Server_RefInfo_toLspRefInfo(v_i_477_, v_a_478_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0(lean_object* v_00_u03b2_481_, lean_object* v_k_482_, lean_object* v_v_483_, lean_object* v_t_484_, lean_object* v_hl_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_482_, v_v_483_, v_t_484_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(lean_object* v_ref_487_, lean_object* v_x_488_){
_start:
{
if (!lean_is_scalar(v_x_488_))
{
lean_object* v_val_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_500_; 
v_val_492_ = lean_ctor_get(v_x_488_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v_x_488_);
if (v_isSharedCheck_500_ == 0)
{
v___x_494_ = v_x_488_;
v_isShared_495_ = v_isSharedCheck_500_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_val_492_);
lean_dec(v_x_488_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_500_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_496_; lean_object* v___x_498_; 
v___x_496_ = l_Lean_Server_RefInfo_addRef(v_val_492_, v_ref_487_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 0, v___x_496_);
v___x_498_ = v___x_494_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_496_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
else
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_489_ = ((lean_object*)(l_Lean_Server_RefInfo_empty));
v___x_490_ = l_Lean_Server_RefInfo_addRef(v___x_489_, v_ref_487_);
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
return v___x_491_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object* v_ref_501_, lean_object* v_k_502_, lean_object* v_t_503_){
_start:
{
if (!lean_is_scalar(v_t_503_))
{
lean_object* v_size_504_; lean_object* v_k_505_; lean_object* v_v_506_; lean_object* v_l_507_; lean_object* v_r_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_523_; 
v_size_504_ = lean_ctor_get(v_t_503_, 0);
v_k_505_ = lean_ctor_get(v_t_503_, 1);
v_v_506_ = lean_ctor_get(v_t_503_, 2);
v_l_507_ = lean_ctor_get(v_t_503_, 3);
v_r_508_ = lean_ctor_get(v_t_503_, 4);
v_isSharedCheck_523_ = !lean_is_exclusive(v_t_503_);
if (v_isSharedCheck_523_ == 0)
{
v___x_510_ = v_t_503_;
v_isShared_511_ = v_isSharedCheck_523_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_r_508_);
lean_inc(v_l_507_);
lean_inc(v_v_506_);
lean_inc(v_k_505_);
lean_inc(v_size_504_);
lean_dec(v_t_503_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_523_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
uint8_t v___x_512_; 
v___x_512_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_502_, v_k_505_);
switch(v___x_512_)
{
case 0:
{
lean_object* v_impl_513_; lean_object* v___x_514_; 
lean_del_object(v___x_510_);
lean_dec(v_size_504_);
v_impl_513_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_501_, v_k_502_, v_l_507_);
v___x_514_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_505_, v_v_506_, v_impl_513_, v_r_508_);
return v___x_514_;
}
case 1:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_val_517_; lean_object* v___x_519_; 
lean_dec(v_k_505_);
v___x_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_515_, 0, v_v_506_);
v___x_516_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_501_, v___x_515_);
v_val_517_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_val_517_);
lean_dec(v___x_516_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 2, v_val_517_);
lean_ctor_set(v___x_510_, 1, v_k_502_);
v___x_519_ = v___x_510_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_size_504_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_k_502_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_val_517_);
lean_ctor_set(v_reuseFailAlloc_520_, 3, v_l_507_);
lean_ctor_set(v_reuseFailAlloc_520_, 4, v_r_508_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
case 2:
{
lean_object* v_impl_521_; lean_object* v___x_522_; 
lean_del_object(v___x_510_);
lean_dec(v_size_504_);
v_impl_521_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_501_, v_k_502_, v_r_508_);
v___x_522_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_505_, v_v_506_, v_l_507_, v_impl_521_);
return v___x_522_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v_val_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_524_ = lean_box(0);
v___x_525_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_501_, v___x_524_);
v_val_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc(v_val_526_);
lean_dec(v___x_525_);
v___x_527_ = lean_unsigned_to_nat(1u);
v___x_528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v_k_502_);
lean_ctor_set(v___x_528_, 2, v_val_526_);
lean_ctor_set(v___x_528_, 3, v_t_503_);
lean_ctor_set(v___x_528_, 4, v_t_503_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_addRef(lean_object* v_self_529_, lean_object* v_ref_530_){
_start:
{
lean_object* v_ident_531_; lean_object* v___x_532_; 
v_ident_531_ = lean_ctor_get(v_ref_530_, 0);
lean_inc_ref(v_ident_531_);
v___x_532_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_530_, v_ident_531_, v_self_529_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0(lean_object* v_ref_533_, lean_object* v_k_534_, lean_object* v_t_535_, lean_object* v_hl_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_533_, v_k_534_, v_t_535_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(lean_object* v_k_538_, lean_object* v_v_539_, lean_object* v_t_540_){
_start:
{
if (!lean_is_scalar(v_t_540_))
{
lean_object* v_size_541_; lean_object* v_k_542_; lean_object* v_v_543_; lean_object* v_l_544_; lean_object* v_r_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_807_; 
v_size_541_ = lean_ctor_get(v_t_540_, 0);
v_k_542_ = lean_ctor_get(v_t_540_, 1);
v_v_543_ = lean_ctor_get(v_t_540_, 2);
v_l_544_ = lean_ctor_get(v_t_540_, 3);
v_r_545_ = lean_ctor_get(v_t_540_, 4);
v_isSharedCheck_807_ = !lean_is_exclusive(v_t_540_);
if (v_isSharedCheck_807_ == 0)
{
v___x_547_ = v_t_540_;
v_isShared_548_ = v_isSharedCheck_807_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_r_545_);
lean_inc(v_l_544_);
lean_inc(v_v_543_);
lean_inc(v_k_542_);
lean_inc(v_size_541_);
lean_dec(v_t_540_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_807_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
uint8_t v___x_549_; 
v___x_549_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_538_, v_k_542_);
switch(v___x_549_)
{
case 0:
{
lean_object* v_impl_550_; lean_object* v___x_551_; 
lean_dec(v_size_541_);
v_impl_550_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_538_, v_v_539_, v_l_544_);
v___x_551_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_545_))
{
lean_object* v_size_552_; lean_object* v_size_553_; lean_object* v_k_554_; lean_object* v_v_555_; lean_object* v_l_556_; lean_object* v_r_557_; lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v_size_552_ = lean_ctor_get(v_r_545_, 0);
v_size_553_ = lean_ctor_get(v_impl_550_, 0);
v_k_554_ = lean_ctor_get(v_impl_550_, 1);
v_v_555_ = lean_ctor_get(v_impl_550_, 2);
v_l_556_ = lean_ctor_get(v_impl_550_, 3);
v_r_557_ = lean_ctor_get(v_impl_550_, 4);
lean_inc(v_r_557_);
v___x_558_ = lean_unsigned_to_nat(3u);
v___x_559_ = lean_nat_mul(v___x_558_, v_size_552_);
v___x_560_ = lean_nat_dec_lt(v___x_559_, v_size_553_);
lean_dec(v___x_559_);
if (v___x_560_ == 0)
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
lean_dec(v_r_557_);
v___x_561_ = lean_nat_add(v___x_551_, v_size_553_);
v___x_562_ = lean_nat_add(v___x_561_, v_size_552_);
lean_dec(v___x_561_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 3, v_impl_550_);
lean_ctor_set(v___x_547_, 0, v___x_562_);
v___x_564_ = v___x_547_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_562_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_565_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_565_, 3, v_impl_550_);
lean_ctor_set(v_reuseFailAlloc_565_, 4, v_r_545_);
v___x_564_ = v_reuseFailAlloc_565_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
return v___x_564_;
}
}
else
{
lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_622_; 
lean_inc(v_l_556_);
lean_inc(v_v_555_);
lean_inc(v_k_554_);
lean_inc(v_size_553_);
v_isSharedCheck_622_ = !lean_is_exclusive(v_impl_550_);
if (v_isSharedCheck_622_ == 0)
{
lean_object* v_unused_623_; lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; 
v_unused_623_ = lean_ctor_get(v_impl_550_, 4);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_impl_550_, 3);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_impl_550_, 2);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_impl_550_, 1);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_impl_550_, 0);
lean_dec(v_unused_627_);
v___x_567_ = v_impl_550_;
v_isShared_568_ = v_isSharedCheck_622_;
goto v_resetjp_566_;
}
else
{
lean_dec(v_impl_550_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_622_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_size_569_; lean_object* v_size_570_; lean_object* v_k_571_; lean_object* v_v_572_; lean_object* v_l_573_; lean_object* v_r_574_; lean_object* v___x_575_; lean_object* v___x_576_; uint8_t v___x_577_; 
v_size_569_ = lean_ctor_get(v_l_556_, 0);
v_size_570_ = lean_ctor_get(v_r_557_, 0);
v_k_571_ = lean_ctor_get(v_r_557_, 1);
v_v_572_ = lean_ctor_get(v_r_557_, 2);
v_l_573_ = lean_ctor_get(v_r_557_, 3);
v_r_574_ = lean_ctor_get(v_r_557_, 4);
v___x_575_ = lean_unsigned_to_nat(2u);
v___x_576_ = lean_nat_mul(v___x_575_, v_size_569_);
v___x_577_ = lean_nat_dec_lt(v_size_570_, v___x_576_);
lean_dec(v___x_576_);
if (v___x_577_ == 0)
{
lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_606_; 
lean_inc(v_r_574_);
lean_inc(v_l_573_);
lean_inc(v_v_572_);
lean_inc(v_k_571_);
v_isSharedCheck_606_ = !lean_is_exclusive(v_r_557_);
if (v_isSharedCheck_606_ == 0)
{
lean_object* v_unused_607_; lean_object* v_unused_608_; lean_object* v_unused_609_; lean_object* v_unused_610_; lean_object* v_unused_611_; 
v_unused_607_ = lean_ctor_get(v_r_557_, 4);
lean_dec(v_unused_607_);
v_unused_608_ = lean_ctor_get(v_r_557_, 3);
lean_dec(v_unused_608_);
v_unused_609_ = lean_ctor_get(v_r_557_, 2);
lean_dec(v_unused_609_);
v_unused_610_ = lean_ctor_get(v_r_557_, 1);
lean_dec(v_unused_610_);
v_unused_611_ = lean_ctor_get(v_r_557_, 0);
lean_dec(v_unused_611_);
v___x_579_ = v_r_557_;
v_isShared_580_ = v_isSharedCheck_606_;
goto v_resetjp_578_;
}
else
{
lean_dec(v_r_557_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_606_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___x_594_; lean_object* v___y_596_; 
v___x_581_ = lean_nat_add(v___x_551_, v_size_553_);
lean_dec(v_size_553_);
v___x_582_ = lean_nat_add(v___x_581_, v_size_552_);
lean_dec(v___x_581_);
v___x_594_ = lean_nat_add(v___x_551_, v_size_569_);
if (!lean_is_scalar(v_l_573_))
{
lean_object* v_size_604_; 
v_size_604_ = lean_ctor_get(v_l_573_, 0);
lean_inc(v_size_604_);
v___y_596_ = v_size_604_;
goto v___jp_595_;
}
else
{
lean_object* v___x_605_; 
v___x_605_ = lean_unsigned_to_nat(0u);
v___y_596_ = v___x_605_;
goto v___jp_595_;
}
v___jp_583_:
{
lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_587_ = lean_nat_add(v___y_585_, v___y_586_);
lean_dec(v___y_586_);
lean_dec(v___y_585_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 4, v_r_545_);
lean_ctor_set(v___x_579_, 3, v_r_574_);
lean_ctor_set(v___x_579_, 2, v_v_543_);
lean_ctor_set(v___x_579_, 1, v_k_542_);
lean_ctor_set(v___x_579_, 0, v___x_587_);
v___x_589_ = v___x_579_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_593_, 3, v_r_574_);
lean_ctor_set(v_reuseFailAlloc_593_, 4, v_r_545_);
v___x_589_ = v_reuseFailAlloc_593_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_591_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 4, v___x_589_);
lean_ctor_set(v___x_567_, 3, v___y_584_);
lean_ctor_set(v___x_567_, 2, v_v_572_);
lean_ctor_set(v___x_567_, 1, v_k_571_);
lean_ctor_set(v___x_567_, 0, v___x_582_);
v___x_591_ = v___x_567_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_571_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_572_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v___y_584_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v___x_589_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
}
v___jp_595_:
{
lean_object* v___x_597_; lean_object* v___x_599_; 
v___x_597_ = lean_nat_add(v___x_594_, v___y_596_);
lean_dec(v___y_596_);
lean_dec(v___x_594_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_l_573_);
lean_ctor_set(v___x_547_, 3, v_l_556_);
lean_ctor_set(v___x_547_, 2, v_v_555_);
lean_ctor_set(v___x_547_, 1, v_k_554_);
lean_ctor_set(v___x_547_, 0, v___x_597_);
v___x_599_ = v___x_547_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_k_554_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_v_555_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_l_556_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_l_573_);
v___x_599_ = v_reuseFailAlloc_603_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_600_; 
v___x_600_ = lean_nat_add(v___x_551_, v_size_552_);
if (!lean_is_scalar(v_r_574_))
{
lean_object* v_size_601_; 
v_size_601_ = lean_ctor_get(v_r_574_, 0);
lean_inc(v_size_601_);
v___y_584_ = v___x_599_;
v___y_585_ = v___x_600_;
v___y_586_ = v_size_601_;
goto v___jp_583_;
}
else
{
lean_object* v___x_602_; 
v___x_602_ = lean_unsigned_to_nat(0u);
v___y_584_ = v___x_599_;
v___y_585_ = v___x_600_;
v___y_586_ = v___x_602_;
goto v___jp_583_;
}
}
}
}
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_617_; 
v___x_612_ = lean_nat_add(v___x_551_, v_size_553_);
lean_dec(v_size_553_);
v___x_613_ = lean_nat_add(v___x_612_, v_size_552_);
lean_dec(v___x_612_);
v___x_614_ = lean_nat_add(v___x_551_, v_size_552_);
v___x_615_ = lean_nat_add(v___x_614_, v_size_570_);
lean_dec(v___x_614_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 4, v_r_545_);
lean_ctor_set(v___x_567_, 3, v_r_557_);
lean_ctor_set(v___x_567_, 2, v_v_543_);
lean_ctor_set(v___x_567_, 1, v_k_542_);
lean_ctor_set(v___x_567_, 0, v___x_615_);
v___x_617_ = v___x_567_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_r_557_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_r_545_);
v___x_617_ = v_reuseFailAlloc_621_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_619_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v___x_617_);
lean_ctor_set(v___x_547_, 3, v_l_556_);
lean_ctor_set(v___x_547_, 2, v_v_555_);
lean_ctor_set(v___x_547_, 1, v_k_554_);
lean_ctor_set(v___x_547_, 0, v___x_613_);
v___x_619_ = v___x_547_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_k_554_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v_v_555_);
lean_ctor_set(v_reuseFailAlloc_620_, 3, v_l_556_);
lean_ctor_set(v_reuseFailAlloc_620_, 4, v___x_617_);
v___x_619_ = v_reuseFailAlloc_620_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
return v___x_619_;
}
}
}
}
}
}
else
{
lean_object* v_l_628_; 
v_l_628_ = lean_ctor_get(v_impl_550_, 3);
if (!lean_is_scalar(v_l_628_))
{
lean_object* v_r_629_; lean_object* v_k_630_; lean_object* v_v_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_642_; 
lean_inc_ref(v_l_628_);
v_r_629_ = lean_ctor_get(v_impl_550_, 4);
v_k_630_ = lean_ctor_get(v_impl_550_, 1);
v_v_631_ = lean_ctor_get(v_impl_550_, 2);
v_isSharedCheck_642_ = !lean_is_exclusive(v_impl_550_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; lean_object* v_unused_644_; 
v_unused_643_ = lean_ctor_get(v_impl_550_, 3);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_impl_550_, 0);
lean_dec(v_unused_644_);
v___x_633_ = v_impl_550_;
v_isShared_634_ = v_isSharedCheck_642_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_r_629_);
lean_inc(v_v_631_);
lean_inc(v_k_630_);
lean_dec(v_impl_550_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_642_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_629_);
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 3, v_r_629_);
lean_ctor_set(v___x_633_, 2, v_v_543_);
lean_ctor_set(v___x_633_, 1, v_k_542_);
lean_ctor_set(v___x_633_, 0, v___x_551_);
v___x_637_ = v___x_633_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_r_629_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v_r_629_);
v___x_637_ = v_reuseFailAlloc_641_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_639_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v___x_637_);
lean_ctor_set(v___x_547_, 3, v_l_628_);
lean_ctor_set(v___x_547_, 2, v_v_631_);
lean_ctor_set(v___x_547_, 1, v_k_630_);
lean_ctor_set(v___x_547_, 0, v___x_635_);
v___x_639_ = v___x_547_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_k_630_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_v_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v_l_628_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v___x_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
else
{
lean_object* v_r_645_; 
v_r_645_ = lean_ctor_get(v_impl_550_, 4);
lean_inc(v_r_645_);
if (!lean_is_scalar(v_r_645_))
{
lean_object* v_k_646_; lean_object* v_v_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_670_; 
lean_inc(v_l_628_);
v_k_646_ = lean_ctor_get(v_impl_550_, 1);
v_v_647_ = lean_ctor_get(v_impl_550_, 2);
v_isSharedCheck_670_ = !lean_is_exclusive(v_impl_550_);
if (v_isSharedCheck_670_ == 0)
{
lean_object* v_unused_671_; lean_object* v_unused_672_; lean_object* v_unused_673_; 
v_unused_671_ = lean_ctor_get(v_impl_550_, 4);
lean_dec(v_unused_671_);
v_unused_672_ = lean_ctor_get(v_impl_550_, 3);
lean_dec(v_unused_672_);
v_unused_673_ = lean_ctor_get(v_impl_550_, 0);
lean_dec(v_unused_673_);
v___x_649_ = v_impl_550_;
v_isShared_650_ = v_isSharedCheck_670_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_v_647_);
lean_inc(v_k_646_);
lean_dec(v_impl_550_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_670_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v_k_651_; lean_object* v_v_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_666_; 
v_k_651_ = lean_ctor_get(v_r_645_, 1);
v_v_652_ = lean_ctor_get(v_r_645_, 2);
v_isSharedCheck_666_ = !lean_is_exclusive(v_r_645_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; lean_object* v_unused_668_; lean_object* v_unused_669_; 
v_unused_667_ = lean_ctor_get(v_r_645_, 4);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_r_645_, 3);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_r_645_, 0);
lean_dec(v_unused_669_);
v___x_654_ = v_r_645_;
v_isShared_655_ = v_isSharedCheck_666_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_v_652_);
lean_inc(v_k_651_);
lean_dec(v_r_645_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_666_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = lean_unsigned_to_nat(3u);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 4, v_l_628_);
lean_ctor_set(v___x_654_, 3, v_l_628_);
lean_ctor_set(v___x_654_, 2, v_v_647_);
lean_ctor_set(v___x_654_, 1, v_k_646_);
lean_ctor_set(v___x_654_, 0, v___x_551_);
v___x_658_ = v___x_654_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_k_646_);
lean_ctor_set(v_reuseFailAlloc_665_, 2, v_v_647_);
lean_ctor_set(v_reuseFailAlloc_665_, 3, v_l_628_);
lean_ctor_set(v_reuseFailAlloc_665_, 4, v_l_628_);
v___x_658_ = v_reuseFailAlloc_665_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_660_; 
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 4, v_l_628_);
lean_ctor_set(v___x_649_, 2, v_v_543_);
lean_ctor_set(v___x_649_, 1, v_k_542_);
lean_ctor_set(v___x_649_, 0, v___x_551_);
v___x_660_ = v___x_649_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_664_, 3, v_l_628_);
lean_ctor_set(v_reuseFailAlloc_664_, 4, v_l_628_);
v___x_660_ = v_reuseFailAlloc_664_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_662_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v___x_660_);
lean_ctor_set(v___x_547_, 3, v___x_658_);
lean_ctor_set(v___x_547_, 2, v_v_652_);
lean_ctor_set(v___x_547_, 1, v_k_651_);
lean_ctor_set(v___x_547_, 0, v___x_656_);
v___x_662_ = v___x_547_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_k_651_);
lean_ctor_set(v_reuseFailAlloc_663_, 2, v_v_652_);
lean_ctor_set(v_reuseFailAlloc_663_, 3, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_663_, 4, v___x_660_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
}
}
}
else
{
lean_object* v___x_674_; lean_object* v___x_676_; 
v___x_674_ = lean_unsigned_to_nat(2u);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_r_645_);
lean_ctor_set(v___x_547_, 3, v_impl_550_);
lean_ctor_set(v___x_547_, 0, v___x_674_);
v___x_676_ = v___x_547_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_677_, 3, v_impl_550_);
lean_ctor_set(v_reuseFailAlloc_677_, 4, v_r_645_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
}
case 1:
{
lean_object* v___x_679_; 
lean_dec(v_v_543_);
lean_dec(v_k_542_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 2, v_v_539_);
lean_ctor_set(v___x_547_, 1, v_k_538_);
v___x_679_ = v___x_547_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_size_541_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_538_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_539_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_l_544_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v_r_545_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
case 2:
{
lean_object* v_impl_681_; lean_object* v___x_682_; 
lean_dec(v_size_541_);
v_impl_681_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_538_, v_v_539_, v_r_545_);
v___x_682_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_544_))
{
lean_object* v_size_683_; lean_object* v_size_684_; lean_object* v_k_685_; lean_object* v_v_686_; lean_object* v_l_687_; lean_object* v_r_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_size_683_ = lean_ctor_get(v_l_544_, 0);
v_size_684_ = lean_ctor_get(v_impl_681_, 0);
v_k_685_ = lean_ctor_get(v_impl_681_, 1);
v_v_686_ = lean_ctor_get(v_impl_681_, 2);
v_l_687_ = lean_ctor_get(v_impl_681_, 3);
lean_inc(v_l_687_);
v_r_688_ = lean_ctor_get(v_impl_681_, 4);
v___x_689_ = lean_unsigned_to_nat(3u);
v___x_690_ = lean_nat_mul(v___x_689_, v_size_683_);
v___x_691_ = lean_nat_dec_lt(v___x_690_, v_size_684_);
lean_dec(v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_695_; 
lean_dec(v_l_687_);
v___x_692_ = lean_nat_add(v___x_682_, v_size_683_);
v___x_693_ = lean_nat_add(v___x_692_, v_size_684_);
lean_dec(v___x_692_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_impl_681_);
lean_ctor_set(v___x_547_, 0, v___x_693_);
v___x_695_ = v___x_547_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_696_, 3, v_l_544_);
lean_ctor_set(v_reuseFailAlloc_696_, 4, v_impl_681_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
else
{
lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_751_; 
lean_inc(v_r_688_);
lean_inc(v_v_686_);
lean_inc(v_k_685_);
lean_inc(v_size_684_);
v_isSharedCheck_751_ = !lean_is_exclusive(v_impl_681_);
if (v_isSharedCheck_751_ == 0)
{
lean_object* v_unused_752_; lean_object* v_unused_753_; lean_object* v_unused_754_; lean_object* v_unused_755_; lean_object* v_unused_756_; 
v_unused_752_ = lean_ctor_get(v_impl_681_, 4);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_impl_681_, 3);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_impl_681_, 2);
lean_dec(v_unused_754_);
v_unused_755_ = lean_ctor_get(v_impl_681_, 1);
lean_dec(v_unused_755_);
v_unused_756_ = lean_ctor_get(v_impl_681_, 0);
lean_dec(v_unused_756_);
v___x_698_ = v_impl_681_;
v_isShared_699_ = v_isSharedCheck_751_;
goto v_resetjp_697_;
}
else
{
lean_dec(v_impl_681_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_751_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v_size_700_; lean_object* v_k_701_; lean_object* v_v_702_; lean_object* v_l_703_; lean_object* v_r_704_; lean_object* v_size_705_; lean_object* v___x_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v_size_700_ = lean_ctor_get(v_l_687_, 0);
v_k_701_ = lean_ctor_get(v_l_687_, 1);
v_v_702_ = lean_ctor_get(v_l_687_, 2);
v_l_703_ = lean_ctor_get(v_l_687_, 3);
v_r_704_ = lean_ctor_get(v_l_687_, 4);
v_size_705_ = lean_ctor_get(v_r_688_, 0);
v___x_706_ = lean_unsigned_to_nat(2u);
v___x_707_ = lean_nat_mul(v___x_706_, v_size_705_);
v___x_708_ = lean_nat_dec_lt(v_size_700_, v___x_707_);
lean_dec(v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_736_; 
lean_inc(v_r_704_);
lean_inc(v_l_703_);
lean_inc(v_v_702_);
lean_inc(v_k_701_);
v_isSharedCheck_736_ = !lean_is_exclusive(v_l_687_);
if (v_isSharedCheck_736_ == 0)
{
lean_object* v_unused_737_; lean_object* v_unused_738_; lean_object* v_unused_739_; lean_object* v_unused_740_; lean_object* v_unused_741_; 
v_unused_737_ = lean_ctor_get(v_l_687_, 4);
lean_dec(v_unused_737_);
v_unused_738_ = lean_ctor_get(v_l_687_, 3);
lean_dec(v_unused_738_);
v_unused_739_ = lean_ctor_get(v_l_687_, 2);
lean_dec(v_unused_739_);
v_unused_740_ = lean_ctor_get(v_l_687_, 1);
lean_dec(v_unused_740_);
v_unused_741_ = lean_ctor_get(v_l_687_, 0);
lean_dec(v_unused_741_);
v___x_710_ = v_l_687_;
v_isShared_711_ = v_isSharedCheck_736_;
goto v_resetjp_709_;
}
else
{
lean_dec(v_l_687_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_736_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_726_; 
v___x_712_ = lean_nat_add(v___x_682_, v_size_683_);
v___x_713_ = lean_nat_add(v___x_712_, v_size_684_);
lean_dec(v_size_684_);
if (!lean_is_scalar(v_l_703_))
{
lean_object* v_size_734_; 
v_size_734_ = lean_ctor_get(v_l_703_, 0);
lean_inc(v_size_734_);
v___y_726_ = v_size_734_;
goto v___jp_725_;
}
else
{
lean_object* v___x_735_; 
v___x_735_ = lean_unsigned_to_nat(0u);
v___y_726_ = v___x_735_;
goto v___jp_725_;
}
v___jp_714_:
{
lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_718_ = lean_nat_add(v___y_716_, v___y_717_);
lean_dec(v___y_717_);
lean_dec(v___y_716_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 4, v_r_688_);
lean_ctor_set(v___x_710_, 3, v_r_704_);
lean_ctor_set(v___x_710_, 2, v_v_686_);
lean_ctor_set(v___x_710_, 1, v_k_685_);
lean_ctor_set(v___x_710_, 0, v___x_718_);
v___x_720_ = v___x_710_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_r_704_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_r_688_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 4, v___x_720_);
lean_ctor_set(v___x_698_, 3, v___y_715_);
lean_ctor_set(v___x_698_, 2, v_v_702_);
lean_ctor_set(v___x_698_, 1, v_k_701_);
lean_ctor_set(v___x_698_, 0, v___x_713_);
v___x_722_ = v___x_698_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_701_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_702_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v___y_715_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v___x_720_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
v___jp_725_:
{
lean_object* v___x_727_; lean_object* v___x_729_; 
v___x_727_ = lean_nat_add(v___x_712_, v___y_726_);
lean_dec(v___y_726_);
lean_dec(v___x_712_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_l_703_);
lean_ctor_set(v___x_547_, 0, v___x_727_);
v___x_729_ = v___x_547_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_733_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_733_, 3, v_l_544_);
lean_ctor_set(v_reuseFailAlloc_733_, 4, v_l_703_);
v___x_729_ = v_reuseFailAlloc_733_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
lean_object* v___x_730_; 
v___x_730_ = lean_nat_add(v___x_682_, v_size_705_);
if (!lean_is_scalar(v_r_704_))
{
lean_object* v_size_731_; 
v_size_731_ = lean_ctor_get(v_r_704_, 0);
lean_inc(v_size_731_);
v___y_715_ = v___x_729_;
v___y_716_ = v___x_730_;
v___y_717_ = v_size_731_;
goto v___jp_714_;
}
else
{
lean_object* v___x_732_; 
v___x_732_ = lean_unsigned_to_nat(0u);
v___y_715_ = v___x_729_;
v___y_716_ = v___x_730_;
v___y_717_ = v___x_732_;
goto v___jp_714_;
}
}
}
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_742_ = lean_nat_add(v___x_682_, v_size_683_);
v___x_743_ = lean_nat_add(v___x_742_, v_size_684_);
lean_dec(v_size_684_);
v___x_744_ = lean_nat_add(v___x_742_, v_size_700_);
lean_dec(v___x_742_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 4, v_l_687_);
lean_ctor_set(v___x_698_, 3, v_l_544_);
lean_ctor_set(v___x_698_, 2, v_v_543_);
lean_ctor_set(v___x_698_, 1, v_k_542_);
lean_ctor_set(v___x_698_, 0, v___x_744_);
v___x_746_ = v___x_698_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v_l_544_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v_l_687_);
v___x_746_ = v_reuseFailAlloc_750_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_748_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_r_688_);
lean_ctor_set(v___x_547_, 3, v___x_746_);
lean_ctor_set(v___x_547_, 2, v_v_686_);
lean_ctor_set(v___x_547_, 1, v_k_685_);
lean_ctor_set(v___x_547_, 0, v___x_743_);
v___x_748_ = v___x_547_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_r_688_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
}
}
else
{
lean_object* v_l_757_; 
v_l_757_ = lean_ctor_get(v_impl_681_, 3);
lean_inc(v_l_757_);
if (!lean_is_scalar(v_l_757_))
{
lean_object* v_r_758_; lean_object* v_k_759_; lean_object* v_v_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_783_; 
v_r_758_ = lean_ctor_get(v_impl_681_, 4);
v_k_759_ = lean_ctor_get(v_impl_681_, 1);
v_v_760_ = lean_ctor_get(v_impl_681_, 2);
v_isSharedCheck_783_ = !lean_is_exclusive(v_impl_681_);
if (v_isSharedCheck_783_ == 0)
{
lean_object* v_unused_784_; lean_object* v_unused_785_; 
v_unused_784_ = lean_ctor_get(v_impl_681_, 3);
lean_dec(v_unused_784_);
v_unused_785_ = lean_ctor_get(v_impl_681_, 0);
lean_dec(v_unused_785_);
v___x_762_ = v_impl_681_;
v_isShared_763_ = v_isSharedCheck_783_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_r_758_);
lean_inc(v_v_760_);
lean_inc(v_k_759_);
lean_dec(v_impl_681_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_783_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v_k_764_; lean_object* v_v_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_779_; 
v_k_764_ = lean_ctor_get(v_l_757_, 1);
v_v_765_ = lean_ctor_get(v_l_757_, 2);
v_isSharedCheck_779_ = !lean_is_exclusive(v_l_757_);
if (v_isSharedCheck_779_ == 0)
{
lean_object* v_unused_780_; lean_object* v_unused_781_; lean_object* v_unused_782_; 
v_unused_780_ = lean_ctor_get(v_l_757_, 4);
lean_dec(v_unused_780_);
v_unused_781_ = lean_ctor_get(v_l_757_, 3);
lean_dec(v_unused_781_);
v_unused_782_ = lean_ctor_get(v_l_757_, 0);
lean_dec(v_unused_782_);
v___x_767_ = v_l_757_;
v_isShared_768_ = v_isSharedCheck_779_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_v_765_);
lean_inc(v_k_764_);
lean_dec(v_l_757_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_779_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_769_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_758_, 2);
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 4, v_r_758_);
lean_ctor_set(v___x_767_, 3, v_r_758_);
lean_ctor_set(v___x_767_, 2, v_v_543_);
lean_ctor_set(v___x_767_, 1, v_k_542_);
lean_ctor_set(v___x_767_, 0, v___x_682_);
v___x_771_ = v___x_767_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_778_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_778_, 3, v_r_758_);
lean_ctor_set(v_reuseFailAlloc_778_, 4, v_r_758_);
v___x_771_ = v_reuseFailAlloc_778_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_object* v___x_773_; 
lean_inc(v_r_758_);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 3, v_r_758_);
lean_ctor_set(v___x_762_, 0, v___x_682_);
v___x_773_ = v___x_762_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_k_759_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v_v_760_);
lean_ctor_set(v_reuseFailAlloc_777_, 3, v_r_758_);
lean_ctor_set(v_reuseFailAlloc_777_, 4, v_r_758_);
v___x_773_ = v_reuseFailAlloc_777_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_775_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v___x_773_);
lean_ctor_set(v___x_547_, 3, v___x_771_);
lean_ctor_set(v___x_547_, 2, v_v_765_);
lean_ctor_set(v___x_547_, 1, v_k_764_);
lean_ctor_set(v___x_547_, 0, v___x_769_);
v___x_775_ = v___x_547_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v___x_769_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_k_764_);
lean_ctor_set(v_reuseFailAlloc_776_, 2, v_v_765_);
lean_ctor_set(v_reuseFailAlloc_776_, 3, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_776_, 4, v___x_773_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
}
}
else
{
lean_object* v_r_786_; 
v_r_786_ = lean_ctor_get(v_impl_681_, 4);
lean_inc(v_r_786_);
if (!lean_is_scalar(v_r_786_))
{
lean_object* v_k_787_; lean_object* v_v_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_799_; 
v_k_787_ = lean_ctor_get(v_impl_681_, 1);
v_v_788_ = lean_ctor_get(v_impl_681_, 2);
v_isSharedCheck_799_ = !lean_is_exclusive(v_impl_681_);
if (v_isSharedCheck_799_ == 0)
{
lean_object* v_unused_800_; lean_object* v_unused_801_; lean_object* v_unused_802_; 
v_unused_800_ = lean_ctor_get(v_impl_681_, 4);
lean_dec(v_unused_800_);
v_unused_801_ = lean_ctor_get(v_impl_681_, 3);
lean_dec(v_unused_801_);
v_unused_802_ = lean_ctor_get(v_impl_681_, 0);
lean_dec(v_unused_802_);
v___x_790_ = v_impl_681_;
v_isShared_791_ = v_isSharedCheck_799_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_v_788_);
lean_inc(v_k_787_);
lean_dec(v_impl_681_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_799_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_unsigned_to_nat(3u);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 4, v_l_757_);
lean_ctor_set(v___x_790_, 2, v_v_543_);
lean_ctor_set(v___x_790_, 1, v_k_542_);
lean_ctor_set(v___x_790_, 0, v___x_682_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_798_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_798_, 3, v_l_757_);
lean_ctor_set(v_reuseFailAlloc_798_, 4, v_l_757_);
v___x_794_ = v_reuseFailAlloc_798_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_796_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_r_786_);
lean_ctor_set(v___x_547_, 3, v___x_794_);
lean_ctor_set(v___x_547_, 2, v_v_788_);
lean_ctor_set(v___x_547_, 1, v_k_787_);
lean_ctor_set(v___x_547_, 0, v___x_792_);
v___x_796_ = v___x_547_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_k_787_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_v_788_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_797_, 4, v_r_786_);
v___x_796_ = v_reuseFailAlloc_797_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
return v___x_796_;
}
}
}
}
else
{
lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_803_ = lean_unsigned_to_nat(2u);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 4, v_impl_681_);
lean_ctor_set(v___x_547_, 3, v_r_786_);
lean_ctor_set(v___x_547_, 0, v___x_803_);
v___x_805_ = v___x_547_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v_r_786_);
lean_ctor_set(v_reuseFailAlloc_806_, 4, v_impl_681_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = lean_unsigned_to_nat(1u);
v___x_809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
lean_ctor_set(v___x_809_, 1, v_k_538_);
lean_ctor_set(v___x_809_, 2, v_v_539_);
lean_ctor_set(v___x_809_, 3, v_t_540_);
lean_ctor_set(v___x_809_, 4, v_t_540_);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(lean_object* v_init_810_, lean_object* v_x_811_, lean_object* v___y_812_){
_start:
{
if (!lean_is_scalar(v_x_811_))
{
lean_object* v_k_814_; lean_object* v_v_815_; lean_object* v_l_816_; lean_object* v_r_817_; lean_object* v___x_818_; lean_object* v_fst_819_; lean_object* v_snd_820_; lean_object* v_a_821_; lean_object* v___x_822_; lean_object* v_fst_823_; lean_object* v_snd_824_; lean_object* v___x_825_; 
v_k_814_ = lean_ctor_get(v_x_811_, 1);
lean_inc(v_k_814_);
v_v_815_ = lean_ctor_get(v_x_811_, 2);
lean_inc(v_v_815_);
v_l_816_ = lean_ctor_get(v_x_811_, 3);
lean_inc(v_l_816_);
v_r_817_ = lean_ctor_get(v_x_811_, 4);
lean_inc(v_r_817_);
lean_dec_ref_known(v_x_811_, 5);
v___x_818_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_810_, v_l_816_, v___y_812_);
v_fst_819_ = lean_ctor_get(v___x_818_, 0);
lean_inc(v_fst_819_);
v_snd_820_ = lean_ctor_get(v___x_818_, 1);
lean_inc(v_snd_820_);
lean_dec_ref(v___x_818_);
v_a_821_ = lean_ctor_get(v_fst_819_, 0);
lean_inc(v_a_821_);
lean_dec(v_fst_819_);
v___x_822_ = l_Lean_Server_RefInfo_toLspRefInfo(v_v_815_, v_snd_820_);
v_fst_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_fst_823_);
v_snd_824_ = lean_ctor_get(v___x_822_, 1);
lean_inc(v_snd_824_);
lean_dec_ref(v___x_822_);
v___x_825_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_814_, v_fst_823_, v_a_821_);
v_init_810_ = v___x_825_;
v_x_811_ = v_r_817_;
v___y_812_ = v_snd_824_;
goto _start;
}
else
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_827_, 0, v_init_810_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v___y_812_);
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1___boxed(lean_object* v_init_829_, lean_object* v_x_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_829_, v_x_830_, v___y_831_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object* v_refs_834_){
_start:
{
lean_object* v_refs_x27_836_; lean_object* v___x_837_; lean_object* v_fst_838_; lean_object* v_snd_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_849_; 
v_refs_x27_836_ = lean_box(1);
v___x_837_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_refs_x27_836_, v_refs_834_, v_refs_x27_836_);
v_fst_838_ = lean_ctor_get(v___x_837_, 0);
v_snd_839_ = lean_ctor_get(v___x_837_, 1);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_849_ == 0)
{
v___x_841_ = v___x_837_;
v_isShared_842_ = v_isSharedCheck_849_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_snd_839_);
lean_inc(v_fst_838_);
lean_dec(v___x_837_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_849_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v_d_844_; lean_object* v_a_848_; 
v_a_848_ = lean_ctor_get(v_fst_838_, 0);
lean_inc(v_a_848_);
lean_dec(v_fst_838_);
v_d_844_ = v_a_848_;
goto v___jp_843_;
v___jp_843_:
{
lean_object* v___x_846_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v_d_844_);
v___x_846_ = v___x_841_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_d_844_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_snd_839_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs___boxed(lean_object* v_refs_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l_Lean_Server_ModuleRefs_toLspModuleRefs(v_refs_850_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0(lean_object* v_00_u03b2_853_, lean_object* v_k_854_, lean_object* v_v_855_, lean_object* v_t_856_, lean_object* v_hl_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_854_, v_v_855_, v_t_856_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_merge(lean_object* v_a_865_, lean_object* v_b_866_){
_start:
{
lean_object* v_definition_x3f_867_; lean_object* v_usages_868_; lean_object* v___y_870_; 
v_definition_x3f_867_ = lean_ctor_get(v_b_866_, 0);
lean_inc(v_definition_x3f_867_);
v_usages_868_ = lean_ctor_get(v_b_866_, 1);
lean_inc_ref(v_usages_868_);
lean_dec_ref(v_b_866_);
if (!lean_is_scalar(v_definition_x3f_867_))
{
v___y_870_ = v_definition_x3f_867_;
goto v___jp_869_;
}
else
{
lean_object* v_definition_x3f_881_; 
v_definition_x3f_881_ = lean_ctor_get(v_a_865_, 0);
lean_inc(v_definition_x3f_881_);
v___y_870_ = v_definition_x3f_881_;
goto v___jp_869_;
}
v___jp_869_:
{
lean_object* v_usages_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_879_; 
v_usages_871_ = lean_ctor_get(v_a_865_, 1);
v_isSharedCheck_879_ = !lean_is_exclusive(v_a_865_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; 
v_unused_880_ = lean_ctor_get(v_a_865_, 0);
lean_dec(v_unused_880_);
v___x_873_ = v_a_865_;
v_isShared_874_ = v_isSharedCheck_879_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_usages_871_);
lean_dec(v_a_865_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_879_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = l_Array_append___redArg(v_usages_871_, v_usages_868_);
lean_dec_ref(v_usages_868_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 1, v___x_875_);
lean_ctor_set(v___x_873_, 0, v___y_870_);
v___x_877_ = v___x_873_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___y_870_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(uint8_t v_includeStop_882_, lean_object* v_range_883_, lean_object* v_pos_884_){
_start:
{
lean_object* v_start_885_; lean_object* v_end_886_; uint8_t v___x_887_; 
v_start_885_ = lean_ctor_get(v_range_883_, 0);
v_end_886_ = lean_ctor_get(v_range_883_, 1);
v___x_887_ = l_Lean_Lsp_instOrdPosition_ord(v_start_885_, v_pos_884_);
if (v___x_887_ == 2)
{
uint8_t v___x_888_; 
v___x_888_ = 0;
return v___x_888_;
}
else
{
if (v_includeStop_882_ == 0)
{
uint8_t v___x_889_; 
v___x_889_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_884_, v_end_886_);
if (v___x_889_ == 0)
{
uint8_t v___x_890_; 
v___x_890_ = 1;
return v___x_890_;
}
else
{
return v_includeStop_882_;
}
}
else
{
uint8_t v___x_891_; 
v___x_891_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_884_, v_end_886_);
if (v___x_891_ == 2)
{
uint8_t v___x_892_; 
v___x_892_ = 0;
return v___x_892_;
}
else
{
return v_includeStop_882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains___boxed(lean_object* v_includeStop_893_, lean_object* v_range_894_, lean_object* v_pos_895_){
_start:
{
uint8_t v_includeStop_boxed_896_; uint8_t v_res_897_; lean_object* v_r_898_; 
v_includeStop_boxed_896_ = lean_unbox(v_includeStop_893_);
v_res_897_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_boxed_896_, v_range_894_, v_pos_895_);
lean_dec_ref(v_pos_895_);
lean_dec_ref(v_range_894_);
v_r_898_ = lean_box(v_res_897_);
return v_r_898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(uint8_t v_includeStop_902_, lean_object* v_pos_903_, lean_object* v_as_904_, size_t v_sz_905_, size_t v_i_906_, lean_object* v_b_907_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = lean_usize_dec_lt(v_i_906_, v_sz_905_);
if (v___x_908_ == 0)
{
lean_object* v___x_909_; 
v___x_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_909_, 0, v_b_907_);
return v___x_909_;
}
else
{
lean_object* v___x_910_; lean_object* v_a_911_; lean_object* v___x_912_; uint8_t v___x_913_; 
lean_dec_ref(v_b_907_);
v___x_910_ = lean_box(0);
v_a_911_ = lean_array_uget_borrowed(v_as_904_, v_i_906_);
v___x_912_ = l_Lean_Lsp_RefInfo_Location_range(v_a_911_);
v___x_913_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_902_, v___x_912_, v_pos_903_);
lean_dec_ref(v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; size_t v___x_915_; size_t v___x_916_; 
v___x_914_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v___x_915_ = ((size_t)1ULL);
v___x_916_ = lean_usize_add(v_i_906_, v___x_915_);
v_i_906_ = v___x_916_;
v_b_907_ = v___x_914_;
goto _start;
}
else
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
lean_inc(v_a_911_);
v___x_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_918_, 0, v_a_911_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v___x_910_);
v___x_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
return v___x_920_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___boxed(lean_object* v_includeStop_921_, lean_object* v_pos_922_, lean_object* v_as_923_, lean_object* v_sz_924_, lean_object* v_i_925_, lean_object* v_b_926_){
_start:
{
uint8_t v_includeStop_boxed_927_; size_t v_sz_boxed_928_; size_t v_i_boxed_929_; lean_object* v_res_930_; 
v_includeStop_boxed_927_ = lean_unbox(v_includeStop_921_);
v_sz_boxed_928_ = lean_unbox_usize(v_sz_924_);
lean_dec(v_sz_924_);
v_i_boxed_929_ = lean_unbox_usize(v_i_925_);
lean_dec(v_i_925_);
v_res_930_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_boxed_927_, v_pos_922_, v_as_923_, v_sz_boxed_928_, v_i_boxed_929_, v_b_926_);
lean_dec_ref(v_as_923_);
lean_dec_ref(v_pos_922_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(lean_object* v_self_931_, lean_object* v_pos_932_, uint8_t v_includeStop_933_){
_start:
{
lean_object* v_definition_x3f_934_; lean_object* v_usages_935_; 
v_definition_x3f_934_ = lean_ctor_get(v_self_931_, 0);
v_usages_935_ = lean_ctor_get(v_self_931_, 1);
if (lean_obj_tag(v_definition_x3f_934_) == 1)
{
lean_object* v_val_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v_val_944_ = lean_ctor_get(v_definition_x3f_934_, 0);
v___x_945_ = l_Lean_Lsp_RefInfo_Location_range(v_val_944_);
v___x_946_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_933_, v___x_945_, v_pos_932_);
lean_dec_ref(v___x_945_);
if (v___x_946_ == 0)
{
goto v___jp_936_;
}
else
{
lean_inc_ref(v_definition_x3f_934_);
return v_definition_x3f_934_;
}
}
else
{
goto v___jp_936_;
}
v___jp_936_:
{
lean_object* v___x_937_; lean_object* v___x_938_; size_t v_sz_939_; size_t v___x_940_; lean_object* v___x_941_; 
v___x_937_ = lean_box(0);
v___x_938_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v_sz_939_ = lean_array_size(v_usages_935_);
v___x_940_ = ((size_t)0ULL);
v___x_941_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_933_, v_pos_932_, v_usages_935_, v_sz_939_, v___x_940_, v___x_938_);
if (!lean_is_scalar(v___x_941_))
{
lean_object* v_val_942_; lean_object* v_fst_943_; 
v_val_942_ = lean_ctor_get(v___x_941_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v___x_941_, 1);
v_fst_943_ = lean_ctor_get(v_val_942_, 0);
lean_inc(v_fst_943_);
lean_dec(v_val_942_);
if (!lean_is_scalar(v_fst_943_))
{
return v_fst_943_;
}
else
{
return v___x_937_;
}
}
else
{
return v___x_937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f___boxed(lean_object* v_self_947_, lean_object* v_pos_948_, lean_object* v_includeStop_949_){
_start:
{
uint8_t v_includeStop_boxed_950_; lean_object* v_res_951_; 
v_includeStop_boxed_950_ = lean_unbox(v_includeStop_949_);
v_res_951_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_947_, v_pos_948_, v_includeStop_boxed_950_);
lean_dec_ref(v_pos_948_);
lean_dec_ref(v_self_947_);
return v_res_951_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_RefInfo_contains(lean_object* v_self_952_, lean_object* v_pos_953_, uint8_t v_includeStop_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_952_, v_pos_953_, v_includeStop_954_);
if (!lean_is_scalar(v___x_955_))
{
uint8_t v___x_957_; 
lean_dec_ref_known(v___x_955_, 1);
v___x_957_ = 1;
return v___x_957_;
}
else
{
uint8_t v___x_956_; 
v___x_956_ = 0;
return v___x_956_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_contains___boxed(lean_object* v_self_958_, lean_object* v_pos_959_, lean_object* v_includeStop_960_){
_start:
{
uint8_t v_includeStop_boxed_961_; uint8_t v_res_962_; lean_object* v_r_963_; 
v_includeStop_boxed_961_ = lean_unbox(v_includeStop_960_);
v_res_962_ = l_Lean_Lsp_RefInfo_contains(v_self_958_, v_pos_959_, v_includeStop_boxed_961_);
lean_dec_ref(v_pos_959_);
lean_dec_ref(v_self_958_);
v_r_963_ = lean_box(v_res_962_);
return v_r_963_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(lean_object* v_pos_964_, uint8_t v_includeStop_965_, lean_object* v_init_966_, lean_object* v_x_967_){
_start:
{
if (!lean_is_scalar(v_x_967_))
{
lean_object* v_k_968_; lean_object* v_v_969_; lean_object* v_l_970_; lean_object* v_r_971_; lean_object* v___x_972_; lean_object* v_a_973_; uint8_t v___x_974_; 
v_k_968_ = lean_ctor_get(v_x_967_, 1);
lean_inc(v_k_968_);
v_v_969_ = lean_ctor_get(v_x_967_, 2);
lean_inc(v_v_969_);
v_l_970_ = lean_ctor_get(v_x_967_, 3);
lean_inc(v_l_970_);
v_r_971_ = lean_ctor_get(v_x_967_, 4);
lean_inc(v_r_971_);
lean_dec_ref_known(v_x_967_, 5);
v___x_972_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_964_, v_includeStop_965_, v_init_966_, v_l_970_);
v_a_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_a_973_);
lean_dec_ref(v___x_972_);
v___x_974_ = l_Lean_Lsp_RefInfo_contains(v_v_969_, v_pos_964_, v_includeStop_965_);
lean_dec(v_v_969_);
if (v___x_974_ == 0)
{
lean_dec(v_k_968_);
v_init_966_ = v_a_973_;
v_x_967_ = v_r_971_;
goto _start;
}
else
{
lean_object* v___x_976_; 
v___x_976_ = lean_array_push(v_a_973_, v_k_968_);
v_init_966_ = v___x_976_;
v_x_967_ = v_r_971_;
goto _start;
}
}
else
{
lean_object* v___x_978_; 
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v_init_966_);
return v___x_978_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0___boxed(lean_object* v_pos_979_, lean_object* v_includeStop_980_, lean_object* v_init_981_, lean_object* v_x_982_){
_start:
{
uint8_t v_includeStop_boxed_983_; lean_object* v_res_984_; 
v_includeStop_boxed_983_ = lean_unbox(v_includeStop_980_);
v_res_984_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_979_, v_includeStop_boxed_983_, v_init_981_, v_x_982_);
lean_dec_ref(v_pos_979_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt(lean_object* v_self_987_, lean_object* v_pos_988_, uint8_t v_includeStop_989_){
_start:
{
lean_object* v_result_990_; lean_object* v___x_991_; lean_object* v_a_992_; 
v_result_990_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_991_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_988_, v_includeStop_989_, v_result_990_, v_self_987_);
v_a_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc(v_a_992_);
lean_dec_ref(v___x_991_);
return v_a_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt___boxed(lean_object* v_self_993_, lean_object* v_pos_994_, lean_object* v_includeStop_995_){
_start:
{
uint8_t v_includeStop_boxed_996_; lean_object* v_res_997_; 
v_includeStop_boxed_996_ = lean_unbox(v_includeStop_995_);
v_res_997_ = l_Lean_Lsp_ModuleRefs_findAt(v_self_993_, v_pos_994_, v_includeStop_boxed_996_);
lean_dec_ref(v_pos_994_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(lean_object* v_pos_1001_, uint8_t v_includeStop_1002_, lean_object* v_init_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v_d_1006_; 
if (!lean_is_scalar(v_x_1004_))
{
lean_object* v_v_1009_; lean_object* v_l_1010_; lean_object* v_r_1011_; lean_object* v___x_1012_; lean_object* v_val_1013_; 
v_v_1009_ = lean_ctor_get(v_x_1004_, 2);
v_l_1010_ = lean_ctor_get(v_x_1004_, 3);
v_r_1011_ = lean_ctor_get(v_x_1004_, 4);
v___x_1012_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1001_, v_includeStop_1002_, v_init_1003_, v_l_1010_);
v_val_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_val_1013_);
lean_dec(v___x_1012_);
if (lean_obj_tag(v_val_1013_) == 0)
{
lean_object* v_a_1014_; 
v_a_1014_ = lean_ctor_get(v_val_1013_, 0);
lean_inc(v_a_1014_);
lean_dec_ref_known(v_val_1013_, 1);
v_d_1006_ = v_a_1014_;
goto v___jp_1005_;
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
lean_dec_ref_known(v_val_1013_, 1);
v___x_1015_ = lean_box(0);
v___x_1016_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_v_1009_, v_pos_1001_, v_includeStop_1002_);
if (lean_obj_tag(v___x_1016_) == 1)
{
lean_object* v_val_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1026_; 
v_val_1017_ = lean_ctor_get(v___x_1016_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_1016_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1019_ = v___x_1016_;
v_isShared_1020_ = v_isSharedCheck_1026_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_val_1017_);
lean_dec(v___x_1016_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1026_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1021_; lean_object* v___x_1023_; 
v___x_1021_ = l_Lean_Lsp_RefInfo_Location_range(v_val_1017_);
lean_dec(v_val_1017_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v___x_1021_);
v___x_1023_ = v___x_1019_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_1021_);
v___x_1023_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v___x_1015_);
v_d_1006_ = v___x_1024_;
goto v___jp_1005_;
}
}
}
else
{
lean_object* v___x_1027_; 
lean_dec(v___x_1016_);
v___x_1027_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v_init_1003_ = v___x_1027_;
v_x_1004_ = v_r_1011_;
goto _start;
}
}
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1029_, 0, v_init_1003_);
v___x_1030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
return v___x_1030_;
}
v___jp_1005_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1007_, 0, v_d_1006_);
v___x_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
return v___x_1008_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___boxed(lean_object* v_pos_1031_, lean_object* v_includeStop_1032_, lean_object* v_init_1033_, lean_object* v_x_1034_){
_start:
{
uint8_t v_includeStop_boxed_1035_; lean_object* v_res_1036_; 
v_includeStop_boxed_1035_ = lean_unbox(v_includeStop_1032_);
v_res_1036_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1031_, v_includeStop_boxed_1035_, v_init_1033_, v_x_1034_);
lean_dec(v_x_1034_);
lean_dec_ref(v_pos_1031_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f(lean_object* v_self_1037_, lean_object* v_pos_1038_, uint8_t v_includeStop_1039_){
_start:
{
lean_object* v___x_1040_; lean_object* v_val_1042_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v_val_1046_; lean_object* v_a_1047_; 
v___x_1040_ = lean_box(0);
v___x_1044_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v___x_1045_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1038_, v_includeStop_1039_, v___x_1044_, v_self_1037_);
v_val_1046_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_val_1046_);
lean_dec(v___x_1045_);
v_a_1047_ = lean_ctor_get(v_val_1046_, 0);
lean_inc(v_a_1047_);
lean_dec(v_val_1046_);
v_val_1042_ = v_a_1047_;
goto v___jp_1041_;
v___jp_1041_:
{
lean_object* v_fst_1043_; 
v_fst_1043_ = lean_ctor_get(v_val_1042_, 0);
lean_inc(v_fst_1043_);
lean_dec_ref(v_val_1042_);
if (!lean_is_scalar(v_fst_1043_))
{
return v_fst_1043_;
}
else
{
return v___x_1040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f___boxed(lean_object* v_self_1048_, lean_object* v_pos_1049_, lean_object* v_includeStop_1050_){
_start:
{
uint8_t v_includeStop_boxed_1051_; lean_object* v_res_1052_; 
v_includeStop_boxed_1051_ = lean_unbox(v_includeStop_1050_);
v_res_1052_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_self_1048_, v_pos_1049_, v_includeStop_boxed_1051_);
lean_dec_ref(v_pos_1049_);
lean_dec(v_self_1048_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object* v_j_1053_, lean_object* v_k_1054_){
_start:
{
lean_object* v___x_1055_; lean_object* v___y_1056_; uint8_t v___y_1057_; 
v___x_1055_ = l_Lean_Json_getObjValD(v_j_1053_, v_k_1054_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1055_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
lean_dec(v___x_1055_);
struct lean_results_1 _res = {v___y_1056_, v___y_1057_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object* v_j_1058_, lean_object* v_k_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_j_1058_, v_k_1059_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec_ref(v_k_1059_);
lean_dec(v_j_1058_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object* v_j_1061_, lean_object* v_k_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_Json_getObjValD(v_j_1061_, v_k_1062_);
return l_Lean_Name_fromJson_x3f(v___x_1063_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object* v_j_1066_, lean_object* v_k_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_j_1066_, v_k_1067_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec_ref(v_k_1067_);
lean_dec(v_j_1066_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(lean_object* v_init_1073_, lean_object* v_x_1074_){
_start:
{
if (!lean_is_scalar(v_x_1074_))
{
lean_object* v_k_1075_; lean_object* v_v_1076_; lean_object* v_l_1077_; lean_object* v_r_1078_; lean_object* v___y_1079_; uint8_t v___y_1080_; 
v_k_1075_ = lean_ctor_get(v_x_1074_, 1);
lean_inc(v_k_1075_);
v_v_1076_ = lean_ctor_get(v_x_1074_, 2);
lean_inc(v_v_1076_);
v_l_1077_ = lean_ctor_get(v_x_1074_, 3);
lean_inc(v_l_1077_);
v_r_1078_ = lean_ctor_get(v_x_1074_, 4);
lean_inc(v_r_1078_);
lean_dec_ref_known(v_x_1074_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(v_init_1073_, v_l_1077_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_dec(v_r_1078_);
lean_dec(v_v_1076_);
lean_dec(v_k_1075_);
struct lean_results_1 _res = {v___y_1079_, v___y_1080_};
return _res;
}
else
{
if (lean_obj_tag(v_v_1076_) == 4)
{
lean_object* v_elems_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v_elems_1081_ = lean_ctor_get(v_v_1076_, 0);
lean_inc_ref(v_elems_1081_);
lean_dec_ref_known(v_v_1076_, 1);
v___x_1082_ = lean_array_get_size(v_elems_1081_);
v___x_1083_ = lean_unsigned_to_nat(8u);
v___x_1084_ = lean_nat_dec_eq(v___x_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; uint8_t v_tag_1088_; 
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v___x_1085_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0));
v___x_1086_ = l_Nat_reprFast(v___x_1082_);
v___x_1087_ = lean_string_append(v___x_1085_, v___x_1086_);
lean_dec_ref(v___x_1086_);
v_tag_1088_ = 0;
struct lean_results_1 _res = {v___x_1087_, v_tag_1088_};
return _res;
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___y_1092_; uint8_t v___y_1093_; 
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_unsigned_to_nat(0u);
v___x_1091_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1090_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1091_);
v___y_1092_ = _res.v0;
v___y_1093_ = _res.v1;
}
if (v___y_1093_ == 0)
{
uint8_t v_tag_1094_; 
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1094_ = 0;
struct lean_results_1 _res = {v___y_1092_, v_tag_1094_};
return _res;
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
v___x_1095_ = lean_unsigned_to_nat(1u);
v___x_1096_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1095_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1096_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
uint8_t v_tag_1099_; 
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___y_1097_, v_tag_1099_};
return _res;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___y_1102_; uint8_t v___y_1103_; 
v___x_1100_ = lean_unsigned_to_nat(2u);
v___x_1101_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1100_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1101_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
uint8_t v_tag_1104_; 
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1104_ = 0;
struct lean_results_1 _res = {v___y_1102_, v_tag_1104_};
return _res;
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1105_ = lean_unsigned_to_nat(3u);
v___x_1106_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1105_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1106_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
uint8_t v_tag_1109_; 
lean_dec(v___y_1102_);
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v___y_1107_, v_tag_1109_};
return _res;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v___x_1110_ = lean_unsigned_to_nat(4u);
v___x_1111_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1110_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1111_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
uint8_t v_tag_1114_; 
lean_dec(v___y_1107_);
lean_dec(v___y_1102_);
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1114_ = 0;
struct lean_results_1 _res = {v___y_1112_, v_tag_1114_};
return _res;
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___y_1117_; uint8_t v___y_1118_; 
v___x_1115_ = lean_unsigned_to_nat(5u);
v___x_1116_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1115_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1116_);
v___y_1117_ = _res.v0;
v___y_1118_ = _res.v1;
}
if (v___y_1118_ == 0)
{
uint8_t v_tag_1119_; 
lean_dec(v___y_1112_);
lean_dec(v___y_1107_);
lean_dec(v___y_1102_);
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1119_ = 0;
struct lean_results_1 _res = {v___y_1117_, v_tag_1119_};
return _res;
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___y_1122_; uint8_t v___y_1123_; 
v___x_1120_ = lean_unsigned_to_nat(6u);
v___x_1121_ = lean_array_get_borrowed(v___x_1089_, v_elems_1081_, v___x_1120_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1121_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
uint8_t v_tag_1124_; 
lean_dec(v___y_1117_);
lean_dec(v___y_1112_);
lean_dec(v___y_1107_);
lean_dec(v___y_1102_);
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec_ref(v_elems_1081_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___y_1122_, v_tag_1124_};
return _res;
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___y_1127_; uint8_t v___y_1128_; 
v___x_1125_ = lean_unsigned_to_nat(7u);
v___x_1126_ = lean_array_get(v___x_1089_, v_elems_1081_, v___x_1125_);
lean_dec_ref(v_elems_1081_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1126_);
v___y_1127_ = _res.v0;
v___y_1128_ = _res.v1;
}
lean_dec(v___x_1126_);
if (v___y_1128_ == 0)
{
uint8_t v_tag_1129_; 
lean_dec(v___y_1122_);
lean_dec(v___y_1117_);
lean_dec(v___y_1112_);
lean_dec(v___y_1107_);
lean_dec(v___y_1102_);
lean_dec(v___y_1097_);
lean_dec(v___y_1092_);
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_k_1075_);
v_tag_1129_ = 0;
struct lean_results_1 _res = {v___y_1127_, v_tag_1129_};
return _res;
}
else
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1130_, 0, v___y_1092_);
lean_ctor_set(v___x_1130_, 1, v___y_1097_);
lean_ctor_set(v___x_1130_, 2, v___y_1102_);
lean_ctor_set(v___x_1130_, 3, v___y_1107_);
lean_ctor_set(v___x_1130_, 4, v___y_1112_);
lean_ctor_set(v___x_1130_, 5, v___y_1117_);
lean_ctor_set(v___x_1130_, 6, v___y_1122_);
lean_ctor_set(v___x_1130_, 7, v___y_1127_);
v___x_1131_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_1075_, v___x_1130_, v___y_1079_);
v_init_1073_ = v___x_1131_;
v_x_1074_ = v_r_1078_;
goto _start;
}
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
lean_object* v___x_1134_; 
lean_dec(v___y_1079_);
lean_dec(v_r_1078_);
lean_dec(v_v_1076_);
lean_dec(v_k_1075_);
v___x_1134_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1134_);
lean_dec_ref(v___x_1134_);
return _res;
}
}
}
else
{
uint8_t v_tag_1135_; 
v_tag_1135_ = 1;
struct lean_results_1 _res = {v_init_1073_, v_tag_1135_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___boxed(lean_object* v_init_1136_, lean_object* v_x_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(v_init_1136_, v_x_1137_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(lean_object* v_j_1139_, lean_object* v_k_1140_){
_start:
{
lean_object* v___x_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v___x_1141_ = l_Lean_Json_getObjValD(v_j_1139_, v_k_1140_);
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v___x_1141_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
lean_dec(v___x_1141_);
if (v___y_1143_ == 0)
{
uint8_t v_tag_1144_; 
v_tag_1144_ = 0;
struct lean_results_1 _res = {v___y_1142_, v_tag_1144_};
return _res;
}
else
{
lean_object* v___x_1145_; 
v___x_1145_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(v___x_1145_, v___y_1142_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4___boxed(lean_object* v_j_1148_, lean_object* v_k_1149_){
_start:
{
lean_object* v_res_1150_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(v_j_1148_, v_k_1149_);
v_res_1150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1150_, 0, _res.v0);
}
lean_dec_ref(v_k_1149_);
lean_dec(v_j_1148_);
return v_res_1150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(size_t v_sz_1151_, size_t v_i_1152_, lean_object* v_bs_1153_){
_start:
{
uint8_t v___x_1154_; 
v___x_1154_ = lean_usize_dec_lt(v_i_1152_, v_sz_1151_);
if (v___x_1154_ == 0)
{
uint8_t v_tag_1155_; 
v_tag_1155_ = 1;
struct lean_results_1 _res = {v_bs_1153_, v_tag_1155_};
return _res;
}
else
{
lean_object* v_v_1156_; lean_object* v___x_1157_; lean_object* v_bs_x27_1158_; size_t v___x_1159_; size_t v___x_1160_; lean_object* v___x_1161_; 
v_v_1156_ = lean_array_uget(v_bs_1153_, v_i_1152_);
v___x_1157_ = lean_unsigned_to_nat(0u);
v_bs_x27_1158_ = lean_array_uset(v_bs_1153_, v_i_1152_, v___x_1157_);
v___x_1159_ = ((size_t)1ULL);
v___x_1160_ = lean_usize_add(v_i_1152_, v___x_1159_);
v___x_1161_ = lean_array_uset(v_bs_x27_1158_, v_i_1152_, v_v_1156_);
v_i_1152_ = v___x_1160_;
v_bs_1153_ = v___x_1161_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13___boxed(lean_object* v_sz_1164_, lean_object* v_i_1165_, lean_object* v_bs_1166_){
_start:
{
size_t v_sz_boxed_1167_; size_t v_i_boxed_1168_; lean_object* v_res_1169_; 
v_sz_boxed_1167_ = lean_unbox_usize(v_sz_1164_);
lean_dec(v_sz_1164_);
v_i_boxed_1168_ = lean_unbox_usize(v_i_1165_);
lean_dec(v_i_1165_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(v_sz_boxed_1167_, v_i_boxed_1168_, v_bs_1166_);
v_res_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1169_, 0, _res.v0);
}
return v_res_1169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(lean_object* v_x_1172_){
_start:
{
if (lean_obj_tag(v_x_1172_) == 4)
{
lean_object* v_elems_1173_; size_t v_sz_1174_; size_t v___x_1175_; 
v_elems_1173_ = lean_ctor_get(v_x_1172_, 0);
lean_inc_ref(v_elems_1173_);
lean_dec_ref_known(v_x_1172_, 1);
v_sz_1174_ = lean_array_size(v_elems_1173_);
v___x_1175_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(v_sz_1174_, v___x_1175_, v_elems_1173_);
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v_tag_1184_; 
v___x_1178_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1179_ = lean_unsigned_to_nat(80u);
v___x_1180_ = l_Lean_Json_pretty(v_x_1172_, v___x_1179_);
v___x_1181_ = lean_string_append(v___x_1178_, v___x_1180_);
lean_dec_ref(v___x_1180_);
v___x_1182_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1183_ = lean_string_append(v___x_1181_, v___x_1182_);
v_tag_1184_ = 0;
struct lean_results_1 _res = {v___x_1183_, v_tag_1184_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___boxed(lean_object* v_x_1185_){
_start:
{
lean_object* v_res_1186_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_x_1185_);
v_res_1186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1186_, 0, _res.v0);
}
return v_res_1186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(size_t v_sz_1187_, size_t v_i_1188_, lean_object* v_bs_1189_){
_start:
{
uint8_t v___x_1190_; 
v___x_1190_ = lean_usize_dec_lt(v_i_1188_, v_sz_1187_);
if (v___x_1190_ == 0)
{
uint8_t v_tag_1191_; 
v_tag_1191_ = 1;
struct lean_results_1 _res = {v_bs_1189_, v_tag_1191_};
return _res;
}
else
{
lean_object* v_v_1192_; lean_object* v___y_1193_; uint8_t v___y_1194_; 
v_v_1192_ = lean_array_uget_borrowed(v_bs_1189_, v_i_1188_);
lean_inc(v_v_1192_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_v_1192_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
uint8_t v_tag_1195_; 
lean_dec_ref(v_bs_1189_);
v_tag_1195_ = 0;
struct lean_results_1 _res = {v___y_1193_, v_tag_1195_};
return _res;
}
else
{
lean_object* v___x_1196_; lean_object* v_bs_x27_1197_; size_t v___x_1198_; size_t v___x_1199_; lean_object* v___x_1200_; 
v___x_1196_ = lean_unsigned_to_nat(0u);
v_bs_x27_1197_ = lean_array_uset(v_bs_1189_, v_i_1188_, v___x_1196_);
v___x_1198_ = ((size_t)1ULL);
v___x_1199_ = lean_usize_add(v_i_1188_, v___x_1198_);
v___x_1200_ = lean_array_uset(v_bs_x27_1197_, v_i_1188_, v___y_1193_);
v_i_1188_ = v___x_1199_;
v_bs_1189_ = v___x_1200_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9___boxed(lean_object* v_sz_1203_, lean_object* v_i_1204_, lean_object* v_bs_1205_){
_start:
{
size_t v_sz_boxed_1206_; size_t v_i_boxed_1207_; lean_object* v_res_1208_; 
v_sz_boxed_1206_ = lean_unbox_usize(v_sz_1203_);
lean_dec(v_sz_1203_);
v_i_boxed_1207_ = lean_unbox_usize(v_i_1204_);
lean_dec(v_i_1204_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(v_sz_boxed_1206_, v_i_boxed_1207_, v_bs_1205_);
v_res_1208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1208_, 0, _res.v0);
}
return v_res_1208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(lean_object* v_x_1209_){
_start:
{
if (lean_obj_tag(v_x_1209_) == 4)
{
lean_object* v_elems_1210_; size_t v_sz_1211_; size_t v___x_1212_; 
v_elems_1210_ = lean_ctor_get(v_x_1209_, 0);
lean_inc_ref(v_elems_1210_);
lean_dec_ref_known(v_x_1209_, 1);
v_sz_1211_ = lean_array_size(v_elems_1210_);
v___x_1212_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(v_sz_1211_, v___x_1212_, v_elems_1210_);
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; uint8_t v_tag_1221_; 
v___x_1215_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1216_ = lean_unsigned_to_nat(80u);
v___x_1217_ = l_Lean_Json_pretty(v_x_1209_, v___x_1216_);
v___x_1218_ = lean_string_append(v___x_1215_, v___x_1217_);
lean_dec_ref(v___x_1217_);
v___x_1219_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1220_ = lean_string_append(v___x_1218_, v___x_1219_);
v_tag_1221_ = 0;
struct lean_results_1 _res = {v___x_1220_, v_tag_1221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6___boxed(lean_object* v_x_1222_){
_start:
{
lean_object* v_res_1223_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(v_x_1222_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
return v_res_1223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(lean_object* v_j_1224_, lean_object* v_k_1225_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Json_getObjValD(v_j_1224_, v_k_1225_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(v___x_1226_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4___boxed(lean_object* v_j_1229_, lean_object* v_k_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v_j_1229_, v_k_1230_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec_ref(v_k_1230_);
lean_dec(v_j_1229_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(size_t v_sz_1234_, size_t v_i_1235_, lean_object* v_bs_1236_){
_start:
{
uint8_t v___x_1237_; 
v___x_1237_ = lean_usize_dec_lt(v_i_1235_, v_sz_1234_);
if (v___x_1237_ == 0)
{
uint8_t v_tag_1238_; 
v_tag_1238_ = 1;
struct lean_results_1 _res = {v_bs_1236_, v_tag_1238_};
return _res;
}
else
{
lean_object* v_v_1239_; lean_object* v___x_1240_; lean_object* v_bs_x27_1241_; lean_object* v_a_1243_; lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1280_; 
v_v_1239_ = lean_array_uget(v_bs_1236_, v_i_1235_);
v___x_1240_ = lean_unsigned_to_nat(0u);
v_bs_x27_1241_ = lean_array_uset(v_bs_1236_, v_i_1235_, v___x_1240_);
v___x_1249_ = lean_array_get_size(v_v_1239_);
v___x_1250_ = lean_unsigned_to_nat(4u);
v___x_1280_ = lean_nat_dec_eq(v___x_1249_, v___x_1250_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = lean_unsigned_to_nat(5u);
v___x_1282_ = lean_nat_dec_eq(v___x_1249_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v_tag_1286_; 
lean_dec_ref(v_bs_x27_1241_);
lean_dec(v_v_1239_);
v___x_1283_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1));
v___x_1284_ = l_Nat_reprFast(v___x_1249_);
v___x_1285_ = lean_string_append(v___x_1283_, v___x_1284_);
lean_dec_ref(v___x_1284_);
v_tag_1286_ = 0;
struct lean_results_1 _res = {v___x_1285_, v_tag_1286_};
return _res;
}
else
{
goto v___jp_1251_;
}
}
else
{
goto v___jp_1251_;
}
v___jp_1242_:
{
size_t v___x_1244_; size_t v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = ((size_t)1ULL);
v___x_1245_ = lean_usize_add(v_i_1235_, v___x_1244_);
v___x_1246_ = lean_array_uset(v_bs_x27_1241_, v_i_1235_, v_a_1243_);
v_i_1235_ = v___x_1245_;
v_bs_1236_ = v___x_1246_;
goto _start;
}
v___jp_1251_:
{
lean_object* v___x_1252_; lean_object* v___y_1253_; uint8_t v___y_1254_; 
v___x_1252_ = lean_array_fget_borrowed(v_v_1239_, v___x_1240_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1252_);
v___y_1253_ = _res.v0;
v___y_1254_ = _res.v1;
}
if (v___y_1254_ == 0)
{
uint8_t v_tag_1255_; 
lean_dec_ref(v_bs_x27_1241_);
lean_dec(v_v_1239_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v___y_1253_, v_tag_1255_};
return _res;
}
else
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___y_1258_; uint8_t v___y_1259_; 
v___x_1256_ = lean_unsigned_to_nat(1u);
v___x_1257_ = lean_array_fget_borrowed(v_v_1239_, v___x_1256_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1257_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
uint8_t v_tag_1260_; 
lean_dec(v___y_1253_);
lean_dec_ref(v_bs_x27_1241_);
lean_dec(v_v_1239_);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___y_1258_, v_tag_1260_};
return _res;
}
else
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___y_1263_; uint8_t v___y_1264_; 
v___x_1261_ = lean_unsigned_to_nat(2u);
v___x_1262_ = lean_array_fget_borrowed(v_v_1239_, v___x_1261_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1262_);
v___y_1263_ = _res.v0;
v___y_1264_ = _res.v1;
}
if (v___y_1264_ == 0)
{
uint8_t v_tag_1265_; 
lean_dec(v___y_1258_);
lean_dec(v___y_1253_);
lean_dec_ref(v_bs_x27_1241_);
lean_dec(v_v_1239_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___y_1263_, v_tag_1265_};
return _res;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___y_1268_; uint8_t v___y_1269_; 
v___x_1266_ = lean_unsigned_to_nat(3u);
v___x_1267_ = lean_array_fget_borrowed(v_v_1239_, v___x_1266_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1267_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
if (v___y_1269_ == 0)
{
uint8_t v_tag_1270_; 
lean_dec(v___y_1263_);
lean_dec(v___y_1258_);
lean_dec(v___y_1253_);
lean_dec_ref(v_bs_x27_1241_);
lean_dec(v_v_1239_);
v_tag_1270_ = 0;
struct lean_results_1 _res = {v___y_1268_, v_tag_1270_};
return _res;
}
else
{
lean_object* v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = lean_unsigned_to_nat(5u);
v___x_1272_ = lean_nat_dec_eq(v___x_1249_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
lean_dec(v_v_1239_);
v___x_1273_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0));
v___x_1274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1274_, 0, v___y_1253_);
lean_ctor_set(v___x_1274_, 1, v___y_1258_);
lean_ctor_set(v___x_1274_, 2, v___y_1263_);
lean_ctor_set(v___x_1274_, 3, v___y_1268_);
lean_ctor_set(v___x_1274_, 4, v___x_1273_);
v_a_1243_ = v___x_1274_;
goto v___jp_1242_;
}
else
{
lean_object* v___x_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v___x_1275_ = lean_array_fget(v_v_1239_, v___x_1250_);
lean_dec(v_v_1239_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1275_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
lean_dec(v___x_1275_);
if (v___y_1277_ == 0)
{
uint8_t v_tag_1278_; 
lean_dec(v___y_1268_);
lean_dec(v___y_1263_);
lean_dec(v___y_1258_);
lean_dec(v___y_1253_);
lean_dec_ref(v_bs_x27_1241_);
v_tag_1278_ = 0;
struct lean_results_1 _res = {v___y_1276_, v_tag_1278_};
return _res;
}
else
{
lean_object* v___x_1279_; 
v___x_1279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1279_, 0, v___y_1253_);
lean_ctor_set(v___x_1279_, 1, v___y_1258_);
lean_ctor_set(v___x_1279_, 2, v___y_1263_);
lean_ctor_set(v___x_1279_, 3, v___y_1268_);
lean_ctor_set(v___x_1279_, 4, v___y_1276_);
v_a_1243_ = v___x_1279_;
goto v___jp_1242_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___boxed(lean_object* v_sz_1287_, lean_object* v_i_1288_, lean_object* v_bs_1289_){
_start:
{
size_t v_sz_boxed_1290_; size_t v_i_boxed_1291_; lean_object* v_res_1292_; 
v_sz_boxed_1290_ = lean_unbox_usize(v_sz_1287_);
lean_dec(v_sz_1287_);
v_i_boxed_1291_ = lean_unbox_usize(v_i_1288_);
lean_dec(v_i_1288_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(v_sz_boxed_1290_, v_i_boxed_1291_, v_bs_1289_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(lean_object* v_x_1295_){
_start:
{
if (lean_obj_tag(v_x_1295_) == 0)
{
lean_object* v___x_1296_; 
v___x_1296_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1296_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1296_);
lean_dec_ref(v___x_1296_);
return _res;
}
else
{
lean_object* v___y_1297_; uint8_t v___y_1298_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_x_1295_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
uint8_t v_tag_1299_; 
v_tag_1299_ = 0;
struct lean_results_1 _res = {v___y_1297_, v_tag_1299_};
return _res;
}
else
{
lean_object* v___x_1300_; uint8_t v_tag_1301_; 
v___x_1300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1300_, 0, v___y_1297_);
v_tag_1301_ = 1;
struct lean_results_1 _res = {v___x_1300_, v_tag_1301_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___boxed(lean_object* v_x_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(v_x_1302_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(lean_object* v_j_1304_, lean_object* v_k_1305_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Lean_Json_getObjValD(v_j_1304_, v_k_1305_);
return l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(v___x_1306_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6___boxed(lean_object* v_j_1309_, lean_object* v_k_1310_){
_start:
{
lean_object* v_res_1311_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v_j_1309_, v_k_1310_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec_ref(v_k_1310_);
lean_dec(v_j_1309_);
return v_res_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(lean_object* v_upperBound_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_b_1317_){
_start:
{
uint8_t v___x_1318_; 
v___x_1318_ = lean_nat_dec_lt(v_a_1316_, v_upperBound_1314_);
if (v___x_1318_ == 0)
{
uint8_t v_tag_1319_; 
lean_dec(v_a_1316_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v_b_1317_, v_tag_1319_};
return _res;
}
else
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___y_1323_; uint8_t v___y_1324_; 
v___x_1320_ = lean_unsigned_to_nat(2u);
v___x_1321_ = lean_nat_mul(v___x_1320_, v_a_1316_);
v___x_1322_ = lean_array_fget_borrowed(v_a_1315_, v___x_1321_);
lean_inc(v___x_1322_);
{
struct lean_results_1 _res = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1322_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
uint8_t v_tag_1325_; 
lean_dec(v___x_1321_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1325_ = 0;
struct lean_results_1 _res = {v___y_1323_, v_tag_1325_};
return _res;
}
else
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v_definition_x3f_1330_; lean_object* v_a_1346_; lean_object* v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v___x_1326_ = lean_unsigned_to_nat(1u);
v___x_1327_ = lean_nat_add(v___x_1321_, v___x_1326_);
lean_dec(v___x_1321_);
v___x_1328_ = lean_array_fget_borrowed(v_a_1315_, v___x_1327_);
lean_dec(v___x_1327_);
v___x_1348_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v___x_1328_, v___x_1348_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
uint8_t v_tag_1351_; 
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1351_ = 0;
struct lean_results_1 _res = {v___y_1349_, v_tag_1351_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1349_))
{
lean_object* v_val_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; uint8_t v___x_1384_; 
v_val_1353_ = lean_ctor_get(v___y_1349_, 0);
lean_inc(v_val_1353_);
lean_dec_ref_known(v___y_1349_, 1);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_array_get_size(v_val_1353_);
v___x_1356_ = lean_unsigned_to_nat(4u);
v___x_1384_ = lean_nat_dec_eq(v___x_1355_, v___x_1356_);
if (v___x_1384_ == 0)
{
lean_object* v___x_1385_; uint8_t v___x_1386_; 
v___x_1385_ = lean_unsigned_to_nat(5u);
v___x_1386_ = lean_nat_dec_eq(v___x_1355_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v_tag_1390_; 
lean_dec(v_val_1353_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v___x_1387_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1));
v___x_1388_ = l_Nat_reprFast(v___x_1355_);
v___x_1389_ = lean_string_append(v___x_1387_, v___x_1388_);
lean_dec_ref(v___x_1388_);
v_tag_1390_ = 0;
struct lean_results_1 _res = {v___x_1389_, v_tag_1390_};
return _res;
}
else
{
goto v___jp_1357_;
}
}
else
{
goto v___jp_1357_;
}
v___jp_1357_:
{
lean_object* v___x_1358_; lean_object* v___y_1359_; uint8_t v___y_1360_; 
v___x_1358_ = lean_array_fget_borrowed(v_val_1353_, v___x_1354_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1358_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
uint8_t v_tag_1361_; 
lean_dec(v_val_1353_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1361_ = 0;
struct lean_results_1 _res = {v___y_1359_, v_tag_1361_};
return _res;
}
else
{
lean_object* v___x_1362_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
v___x_1362_ = lean_array_fget_borrowed(v_val_1353_, v___x_1326_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1362_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
uint8_t v_tag_1365_; 
lean_dec(v___y_1359_);
lean_dec(v_val_1353_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1365_ = 0;
struct lean_results_1 _res = {v___y_1363_, v_tag_1365_};
return _res;
}
else
{
lean_object* v___x_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; 
v___x_1366_ = lean_array_fget_borrowed(v_val_1353_, v___x_1320_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1366_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
uint8_t v_tag_1369_; 
lean_dec(v___y_1363_);
lean_dec(v___y_1359_);
lean_dec(v_val_1353_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1369_ = 0;
struct lean_results_1 _res = {v___y_1367_, v_tag_1369_};
return _res;
}
else
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___y_1372_; uint8_t v___y_1373_; 
v___x_1370_ = lean_unsigned_to_nat(3u);
v___x_1371_ = lean_array_fget_borrowed(v_val_1353_, v___x_1370_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1371_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
uint8_t v_tag_1374_; 
lean_dec(v___y_1367_);
lean_dec(v___y_1363_);
lean_dec(v___y_1359_);
lean_dec(v_val_1353_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1374_ = 0;
struct lean_results_1 _res = {v___y_1372_, v_tag_1374_};
return _res;
}
else
{
lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1375_ = lean_unsigned_to_nat(5u);
v___x_1376_ = lean_nat_dec_eq(v___x_1355_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
lean_dec(v_val_1353_);
v___x_1377_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0));
v___x_1378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1378_, 0, v___y_1359_);
lean_ctor_set(v___x_1378_, 1, v___y_1363_);
lean_ctor_set(v___x_1378_, 2, v___y_1367_);
lean_ctor_set(v___x_1378_, 3, v___y_1372_);
lean_ctor_set(v___x_1378_, 4, v___x_1377_);
v_a_1346_ = v___x_1378_;
goto v___jp_1345_;
}
else
{
lean_object* v___x_1379_; lean_object* v___y_1380_; uint8_t v___y_1381_; 
v___x_1379_ = lean_array_fget(v_val_1353_, v___x_1356_);
lean_dec(v_val_1353_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1379_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
lean_dec(v___x_1379_);
if (v___y_1381_ == 0)
{
uint8_t v_tag_1382_; 
lean_dec(v___y_1372_);
lean_dec(v___y_1367_);
lean_dec(v___y_1363_);
lean_dec(v___y_1359_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1382_ = 0;
struct lean_results_1 _res = {v___y_1380_, v_tag_1382_};
return _res;
}
else
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1383_, 0, v___y_1359_);
lean_ctor_set(v___x_1383_, 1, v___y_1363_);
lean_ctor_set(v___x_1383_, 2, v___y_1367_);
lean_ctor_set(v___x_1383_, 3, v___y_1372_);
lean_ctor_set(v___x_1383_, 4, v___y_1380_);
v_a_1346_ = v___x_1383_;
goto v___jp_1345_;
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
lean_object* v___x_1352_; 
v___x_1352_ = lean_box(0);
v_definition_x3f_1330_ = v___x_1352_;
goto v___jp_1329_;
}
}
v___jp_1329_:
{
lean_object* v___x_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; 
v___x_1331_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v___x_1328_, v___x_1331_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
if (v___y_1333_ == 0)
{
uint8_t v_tag_1334_; 
lean_dec(v_definition_x3f_1330_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___y_1332_, v_tag_1334_};
return _res;
}
else
{
size_t v_sz_1335_; size_t v___x_1336_; lean_object* v___y_1337_; uint8_t v___y_1338_; 
v_sz_1335_ = lean_array_size(v___y_1332_);
v___x_1336_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(v_sz_1335_, v___x_1336_, v___y_1332_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
uint8_t v_tag_1339_; 
lean_dec(v_definition_x3f_1330_);
lean_dec(v___y_1323_);
lean_dec(v_b_1317_);
lean_dec(v_a_1316_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v___y_1337_, v_tag_1339_};
return _res;
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1340_, 0, v_definition_x3f_1330_);
lean_ctor_set(v___x_1340_, 1, v___y_1337_);
v___x_1341_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v___y_1323_, v___x_1340_, v_b_1317_);
v___x_1342_ = lean_nat_add(v_a_1316_, v___x_1326_);
lean_dec(v_a_1316_);
v_a_1316_ = v___x_1342_;
v_b_1317_ = v___x_1341_;
goto _start;
}
}
}
v___jp_1345_:
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1347_, 0, v_a_1346_);
v_definition_x3f_1330_ = v___x_1347_;
goto v___jp_1329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___boxed(lean_object* v_upperBound_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_b_1394_){
_start:
{
lean_object* v_res_1395_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1391_, v_a_1392_, v_a_1393_, v_b_1394_);
v_res_1395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1395_, 0, _res.v0);
}
lean_dec_ref(v_a_1392_);
lean_dec(v_upperBound_1391_);
return v_res_1395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object* v_j_1399_, lean_object* v_k_1400_){
_start:
{
lean_object* v___x_1401_; lean_object* v___y_1402_; uint8_t v___y_1403_; 
v___x_1401_ = l_Lean_Json_getObjValD(v_j_1399_, v_k_1400_);
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v___x_1401_);
v___y_1402_ = _res.v0;
v___y_1403_ = _res.v1;
}
lean_dec(v___x_1401_);
if (v___y_1403_ == 0)
{
uint8_t v_tag_1404_; 
v_tag_1404_ = 0;
struct lean_results_1 _res = {v___y_1402_, v_tag_1404_};
return _res;
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v___x_1405_ = lean_array_get_size(v___y_1402_);
v___x_1406_ = lean_unsigned_to_nat(2u);
v___x_1407_ = lean_nat_mod(v___x_1405_, v___x_1406_);
v___x_1408_ = lean_unsigned_to_nat(0u);
v___x_1409_ = lean_nat_dec_eq(v___x_1407_, v___x_1408_);
lean_dec(v___x_1407_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; 
lean_dec(v___y_1402_);
v___x_1410_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1410_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1410_);
lean_dec_ref(v___x_1410_);
return _res;
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___y_1414_; uint8_t v___y_1415_; 
v___x_1411_ = lean_box(1);
v___x_1412_ = lean_unsigned_to_nat(1u);
v___x_1413_ = lean_nat_shiftr(v___x_1405_, v___x_1412_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v___x_1413_, v___y_1402_, v___x_1408_, v___x_1411_);
v___y_1414_ = _res.v0;
v___y_1415_ = _res.v1;
}
lean_dec(v___y_1402_);
lean_dec(v___x_1413_);
struct lean_results_1 _res = {v___y_1414_, v___y_1415_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object* v_j_1416_, lean_object* v_k_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_j_1416_, v_k_1417_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec_ref(v_k_1417_);
lean_dec(v_j_1416_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(size_t v_sz_1422_, size_t v_i_1423_, lean_object* v_bs_1424_){
_start:
{
uint8_t v___x_1427_; 
v___x_1427_ = lean_usize_dec_lt(v_i_1423_, v_sz_1422_);
if (v___x_1427_ == 0)
{
uint8_t v_tag_1428_; 
v_tag_1428_ = 1;
struct lean_results_1 _res = {v_bs_1424_, v_tag_1428_};
return _res;
}
else
{
lean_object* v_v_1429_; 
v_v_1429_ = lean_array_uget_borrowed(v_bs_1424_, v_i_1423_);
if (lean_obj_tag(v_v_1429_) == 4)
{
lean_object* v_elems_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v_elems_1430_ = lean_ctor_get(v_v_1429_, 0);
v___x_1431_ = lean_array_get_size(v_elems_1430_);
v___x_1432_ = lean_unsigned_to_nat(4u);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_dec_ref(v_bs_1424_);
goto v___jp_1425_;
}
else
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; 
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = lean_array_fget_borrowed(v_elems_1430_, v___x_1434_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1435_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
uint8_t v_tag_1438_; 
lean_dec_ref(v_bs_1424_);
v_tag_1438_ = 0;
struct lean_results_1 _res = {v___y_1436_, v_tag_1438_};
return _res;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v___x_1439_ = lean_unsigned_to_nat(1u);
v___x_1440_ = lean_array_fget_borrowed(v_elems_1430_, v___x_1439_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1440_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
uint8_t v_tag_1443_; 
lean_dec(v___y_1436_);
lean_dec_ref(v_bs_1424_);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v___y_1441_, v_tag_1443_};
return _res;
}
else
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___y_1446_; uint8_t v___y_1447_; 
v___x_1444_ = lean_unsigned_to_nat(2u);
v___x_1445_ = lean_array_fget_borrowed(v_elems_1430_, v___x_1444_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1445_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
uint8_t v_tag_1448_; 
lean_dec(v___y_1441_);
lean_dec(v___y_1436_);
lean_dec_ref(v_bs_1424_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___y_1446_, v_tag_1448_};
return _res;
}
else
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___y_1451_; uint8_t v___y_1452_; 
v___x_1449_ = lean_unsigned_to_nat(3u);
v___x_1450_ = lean_array_fget_borrowed(v_elems_1430_, v___x_1449_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1450_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
uint8_t v_tag_1453_; 
lean_dec(v___y_1446_);
lean_dec(v___y_1441_);
lean_dec(v___y_1436_);
lean_dec_ref(v_bs_1424_);
v_tag_1453_ = 0;
struct lean_results_1 _res = {v___y_1451_, v_tag_1453_};
return _res;
}
else
{
lean_object* v_bs_x27_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; uint8_t v___x_1457_; uint8_t v___x_1458_; size_t v___x_1459_; size_t v___x_1460_; lean_object* v___x_1461_; 
v_bs_x27_1454_ = lean_array_uset(v_bs_1424_, v_i_1423_, v___x_1434_);
v___x_1455_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1455_, 0, v___y_1436_);
v___x_1456_ = lean_unbox(v___y_1441_);
lean_dec(v___y_1441_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1, v___x_1456_);
v___x_1457_ = lean_unbox(v___y_1446_);
lean_dec(v___y_1446_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1 + 1, v___x_1457_);
v___x_1458_ = lean_unbox(v___y_1451_);
lean_dec(v___y_1451_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1 + 2, v___x_1458_);
v___x_1459_ = ((size_t)1ULL);
v___x_1460_ = lean_usize_add(v_i_1423_, v___x_1459_);
v___x_1461_ = lean_array_uset(v_bs_x27_1454_, v_i_1423_, v___x_1455_);
v_i_1423_ = v___x_1460_;
v_bs_1424_ = v___x_1461_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_1424_);
goto v___jp_1425_;
}
}
v___jp_1425_:
{
lean_object* v___x_1426_; 
v___x_1426_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1426_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1426_);
lean_dec_ref(v___x_1426_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1464_, lean_object* v_i_1465_, lean_object* v_bs_1466_){
_start:
{
size_t v_sz_boxed_1467_; size_t v_i_boxed_1468_; lean_object* v_res_1469_; 
v_sz_boxed_1467_ = lean_unbox_usize(v_sz_1464_);
lean_dec(v_sz_1464_);
v_i_boxed_1468_ = lean_unbox_usize(v_i_1465_);
lean_dec(v_i_1465_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_1467_, v_i_boxed_1468_, v_bs_1466_);
v_res_1469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1469_, 0, _res.v0);
}
return v_res_1469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(lean_object* v_x_1470_){
_start:
{
if (lean_obj_tag(v_x_1470_) == 4)
{
lean_object* v_elems_1471_; size_t v_sz_1472_; size_t v___x_1473_; 
v_elems_1471_ = lean_ctor_get(v_x_1470_, 0);
lean_inc_ref(v_elems_1471_);
lean_dec_ref_known(v_x_1470_, 1);
v_sz_1472_ = lean_array_size(v_elems_1471_);
v___x_1473_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_1472_, v___x_1473_, v_elems_1471_);
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; uint8_t v_tag_1482_; 
v___x_1476_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1477_ = lean_unsigned_to_nat(80u);
v___x_1478_ = l_Lean_Json_pretty(v_x_1470_, v___x_1477_);
v___x_1479_ = lean_string_append(v___x_1476_, v___x_1478_);
lean_dec_ref(v___x_1478_);
v___x_1480_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1481_ = lean_string_append(v___x_1479_, v___x_1480_);
v_tag_1482_ = 0;
struct lean_results_1 _res = {v___x_1481_, v_tag_1482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2___boxed(lean_object* v_x_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(v_x_1483_);
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
return v_res_1484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object* v_j_1485_, lean_object* v_k_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_Json_getObjValD(v_j_1485_, v_k_1486_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(v___x_1487_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object* v_j_1490_, lean_object* v_k_1491_){
_start:
{
lean_object* v_res_1492_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_j_1490_, v_k_1491_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec_ref(v_k_1491_);
lean_dec(v_j_1490_);
return v_res_1492_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1501_ = 1;
v___x_1502_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__4));
v___x_1503_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1502_, v___x_1501_);
return v___x_1503_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__6));
v___x_1506_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__5, &l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5);
v___x_1507_ = lean_string_append(v___x_1506_, v___x_1505_);
return v___x_1507_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = 1;
v___x_1511_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__8));
v___x_1512_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1511_, v___x_1510_);
return v___x_1512_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__9, &l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9);
v___x_1514_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1515_ = lean_string_append(v___x_1514_, v___x_1513_);
return v___x_1515_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1517_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1518_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__10, &l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10);
v___x_1519_ = lean_string_append(v___x_1518_, v___x_1517_);
return v___x_1519_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1523_ = 1;
v___x_1524_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__14));
v___x_1525_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1524_, v___x_1523_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__15, &l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15);
v___x_1527_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1528_ = lean_string_append(v___x_1527_, v___x_1526_);
return v___x_1528_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1529_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1530_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__16, &l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16);
v___x_1531_ = lean_string_append(v___x_1530_, v___x_1529_);
return v___x_1531_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1535_ = 1;
v___x_1536_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__19));
v___x_1537_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1536_, v___x_1535_);
return v___x_1537_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1538_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__20, &l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20);
v___x_1539_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1540_ = lean_string_append(v___x_1539_, v___x_1538_);
return v___x_1540_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1541_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1542_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__21, &l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21);
v___x_1543_ = lean_string_append(v___x_1542_, v___x_1541_);
return v___x_1543_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1547_ = 1;
v___x_1548_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__24));
v___x_1549_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1548_, v___x_1547_);
return v___x_1549_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1550_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__25, &l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25);
v___x_1551_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1552_ = lean_string_append(v___x_1551_, v___x_1550_);
return v___x_1552_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1553_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1554_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__26, &l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26);
v___x_1555_ = lean_string_append(v___x_1554_, v___x_1553_);
return v___x_1555_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30(void){
_start:
{
uint8_t v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1559_ = 1;
v___x_1560_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__29));
v___x_1561_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1560_, v___x_1559_);
return v___x_1561_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1562_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__30, &l_Lean_Server_instFromJsonIlean_fromJson___closed__30_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30);
v___x_1563_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1564_ = lean_string_append(v___x_1563_, v___x_1562_);
return v___x_1564_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1565_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1566_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__31, &l_Lean_Server_instFromJsonIlean_fromJson___closed__31_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31);
v___x_1567_ = lean_string_append(v___x_1566_, v___x_1565_);
return v___x_1567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instFromJsonIlean_fromJson(lean_object* v_json_1568_){
_start:
{
lean_object* v___x_1569_; lean_object* v___y_1570_; uint8_t v___y_1571_; 
v___x_1569_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_json_1568_, v___x_1569_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
if (v___y_1571_ == 0)
{
lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v_tag_1574_; 
v___x_1572_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__12, &l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12);
v___x_1573_ = lean_string_append(v___x_1572_, v___y_1570_);
lean_dec(v___y_1570_);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v___x_1573_, v_tag_1574_};
return _res;
}
else
{
lean_object* v___x_1575_; lean_object* v___y_1576_; uint8_t v___y_1577_; 
v___x_1575_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_json_1568_, v___x_1575_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
if (v___y_1577_ == 0)
{
lean_object* v___x_1578_; lean_object* v___x_1579_; uint8_t v_tag_1580_; 
lean_dec(v___y_1570_);
v___x_1578_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__17, &l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17);
v___x_1579_ = lean_string_append(v___x_1578_, v___y_1576_);
lean_dec(v___y_1576_);
v_tag_1580_ = 0;
struct lean_results_1 _res = {v___x_1579_, v_tag_1580_};
return _res;
}
else
{
lean_object* v___x_1581_; lean_object* v___y_1582_; uint8_t v___y_1583_; 
v___x_1581_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_json_1568_, v___x_1581_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; uint8_t v_tag_1586_; 
lean_dec(v___y_1576_);
lean_dec(v___y_1570_);
v___x_1584_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__22, &l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22);
v___x_1585_ = lean_string_append(v___x_1584_, v___y_1582_);
lean_dec(v___y_1582_);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1585_, v_tag_1586_};
return _res;
}
else
{
lean_object* v___x_1587_; lean_object* v___y_1588_; uint8_t v___y_1589_; 
v___x_1587_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_json_1568_, v___x_1587_);
v___y_1588_ = _res.v0;
v___y_1589_ = _res.v1;
}
if (v___y_1589_ == 0)
{
lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v_tag_1592_; 
lean_dec(v___y_1582_);
lean_dec(v___y_1576_);
lean_dec(v___y_1570_);
v___x_1590_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__27, &l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27);
v___x_1591_ = lean_string_append(v___x_1590_, v___y_1588_);
lean_dec(v___y_1588_);
v_tag_1592_ = 0;
struct lean_results_1 _res = {v___x_1591_, v_tag_1592_};
return _res;
}
else
{
lean_object* v___x_1593_; lean_object* v___y_1594_; uint8_t v___y_1595_; 
v___x_1593_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(v_json_1568_, v___x_1593_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
if (v___y_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; uint8_t v_tag_1598_; 
lean_dec(v___y_1588_);
lean_dec(v___y_1582_);
lean_dec(v___y_1576_);
lean_dec(v___y_1570_);
v___x_1596_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__32, &l_Lean_Server_instFromJsonIlean_fromJson___closed__32_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32);
v___x_1597_ = lean_string_append(v___x_1596_, v___y_1594_);
lean_dec(v___y_1594_);
v_tag_1598_ = 0;
struct lean_results_1 _res = {v___x_1597_, v_tag_1598_};
return _res;
}
else
{
lean_object* v___x_1599_; uint8_t v_tag_1600_; 
v___x_1599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1599_, 0, v___y_1570_);
lean_ctor_set(v___x_1599_, 1, v___y_1576_);
lean_ctor_set(v___x_1599_, 2, v___y_1582_);
lean_ctor_set(v___x_1599_, 3, v___y_1588_);
lean_ctor_set(v___x_1599_, 4, v___y_1594_);
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___x_1599_, v_tag_1600_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson___boxed(lean_object* v_json_1601_){
_start:
{
lean_object* v_res_1602_; 
{
struct lean_results_1 _res = l_Lean_Server_instFromJsonIlean_fromJson(v_json_1601_);
v_res_1602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1602_, 0, _res.v0);
}
lean_dec(v_json_1601_);
return v_res_1602_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(lean_object* v_upperBound_1603_, lean_object* v_a_1604_, lean_object* v_inst_1605_, lean_object* v_R_1606_, lean_object* v_a_1607_, lean_object* v_b_1608_, lean_object* v_c_1609_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1603_, v_a_1604_, v_a_1607_, v_b_1608_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___boxed(lean_object* v_upperBound_1612_, lean_object* v_a_1613_, lean_object* v_inst_1614_, lean_object* v_R_1615_, lean_object* v_a_1616_, lean_object* v_b_1617_, lean_object* v_c_1618_){
_start:
{
lean_object* v_res_1619_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(v_upperBound_1612_, v_a_1613_, v_inst_1614_, v_R_1615_, v_a_1616_, v_b_1617_, v_c_1618_);
v_res_1619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1619_, 0, _res.v0);
}
lean_dec_ref(v_a_1613_);
lean_dec(v_upperBound_1612_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(size_t v_sz_1622_, size_t v_i_1623_, lean_object* v_bs_1624_){
_start:
{
uint8_t v___x_1625_; 
v___x_1625_ = lean_usize_dec_lt(v_i_1623_, v_sz_1622_);
if (v___x_1625_ == 0)
{
return v_bs_1624_;
}
else
{
lean_object* v_v_1626_; lean_object* v_module_1627_; uint8_t v_isPrivate_1628_; uint8_t v_isAll_1629_; uint8_t v_isMeta_1630_; lean_object* v___x_1631_; lean_object* v_bs_x27_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; size_t v___x_1644_; size_t v___x_1645_; lean_object* v___x_1646_; 
v_v_1626_ = lean_array_uget_borrowed(v_bs_1624_, v_i_1623_);
v_module_1627_ = lean_ctor_get(v_v_1626_, 0);
lean_inc_ref(v_module_1627_);
v_isPrivate_1628_ = lean_ctor_get_uint8(v_v_1626_, sizeof(void*)*1);
v_isAll_1629_ = lean_ctor_get_uint8(v_v_1626_, sizeof(void*)*1 + 1);
v_isMeta_1630_ = lean_ctor_get_uint8(v_v_1626_, sizeof(void*)*1 + 2);
v___x_1631_ = lean_unsigned_to_nat(0u);
v_bs_x27_1632_ = lean_array_uset(v_bs_1624_, v_i_1623_, v___x_1631_);
v___x_1633_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1633_, 0, v_module_1627_);
v___x_1634_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1634_, 0, v_isPrivate_1628_);
v___x_1635_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1635_, 0, v_isAll_1629_);
v___x_1636_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1636_, 0, v_isMeta_1630_);
v___x_1637_ = lean_unsigned_to_nat(4u);
v___x_1638_ = lean_mk_empty_array_with_capacity(v___x_1637_);
v___x_1639_ = lean_array_push(v___x_1638_, v___x_1633_);
v___x_1640_ = lean_array_push(v___x_1639_, v___x_1634_);
v___x_1641_ = lean_array_push(v___x_1640_, v___x_1635_);
v___x_1642_ = lean_array_push(v___x_1641_, v___x_1636_);
v___x_1643_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1642_);
v___x_1644_ = ((size_t)1ULL);
v___x_1645_ = lean_usize_add(v_i_1623_, v___x_1644_);
v___x_1646_ = lean_array_uset(v_bs_x27_1632_, v_i_1623_, v___x_1643_);
v_i_1623_ = v___x_1645_;
v_bs_1624_ = v___x_1646_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6___boxed(lean_object* v_sz_1648_, lean_object* v_i_1649_, lean_object* v_bs_1650_){
_start:
{
size_t v_sz_boxed_1651_; size_t v_i_boxed_1652_; lean_object* v_res_1653_; 
v_sz_boxed_1651_ = lean_unbox_usize(v_sz_1648_);
lean_dec(v_sz_1648_);
v_i_boxed_1652_ = lean_unbox_usize(v_i_1649_);
lean_dec(v_i_1649_);
v_res_1653_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_boxed_1651_, v_i_boxed_1652_, v_bs_1650_);
return v_res_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(lean_object* v_a_1654_){
_start:
{
size_t v_sz_1655_; size_t v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v_sz_1655_ = lean_array_size(v_a_1654_);
v___x_1656_ = ((size_t)0ULL);
v___x_1657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_1655_, v___x_1656_, v_a_1654_);
v___x_1658_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(lean_object* v_a_1659_, lean_object* v_a_1660_){
_start:
{
if (!lean_is_scalar(v_a_1659_))
{
lean_object* v_head_1662_; lean_object* v_snd_1663_; lean_object* v_tail_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1716_; 
v_head_1662_ = lean_ctor_get(v_a_1659_, 0);
lean_inc(v_head_1662_);
v_snd_1663_ = lean_ctor_get(v_head_1662_, 1);
lean_inc(v_snd_1663_);
v_tail_1664_ = lean_ctor_get(v_a_1659_, 1);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_a_1659_);
if (v_isSharedCheck_1716_ == 0)
{
lean_object* v_unused_1717_; 
v_unused_1717_ = lean_ctor_get(v_a_1659_, 0);
lean_dec(v_unused_1717_);
v___x_1666_ = v_a_1659_;
v_isShared_1667_ = v_isSharedCheck_1716_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_tail_1664_);
lean_dec(v_a_1659_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1716_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v_fst_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1714_; 
v_fst_1668_ = lean_ctor_get(v_head_1662_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_head_1662_);
if (v_isSharedCheck_1714_ == 0)
{
lean_object* v_unused_1715_; 
v_unused_1715_ = lean_ctor_get(v_head_1662_, 1);
lean_dec(v_unused_1715_);
v___x_1670_ = v_head_1662_;
v_isShared_1671_ = v_isSharedCheck_1714_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_fst_1668_);
lean_dec(v_head_1662_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1714_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v_rangeStartPosLine_1672_; lean_object* v_rangeStartPosCharacter_1673_; lean_object* v_rangeEndPosLine_1674_; lean_object* v_rangeEndPosCharacter_1675_; lean_object* v_selectionRangeStartPosLine_1676_; lean_object* v_selectionRangeStartPosCharacter_1677_; lean_object* v_selectionRangeEndPosLine_1678_; lean_object* v_selectionRangeEndPosCharacter_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1708_; 
v_rangeStartPosLine_1672_ = lean_ctor_get(v_snd_1663_, 0);
lean_inc(v_rangeStartPosLine_1672_);
v_rangeStartPosCharacter_1673_ = lean_ctor_get(v_snd_1663_, 1);
lean_inc(v_rangeStartPosCharacter_1673_);
v_rangeEndPosLine_1674_ = lean_ctor_get(v_snd_1663_, 2);
lean_inc(v_rangeEndPosLine_1674_);
v_rangeEndPosCharacter_1675_ = lean_ctor_get(v_snd_1663_, 3);
lean_inc(v_rangeEndPosCharacter_1675_);
v_selectionRangeStartPosLine_1676_ = lean_ctor_get(v_snd_1663_, 4);
lean_inc(v_selectionRangeStartPosLine_1676_);
v_selectionRangeStartPosCharacter_1677_ = lean_ctor_get(v_snd_1663_, 5);
lean_inc(v_selectionRangeStartPosCharacter_1677_);
v_selectionRangeEndPosLine_1678_ = lean_ctor_get(v_snd_1663_, 6);
lean_inc(v_selectionRangeEndPosLine_1678_);
v_selectionRangeEndPosCharacter_1679_ = lean_ctor_get(v_snd_1663_, 7);
lean_inc(v_selectionRangeEndPosCharacter_1679_);
lean_dec(v_snd_1663_);
v___x_1680_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_1672_);
v___x_1681_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1680_);
v___x_1682_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_1673_);
v___x_1683_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
v___x_1684_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_1674_);
v___x_1685_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
v___x_1686_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_1675_);
v___x_1687_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
v___x_1688_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_1676_);
v___x_1689_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1688_);
v___x_1690_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_1677_);
v___x_1691_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
v___x_1692_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_1678_);
v___x_1693_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
v___x_1694_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_1679_);
v___x_1695_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
v___x_1696_ = lean_unsigned_to_nat(8u);
v___x_1697_ = lean_mk_empty_array_with_capacity(v___x_1696_);
v___x_1698_ = lean_array_push(v___x_1697_, v___x_1681_);
v___x_1699_ = lean_array_push(v___x_1698_, v___x_1683_);
v___x_1700_ = lean_array_push(v___x_1699_, v___x_1685_);
v___x_1701_ = lean_array_push(v___x_1700_, v___x_1687_);
v___x_1702_ = lean_array_push(v___x_1701_, v___x_1689_);
v___x_1703_ = lean_array_push(v___x_1702_, v___x_1691_);
v___x_1704_ = lean_array_push(v___x_1703_, v___x_1693_);
v___x_1705_ = lean_array_push(v___x_1704_, v___x_1695_);
v___x_1706_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1705_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 1, v___x_1706_);
v___x_1708_ = v___x_1670_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_fst_1668_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1710_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 1, v_a_1660_);
lean_ctor_set(v___x_1666_, 0, v___x_1708_);
v___x_1710_ = v___x_1666_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v_a_1660_);
v___x_1710_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
v_a_1659_ = v_tail_1664_;
v_a_1660_ = v___x_1710_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_1661_; 
v___x_1661_ = l_List_reverse___redArg(v_a_1660_);
return v___x_1661_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(lean_object* v_init_1718_, lean_object* v_x_1719_){
_start:
{
if (!lean_is_scalar(v_x_1719_))
{
lean_object* v_k_1720_; lean_object* v_v_1721_; lean_object* v_l_1722_; lean_object* v_r_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v_k_1720_ = lean_ctor_get(v_x_1719_, 1);
v_v_1721_ = lean_ctor_get(v_x_1719_, 2);
v_l_1722_ = lean_ctor_get(v_x_1719_, 3);
v_r_1723_ = lean_ctor_get(v_x_1719_, 4);
v___x_1724_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_1718_, v_r_1723_);
lean_inc(v_v_1721_);
lean_inc(v_k_1720_);
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_k_1720_);
lean_ctor_set(v___x_1725_, 1, v_v_1721_);
v___x_1726_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v___x_1724_);
v_init_1718_ = v___x_1726_;
v_x_1719_ = v_l_1722_;
goto _start;
}
else
{
return v_init_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5___boxed(lean_object* v_init_1728_, lean_object* v_x_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_1728_, v_x_1729_);
lean_dec(v_x_1729_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
if (!lean_is_scalar(v_a_1731_))
{
lean_object* v_head_1734_; lean_object* v_tail_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1745_; 
v_head_1734_ = lean_ctor_get(v_a_1731_, 0);
v_tail_1735_ = lean_ctor_get(v_a_1731_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_a_1731_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1737_ = v_a_1731_;
v_isShared_1738_ = v_isSharedCheck_1745_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_tail_1735_);
lean_inc(v_head_1734_);
lean_dec(v_a_1731_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1745_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1739_ = l_Lean_JsonNumber_fromNat(v_head_1734_);
v___x_1740_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 1, v_a_1732_);
lean_ctor_set(v___x_1737_, 0, v___x_1740_);
v___x_1742_ = v___x_1737_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1740_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v_a_1732_);
v___x_1742_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
v_a_1731_ = v_tail_1735_;
v_a_1732_ = v___x_1742_;
goto _start;
}
}
}
else
{
lean_object* v___x_1733_; 
v___x_1733_ = l_List_reverse___redArg(v_a_1732_);
return v___x_1733_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(size_t v_sz_1746_, size_t v_i_1747_, lean_object* v_bs_1748_){
_start:
{
uint8_t v___x_1749_; 
v___x_1749_ = lean_usize_dec_lt(v_i_1747_, v_sz_1746_);
if (v___x_1749_ == 0)
{
return v_bs_1748_;
}
else
{
lean_object* v_v_1750_; lean_object* v___x_1751_; lean_object* v_bs_x27_1752_; size_t v___x_1753_; size_t v___x_1754_; lean_object* v___x_1755_; 
v_v_1750_ = lean_array_uget(v_bs_1748_, v_i_1747_);
v___x_1751_ = lean_unsigned_to_nat(0u);
v_bs_x27_1752_ = lean_array_uset(v_bs_1748_, v_i_1747_, v___x_1751_);
v___x_1753_ = ((size_t)1ULL);
v___x_1754_ = lean_usize_add(v_i_1747_, v___x_1753_);
v___x_1755_ = lean_array_uset(v_bs_x27_1752_, v_i_1747_, v_v_1750_);
v_i_1747_ = v___x_1754_;
v_bs_1748_ = v___x_1755_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10___boxed(lean_object* v_sz_1757_, lean_object* v_i_1758_, lean_object* v_bs_1759_){
_start:
{
size_t v_sz_boxed_1760_; size_t v_i_boxed_1761_; lean_object* v_res_1762_; 
v_sz_boxed_1760_ = lean_unbox_usize(v_sz_1757_);
lean_dec(v_sz_1757_);
v_i_boxed_1761_ = lean_unbox_usize(v_i_1758_);
lean_dec(v_i_1758_);
v_res_1762_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_boxed_1760_, v_i_boxed_1761_, v_bs_1759_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(lean_object* v_a_1763_){
_start:
{
size_t v_sz_1764_; size_t v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v_sz_1764_ = lean_array_size(v_a_1763_);
v___x_1765_ = ((size_t)0ULL);
v___x_1766_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_1764_, v___x_1765_, v_a_1763_);
v___x_1767_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(lean_object* v_a_1768_){
_start:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; 
v___x_1769_ = lean_array_mk(v_a_1768_);
v___x_1770_ = l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(v___x_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(lean_object* v_x_1771_){
_start:
{
if (!lean_is_scalar(v_x_1771_))
{
lean_object* v_val_1773_; lean_object* v___x_1774_; 
v_val_1773_ = lean_ctor_get(v_x_1771_, 0);
lean_inc(v_val_1773_);
lean_dec_ref_known(v_x_1771_, 1);
v___x_1774_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_val_1773_);
return v___x_1774_;
}
else
{
lean_object* v___x_1772_; 
v___x_1772_ = lean_box(0);
return v___x_1772_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(size_t v_sz_1775_, size_t v_i_1776_, lean_object* v_bs_1777_){
_start:
{
uint8_t v___x_1778_; 
v___x_1778_ = lean_usize_dec_lt(v_i_1776_, v_sz_1775_);
if (v___x_1778_ == 0)
{
return v_bs_1777_;
}
else
{
lean_object* v_v_1779_; lean_object* v_startPosLine_1780_; lean_object* v_startPosCharacter_1781_; lean_object* v_endPosLine_1782_; lean_object* v_endPosCharacter_1783_; lean_object* v___x_1784_; lean_object* v_bs_x27_1785_; lean_object* v___y_1787_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_range_1797_; lean_object* v___x_1798_; 
v_v_1779_ = lean_array_uget(v_bs_1777_, v_i_1776_);
v_startPosLine_1780_ = lean_ctor_get(v_v_1779_, 0);
v_startPosCharacter_1781_ = lean_ctor_get(v_v_1779_, 1);
v_endPosLine_1782_ = lean_ctor_get(v_v_1779_, 2);
v_endPosCharacter_1783_ = lean_ctor_get(v_v_1779_, 3);
v___x_1784_ = lean_unsigned_to_nat(0u);
v_bs_x27_1785_ = lean_array_uset(v_bs_1777_, v_i_1776_, v___x_1784_);
v___x_1792_ = lean_box(0);
lean_inc(v_endPosCharacter_1783_);
v___x_1793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1793_, 0, v_endPosCharacter_1783_);
lean_ctor_set(v___x_1793_, 1, v___x_1792_);
lean_inc(v_endPosLine_1782_);
v___x_1794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1794_, 0, v_endPosLine_1782_);
lean_ctor_set(v___x_1794_, 1, v___x_1793_);
lean_inc(v_startPosCharacter_1781_);
v___x_1795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1795_, 0, v_startPosCharacter_1781_);
lean_ctor_set(v___x_1795_, 1, v___x_1794_);
lean_inc(v_startPosLine_1780_);
v___x_1796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1796_, 0, v_startPosLine_1780_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v_range_1797_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_1796_, v___x_1792_);
v___x_1798_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_v_1779_);
lean_dec(v_v_1779_);
if (!lean_is_scalar(v___x_1798_))
{
lean_object* v_val_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1809_; 
v_val_1800_ = lean_ctor_get(v___x_1798_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1798_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1802_ = v___x_1798_;
v_isShared_1803_ = v_isSharedCheck_1809_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_val_1800_);
lean_dec(v___x_1798_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1809_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1805_; 
if (v_isShared_1803_ == 0)
{
lean_ctor_set_tag(v___x_1802_, 3);
v___x_1805_ = v___x_1802_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_val_1800_);
v___x_1805_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1805_);
lean_ctor_set(v___x_1806_, 1, v___x_1792_);
v___x_1807_ = l_List_appendTR___redArg(v_range_1797_, v___x_1806_);
v___y_1787_ = v___x_1807_;
goto v___jp_1786_;
}
}
}
else
{
lean_object* v___x_1799_; 
v___x_1799_ = l_List_appendTR___redArg(v_range_1797_, v___x_1792_);
v___y_1787_ = v___x_1799_;
goto v___jp_1786_;
}
v___jp_1786_:
{
size_t v___x_1788_; size_t v___x_1789_; lean_object* v___x_1790_; 
v___x_1788_ = ((size_t)1ULL);
v___x_1789_ = lean_usize_add(v_i_1776_, v___x_1788_);
v___x_1790_ = lean_array_uset(v_bs_x27_1785_, v_i_1776_, v___y_1787_);
v_i_1776_ = v___x_1789_;
v_bs_1777_ = v___x_1790_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2___boxed(lean_object* v_sz_1810_, lean_object* v_i_1811_, lean_object* v_bs_1812_){
_start:
{
size_t v_sz_boxed_1813_; size_t v_i_boxed_1814_; lean_object* v_res_1815_; 
v_sz_boxed_1813_ = lean_unbox_usize(v_sz_1810_);
lean_dec(v_sz_1810_);
v_i_boxed_1814_ = lean_unbox_usize(v_i_1811_);
lean_dec(v_i_1811_);
v_res_1815_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_boxed_1813_, v_i_boxed_1814_, v_bs_1812_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(size_t v_sz_1816_, size_t v_i_1817_, lean_object* v_bs_1818_){
_start:
{
uint8_t v___x_1819_; 
v___x_1819_ = lean_usize_dec_lt(v_i_1817_, v_sz_1816_);
if (v___x_1819_ == 0)
{
return v_bs_1818_;
}
else
{
lean_object* v_v_1820_; lean_object* v___x_1821_; lean_object* v_bs_x27_1822_; lean_object* v___x_1823_; size_t v___x_1824_; size_t v___x_1825_; lean_object* v___x_1826_; 
v_v_1820_ = lean_array_uget(v_bs_1818_, v_i_1817_);
v___x_1821_ = lean_unsigned_to_nat(0u);
v_bs_x27_1822_ = lean_array_uset(v_bs_1818_, v_i_1817_, v___x_1821_);
v___x_1823_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_v_1820_);
v___x_1824_ = ((size_t)1ULL);
v___x_1825_ = lean_usize_add(v_i_1817_, v___x_1824_);
v___x_1826_ = lean_array_uset(v_bs_x27_1822_, v_i_1817_, v___x_1823_);
v_i_1817_ = v___x_1825_;
v_bs_1818_ = v___x_1826_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4___boxed(lean_object* v_sz_1828_, lean_object* v_i_1829_, lean_object* v_bs_1830_){
_start:
{
size_t v_sz_boxed_1831_; size_t v_i_boxed_1832_; lean_object* v_res_1833_; 
v_sz_boxed_1831_ = lean_unbox_usize(v_sz_1828_);
lean_dec(v_sz_1828_);
v_i_boxed_1832_ = lean_unbox_usize(v_i_1829_);
lean_dec(v_i_1829_);
v_res_1833_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_boxed_1831_, v_i_boxed_1832_, v_bs_1830_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(lean_object* v_a_1834_){
_start:
{
size_t v_sz_1835_; size_t v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_sz_1835_ = lean_array_size(v_a_1834_);
v___x_1836_ = ((size_t)0ULL);
v___x_1837_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_1835_, v___x_1836_, v_a_1834_);
v___x_1838_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(lean_object* v_init_1839_, lean_object* v_x_1840_){
_start:
{
if (!lean_is_scalar(v_x_1840_))
{
lean_object* v_k_1841_; lean_object* v_v_1842_; lean_object* v_l_1843_; lean_object* v_r_1844_; lean_object* v___x_1845_; lean_object* v_a_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1906_; 
v_k_1841_ = lean_ctor_get(v_x_1840_, 1);
lean_inc(v_k_1841_);
v_v_1842_ = lean_ctor_get(v_x_1840_, 2);
lean_inc(v_v_1842_);
v_l_1843_ = lean_ctor_get(v_x_1840_, 3);
lean_inc(v_l_1843_);
v_r_1844_ = lean_ctor_get(v_x_1840_, 4);
lean_inc(v_r_1844_);
lean_dec_ref_known(v_x_1840_, 5);
v___x_1845_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_init_1839_, v_l_1843_);
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1906_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1848_ = v___x_1845_;
v_isShared_1849_ = v_isSharedCheck_1906_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_a_1846_);
lean_dec(v___x_1845_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1906_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v_definition_x3f_1850_; lean_object* v_usages_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1905_; 
v_definition_x3f_1850_ = lean_ctor_get(v_v_1842_, 0);
v_usages_1851_ = lean_ctor_get(v_v_1842_, 1);
v_isSharedCheck_1905_ = !lean_is_exclusive(v_v_1842_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1853_ = v_v_1842_;
v_isShared_1854_ = v_isSharedCheck_1905_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_usages_1851_);
lean_inc(v_definition_x3f_1850_);
lean_dec(v_v_1842_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1905_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___y_1859_; lean_object* v___y_1877_; 
v___x_1855_ = l_Lean_Lsp_RefIdent_toJson(v_k_1841_);
lean_dec(v_k_1841_);
v___x_1856_ = lean_array_push(v_a_1846_, v___x_1855_);
v___x_1857_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
if (!lean_is_scalar(v_definition_x3f_1850_))
{
lean_object* v_val_1882_; lean_object* v_startPosLine_1883_; lean_object* v_startPosCharacter_1884_; lean_object* v_endPosLine_1885_; lean_object* v_endPosCharacter_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v_range_1892_; lean_object* v___x_1893_; 
v_val_1882_ = lean_ctor_get(v_definition_x3f_1850_, 0);
lean_inc(v_val_1882_);
lean_dec_ref_known(v_definition_x3f_1850_, 1);
v_startPosLine_1883_ = lean_ctor_get(v_val_1882_, 0);
v_startPosCharacter_1884_ = lean_ctor_get(v_val_1882_, 1);
v_endPosLine_1885_ = lean_ctor_get(v_val_1882_, 2);
v_endPosCharacter_1886_ = lean_ctor_get(v_val_1882_, 3);
v___x_1887_ = lean_box(0);
lean_inc(v_endPosCharacter_1886_);
v___x_1888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1888_, 0, v_endPosCharacter_1886_);
lean_ctor_set(v___x_1888_, 1, v___x_1887_);
lean_inc(v_endPosLine_1885_);
v___x_1889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1889_, 0, v_endPosLine_1885_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
lean_inc(v_startPosCharacter_1884_);
v___x_1890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1890_, 0, v_startPosCharacter_1884_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
lean_inc(v_startPosLine_1883_);
v___x_1891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1891_, 0, v_startPosLine_1883_);
lean_ctor_set(v___x_1891_, 1, v___x_1890_);
v_range_1892_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_1891_, v___x_1887_);
v___x_1893_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_1882_);
lean_dec(v_val_1882_);
if (!lean_is_scalar(v___x_1893_))
{
lean_object* v_val_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1904_; 
v_val_1895_ = lean_ctor_get(v___x_1893_, 0);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___x_1893_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1897_ = v___x_1893_;
v_isShared_1898_ = v_isSharedCheck_1904_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_val_1895_);
lean_dec(v___x_1893_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1904_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1900_; 
if (v_isShared_1898_ == 0)
{
lean_ctor_set_tag(v___x_1897_, 3);
v___x_1900_ = v___x_1897_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_val_1895_);
v___x_1900_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
lean_ctor_set(v___x_1901_, 1, v___x_1887_);
v___x_1902_ = l_List_appendTR___redArg(v_range_1892_, v___x_1901_);
v___y_1877_ = v___x_1902_;
goto v___jp_1876_;
}
}
}
else
{
lean_object* v___x_1894_; 
v___x_1894_ = l_List_appendTR___redArg(v_range_1892_, v___x_1887_);
v___y_1877_ = v___x_1894_;
goto v___jp_1876_;
}
}
else
{
lean_object* v___x_1881_; 
lean_del_object(v___x_1848_);
v___x_1881_ = lean_box(0);
v___y_1859_ = v___x_1881_;
goto v___jp_1858_;
}
v___jp_1858_:
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(v___y_1859_);
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 1, v___x_1860_);
lean_ctor_set(v___x_1853_, 0, v___x_1857_);
v___x_1862_ = v___x_1853_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1857_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v___x_1860_);
v___x_1862_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
lean_object* v___x_1863_; size_t v_sz_1864_; size_t v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1863_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
v_sz_1864_ = lean_array_size(v_usages_1851_);
v___x_1865_ = ((size_t)0ULL);
v___x_1866_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_1864_, v___x_1865_, v_usages_1851_);
v___x_1867_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(v___x_1866_);
v___x_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1863_);
lean_ctor_set(v___x_1868_, 1, v___x_1867_);
v___x_1869_ = lean_box(0);
v___x_1870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1868_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1862_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = l_Lean_Json_mkObj(v___x_1871_);
lean_dec_ref_known(v___x_1871_, 2);
v___x_1873_ = lean_array_push(v___x_1856_, v___x_1872_);
v_init_1839_ = v___x_1873_;
v_x_1840_ = v_r_1844_;
goto _start;
}
}
v___jp_1876_:
{
lean_object* v___x_1879_; 
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v___y_1877_);
v___x_1879_ = v___x_1848_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___y_1877_);
v___x_1879_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
v___y_1859_ = v___x_1879_;
goto v___jp_1858_;
}
}
}
}
}
else
{
lean_object* v___x_1907_; 
v___x_1907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1907_, 0, v_init_1839_);
return v___x_1907_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
if (!lean_is_scalar(v_a_1908_))
{
lean_object* v_head_1911_; lean_object* v_tail_1912_; lean_object* v___x_1913_; 
v_head_1911_ = lean_ctor_get(v_a_1908_, 0);
lean_inc(v_head_1911_);
v_tail_1912_ = lean_ctor_get(v_a_1908_, 1);
lean_inc(v_tail_1912_);
lean_dec_ref_known(v_a_1908_, 2);
v___x_1913_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1909_, v_head_1911_);
v_a_1908_ = v_tail_1912_;
v_a_1909_ = v___x_1913_;
goto _start;
}
else
{
lean_object* v___x_1910_; 
v___x_1910_ = lean_array_to_list(v_a_1909_);
return v___x_1910_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object* v_x_1919_){
_start:
{
lean_object* v_version_1920_; lean_object* v_module_1921_; lean_object* v_directImports_1922_; lean_object* v_references_1923_; lean_object* v_decls_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___y_1943_; lean_object* v_a_1960_; lean_object* v___x_1961_; lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
v_version_1920_ = lean_ctor_get(v_x_1919_, 0);
lean_inc(v_version_1920_);
v_module_1921_ = lean_ctor_get(v_x_1919_, 1);
lean_inc(v_module_1921_);
v_directImports_1922_ = lean_ctor_get(v_x_1919_, 2);
lean_inc_ref(v_directImports_1922_);
v_references_1923_ = lean_ctor_get(v_x_1919_, 3);
lean_inc(v_references_1923_);
v_decls_1924_ = lean_ctor_get(v_x_1919_, 4);
lean_inc(v_decls_1924_);
lean_dec_ref(v_x_1919_);
v___x_1925_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
v___x_1926_ = l_Lean_JsonNumber_fromNat(v_version_1920_);
v___x_1927_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
v___x_1928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1925_);
lean_ctor_set(v___x_1928_, 1, v___x_1927_);
v___x_1929_ = lean_box(0);
v___x_1930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1928_);
lean_ctor_set(v___x_1930_, 1, v___x_1929_);
v___x_1931_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
v___x_1932_ = 1;
v___x_1933_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_1921_, v___x_1932_);
v___x_1934_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1933_);
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1931_);
lean_ctor_set(v___x_1935_, 1, v___x_1934_);
v___x_1936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1935_);
lean_ctor_set(v___x_1936_, 1, v___x_1929_);
v___x_1937_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
v___x_1938_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(v_directImports_1922_);
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1937_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
lean_ctor_set(v___x_1940_, 1, v___x_1929_);
v___x_1941_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
v_a_1960_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__1));
v___x_1961_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_a_1960_, v_references_1923_);
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1961_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1961_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v___jp_1942_:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1941_);
lean_ctor_set(v___x_1944_, 1, v___y_1943_);
v___x_1945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1945_, 0, v___x_1944_);
lean_ctor_set(v___x_1945_, 1, v___x_1929_);
v___x_1946_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
v___x_1947_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v___x_1929_, v_decls_1924_);
lean_dec(v_decls_1924_);
v___x_1948_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(v___x_1947_, v___x_1929_);
v___x_1949_ = l_Lean_Json_mkObj(v___x_1948_);
lean_dec(v___x_1948_);
v___x_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1946_);
lean_ctor_set(v___x_1950_, 1, v___x_1949_);
v___x_1951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1950_);
lean_ctor_set(v___x_1951_, 1, v___x_1929_);
v___x_1952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
lean_ctor_set(v___x_1952_, 1, v___x_1929_);
v___x_1953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1945_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
v___x_1954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1940_);
lean_ctor_set(v___x_1954_, 1, v___x_1953_);
v___x_1955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1936_);
lean_ctor_set(v___x_1955_, 1, v___x_1954_);
v___x_1956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1930_);
lean_ctor_set(v___x_1956_, 1, v___x_1955_);
v___x_1957_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__0));
v___x_1958_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(v___x_1956_, v___x_1957_);
v___x_1959_ = l_Lean_Json_mkObj(v___x_1958_);
lean_dec(v___x_1958_);
return v___x_1959_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
lean_ctor_set_tag(v___x_1964_, 4);
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
v___y_1943_ = v___x_1967_;
goto v___jp_1942_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object* v_compactedIleanPath_1976_){
_start:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; 
v___x_1978_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_1979_ = lean_compacted_region_read(v_compactedIleanPath_1976_, v___x_1978_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1979_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1979_);
lean_dec_ref(v___x_1979_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object* v_compactedIleanPath_1980_, lean_object* v_a_1981_){
_start:
{
lean_object* v_res_1982_; 
{
struct lean_results_1 _res = l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(v_compactedIleanPath_1980_);
v_res_1982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1982_, 0, _res.v0);
}
lean_dec_ref(v_compactedIleanPath_1980_);
return v_res_1982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Ilean_loadCompacted_x3f(lean_object* v_ileanPath_1988_){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1990_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v_ileanPath_1988_);
v___x_1991_ = l_System_FilePath_extension(v_ileanPath_1988_);
v___x_1992_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__1));
v___x_1993_ = l_Option_instDecidableEq___redArg(v___x_1990_, v___x_1991_, v___x_1992_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; uint8_t v_tag_1999_; 
v___x_1994_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__2));
v___x_1995_ = lean_string_append(v___x_1994_, v_ileanPath_1988_);
lean_dec_ref(v_ileanPath_1988_);
v___x_1996_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__3));
v___x_1997_ = lean_string_append(v___x_1995_, v___x_1996_);
v___x_1998_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1997_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___x_1998_, v_tag_1999_};
return _res;
}
else
{
lean_object* v___x_2000_; lean_object* v_compactedIleanPath_2001_; lean_object* v___x_2002_; 
v___x_2000_ = ((lean_object*)(l_Lean_Server_Ilean_compactedExt___closed__0));
lean_inc_ref(v_ileanPath_1988_);
v_compactedIleanPath_2001_ = l_System_FilePath_withExtension(v_ileanPath_1988_, v___x_2000_);
v___x_2002_ = lean_io_metadata(v_compactedIleanPath_2001_);
if (lean_ptr_tag(v___x_2002_) == 0)
{
lean_object* v_a_2003_; lean_object* v_modified_2004_; lean_object* v___x_2005_; 
v_a_2003_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_a_2003_);
lean_dec_ref_known(v___x_2002_, 1);
v_modified_2004_ = lean_ctor_get(v_a_2003_, 1);
lean_inc_ref(v_modified_2004_);
lean_dec(v_a_2003_);
v___x_2005_ = lean_io_metadata(v_ileanPath_1988_);
lean_dec_ref(v_ileanPath_1988_);
if (lean_ptr_tag(v___x_2005_) == 0)
{
lean_object* v_a_2006_; lean_object* v_modified_2022_; uint8_t v___x_2023_; 
v_a_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_a_2006_);
lean_dec_ref_known(v___x_2005_, 1);
v_modified_2022_ = lean_ctor_get(v_a_2006_, 1);
lean_inc_ref(v_modified_2022_);
lean_dec(v_a_2006_);
v___x_2023_ = l_IO_FS_instOrdSystemTime_ord(v_modified_2004_, v_modified_2022_);
lean_dec_ref(v_modified_2022_);
lean_dec_ref(v_modified_2004_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; uint8_t v_tag_2025_; 
lean_dec_ref(v_compactedIleanPath_2001_);
v___x_2024_ = lean_box(0);
v_tag_2025_ = 0;
struct lean_results_1 _res = {v___x_2024_, v_tag_2025_};
return _res;
}
else
{
goto v___jp_2007_;
}
v___jp_2007_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2008_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_2009_ = lean_compacted_region_read(v_compactedIleanPath_2001_, v___x_2008_);
lean_dec_ref(v_compactedIleanPath_2001_);
if (lean_ptr_tag(v___x_2009_) == 0)
{
lean_object* v_a_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2019_; 
v_a_2010_ = lean_ctor_get(v___x_2009_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2012_ = v___x_2009_;
v_isShared_2013_ = v_isSharedCheck_2019_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_2009_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2019_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v_fst_2014_; lean_object* v___x_2016_; 
v_fst_2014_ = lean_ctor_get(v_a_2010_, 0);
lean_inc(v_fst_2014_);
lean_dec(v_a_2010_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set_tag(v___x_2012_, 1);
lean_ctor_set(v___x_2012_, 0, v_fst_2014_);
v___x_2016_ = v___x_2012_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_fst_2014_);
v___x_2016_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
uint8_t v_tag_2017_; 
v_tag_2017_ = 0;
struct lean_results_1 _res = {v___x_2016_, v_tag_2017_};
return _res;
}
}
}
else
{
lean_object* v_a_2020_; uint8_t v_tag_2021_; 
v_a_2020_ = lean_ctor_get(v___x_2009_, 0);
lean_inc(v_a_2020_);
lean_dec_ref_known(v___x_2009_, 1);
v_tag_2021_ = 1;
struct lean_results_1 _res = {v_a_2020_, v_tag_2021_};
return _res;
}
}
}
else
{
lean_object* v_a_2026_; uint8_t v_tag_2027_; 
lean_dec_ref(v_modified_2004_);
lean_dec_ref(v_compactedIleanPath_2001_);
v_a_2026_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2005_, 1);
v_tag_2027_ = 1;
struct lean_results_1 _res = {v_a_2026_, v_tag_2027_};
return _res;
}
}
else
{
lean_object* v___x_2028_; uint8_t v_tag_2029_; 
lean_dec_ref_known(v___x_2002_, 1);
lean_dec_ref(v_compactedIleanPath_2001_);
lean_dec_ref(v_ileanPath_1988_);
v___x_2028_ = lean_box(0);
v_tag_2029_ = 0;
struct lean_results_1 _res = {v___x_2028_, v_tag_2029_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object* v_ileanPath_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_res_2032_; 
{
struct lean_results_1 _res = l_Lean_Server_Ilean_loadCompacted_x3f(v_ileanPath_2030_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
return v_res_2032_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Ilean_load(lean_object* v_path_2034_){
_start:
{
lean_object* v___y_2036_; uint8_t v___y_2037_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_path_2034_);
v___y_2036_ = _res.v0;
v___y_2037_ = _res.v1;
}
if (v___y_2037_ == 0)
{
lean_object* v_a_2039_; lean_object* v___y_2047_; uint8_t v___y_2048_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_2036_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
if (v___y_2048_ == 0)
{
v_a_2039_ = v___y_2047_;
goto v___jp_2038_;
}
else
{
lean_object* v___y_2049_; uint8_t v___y_2050_; 
{
struct lean_results_1 _res = l_Lean_Server_instFromJsonIlean_fromJson(v___y_2047_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
lean_dec(v___y_2047_);
if (v___y_2050_ == 0)
{
v_a_2039_ = v___y_2049_;
goto v___jp_2038_;
}
else
{
uint8_t v_tag_2051_; 
v_tag_2051_ = 0;
struct lean_results_1 _res = {v___y_2049_, v_tag_2051_};
return _res;
}
}
v___jp_2038_:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2040_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_2041_ = lean_string_append(v___x_2040_, v_path_2034_);
v___x_2042_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_2043_ = lean_string_append(v___x_2041_, v___x_2042_);
v___x_2044_ = lean_string_append(v___x_2043_, v_a_2039_);
lean_dec_ref(v_a_2039_);
return l_Lean_IO_throwServerError___redArg(v___x_2044_);
}
}
else
{
uint8_t v_tag_2052_; 
v_tag_2052_ = 1;
struct lean_results_1 _res = {v___y_2036_, v_tag_2052_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object* v_path_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_Server_Ilean_load(v_path_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec_ref(v_path_2053_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object* v_env_2056_, lean_object* v_declName_2057_){
_start:
{
lean_object* v___x_2058_; 
v___x_2058_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2056_, v_declName_2057_);
if (lean_obj_tag(v___x_2058_) == 1)
{
lean_object* v_val_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2071_; 
v_val_2059_ = lean_ctor_get(v___x_2058_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2058_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2061_ = v___x_2058_;
v_isShared_2062_ = v_isSharedCheck_2071_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_val_2059_);
lean_dec(v___x_2058_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2071_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v___x_2063_ = l_Lean_Environment_allImportedModuleNames(v_env_2056_);
v___x_2064_ = lean_array_get_size(v___x_2063_);
v___x_2065_ = lean_nat_dec_lt(v_val_2059_, v___x_2064_);
if (v___x_2065_ == 0)
{
lean_object* v___x_2066_; 
lean_dec_ref(v___x_2063_);
lean_del_object(v___x_2061_);
lean_dec(v_val_2059_);
v___x_2066_ = lean_box(0);
return v___x_2066_;
}
else
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_array_fget(v___x_2063_, v_val_2059_);
lean_dec(v_val_2059_);
lean_dec_ref(v___x_2063_);
if (v_isShared_2062_ == 0)
{
lean_ctor_set(v___x_2061_, 0, v___x_2067_);
v___x_2069_ = v___x_2061_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
else
{
lean_object* v___x_2072_; lean_object* v_mainModule_2073_; lean_object* v___x_2074_; 
lean_dec(v___x_2058_);
v___x_2072_ = l_Lean_Environment_header(v_env_2056_);
v_mainModule_2073_ = lean_ctor_get(v___x_2072_, 0);
lean_inc(v_mainModule_2073_);
lean_dec_ref(v___x_2072_);
v___x_2074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2074_, 0, v_mainModule_2073_);
return v___x_2074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object* v_env_2075_, lean_object* v_declName_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2075_, v_declName_2076_);
lean_dec(v_declName_2076_);
lean_dec_ref(v_env_2075_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object* v_ci_2078_, lean_object* v_i_2079_){
_start:
{
switch(lean_ptr_tag(v_i_2079_))
{
case 1:
{
lean_object* v_i_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2121_; 
v_i_2080_ = lean_ctor_get(v_i_2079_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v_i_2079_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2082_ = v_i_2079_;
v_isShared_2083_ = v_isSharedCheck_2121_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_i_2080_);
lean_dec(v_i_2079_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2121_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v_expr_2084_; 
v_expr_2084_ = lean_ctor_get(v_i_2080_, 3);
lean_inc_ref(v_expr_2084_);
switch(lean_ptr_tag(v_expr_2084_))
{
case 4:
{
lean_object* v_toCommandContextInfo_2085_; uint8_t v_isBinder_2086_; lean_object* v_declName_2087_; lean_object* v_env_2088_; lean_object* v___x_2089_; 
lean_del_object(v___x_2082_);
v_toCommandContextInfo_2085_ = lean_ctor_get(v_ci_2078_, 0);
v_isBinder_2086_ = lean_ctor_get_uint8(v_i_2080_, sizeof(void*)*4);
lean_dec_ref(v_i_2080_);
v_declName_2087_ = lean_ctor_get(v_expr_2084_, 0);
lean_inc(v_declName_2087_);
lean_dec_ref_known(v_expr_2084_, 2);
v_env_2088_ = lean_ctor_get(v_toCommandContextInfo_2085_, 0);
v___x_2089_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2088_, v_declName_2087_);
if (!lean_is_scalar(v___x_2089_))
{
lean_object* v_val_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2104_; 
v_val_2091_ = lean_ctor_get(v___x_2089_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___x_2089_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2093_ = v___x_2089_;
v_isShared_2094_ = v_isSharedCheck_2104_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_val_2091_);
lean_dec(v___x_2089_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2104_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
uint8_t v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2102_; 
v___x_2095_ = 1;
v___x_2096_ = l_Lean_Name_toString(v_val_2091_, v___x_2095_);
v___x_2097_ = l_Lean_Name_toString(v_declName_2087_, v___x_2095_);
v___x_2098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2096_);
lean_ctor_set(v___x_2098_, 1, v___x_2097_);
v___x_2099_ = lean_box(v_isBinder_2086_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2098_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 0, v___x_2100_);
v___x_2102_ = v___x_2093_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2100_);
v___x_2102_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
return v___x_2102_;
}
}
}
else
{
lean_object* v___x_2090_; 
lean_dec(v_declName_2087_);
v___x_2090_ = lean_box(0);
return v___x_2090_;
}
}
case 1:
{
lean_object* v_toCommandContextInfo_2105_; uint8_t v_isBinder_2106_; lean_object* v_fvarId_2107_; lean_object* v_env_2108_; lean_object* v___x_2109_; lean_object* v_mainModule_2110_; uint8_t v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v_toCommandContextInfo_2105_ = lean_ctor_get(v_ci_2078_, 0);
v_isBinder_2106_ = lean_ctor_get_uint8(v_i_2080_, sizeof(void*)*4);
lean_dec_ref(v_i_2080_);
v_fvarId_2107_ = lean_ctor_get(v_expr_2084_, 0);
lean_inc(v_fvarId_2107_);
lean_dec_ref_known(v_expr_2084_, 1);
v_env_2108_ = lean_ctor_get(v_toCommandContextInfo_2105_, 0);
v___x_2109_ = l_Lean_Environment_header(v_env_2108_);
v_mainModule_2110_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_mainModule_2110_);
lean_dec_ref(v___x_2109_);
v___x_2111_ = 1;
v___x_2112_ = l_Lean_Name_toString(v_mainModule_2110_, v___x_2111_);
v___x_2113_ = l_Lean_Name_toString(v_fvarId_2107_, v___x_2111_);
v___x_2114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2112_);
lean_ctor_set(v___x_2114_, 1, v___x_2113_);
v___x_2115_ = lean_box(v_isBinder_2106_);
v___x_2116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2114_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v___x_2116_);
v___x_2118_ = v___x_2082_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
return v___x_2118_;
}
}
default: 
{
lean_object* v___x_2120_; 
lean_dec_ref(v_expr_2084_);
lean_del_object(v___x_2082_);
lean_dec_ref(v_i_2080_);
v___x_2120_ = lean_box(0);
return v___x_2120_;
}
}
}
}
case 7:
{
lean_object* v_toCommandContextInfo_2122_; lean_object* v_i_2123_; lean_object* v_env_2124_; lean_object* v_projName_2125_; lean_object* v___x_2126_; 
v_toCommandContextInfo_2122_ = lean_ctor_get(v_ci_2078_, 0);
v_i_2123_ = lean_ctor_get(v_i_2079_, 0);
lean_inc_ref(v_i_2123_);
lean_dec_ref_known(v_i_2079_, 1);
v_env_2124_ = lean_ctor_get(v_toCommandContextInfo_2122_, 0);
v_projName_2125_ = lean_ctor_get(v_i_2123_, 0);
lean_inc(v_projName_2125_);
lean_dec_ref(v_i_2123_);
v___x_2126_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2124_, v_projName_2125_);
if (!lean_is_scalar(v___x_2126_))
{
lean_object* v_val_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2142_; 
v_val_2128_ = lean_ctor_get(v___x_2126_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2126_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2130_ = v___x_2126_;
v_isShared_2131_ = v_isSharedCheck_2142_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_val_2128_);
lean_dec(v___x_2126_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2142_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
uint8_t v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; uint8_t v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2132_ = 1;
v___x_2133_ = l_Lean_Name_toString(v_val_2128_, v___x_2132_);
v___x_2134_ = l_Lean_Name_toString(v_projName_2125_, v___x_2132_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2133_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
v___x_2136_ = 0;
v___x_2137_ = lean_box(v___x_2136_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2135_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v___x_2138_);
v___x_2140_ = v___x_2130_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
return v___x_2140_;
}
}
}
else
{
lean_object* v___x_2127_; 
lean_dec(v_projName_2125_);
v___x_2127_ = lean_box(0);
return v___x_2127_;
}
}
case 5:
{
lean_object* v_toCommandContextInfo_2143_; lean_object* v_i_2144_; lean_object* v_env_2145_; lean_object* v_declName_2146_; lean_object* v___x_2147_; 
v_toCommandContextInfo_2143_ = lean_ctor_get(v_ci_2078_, 0);
v_i_2144_ = lean_ctor_get(v_i_2079_, 0);
lean_inc_ref(v_i_2144_);
lean_dec_ref_known(v_i_2079_, 1);
v_env_2145_ = lean_ctor_get(v_toCommandContextInfo_2143_, 0);
v_declName_2146_ = lean_ctor_get(v_i_2144_, 2);
lean_inc(v_declName_2146_);
lean_dec_ref(v_i_2144_);
v___x_2147_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2145_, v_declName_2146_);
if (!lean_is_scalar(v___x_2147_))
{
lean_object* v_val_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2163_; 
v_val_2149_ = lean_ctor_get(v___x_2147_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2147_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2151_ = v___x_2147_;
v_isShared_2152_ = v_isSharedCheck_2163_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_val_2149_);
lean_dec(v___x_2147_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2163_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
uint8_t v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; uint8_t v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2161_; 
v___x_2153_ = 1;
v___x_2154_ = l_Lean_Name_toString(v_val_2149_, v___x_2153_);
v___x_2155_ = l_Lean_Name_toString(v_declName_2146_, v___x_2153_);
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2154_);
lean_ctor_set(v___x_2156_, 1, v___x_2155_);
v___x_2157_ = 0;
v___x_2158_ = lean_box(v___x_2157_);
v___x_2159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2156_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 0, v___x_2159_);
v___x_2161_ = v___x_2151_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2159_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
return v___x_2161_;
}
}
}
else
{
lean_object* v___x_2148_; 
lean_dec(v_declName_2146_);
v___x_2148_ = lean_box(0);
return v___x_2148_;
}
}
case 17:
{
lean_object* v_toCommandContextInfo_2164_; lean_object* v_i_2165_; lean_object* v_env_2166_; lean_object* v_name_2167_; lean_object* v___x_2168_; 
v_toCommandContextInfo_2164_ = lean_ctor_get(v_ci_2078_, 0);
v_i_2165_ = lean_ctor_get(v_i_2079_, 0);
lean_inc_ref(v_i_2165_);
lean_dec_ref_known(v_i_2079_, 1);
v_env_2166_ = lean_ctor_get(v_toCommandContextInfo_2164_, 0);
v_name_2167_ = lean_ctor_get(v_i_2165_, 1);
lean_inc(v_name_2167_);
lean_dec_ref(v_i_2165_);
v___x_2168_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2166_, v_name_2167_);
if (!lean_is_scalar(v___x_2168_))
{
lean_object* v_val_2170_; lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2184_; 
v_val_2170_ = lean_ctor_get(v___x_2168_, 0);
v_isSharedCheck_2184_ = !lean_is_exclusive(v___x_2168_);
if (v_isSharedCheck_2184_ == 0)
{
v___x_2172_ = v___x_2168_;
v_isShared_2173_ = v_isSharedCheck_2184_;
goto v_resetjp_2171_;
}
else
{
lean_inc(v_val_2170_);
lean_dec(v___x_2168_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2184_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
uint8_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2182_; 
v___x_2174_ = 1;
v___x_2175_ = l_Lean_Name_toString(v_val_2170_, v___x_2174_);
v___x_2176_ = l_Lean_Name_toString(v_name_2167_, v___x_2174_);
v___x_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = 0;
v___x_2179_ = lean_box(v___x_2178_);
v___x_2180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2177_);
lean_ctor_set(v___x_2180_, 1, v___x_2179_);
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 0, v___x_2180_);
v___x_2182_ = v___x_2172_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___x_2180_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
else
{
lean_object* v___x_2169_; 
lean_dec(v_name_2167_);
v___x_2169_ = lean_box(0);
return v___x_2169_;
}
}
default: 
{
lean_object* v___x_2185_; 
lean_dec_ref(v_i_2079_);
v___x_2185_ = lean_box(0);
return v___x_2185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object* v_ci_2186_, lean_object* v_i_2187_){
_start:
{
lean_object* v_res_2188_; 
v_res_2188_ = l_Lean_Server_identOf(v_ci_2186_, v_i_2187_);
lean_dec_ref(v_ci_2186_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t v___x_2189_, lean_object* v_x_2190_, lean_object* v_x_2191_, lean_object* v_x_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2194_ = lean_box(v___x_2189_);
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2194_);
lean_ctor_set(v___x_2195_, 1, v___y_2193_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object* v___x_2196_, lean_object* v_x_2197_, lean_object* v_x_2198_, lean_object* v_x_2199_, lean_object* v___y_2200_){
_start:
{
uint8_t v___x_1924__boxed_2201_; lean_object* v_res_2202_; 
v___x_1924__boxed_2201_ = lean_unbox(v___x_2196_);
v_res_2202_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_1924__boxed_2201_, v_x_2197_, v_x_2198_, v_x_2199_, v___y_2200_);
lean_dec_ref(v_x_2199_);
lean_dec_ref(v_x_2198_);
lean_dec_ref(v_x_2197_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object* v_text_2203_, lean_object* v_ci_2204_, lean_object* v_info_2205_, lean_object* v_x_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v___x_2208_; 
lean_inc_ref(v_info_2205_);
v___x_2208_ = l_Lean_Server_identOf(v_ci_2204_, v_info_2205_);
if (lean_obj_tag(v___x_2208_) == 1)
{
lean_object* v_val_2209_; lean_object* v_fst_2210_; lean_object* v_snd_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2236_; 
v_val_2209_ = lean_ctor_get(v___x_2208_, 0);
lean_inc(v_val_2209_);
lean_dec_ref_known(v___x_2208_, 1);
v_fst_2210_ = lean_ctor_get(v_val_2209_, 0);
v_snd_2211_ = lean_ctor_get(v_val_2209_, 1);
v_isSharedCheck_2236_ = !lean_is_exclusive(v_val_2209_);
if (v_isSharedCheck_2236_ == 0)
{
v___x_2213_ = v_val_2209_;
v_isShared_2214_ = v_isSharedCheck_2236_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_snd_2211_);
lean_inc(v_fst_2210_);
lean_dec(v_val_2209_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2236_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; 
v___x_2215_ = l_Lean_Elab_Info_range_x3f(v_info_2205_);
if (lean_obj_tag(v___x_2215_) == 1)
{
lean_object* v_val_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v_val_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_val_2216_);
lean_dec_ref_known(v___x_2215_, 1);
v___x_2217_ = l_Lean_Elab_Info_stx(v_info_2205_);
v___x_2218_ = l_Lean_Syntax_getHeadInfo(v___x_2217_);
if (lean_obj_tag(v___x_2218_) == 0)
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2226_; 
lean_dec_ref_known(v___x_2218_, 4);
v___x_2219_ = lean_box(0);
v___x_2220_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_2221_ = l_Lean_Syntax_Range_toLspRange(v_text_2203_, v_val_2216_);
v___x_2222_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_2222_, 0, v_fst_2210_);
lean_ctor_set(v___x_2222_, 1, v___x_2220_);
lean_ctor_set(v___x_2222_, 2, v___x_2221_);
lean_ctor_set(v___x_2222_, 3, v___x_2217_);
lean_ctor_set(v___x_2222_, 4, v_ci_2204_);
lean_ctor_set(v___x_2222_, 5, v_info_2205_);
v___x_2223_ = lean_unbox(v_snd_2211_);
lean_dec(v_snd_2211_);
lean_ctor_set_uint8(v___x_2222_, sizeof(void*)*6, v___x_2223_);
v___x_2224_ = lean_array_push(v___y_2207_, v___x_2222_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 1, v___x_2224_);
lean_ctor_set(v___x_2213_, 0, v___x_2219_);
v___x_2226_ = v___x_2213_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2219_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v___x_2224_);
v___x_2226_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
return v___x_2226_;
}
}
else
{
lean_object* v___x_2228_; lean_object* v___x_2230_; 
lean_dec(v___x_2218_);
lean_dec(v___x_2217_);
lean_dec(v_val_2216_);
lean_dec(v_snd_2211_);
lean_dec(v_fst_2210_);
lean_dec_ref(v_info_2205_);
lean_dec_ref(v_ci_2204_);
lean_dec_ref(v_text_2203_);
v___x_2228_ = lean_box(0);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 1, v___y_2207_);
lean_ctor_set(v___x_2213_, 0, v___x_2228_);
v___x_2230_ = v___x_2213_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v___x_2228_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v___y_2207_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
else
{
lean_object* v___x_2232_; lean_object* v___x_2234_; 
lean_dec(v___x_2215_);
lean_dec(v_snd_2211_);
lean_dec(v_fst_2210_);
lean_dec_ref(v_info_2205_);
lean_dec_ref(v_ci_2204_);
lean_dec_ref(v_text_2203_);
v___x_2232_ = lean_box(0);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 1, v___y_2207_);
lean_ctor_set(v___x_2213_, 0, v___x_2232_);
v___x_2234_ = v___x_2213_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v___x_2232_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v___y_2207_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
return v___x_2234_;
}
}
}
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
lean_dec(v___x_2208_);
lean_dec_ref(v_info_2205_);
lean_dec_ref(v_ci_2204_);
lean_dec_ref(v_text_2203_);
v___x_2237_ = lean_box(0);
v___x_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2237_);
lean_ctor_set(v___x_2238_, 1, v___y_2207_);
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object* v_text_2239_, lean_object* v_ci_2240_, lean_object* v_info_2241_, lean_object* v_x_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v_res_2244_; 
v_res_2244_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(v_text_2239_, v_ci_2240_, v_info_2241_, v_x_2242_, v___y_2243_);
lean_dec_ref(v_x_2242_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object* v_msg_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v___f_2254_; lean_object* v___f_2255_; lean_object* v___f_2256_; lean_object* v___f_2257_; lean_object* v___f_2258_; lean_object* v___f_2259_; lean_object* v___f_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___f_2264_; lean_object* v___f_2265_; lean_object* v___f_2266_; lean_object* v___f_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_914__overap_2276_; lean_object* v___x_2277_; 
v___f_2254_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__0));
v___f_2255_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__1));
v___f_2256_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__2));
v___f_2257_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__3));
v___f_2258_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__4));
v___f_2259_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__5));
v___f_2260_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__6));
v___x_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2261_, 0, v___f_2254_);
lean_ctor_set(v___x_2261_, 1, v___f_2255_);
v___x_2262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
lean_ctor_set(v___x_2262_, 1, v___f_2256_);
lean_ctor_set(v___x_2262_, 2, v___f_2257_);
lean_ctor_set(v___x_2262_, 3, v___f_2258_);
lean_ctor_set(v___x_2262_, 4, v___f_2259_);
v___x_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2262_);
lean_ctor_set(v___x_2263_, 1, v___f_2260_);
lean_inc_ref_n(v___x_2263_, 6);
v___f_2264_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2264_, 0, v___x_2263_);
v___f_2265_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2265_, 0, v___x_2263_);
v___f_2266_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2266_, 0, v___x_2263_);
v___f_2267_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2267_, 0, v___x_2263_);
v___x_2268_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2268_, 0, lean_box(0));
lean_closure_set(v___x_2268_, 1, lean_box(0));
lean_closure_set(v___x_2268_, 2, v___x_2263_);
v___x_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
lean_ctor_set(v___x_2269_, 1, v___f_2264_);
v___x_2270_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2270_, 0, lean_box(0));
lean_closure_set(v___x_2270_, 1, lean_box(0));
lean_closure_set(v___x_2270_, 2, v___x_2263_);
v___x_2271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2271_, 0, v___x_2269_);
lean_ctor_set(v___x_2271_, 1, v___x_2270_);
lean_ctor_set(v___x_2271_, 2, v___f_2265_);
lean_ctor_set(v___x_2271_, 3, v___f_2266_);
lean_ctor_set(v___x_2271_, 4, v___f_2267_);
v___x_2272_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2272_, 0, lean_box(0));
lean_closure_set(v___x_2272_, 1, lean_box(0));
lean_closure_set(v___x_2272_, 2, v___x_2263_);
v___x_2273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2271_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
v___x_2274_ = lean_box(0);
v___x_2275_ = l_instInhabitedOfMonad___redArg(v___x_2273_, v___x_2274_);
v___x_914__overap_2276_ = lean_panic_fn_borrowed(v___x_2275_, v_msg_2252_);
lean_dec(v___x_2275_);
v___x_2277_ = lean_apply_1(v___x_914__overap_2276_, v___y_2253_);
return v___x_2277_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
v___x_2281_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__2));
v___x_2282_ = lean_unsigned_to_nat(23u);
v___x_2283_ = lean_unsigned_to_nat(81u);
v___x_2284_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__1));
v___x_2285_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__0));
v___x_2286_ = l_mkPanicMessageWithDecl(v___x_2285_, v___x_2284_, v___x_2283_, v___x_2282_, v___x_2281_);
return v___x_2286_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4(lean_object* v_preNode_2288_, lean_object* v_postNode_2289_, lean_object* v___x_2290_, lean_object* v_x_2291_, lean_object* v___y_2292_){
_start:
{
if (lean_ptr_tag(v_x_2291_) == 0)
{
lean_object* v_cs_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
v_cs_2293_ = lean_ctor_get(v_x_2291_, 0);
v___x_2294_ = lean_unsigned_to_nat(0u);
v___x_2295_ = lean_array_get_size(v_cs_2293_);
v___x_2296_ = lean_box(0);
v___x_2297_ = lean_nat_dec_lt(v___x_2294_, v___x_2295_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2298_; 
lean_dec(v___x_2290_);
lean_dec_ref(v_postNode_2289_);
lean_dec_ref(v_preNode_2288_);
v___x_2298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2296_);
lean_ctor_set(v___x_2298_, 1, v___y_2292_);
return v___x_2298_;
}
else
{
size_t v___x_2299_; size_t v___x_2300_; lean_object* v___x_2301_; 
v___x_2299_ = ((size_t)0ULL);
v___x_2300_ = lean_usize_of_nat(v___x_2295_);
v___x_2301_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5(v_preNode_2288_, v_postNode_2289_, v___x_2290_, v_cs_2293_, v___x_2299_, v___x_2300_, v___x_2296_, v___y_2292_);
return v___x_2301_;
}
}
else
{
lean_object* v_vs_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; 
v_vs_2302_ = lean_ctor_get(v_x_2291_, 0);
v___x_2303_ = lean_unsigned_to_nat(0u);
v___x_2304_ = lean_array_get_size(v_vs_2302_);
v___x_2305_ = lean_box(0);
v___x_2306_ = lean_nat_dec_lt(v___x_2303_, v___x_2304_);
if (v___x_2306_ == 0)
{
lean_object* v___x_2307_; 
lean_dec(v___x_2290_);
lean_dec_ref(v_postNode_2289_);
lean_dec_ref(v_preNode_2288_);
v___x_2307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2305_);
lean_ctor_set(v___x_2307_, 1, v___y_2292_);
return v___x_2307_;
}
else
{
size_t v___x_2308_; size_t v___x_2309_; lean_object* v___x_2310_; 
v___x_2308_ = ((size_t)0ULL);
v___x_2309_ = lean_usize_of_nat(v___x_2304_);
v___x_2310_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2288_, v_postNode_2289_, v___x_2290_, v_vs_2302_, v___x_2308_, v___x_2309_, v___x_2305_, v___y_2292_);
return v___x_2310_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5(lean_object* v_preNode_2311_, lean_object* v_postNode_2312_, lean_object* v___x_2313_, lean_object* v_as_2314_, size_t v_i_2315_, size_t v_stop_2316_, lean_object* v_b_2317_, lean_object* v___y_2318_){
_start:
{
uint8_t v___x_2319_; 
v___x_2319_ = lean_usize_dec_eq(v_i_2315_, v_stop_2316_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v_fst_2322_; lean_object* v_snd_2323_; size_t v___x_2324_; size_t v___x_2325_; 
v___x_2320_ = lean_array_uget_borrowed(v_as_2314_, v_i_2315_);
lean_inc(v___x_2313_);
lean_inc_ref(v_postNode_2312_);
lean_inc_ref(v_preNode_2311_);
v___x_2321_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4(v_preNode_2311_, v_postNode_2312_, v___x_2313_, v___x_2320_, v___y_2318_);
v_fst_2322_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_fst_2322_);
v_snd_2323_ = lean_ctor_get(v___x_2321_, 1);
lean_inc(v_snd_2323_);
lean_dec_ref(v___x_2321_);
v___x_2324_ = ((size_t)1ULL);
v___x_2325_ = lean_usize_add(v_i_2315_, v___x_2324_);
v_i_2315_ = v___x_2325_;
v_b_2317_ = v_fst_2322_;
v___y_2318_ = v_snd_2323_;
goto _start;
}
else
{
lean_object* v___x_2327_; 
lean_dec(v___x_2313_);
lean_dec_ref(v_postNode_2312_);
lean_dec_ref(v_preNode_2311_);
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v_b_2317_);
lean_ctor_set(v___x_2327_, 1, v___y_2318_);
return v___x_2327_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2(lean_object* v_preNode_2328_, lean_object* v_postNode_2329_, lean_object* v___x_2330_, lean_object* v_x_2331_, size_t v_x_2332_, size_t v_x_2333_, lean_object* v___y_2334_){
_start:
{
if (lean_ptr_tag(v_x_2331_) == 0)
{
lean_object* v_cs_2335_; lean_object* v___x_2336_; size_t v___x_2337_; lean_object* v_j_2338_; lean_object* v___x_2339_; size_t v___x_2340_; size_t v___x_2341_; size_t v___x_2342_; size_t v___x_2343_; size_t v___x_2344_; size_t v___x_2345_; lean_object* v___x_2346_; lean_object* v_snd_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2362_; 
v_cs_2335_ = lean_ctor_get(v_x_2331_, 0);
v___x_2336_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0);
v___x_2337_ = lean_usize_shift_right(v_x_2332_, v_x_2333_);
v_j_2338_ = lean_usize_to_nat(v___x_2337_);
v___x_2339_ = lean_array_get_borrowed(v___x_2336_, v_cs_2335_, v_j_2338_);
v___x_2340_ = ((size_t)1ULL);
v___x_2341_ = lean_usize_shift_left(v___x_2340_, v_x_2333_);
v___x_2342_ = lean_usize_sub(v___x_2341_, v___x_2340_);
v___x_2343_ = lean_usize_land(v_x_2332_, v___x_2342_);
v___x_2344_ = ((size_t)5ULL);
v___x_2345_ = lean_usize_sub(v_x_2333_, v___x_2344_);
lean_inc(v___x_2330_);
lean_inc_ref(v_postNode_2329_);
lean_inc_ref(v_preNode_2328_);
v___x_2346_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2(v_preNode_2328_, v_postNode_2329_, v___x_2330_, v___x_2339_, v___x_2343_, v___x_2345_, v___y_2334_);
v_snd_2347_ = lean_ctor_get(v___x_2346_, 1);
v_isSharedCheck_2362_ = !lean_is_exclusive(v___x_2346_);
if (v_isSharedCheck_2362_ == 0)
{
lean_object* v_unused_2363_; 
v_unused_2363_ = lean_ctor_get(v___x_2346_, 0);
lean_dec(v_unused_2363_);
v___x_2349_ = v___x_2346_;
v_isShared_2350_ = v_isSharedCheck_2362_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_snd_2347_);
lean_dec(v___x_2346_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2362_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v___x_2351_ = lean_unsigned_to_nat(1u);
v___x_2352_ = lean_nat_add(v_j_2338_, v___x_2351_);
lean_dec(v_j_2338_);
v___x_2353_ = lean_array_get_size(v_cs_2335_);
v___x_2354_ = lean_box(0);
v___x_2355_ = lean_nat_dec_lt(v___x_2352_, v___x_2353_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2357_; 
lean_dec(v___x_2352_);
lean_dec(v___x_2330_);
lean_dec_ref(v_postNode_2329_);
lean_dec_ref(v_preNode_2328_);
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 0, v___x_2354_);
v___x_2357_ = v___x_2349_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v_snd_2347_);
v___x_2357_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
return v___x_2357_;
}
}
else
{
size_t v___x_2359_; size_t v___x_2360_; lean_object* v___x_2361_; 
lean_del_object(v___x_2349_);
v___x_2359_ = lean_usize_of_nat(v___x_2352_);
lean_dec(v___x_2352_);
v___x_2360_ = lean_usize_of_nat(v___x_2353_);
v___x_2361_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5(v_preNode_2328_, v_postNode_2329_, v___x_2330_, v_cs_2335_, v___x_2359_, v___x_2360_, v___x_2354_, v_snd_2347_);
return v___x_2361_;
}
}
}
else
{
lean_object* v_vs_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; uint8_t v___x_2368_; 
v_vs_2364_ = lean_ctor_get(v_x_2331_, 0);
v___x_2365_ = lean_usize_to_nat(v_x_2332_);
v___x_2366_ = lean_array_get_size(v_vs_2364_);
v___x_2367_ = lean_box(0);
v___x_2368_ = lean_nat_dec_lt(v___x_2365_, v___x_2366_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; 
lean_dec(v___x_2365_);
lean_dec(v___x_2330_);
lean_dec_ref(v_postNode_2329_);
lean_dec_ref(v_preNode_2328_);
v___x_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2367_);
lean_ctor_set(v___x_2369_, 1, v___y_2334_);
return v___x_2369_;
}
else
{
size_t v___x_2370_; size_t v___x_2371_; lean_object* v___x_2372_; 
v___x_2370_ = lean_usize_of_nat(v___x_2365_);
lean_dec(v___x_2365_);
v___x_2371_ = lean_usize_of_nat(v___x_2366_);
v___x_2372_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2328_, v_postNode_2329_, v___x_2330_, v_vs_2364_, v___x_2370_, v___x_2371_, v___x_2367_, v___y_2334_);
return v___x_2372_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4(lean_object* v_preNode_2373_, lean_object* v_postNode_2374_, lean_object* v___x_2375_, lean_object* v_t_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v_root_2378_; lean_object* v_tail_2379_; lean_object* v___x_2380_; lean_object* v_snd_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2395_; 
v_root_2378_ = lean_ctor_get(v_t_2376_, 0);
v_tail_2379_ = lean_ctor_get(v_t_2376_, 1);
lean_inc(v___x_2375_);
lean_inc_ref(v_postNode_2374_);
lean_inc_ref(v_preNode_2373_);
v___x_2380_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4(v_preNode_2373_, v_postNode_2374_, v___x_2375_, v_root_2378_, v___y_2377_);
v_snd_2381_ = lean_ctor_get(v___x_2380_, 1);
v_isSharedCheck_2395_ = !lean_is_exclusive(v___x_2380_);
if (v_isSharedCheck_2395_ == 0)
{
lean_object* v_unused_2396_; 
v_unused_2396_ = lean_ctor_get(v___x_2380_, 0);
lean_dec(v_unused_2396_);
v___x_2383_ = v___x_2380_;
v_isShared_2384_ = v_isSharedCheck_2395_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_snd_2381_);
lean_dec(v___x_2380_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2395_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v___x_2385_ = lean_unsigned_to_nat(0u);
v___x_2386_ = lean_array_get_size(v_tail_2379_);
v___x_2387_ = lean_box(0);
v___x_2388_ = lean_nat_dec_lt(v___x_2385_, v___x_2386_);
if (v___x_2388_ == 0)
{
lean_object* v___x_2390_; 
lean_dec(v___x_2375_);
lean_dec_ref(v_postNode_2374_);
lean_dec_ref(v_preNode_2373_);
if (v_isShared_2384_ == 0)
{
lean_ctor_set(v___x_2383_, 0, v___x_2387_);
v___x_2390_ = v___x_2383_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2387_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v_snd_2381_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
else
{
size_t v___x_2392_; size_t v___x_2393_; lean_object* v___x_2394_; 
lean_del_object(v___x_2383_);
v___x_2392_ = ((size_t)0ULL);
v___x_2393_ = lean_usize_of_nat(v___x_2386_);
v___x_2394_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2373_, v_postNode_2374_, v___x_2375_, v_tail_2379_, v___x_2392_, v___x_2393_, v___x_2387_, v_snd_2381_);
return v___x_2394_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1(lean_object* v_preNode_2397_, lean_object* v_postNode_2398_, lean_object* v___x_2399_, lean_object* v_t_2400_, lean_object* v_start_2401_, lean_object* v___y_2402_){
_start:
{
lean_object* v___x_2403_; uint8_t v___x_2404_; 
v___x_2403_ = lean_unsigned_to_nat(0u);
v___x_2404_ = lean_nat_dec_eq(v_start_2401_, v___x_2403_);
if (v___x_2404_ == 0)
{
lean_object* v_root_2405_; lean_object* v_tail_2406_; size_t v_shift_2407_; lean_object* v_tailOff_2408_; uint8_t v___x_2409_; 
v_root_2405_ = lean_ctor_get(v_t_2400_, 0);
v_tail_2406_ = lean_ctor_get(v_t_2400_, 1);
v_shift_2407_ = lean_ctor_get_usize(v_t_2400_, 4);
v_tailOff_2408_ = lean_ctor_get(v_t_2400_, 3);
v___x_2409_ = lean_nat_dec_le(v_tailOff_2408_, v_start_2401_);
if (v___x_2409_ == 0)
{
size_t v___x_2410_; lean_object* v___x_2411_; lean_object* v_snd_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2425_; 
v___x_2410_ = lean_usize_of_nat(v_start_2401_);
lean_inc(v___x_2399_);
lean_inc_ref(v_postNode_2398_);
lean_inc_ref(v_preNode_2397_);
v___x_2411_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2(v_preNode_2397_, v_postNode_2398_, v___x_2399_, v_root_2405_, v___x_2410_, v_shift_2407_, v___y_2402_);
v_snd_2412_ = lean_ctor_get(v___x_2411_, 1);
v_isSharedCheck_2425_ = !lean_is_exclusive(v___x_2411_);
if (v_isSharedCheck_2425_ == 0)
{
lean_object* v_unused_2426_; 
v_unused_2426_ = lean_ctor_get(v___x_2411_, 0);
lean_dec(v_unused_2426_);
v___x_2414_ = v___x_2411_;
v_isShared_2415_ = v_isSharedCheck_2425_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_snd_2412_);
lean_dec(v___x_2411_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2425_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; 
v___x_2416_ = lean_array_get_size(v_tail_2406_);
v___x_2417_ = lean_box(0);
v___x_2418_ = lean_nat_dec_lt(v___x_2403_, v___x_2416_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2420_; 
lean_dec(v___x_2399_);
lean_dec_ref(v_postNode_2398_);
lean_dec_ref(v_preNode_2397_);
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 0, v___x_2417_);
v___x_2420_ = v___x_2414_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2417_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v_snd_2412_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
else
{
size_t v___x_2422_; size_t v___x_2423_; lean_object* v___x_2424_; 
lean_del_object(v___x_2414_);
v___x_2422_ = ((size_t)0ULL);
v___x_2423_ = lean_usize_of_nat(v___x_2416_);
v___x_2424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2397_, v_postNode_2398_, v___x_2399_, v_tail_2406_, v___x_2422_, v___x_2423_, v___x_2417_, v_snd_2412_);
return v___x_2424_;
}
}
}
else
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
v___x_2427_ = lean_nat_sub(v_start_2401_, v_tailOff_2408_);
v___x_2428_ = lean_array_get_size(v_tail_2406_);
v___x_2429_ = lean_box(0);
v___x_2430_ = lean_nat_dec_lt(v___x_2427_, v___x_2428_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2431_; 
lean_dec(v___x_2427_);
lean_dec(v___x_2399_);
lean_dec_ref(v_postNode_2398_);
lean_dec_ref(v_preNode_2397_);
v___x_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2429_);
lean_ctor_set(v___x_2431_, 1, v___y_2402_);
return v___x_2431_;
}
else
{
size_t v___x_2432_; size_t v___x_2433_; lean_object* v___x_2434_; 
v___x_2432_ = lean_usize_of_nat(v___x_2427_);
lean_dec(v___x_2427_);
v___x_2433_ = lean_usize_of_nat(v___x_2428_);
v___x_2434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2397_, v_postNode_2398_, v___x_2399_, v_tail_2406_, v___x_2432_, v___x_2433_, v___x_2429_, v___y_2402_);
return v___x_2434_;
}
}
}
else
{
lean_object* v___x_2435_; 
v___x_2435_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4(v_preNode_2397_, v_postNode_2398_, v___x_2399_, v_t_2400_, v___y_2402_);
return v___x_2435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0(lean_object* v_preNode_2436_, lean_object* v_postNode_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v___y_2440_){
_start:
{
switch(lean_ptr_tag(v_a_2439_))
{
case 0:
{
lean_object* v_i_2441_; lean_object* v_t_2442_; lean_object* v___x_2443_; 
v_i_2441_ = lean_ctor_get(v_a_2439_, 0);
lean_inc_ref(v_i_2441_);
v_t_2442_ = lean_ctor_get(v_a_2439_, 1);
lean_inc_ref(v_t_2442_);
lean_dec_ref_known(v_a_2439_, 2);
v___x_2443_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_2441_, v_a_2438_);
v_a_2438_ = v___x_2443_;
v_a_2439_ = v_t_2442_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_2438_))
{
lean_object* v_i_2447_; lean_object* v_children_2448_; lean_object* v_val_2449_; lean_object* v___x_2450_; lean_object* v_fst_2451_; uint8_t v___x_2452_; 
v_i_2447_ = lean_ctor_get(v_a_2439_, 0);
lean_inc_ref_n(v_i_2447_, 2);
v_children_2448_ = lean_ctor_get(v_a_2439_, 1);
lean_inc_ref_n(v_children_2448_, 2);
lean_dec_ref_known(v_a_2439_, 2);
v_val_2449_ = lean_ctor_get(v_a_2438_, 0);
lean_inc_n(v_val_2449_, 2);
lean_inc_ref(v_preNode_2436_);
v___x_2450_ = lean_apply_4(v_preNode_2436_, v_val_2449_, v_i_2447_, v_children_2448_, v___y_2440_);
v_fst_2451_ = lean_ctor_get(v___x_2450_, 0);
lean_inc(v_fst_2451_);
v___x_2452_ = lean_unbox(v_fst_2451_);
lean_dec(v_fst_2451_);
if (v___x_2452_ == 0)
{
lean_object* v_snd_2453_; lean_object* v___x_2454_; 
lean_dec_ref_known(v_a_2438_, 1);
lean_dec_ref(v_preNode_2436_);
v_snd_2453_ = lean_ctor_get(v___x_2450_, 1);
lean_inc(v_snd_2453_);
lean_dec_ref(v___x_2450_);
v___x_2454_ = lean_apply_4(v_postNode_2437_, v_val_2449_, v_i_2447_, v_children_2448_, v_snd_2453_);
return v___x_2454_;
}
else
{
lean_object* v_snd_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v_snd_2459_; lean_object* v___x_2460_; 
v_snd_2455_ = lean_ctor_get(v___x_2450_, 1);
lean_inc(v_snd_2455_);
lean_dec_ref(v___x_2450_);
v___x_2456_ = l_Lean_Elab_Info_updateContext_x3f(v_a_2438_, v_i_2447_);
v___x_2457_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_2437_);
v___x_2458_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1(v_preNode_2436_, v_postNode_2437_, v___x_2456_, v_children_2448_, v___x_2457_, v_snd_2455_);
v_snd_2459_ = lean_ctor_get(v___x_2458_, 1);
lean_inc(v_snd_2459_);
lean_dec_ref(v___x_2458_);
v___x_2460_ = lean_apply_4(v_postNode_2437_, v_val_2449_, v_i_2447_, v_children_2448_, v_snd_2459_);
return v___x_2460_;
}
}
else
{
lean_object* v___x_2445_; lean_object* v___x_2446_; 
lean_dec_ref_known(v_a_2439_, 2);
lean_dec_ref(v_postNode_2437_);
lean_dec_ref(v_preNode_2436_);
v___x_2445_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3);
v___x_2446_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0(v___x_2445_, v___y_2440_);
return v___x_2446_;
}
}
case 2:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; 
lean_dec_ref_known(v_a_2439_, 1);
lean_dec(v_a_2438_);
lean_dec_ref(v_postNode_2437_);
lean_dec_ref(v_preNode_2436_);
v___x_2461_ = lean_box(0);
v___x_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2461_);
lean_ctor_set(v___x_2462_, 1, v___y_2440_);
return v___x_2462_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(lean_object* v_preNode_2463_, lean_object* v_postNode_2464_, lean_object* v___x_2465_, lean_object* v_as_2466_, size_t v_i_2467_, size_t v_stop_2468_, lean_object* v_b_2469_, lean_object* v___y_2470_){
_start:
{
uint8_t v___x_2471_; 
v___x_2471_ = lean_usize_dec_eq(v_i_2467_, v_stop_2468_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v_fst_2474_; lean_object* v_snd_2475_; size_t v___x_2476_; size_t v___x_2477_; 
v___x_2472_ = lean_array_uget_borrowed(v_as_2466_, v_i_2467_);
lean_inc(v___x_2472_);
lean_inc(v___x_2465_);
lean_inc_ref(v_postNode_2464_);
lean_inc_ref(v_preNode_2463_);
v___x_2473_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0(v_preNode_2463_, v_postNode_2464_, v___x_2465_, v___x_2472_, v___y_2470_);
v_fst_2474_ = lean_ctor_get(v___x_2473_, 0);
lean_inc(v_fst_2474_);
v_snd_2475_ = lean_ctor_get(v___x_2473_, 1);
lean_inc(v_snd_2475_);
lean_dec_ref(v___x_2473_);
v___x_2476_ = ((size_t)1ULL);
v___x_2477_ = lean_usize_add(v_i_2467_, v___x_2476_);
v_i_2467_ = v___x_2477_;
v_b_2469_ = v_fst_2474_;
v___y_2470_ = v_snd_2475_;
goto _start;
}
else
{
lean_object* v___x_2479_; 
lean_dec(v___x_2465_);
lean_dec_ref(v_postNode_2464_);
lean_dec_ref(v_preNode_2463_);
v___x_2479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2479_, 0, v_b_2469_);
lean_ctor_set(v___x_2479_, 1, v___y_2470_);
return v___x_2479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3___boxed(lean_object* v_preNode_2480_, lean_object* v_postNode_2481_, lean_object* v___x_2482_, lean_object* v_as_2483_, lean_object* v_i_2484_, lean_object* v_stop_2485_, lean_object* v_b_2486_, lean_object* v___y_2487_){
_start:
{
size_t v_i_boxed_2488_; size_t v_stop_boxed_2489_; lean_object* v_res_2490_; 
v_i_boxed_2488_ = lean_unbox_usize(v_i_2484_);
lean_dec(v_i_2484_);
v_stop_boxed_2489_ = lean_unbox_usize(v_stop_2485_);
lean_dec(v_stop_2485_);
v_res_2490_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__3(v_preNode_2480_, v_postNode_2481_, v___x_2482_, v_as_2483_, v_i_boxed_2488_, v_stop_boxed_2489_, v_b_2486_, v___y_2487_);
lean_dec_ref(v_as_2483_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5___boxed(lean_object* v_preNode_2491_, lean_object* v_postNode_2492_, lean_object* v___x_2493_, lean_object* v_as_2494_, lean_object* v_i_2495_, lean_object* v_stop_2496_, lean_object* v_b_2497_, lean_object* v___y_2498_){
_start:
{
size_t v_i_boxed_2499_; size_t v_stop_boxed_2500_; lean_object* v_res_2501_; 
v_i_boxed_2499_ = lean_unbox_usize(v_i_2495_);
lean_dec(v_i_2495_);
v_stop_boxed_2500_ = lean_unbox_usize(v_stop_2496_);
lean_dec(v_stop_2496_);
v_res_2501_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__5(v_preNode_2491_, v_postNode_2492_, v___x_2493_, v_as_2494_, v_i_boxed_2499_, v_stop_boxed_2500_, v_b_2497_, v___y_2498_);
lean_dec_ref(v_as_2494_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4___boxed(lean_object* v_preNode_2502_, lean_object* v_postNode_2503_, lean_object* v___x_2504_, lean_object* v_t_2505_, lean_object* v___y_2506_){
_start:
{
lean_object* v_res_2507_; 
v_res_2507_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__4(v_preNode_2502_, v_postNode_2503_, v___x_2504_, v_t_2505_, v___y_2506_);
lean_dec_ref(v_t_2505_);
return v_res_2507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_preNode_2508_, lean_object* v_postNode_2509_, lean_object* v___x_2510_, lean_object* v_x_2511_, lean_object* v___y_2512_){
_start:
{
lean_object* v_res_2513_; 
v_res_2513_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2_spec__4(v_preNode_2508_, v_postNode_2509_, v___x_2510_, v_x_2511_, v___y_2512_);
lean_dec_ref(v_x_2511_);
return v_res_2513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1___boxed(lean_object* v_preNode_2514_, lean_object* v_postNode_2515_, lean_object* v___x_2516_, lean_object* v_t_2517_, lean_object* v_start_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1(v_preNode_2514_, v_postNode_2515_, v___x_2516_, v_t_2517_, v_start_2518_, v___y_2519_);
lean_dec(v_start_2518_);
lean_dec_ref(v_t_2517_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___boxed(lean_object* v_preNode_2521_, lean_object* v_postNode_2522_, lean_object* v___x_2523_, lean_object* v_x_2524_, lean_object* v_x_2525_, lean_object* v_x_2526_, lean_object* v___y_2527_){
_start:
{
size_t v_x_2216__boxed_2528_; size_t v_x_2217__boxed_2529_; lean_object* v_res_2530_; 
v_x_2216__boxed_2528_ = lean_unbox_usize(v_x_2525_);
lean_dec(v_x_2525_);
v_x_2217__boxed_2529_ = lean_unbox_usize(v_x_2526_);
lean_dec(v_x_2526_);
v_res_2530_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2(v_preNode_2521_, v_postNode_2522_, v___x_2523_, v_x_2524_, v_x_2216__boxed_2528_, v_x_2217__boxed_2529_, v___y_2527_);
lean_dec_ref(v_x_2524_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object* v_text_2531_, lean_object* v_as_2532_, size_t v_sz_2533_, size_t v_i_2534_, lean_object* v_b_2535_, lean_object* v___y_2536_){
_start:
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_usize_dec_lt(v_i_2534_, v_sz_2533_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; 
lean_dec_ref(v_text_2531_);
v___x_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2538_, 0, v_b_2535_);
lean_ctor_set(v___x_2538_, 1, v___y_2536_);
return v___x_2538_;
}
else
{
lean_object* v___x_2539_; lean_object* v___f_2540_; lean_object* v___f_2541_; lean_object* v_a_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v_snd_2545_; lean_object* v___x_2546_; size_t v___x_2547_; size_t v___x_2548_; 
v___x_2539_ = lean_box(v___x_2537_);
v___f_2540_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2540_, 0, v___x_2539_);
lean_inc_ref(v_text_2531_);
v___f_2541_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed), 5, 1);
lean_closure_set(v___f_2541_, 0, v_text_2531_);
v_a_2542_ = lean_array_uget_borrowed(v_as_2532_, v_i_2534_);
v___x_2543_ = lean_box(0);
lean_inc(v_a_2542_);
v___x_2544_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0(v___f_2540_, v___f_2541_, v___x_2543_, v_a_2542_, v___y_2536_);
v_snd_2545_ = lean_ctor_get(v___x_2544_, 1);
lean_inc(v_snd_2545_);
lean_dec_ref(v___x_2544_);
v___x_2546_ = lean_box(0);
v___x_2547_ = ((size_t)1ULL);
v___x_2548_ = lean_usize_add(v_i_2534_, v___x_2547_);
v_i_2534_ = v___x_2548_;
v_b_2535_ = v___x_2546_;
v___y_2536_ = v_snd_2545_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object* v_text_2550_, lean_object* v_as_2551_, lean_object* v_sz_2552_, lean_object* v_i_2553_, lean_object* v_b_2554_, lean_object* v___y_2555_){
_start:
{
size_t v_sz_boxed_2556_; size_t v_i_boxed_2557_; lean_object* v_res_2558_; 
v_sz_boxed_2556_ = lean_unbox_usize(v_sz_2552_);
lean_dec(v_sz_2552_);
v_i_boxed_2557_ = lean_unbox_usize(v_i_2553_);
lean_dec(v_i_2553_);
v_res_2558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2550_, v_as_2551_, v_sz_boxed_2556_, v_i_boxed_2557_, v_b_2554_, v___y_2555_);
lean_dec_ref(v_as_2551_);
return v_res_2558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object* v_text_2559_, lean_object* v_trees_2560_){
_start:
{
lean_object* v___x_2561_; size_t v_sz_2562_; size_t v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v_snd_2566_; 
v___x_2561_ = lean_box(0);
v_sz_2562_ = lean_array_size(v_trees_2560_);
v___x_2563_ = ((size_t)0ULL);
v___x_2564_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_2565_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2559_, v_trees_2560_, v_sz_2562_, v___x_2563_, v___x_2561_, v___x_2564_);
v_snd_2566_ = lean_ctor_get(v___x_2565_, 1);
lean_inc(v_snd_2566_);
lean_dec_ref(v___x_2565_);
return v_snd_2566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object* v_text_2567_, lean_object* v_trees_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_Lean_Server_findReferences(v_text_2567_, v_trees_2568_);
lean_dec_ref(v_trees_2568_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object* v_a_2570_, lean_object* v_x_2571_){
_start:
{
lean_object* v_key_2572_; lean_object* v_value_2573_; lean_object* v_tail_2574_; uint8_t v___x_2575_; 
v_key_2572_ = lean_ctor_get(v_x_2571_, 0);
v_value_2573_ = lean_ctor_get(v_x_2571_, 1);
v_tail_2574_ = lean_ctor_get(v_x_2571_, 2);
v___x_2575_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2572_, v_a_2570_);
if (v___x_2575_ == 0)
{
v_x_2571_ = v_tail_2574_;
goto _start;
}
else
{
lean_inc(v_value_2573_);
return v_value_2573_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object* v_a_2577_, lean_object* v_x_2578_){
_start:
{
lean_object* v_res_2579_; 
v_res_2579_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2577_, v_x_2578_);
lean_dec(v_x_2578_);
lean_dec_ref(v_a_2577_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object* v_m_2580_, lean_object* v_a_2581_){
_start:
{
lean_object* v_buckets_2582_; lean_object* v___x_2583_; uint64_t v___x_2584_; uint64_t v___x_2585_; uint64_t v___x_2586_; uint64_t v_fold_2587_; uint64_t v___x_2588_; uint64_t v___x_2589_; uint64_t v___x_2590_; size_t v___x_2591_; size_t v___x_2592_; size_t v___x_2593_; size_t v___x_2594_; size_t v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v_buckets_2582_ = lean_ctor_get(v_m_2580_, 1);
v___x_2583_ = lean_array_get_size(v_buckets_2582_);
v___x_2584_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2581_);
v___x_2585_ = 32ULL;
v___x_2586_ = lean_uint64_shift_right(v___x_2584_, v___x_2585_);
v_fold_2587_ = lean_uint64_xor(v___x_2584_, v___x_2586_);
v___x_2588_ = 16ULL;
v___x_2589_ = lean_uint64_shift_right(v_fold_2587_, v___x_2588_);
v___x_2590_ = lean_uint64_xor(v_fold_2587_, v___x_2589_);
v___x_2591_ = lean_uint64_to_usize(v___x_2590_);
v___x_2592_ = lean_usize_of_nat(v___x_2583_);
v___x_2593_ = ((size_t)1ULL);
v___x_2594_ = lean_usize_sub(v___x_2592_, v___x_2593_);
v___x_2595_ = lean_usize_land(v___x_2591_, v___x_2594_);
v___x_2596_ = lean_array_uget_borrowed(v_buckets_2582_, v___x_2595_);
v___x_2597_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2581_, v___x_2596_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object* v_m_2598_, lean_object* v_a_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2598_, v_a_2599_);
lean_dec_ref(v_a_2599_);
lean_dec_ref(v_m_2598_);
return v_res_2600_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object* v_a_2601_, lean_object* v_x_2602_){
_start:
{
if (!lean_is_scalar(v_x_2602_))
{
lean_object* v_key_2604_; lean_object* v_tail_2605_; uint8_t v___x_2606_; 
v_key_2604_ = lean_ctor_get(v_x_2602_, 0);
v_tail_2605_ = lean_ctor_get(v_x_2602_, 2);
v___x_2606_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2604_, v_a_2601_);
if (v___x_2606_ == 0)
{
v_x_2602_ = v_tail_2605_;
goto _start;
}
else
{
return v___x_2606_;
}
}
else
{
uint8_t v___x_2603_; 
v___x_2603_ = 0;
return v___x_2603_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object* v_a_2608_, lean_object* v_x_2609_){
_start:
{
uint8_t v_res_2610_; lean_object* v_r_2611_; 
v_res_2610_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2608_, v_x_2609_);
lean_dec(v_x_2609_);
lean_dec_ref(v_a_2608_);
v_r_2611_ = lean_box(v_res_2610_);
return v_r_2611_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object* v_m_2612_, lean_object* v_a_2613_){
_start:
{
lean_object* v_buckets_2614_; lean_object* v___x_2615_; uint64_t v___x_2616_; uint64_t v___x_2617_; uint64_t v___x_2618_; uint64_t v_fold_2619_; uint64_t v___x_2620_; uint64_t v___x_2621_; uint64_t v___x_2622_; size_t v___x_2623_; size_t v___x_2624_; size_t v___x_2625_; size_t v___x_2626_; size_t v___x_2627_; lean_object* v___x_2628_; uint8_t v___x_2629_; 
v_buckets_2614_ = lean_ctor_get(v_m_2612_, 1);
v___x_2615_ = lean_array_get_size(v_buckets_2614_);
v___x_2616_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2613_);
v___x_2617_ = 32ULL;
v___x_2618_ = lean_uint64_shift_right(v___x_2616_, v___x_2617_);
v_fold_2619_ = lean_uint64_xor(v___x_2616_, v___x_2618_);
v___x_2620_ = 16ULL;
v___x_2621_ = lean_uint64_shift_right(v_fold_2619_, v___x_2620_);
v___x_2622_ = lean_uint64_xor(v_fold_2619_, v___x_2621_);
v___x_2623_ = lean_uint64_to_usize(v___x_2622_);
v___x_2624_ = lean_usize_of_nat(v___x_2615_);
v___x_2625_ = ((size_t)1ULL);
v___x_2626_ = lean_usize_sub(v___x_2624_, v___x_2625_);
v___x_2627_ = lean_usize_land(v___x_2623_, v___x_2626_);
v___x_2628_ = lean_array_uget_borrowed(v_buckets_2614_, v___x_2627_);
v___x_2629_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2613_, v___x_2628_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object* v_m_2630_, lean_object* v_a_2631_){
_start:
{
uint8_t v_res_2632_; lean_object* v_r_2633_; 
v_res_2632_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2630_, v_a_2631_);
lean_dec_ref(v_a_2631_);
lean_dec_ref(v_m_2630_);
v_r_2633_ = lean_box(v_res_2632_);
return v_r_2633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object* v_idMap_2634_, lean_object* v_a_2635_){
_start:
{
uint8_t v___x_2636_; 
v___x_2636_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_idMap_2634_, v_a_2635_);
if (v___x_2636_ == 0)
{
return v_a_2635_;
}
else
{
lean_object* v___x_2637_; 
v___x_2637_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_idMap_2634_, v_a_2635_);
lean_dec_ref(v_a_2635_);
v_a_2635_ = v___x_2637_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object* v_idMap_2639_, lean_object* v_a_2640_){
_start:
{
lean_object* v_res_2641_; 
v_res_2641_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2639_, v_a_2640_);
lean_dec_ref(v_idMap_2639_);
return v_res_2641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object* v_idMap_2642_, lean_object* v_id_2643_){
_start:
{
lean_object* v___x_2644_; 
v___x_2644_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2642_, v_id_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object* v_idMap_2645_, lean_object* v_id_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(v_idMap_2645_, v_id_2646_);
lean_dec_ref(v_idMap_2645_);
return v_res_2647_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object* v_00_u03b2_2648_, lean_object* v_m_2649_, lean_object* v_a_2650_){
_start:
{
uint8_t v___x_2651_; 
v___x_2651_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2649_, v_a_2650_);
return v___x_2651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object* v_00_u03b2_2652_, lean_object* v_m_2653_, lean_object* v_a_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(v_00_u03b2_2652_, v_m_2653_, v_a_2654_);
lean_dec_ref(v_a_2654_);
lean_dec_ref(v_m_2653_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object* v_00_u03b2_2657_, lean_object* v_m_2658_, lean_object* v_a_2659_, lean_object* v_hma_2660_){
_start:
{
lean_object* v___x_2661_; 
v___x_2661_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2658_, v_a_2659_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object* v_00_u03b2_2662_, lean_object* v_m_2663_, lean_object* v_a_2664_, lean_object* v_hma_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(v_00_u03b2_2662_, v_m_2663_, v_a_2664_, v_hma_2665_);
lean_dec_ref(v_a_2664_);
lean_dec_ref(v_m_2663_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object* v_idMap_2667_, lean_object* v_inst_2668_, lean_object* v_a_2669_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2667_, v_a_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object* v_idMap_2671_, lean_object* v_inst_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(v_idMap_2671_, v_inst_2672_, v_a_2673_);
lean_dec_ref(v_idMap_2671_);
return v_res_2674_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object* v_00_u03b2_2675_, lean_object* v_a_2676_, lean_object* v_x_2677_){
_start:
{
uint8_t v___x_2678_; 
v___x_2678_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2676_, v_x_2677_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2679_, lean_object* v_a_2680_, lean_object* v_x_2681_){
_start:
{
uint8_t v_res_2682_; lean_object* v_r_2683_; 
v_res_2682_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(v_00_u03b2_2679_, v_a_2680_, v_x_2681_);
lean_dec(v_x_2681_);
lean_dec_ref(v_a_2680_);
v_r_2683_ = lean_box(v_res_2682_);
return v_r_2683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object* v_00_u03b2_2684_, lean_object* v_a_2685_, lean_object* v_x_2686_, lean_object* v_x_2687_){
_start:
{
lean_object* v___x_2688_; 
v___x_2688_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2685_, v_x_2686_);
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2689_, lean_object* v_a_2690_, lean_object* v_x_2691_, lean_object* v_x_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(v_00_u03b2_2689_, v_a_2690_, v_x_2691_, v_x_2692_);
lean_dec(v_x_2691_);
lean_dec_ref(v_a_2690_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object* v_a_2694_, lean_object* v_a_2695_){
_start:
{
if (!lean_is_scalar(v_a_2694_))
{
if (lean_ptr_tag(v_a_2695_) == 0)
{
lean_object* v_tail_2697_; 
v_tail_2697_ = lean_ctor_get(v_a_2694_, 2);
lean_inc(v_tail_2697_);
lean_dec_ref_known(v_a_2694_, 3);
v_a_2694_ = v_tail_2697_;
goto _start;
}
else
{
lean_object* v_key_2699_; 
v_key_2699_ = lean_ctor_get(v_a_2694_, 0);
if (lean_obj_tag(v_key_2699_) == 0)
{
lean_object* v_tail_2700_; 
lean_inc_ref(v_key_2699_);
lean_dec_ref_known(v_a_2695_, 2);
v_tail_2700_ = lean_ctor_get(v_a_2694_, 2);
lean_inc(v_tail_2700_);
lean_dec_ref_known(v_a_2694_, 3);
v_a_2694_ = v_tail_2700_;
v_a_2695_ = v_key_2699_;
goto _start;
}
else
{
lean_object* v_tail_2702_; 
v_tail_2702_ = lean_ctor_get(v_a_2694_, 2);
lean_inc(v_tail_2702_);
lean_dec_ref_known(v_a_2694_, 3);
v_a_2694_ = v_tail_2702_;
goto _start;
}
}
}
else
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2696_, 0, v_a_2695_);
return v___x_2696_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object* v_as_2704_, size_t v_sz_2705_, size_t v_i_2706_, lean_object* v_b_2707_){
_start:
{
uint8_t v___x_2708_; 
v___x_2708_ = lean_usize_dec_lt(v_i_2706_, v_sz_2705_);
if (v___x_2708_ == 0)
{
return v_b_2707_;
}
else
{
lean_object* v_a_2709_; lean_object* v___x_2710_; 
v_a_2709_ = lean_array_uget_borrowed(v_as_2704_, v_i_2706_);
lean_inc(v_a_2709_);
v___x_2710_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(v_a_2709_, v_b_2707_);
if (lean_ptr_tag(v___x_2710_) == 0)
{
lean_object* v_a_2711_; 
v_a_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_a_2711_);
lean_dec_ref_known(v___x_2710_, 1);
return v_a_2711_;
}
else
{
lean_object* v_a_2712_; size_t v___x_2713_; size_t v___x_2714_; 
v_a_2712_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_a_2712_);
lean_dec_ref_known(v___x_2710_, 1);
v___x_2713_ = ((size_t)1ULL);
v___x_2714_ = lean_usize_add(v_i_2706_, v___x_2713_);
v_i_2706_ = v___x_2714_;
v_b_2707_ = v_a_2712_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object* v_as_2716_, lean_object* v_sz_2717_, lean_object* v_i_2718_, lean_object* v_b_2719_){
_start:
{
size_t v_sz_boxed_2720_; size_t v_i_boxed_2721_; lean_object* v_res_2722_; 
v_sz_boxed_2720_ = lean_unbox_usize(v_sz_2717_);
lean_dec(v_sz_2717_);
v_i_boxed_2721_ = lean_unbox_usize(v_i_2718_);
lean_dec(v_i_2718_);
v_res_2722_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_as_2716_, v_sz_boxed_2720_, v_i_boxed_2721_, v_b_2719_);
lean_dec_ref(v_as_2716_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object* v_a_2723_, lean_object* v_b_2724_, lean_object* v_x_2725_){
_start:
{
if (!lean_is_scalar(v_x_2725_))
{
lean_object* v_key_2726_; lean_object* v_value_2727_; lean_object* v_tail_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2740_; 
v_key_2726_ = lean_ctor_get(v_x_2725_, 0);
v_value_2727_ = lean_ctor_get(v_x_2725_, 1);
v_tail_2728_ = lean_ctor_get(v_x_2725_, 2);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_x_2725_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2730_ = v_x_2725_;
v_isShared_2731_ = v_isSharedCheck_2740_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_tail_2728_);
lean_inc(v_value_2727_);
lean_inc(v_key_2726_);
lean_dec(v_x_2725_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2740_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
uint8_t v___x_2732_; 
v___x_2732_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2726_, v_a_2723_);
if (v___x_2732_ == 0)
{
lean_object* v___x_2733_; lean_object* v___x_2735_; 
v___x_2733_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2723_, v_b_2724_, v_tail_2728_);
if (v_isShared_2731_ == 0)
{
lean_ctor_set(v___x_2730_, 2, v___x_2733_);
v___x_2735_ = v___x_2730_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_key_2726_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_value_2727_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v___x_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
else
{
lean_object* v___x_2738_; 
lean_dec(v_value_2727_);
lean_dec(v_key_2726_);
if (v_isShared_2731_ == 0)
{
lean_ctor_set(v___x_2730_, 1, v_b_2724_);
lean_ctor_set(v___x_2730_, 0, v_a_2723_);
v___x_2738_ = v___x_2730_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_a_2723_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v_b_2724_);
lean_ctor_set(v_reuseFailAlloc_2739_, 2, v_tail_2728_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
return v___x_2738_;
}
}
}
}
else
{
lean_dec(v_b_2724_);
lean_dec_ref(v_a_2723_);
return v_x_2725_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_2741_, lean_object* v_x_2742_){
_start:
{
if (!lean_is_scalar(v_x_2742_))
{
lean_object* v_key_2743_; lean_object* v_value_2744_; lean_object* v_tail_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2768_; 
v_key_2743_ = lean_ctor_get(v_x_2742_, 0);
v_value_2744_ = lean_ctor_get(v_x_2742_, 1);
v_tail_2745_ = lean_ctor_get(v_x_2742_, 2);
v_isSharedCheck_2768_ = !lean_is_exclusive(v_x_2742_);
if (v_isSharedCheck_2768_ == 0)
{
v___x_2747_ = v_x_2742_;
v_isShared_2748_ = v_isSharedCheck_2768_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_tail_2745_);
lean_inc(v_value_2744_);
lean_inc(v_key_2743_);
lean_dec(v_x_2742_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2768_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2749_; uint64_t v___x_2750_; uint64_t v___x_2751_; uint64_t v___x_2752_; uint64_t v_fold_2753_; uint64_t v___x_2754_; uint64_t v___x_2755_; uint64_t v___x_2756_; size_t v___x_2757_; size_t v___x_2758_; size_t v___x_2759_; size_t v___x_2760_; size_t v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2764_; 
v___x_2749_ = lean_array_get_size(v_x_2741_);
v___x_2750_ = l_Lean_Lsp_instHashableRefIdent_hash(v_key_2743_);
v___x_2751_ = 32ULL;
v___x_2752_ = lean_uint64_shift_right(v___x_2750_, v___x_2751_);
v_fold_2753_ = lean_uint64_xor(v___x_2750_, v___x_2752_);
v___x_2754_ = 16ULL;
v___x_2755_ = lean_uint64_shift_right(v_fold_2753_, v___x_2754_);
v___x_2756_ = lean_uint64_xor(v_fold_2753_, v___x_2755_);
v___x_2757_ = lean_uint64_to_usize(v___x_2756_);
v___x_2758_ = lean_usize_of_nat(v___x_2749_);
v___x_2759_ = ((size_t)1ULL);
v___x_2760_ = lean_usize_sub(v___x_2758_, v___x_2759_);
v___x_2761_ = lean_usize_land(v___x_2757_, v___x_2760_);
v___x_2762_ = lean_array_uget_borrowed(v_x_2741_, v___x_2761_);
lean_inc(v___x_2762_);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 2, v___x_2762_);
v___x_2764_ = v___x_2747_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2767_; 
v_reuseFailAlloc_2767_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2767_, 0, v_key_2743_);
lean_ctor_set(v_reuseFailAlloc_2767_, 1, v_value_2744_);
lean_ctor_set(v_reuseFailAlloc_2767_, 2, v___x_2762_);
v___x_2764_ = v_reuseFailAlloc_2767_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
lean_object* v___x_2765_; 
v___x_2765_ = lean_array_uset(v_x_2741_, v___x_2761_, v___x_2764_);
v_x_2741_ = v___x_2765_;
v_x_2742_ = v_tail_2745_;
goto _start;
}
}
}
else
{
return v_x_2741_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object* v_i_2769_, lean_object* v_source_2770_, lean_object* v_target_2771_){
_start:
{
lean_object* v___x_2772_; uint8_t v___x_2773_; 
v___x_2772_ = lean_array_get_size(v_source_2770_);
v___x_2773_ = lean_nat_dec_lt(v_i_2769_, v___x_2772_);
if (v___x_2773_ == 0)
{
lean_dec_ref(v_source_2770_);
lean_dec(v_i_2769_);
return v_target_2771_;
}
else
{
lean_object* v_xs_2774_; lean_object* v_es_2775_; lean_object* v___x_2776_; lean_object* v_source_2777_; lean_object* v_target_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
v_xs_2774_ = lean_ensure_exclusive_array(v_source_2770_);
v_es_2775_ = lean_array_fget_borrowed(v_xs_2774_, v_i_2769_);
v___x_2776_ = lean_box(0);
v_source_2777_ = lean_array_fset_exclusive_no_dec(v_xs_2774_, v_i_2769_, v___x_2776_);
v_target_2778_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_2771_, v_es_2775_);
v___x_2779_ = lean_unsigned_to_nat(1u);
v___x_2780_ = lean_nat_add(v_i_2769_, v___x_2779_);
lean_dec(v_i_2769_);
v_i_2769_ = v___x_2780_;
v_source_2770_ = v_source_2777_;
v_target_2771_ = v_target_2778_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object* v_data_2782_){
_start:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v_nbuckets_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2783_ = lean_array_get_size(v_data_2782_);
v___x_2784_ = lean_unsigned_to_nat(2u);
v_nbuckets_2785_ = lean_nat_mul(v___x_2783_, v___x_2784_);
v___x_2786_ = lean_unsigned_to_nat(0u);
v___x_2787_ = lean_box(0);
v___x_2788_ = lean_mk_array(v_nbuckets_2785_, v___x_2787_);
v___x_2789_ = lean_array_propagate_mark(v_data_2782_, v___x_2788_);
v___x_2790_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v___x_2786_, v_data_2782_, v___x_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object* v_m_2791_, lean_object* v_a_2792_, lean_object* v_b_2793_){
_start:
{
lean_object* v_size_2794_; lean_object* v_buckets_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2838_; 
v_size_2794_ = lean_ctor_get(v_m_2791_, 0);
v_buckets_2795_ = lean_ctor_get(v_m_2791_, 1);
v_isSharedCheck_2838_ = !lean_is_exclusive(v_m_2791_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2797_ = v_m_2791_;
v_isShared_2798_ = v_isSharedCheck_2838_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_buckets_2795_);
lean_inc(v_size_2794_);
lean_dec(v_m_2791_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2838_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v___x_2799_; uint64_t v___x_2800_; uint64_t v___x_2801_; uint64_t v___x_2802_; uint64_t v_fold_2803_; uint64_t v___x_2804_; uint64_t v___x_2805_; uint64_t v___x_2806_; size_t v___x_2807_; size_t v___x_2808_; size_t v___x_2809_; size_t v___x_2810_; size_t v___x_2811_; lean_object* v_bkt_2812_; uint8_t v___x_2813_; 
v___x_2799_ = lean_array_get_size(v_buckets_2795_);
v___x_2800_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2792_);
v___x_2801_ = 32ULL;
v___x_2802_ = lean_uint64_shift_right(v___x_2800_, v___x_2801_);
v_fold_2803_ = lean_uint64_xor(v___x_2800_, v___x_2802_);
v___x_2804_ = 16ULL;
v___x_2805_ = lean_uint64_shift_right(v_fold_2803_, v___x_2804_);
v___x_2806_ = lean_uint64_xor(v_fold_2803_, v___x_2805_);
v___x_2807_ = lean_uint64_to_usize(v___x_2806_);
v___x_2808_ = lean_usize_of_nat(v___x_2799_);
v___x_2809_ = ((size_t)1ULL);
v___x_2810_ = lean_usize_sub(v___x_2808_, v___x_2809_);
v___x_2811_ = lean_usize_land(v___x_2807_, v___x_2810_);
v_bkt_2812_ = lean_array_uget_borrowed(v_buckets_2795_, v___x_2811_);
v___x_2813_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2792_, v_bkt_2812_);
if (v___x_2813_ == 0)
{
lean_object* v___x_2814_; lean_object* v_size_x27_2815_; lean_object* v___x_2816_; lean_object* v_buckets_x27_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v___x_2823_; 
v___x_2814_ = lean_unsigned_to_nat(1u);
v_size_x27_2815_ = lean_nat_add(v_size_2794_, v___x_2814_);
lean_dec(v_size_2794_);
lean_inc(v_bkt_2812_);
v___x_2816_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2816_, 0, v_a_2792_);
lean_ctor_set(v___x_2816_, 1, v_b_2793_);
lean_ctor_set(v___x_2816_, 2, v_bkt_2812_);
v_buckets_x27_2817_ = lean_array_uset(v_buckets_2795_, v___x_2811_, v___x_2816_);
v___x_2818_ = lean_unsigned_to_nat(4u);
v___x_2819_ = lean_nat_mul(v_size_x27_2815_, v___x_2818_);
v___x_2820_ = lean_unsigned_to_nat(3u);
v___x_2821_ = lean_nat_div(v___x_2819_, v___x_2820_);
lean_dec(v___x_2819_);
v___x_2822_ = lean_array_get_size(v_buckets_x27_2817_);
v___x_2823_ = lean_nat_dec_le(v___x_2821_, v___x_2822_);
lean_dec(v___x_2821_);
if (v___x_2823_ == 0)
{
lean_object* v_val_2824_; lean_object* v___x_2826_; 
v_val_2824_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_2817_);
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 1, v_val_2824_);
lean_ctor_set(v___x_2797_, 0, v_size_x27_2815_);
v___x_2826_ = v___x_2797_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v_size_x27_2815_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v_val_2824_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
else
{
lean_object* v___x_2829_; 
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 1, v_buckets_x27_2817_);
lean_ctor_set(v___x_2797_, 0, v_size_x27_2815_);
v___x_2829_ = v___x_2797_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_size_x27_2815_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_buckets_x27_2817_);
v___x_2829_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
return v___x_2829_;
}
}
}
else
{
lean_object* v___x_2831_; lean_object* v_buckets_x27_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2836_; 
lean_inc(v_bkt_2812_);
v___x_2831_ = lean_box(0);
v_buckets_x27_2832_ = lean_array_uset(v_buckets_2795_, v___x_2811_, v___x_2831_);
v___x_2833_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2792_, v_b_2793_, v_bkt_2812_);
v___x_2834_ = lean_array_uset(v_buckets_x27_2832_, v___x_2811_, v___x_2833_);
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 1, v___x_2834_);
v___x_2836_ = v___x_2797_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_size_2794_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v___x_2834_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object* v___x_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_){
_start:
{
if (!lean_is_scalar(v_a_2840_))
{
lean_object* v_key_2843_; lean_object* v_tail_2844_; uint8_t v___x_2845_; 
v_key_2843_ = lean_ctor_get(v_a_2840_, 0);
lean_inc(v_key_2843_);
v_tail_2844_ = lean_ctor_get(v_a_2840_, 2);
lean_inc(v_tail_2844_);
lean_dec_ref_known(v_a_2840_, 3);
v___x_2845_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2843_, v___x_2839_);
if (v___x_2845_ == 0)
{
lean_object* v___x_2846_; 
lean_inc_ref(v___x_2839_);
v___x_2846_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_2841_, v_key_2843_, v___x_2839_);
v_a_2840_ = v_tail_2844_;
v_a_2841_ = v___x_2846_;
goto _start;
}
else
{
lean_dec(v_key_2843_);
v_a_2840_ = v_tail_2844_;
goto _start;
}
}
else
{
lean_object* v___x_2842_; 
lean_dec_ref(v___x_2839_);
v___x_2842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2842_, 0, v_a_2841_);
return v___x_2842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object* v___x_2849_, lean_object* v_as_2850_, size_t v_sz_2851_, size_t v_i_2852_, lean_object* v_b_2853_){
_start:
{
uint8_t v___x_2854_; 
v___x_2854_ = lean_usize_dec_lt(v_i_2852_, v_sz_2851_);
if (v___x_2854_ == 0)
{
lean_dec_ref(v___x_2849_);
return v_b_2853_;
}
else
{
lean_object* v_a_2855_; lean_object* v___x_2856_; 
v_a_2855_ = lean_array_uget_borrowed(v_as_2850_, v_i_2852_);
lean_inc(v_a_2855_);
lean_inc_ref(v___x_2849_);
v___x_2856_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(v___x_2849_, v_a_2855_, v_b_2853_);
if (lean_ptr_tag(v___x_2856_) == 0)
{
lean_object* v_a_2857_; 
lean_dec_ref(v___x_2849_);
v_a_2857_ = lean_ctor_get(v___x_2856_, 0);
lean_inc(v_a_2857_);
lean_dec_ref_known(v___x_2856_, 1);
return v_a_2857_;
}
else
{
lean_object* v_a_2858_; size_t v___x_2859_; size_t v___x_2860_; 
v_a_2858_ = lean_ctor_get(v___x_2856_, 0);
lean_inc(v_a_2858_);
lean_dec_ref_known(v___x_2856_, 1);
v___x_2859_ = ((size_t)1ULL);
v___x_2860_ = lean_usize_add(v_i_2852_, v___x_2859_);
v_i_2852_ = v___x_2860_;
v_b_2853_ = v_a_2858_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object* v___x_2862_, lean_object* v_as_2863_, lean_object* v_sz_2864_, lean_object* v_i_2865_, lean_object* v_b_2866_){
_start:
{
size_t v_sz_boxed_2867_; size_t v_i_boxed_2868_; lean_object* v_res_2869_; 
v_sz_boxed_2867_ = lean_unbox_usize(v_sz_2864_);
lean_dec(v_sz_2864_);
v_i_boxed_2868_ = lean_unbox_usize(v_i_2865_);
lean_dec(v_i_2865_);
v_res_2869_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_2862_, v_as_2863_, v_sz_boxed_2867_, v_i_boxed_2868_, v_b_2866_);
lean_dec_ref(v_as_2863_);
return v_res_2869_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object* v_a_2870_, lean_object* v_a_2871_){
_start:
{
if (!lean_is_scalar(v_a_2870_))
{
lean_object* v_value_2873_; lean_object* v_key_2874_; lean_object* v_tail_2875_; lean_object* v_buckets_2876_; size_t v_sz_2877_; size_t v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; 
v_value_2873_ = lean_ctor_get(v_a_2870_, 1);
lean_inc(v_value_2873_);
v_key_2874_ = lean_ctor_get(v_a_2870_, 0);
lean_inc(v_key_2874_);
v_tail_2875_ = lean_ctor_get(v_a_2870_, 2);
lean_inc(v_tail_2875_);
lean_dec_ref_known(v_a_2870_, 3);
v_buckets_2876_ = lean_ctor_get(v_value_2873_, 1);
lean_inc_ref(v_buckets_2876_);
lean_dec(v_value_2873_);
v_sz_2877_ = lean_array_size(v_buckets_2876_);
v___x_2878_ = ((size_t)0ULL);
v___x_2879_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_buckets_2876_, v_sz_2877_, v___x_2878_, v_key_2874_);
v___x_2880_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_2879_, v_buckets_2876_, v_sz_2877_, v___x_2878_, v_a_2871_);
lean_dec_ref(v_buckets_2876_);
v_a_2870_ = v_tail_2875_;
v_a_2871_ = v___x_2880_;
goto _start;
}
else
{
lean_object* v___x_2872_; 
v___x_2872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2872_, 0, v_a_2871_);
return v___x_2872_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object* v_as_2882_, size_t v_sz_2883_, size_t v_i_2884_, lean_object* v_b_2885_){
_start:
{
uint8_t v___x_2886_; 
v___x_2886_ = lean_usize_dec_lt(v_i_2884_, v_sz_2883_);
if (v___x_2886_ == 0)
{
return v_b_2885_;
}
else
{
lean_object* v_a_2887_; lean_object* v___x_2888_; 
v_a_2887_ = lean_array_uget_borrowed(v_as_2882_, v_i_2884_);
lean_inc(v_a_2887_);
v___x_2888_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(v_a_2887_, v_b_2885_);
if (lean_ptr_tag(v___x_2888_) == 0)
{
lean_object* v_a_2889_; 
v_a_2889_ = lean_ctor_get(v___x_2888_, 0);
lean_inc(v_a_2889_);
lean_dec_ref_known(v___x_2888_, 1);
return v_a_2889_;
}
else
{
lean_object* v_a_2890_; size_t v___x_2891_; size_t v___x_2892_; 
v_a_2890_ = lean_ctor_get(v___x_2888_, 0);
lean_inc(v_a_2890_);
lean_dec_ref_known(v___x_2888_, 1);
v___x_2891_ = ((size_t)1ULL);
v___x_2892_ = lean_usize_add(v_i_2884_, v___x_2891_);
v_i_2884_ = v___x_2892_;
v_b_2885_ = v_a_2890_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object* v_as_2894_, lean_object* v_sz_2895_, lean_object* v_i_2896_, lean_object* v_b_2897_){
_start:
{
size_t v_sz_boxed_2898_; size_t v_i_boxed_2899_; lean_object* v_res_2900_; 
v_sz_boxed_2898_ = lean_unbox_usize(v_sz_2895_);
lean_dec(v_sz_2895_);
v_i_boxed_2899_ = lean_unbox_usize(v_i_2896_);
lean_dec(v_i_2896_);
v_res_2900_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_as_2894_, v_sz_boxed_2898_, v_i_boxed_2899_, v_b_2897_);
lean_dec_ref(v_as_2894_);
return v_res_2900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object* v_a_2901_, lean_object* v_x_2902_){
_start:
{
if (!lean_is_scalar(v_x_2902_))
{
lean_object* v_key_2903_; lean_object* v_value_2904_; lean_object* v_tail_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2914_; 
v_key_2903_ = lean_ctor_get(v_x_2902_, 0);
v_value_2904_ = lean_ctor_get(v_x_2902_, 1);
v_tail_2905_ = lean_ctor_get(v_x_2902_, 2);
v_isSharedCheck_2914_ = !lean_is_exclusive(v_x_2902_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2907_ = v_x_2902_;
v_isShared_2908_ = v_isSharedCheck_2914_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_tail_2905_);
lean_inc(v_value_2904_);
lean_inc(v_key_2903_);
lean_dec(v_x_2902_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2914_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
uint8_t v___x_2909_; 
v___x_2909_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2903_, v_a_2901_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2910_; lean_object* v___x_2912_; 
v___x_2910_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2901_, v_tail_2905_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 2, v___x_2910_);
v___x_2912_ = v___x_2907_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v_key_2903_);
lean_ctor_set(v_reuseFailAlloc_2913_, 1, v_value_2904_);
lean_ctor_set(v_reuseFailAlloc_2913_, 2, v___x_2910_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
else
{
lean_del_object(v___x_2907_);
lean_dec(v_value_2904_);
lean_dec(v_key_2903_);
return v_tail_2905_;
}
}
}
else
{
return v_x_2902_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object* v_a_2915_, lean_object* v_x_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2915_, v_x_2916_);
lean_dec_ref(v_a_2915_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object* v_m_2918_, lean_object* v_a_2919_){
_start:
{
lean_object* v_size_2920_; lean_object* v_buckets_2921_; lean_object* v___x_2922_; uint64_t v___x_2923_; uint64_t v___x_2924_; uint64_t v___x_2925_; uint64_t v_fold_2926_; uint64_t v___x_2927_; uint64_t v___x_2928_; uint64_t v___x_2929_; size_t v___x_2930_; size_t v___x_2931_; size_t v___x_2932_; size_t v___x_2933_; size_t v___x_2934_; lean_object* v_bkt_2935_; uint8_t v___x_2936_; 
v_size_2920_ = lean_ctor_get(v_m_2918_, 0);
v_buckets_2921_ = lean_ctor_get(v_m_2918_, 1);
v___x_2922_ = lean_array_get_size(v_buckets_2921_);
v___x_2923_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2919_);
v___x_2924_ = 32ULL;
v___x_2925_ = lean_uint64_shift_right(v___x_2923_, v___x_2924_);
v_fold_2926_ = lean_uint64_xor(v___x_2923_, v___x_2925_);
v___x_2927_ = 16ULL;
v___x_2928_ = lean_uint64_shift_right(v_fold_2926_, v___x_2927_);
v___x_2929_ = lean_uint64_xor(v_fold_2926_, v___x_2928_);
v___x_2930_ = lean_uint64_to_usize(v___x_2929_);
v___x_2931_ = lean_usize_of_nat(v___x_2922_);
v___x_2932_ = ((size_t)1ULL);
v___x_2933_ = lean_usize_sub(v___x_2931_, v___x_2932_);
v___x_2934_ = lean_usize_land(v___x_2930_, v___x_2933_);
v_bkt_2935_ = lean_array_uget_borrowed(v_buckets_2921_, v___x_2934_);
v___x_2936_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2919_, v_bkt_2935_);
if (v___x_2936_ == 0)
{
return v_m_2918_;
}
else
{
lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2949_; 
lean_inc(v_bkt_2935_);
lean_inc_ref(v_buckets_2921_);
lean_inc(v_size_2920_);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_m_2918_);
if (v_isSharedCheck_2949_ == 0)
{
lean_object* v_unused_2950_; lean_object* v_unused_2951_; 
v_unused_2950_ = lean_ctor_get(v_m_2918_, 1);
lean_dec(v_unused_2950_);
v_unused_2951_ = lean_ctor_get(v_m_2918_, 0);
lean_dec(v_unused_2951_);
v___x_2938_ = v_m_2918_;
v_isShared_2939_ = v_isSharedCheck_2949_;
goto v_resetjp_2937_;
}
else
{
lean_dec(v_m_2918_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2949_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___x_2940_; lean_object* v_buckets_x27_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2947_; 
v___x_2940_ = lean_box(0);
v_buckets_x27_2941_ = lean_array_uset(v_buckets_2921_, v___x_2934_, v___x_2940_);
v___x_2942_ = lean_unsigned_to_nat(1u);
v___x_2943_ = lean_nat_sub(v_size_2920_, v___x_2942_);
lean_dec(v_size_2920_);
v___x_2944_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2919_, v_bkt_2935_);
v___x_2945_ = lean_array_uset(v_buckets_x27_2941_, v___x_2934_, v___x_2944_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 1, v___x_2945_);
lean_ctor_set(v___x_2938_, 0, v___x_2943_);
v___x_2947_ = v___x_2938_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2943_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v___x_2945_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
return v___x_2947_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object* v_m_2952_, lean_object* v_a_2953_){
_start:
{
lean_object* v_res_2954_; 
v_res_2954_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_2952_, v_a_2953_);
lean_dec_ref(v_a_2953_);
return v_res_2954_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object* v_m_2955_, lean_object* v_a_2956_, lean_object* v_b_2957_){
_start:
{
lean_object* v_size_2958_; lean_object* v_buckets_2959_; lean_object* v___x_2960_; uint64_t v___x_2961_; uint64_t v___x_2962_; uint64_t v___x_2963_; uint64_t v_fold_2964_; uint64_t v___x_2965_; uint64_t v___x_2966_; uint64_t v___x_2967_; size_t v___x_2968_; size_t v___x_2969_; size_t v___x_2970_; size_t v___x_2971_; size_t v___x_2972_; lean_object* v_bkt_2973_; uint8_t v___x_2974_; 
v_size_2958_ = lean_ctor_get(v_m_2955_, 0);
v_buckets_2959_ = lean_ctor_get(v_m_2955_, 1);
v___x_2960_ = lean_array_get_size(v_buckets_2959_);
v___x_2961_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2956_);
v___x_2962_ = 32ULL;
v___x_2963_ = lean_uint64_shift_right(v___x_2961_, v___x_2962_);
v_fold_2964_ = lean_uint64_xor(v___x_2961_, v___x_2963_);
v___x_2965_ = 16ULL;
v___x_2966_ = lean_uint64_shift_right(v_fold_2964_, v___x_2965_);
v___x_2967_ = lean_uint64_xor(v_fold_2964_, v___x_2966_);
v___x_2968_ = lean_uint64_to_usize(v___x_2967_);
v___x_2969_ = lean_usize_of_nat(v___x_2960_);
v___x_2970_ = ((size_t)1ULL);
v___x_2971_ = lean_usize_sub(v___x_2969_, v___x_2970_);
v___x_2972_ = lean_usize_land(v___x_2968_, v___x_2971_);
v_bkt_2973_ = lean_array_uget_borrowed(v_buckets_2959_, v___x_2972_);
v___x_2974_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2956_, v_bkt_2973_);
if (v___x_2974_ == 0)
{
lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_2995_; 
lean_inc_ref(v_buckets_2959_);
lean_inc(v_size_2958_);
v_isSharedCheck_2995_ = !lean_is_exclusive(v_m_2955_);
if (v_isSharedCheck_2995_ == 0)
{
lean_object* v_unused_2996_; lean_object* v_unused_2997_; 
v_unused_2996_ = lean_ctor_get(v_m_2955_, 1);
lean_dec(v_unused_2996_);
v_unused_2997_ = lean_ctor_get(v_m_2955_, 0);
lean_dec(v_unused_2997_);
v___x_2976_ = v_m_2955_;
v_isShared_2977_ = v_isSharedCheck_2995_;
goto v_resetjp_2975_;
}
else
{
lean_dec(v_m_2955_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_2995_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2978_; lean_object* v_size_x27_2979_; lean_object* v___x_2980_; lean_object* v_buckets_x27_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; uint8_t v___x_2987_; 
v___x_2978_ = lean_unsigned_to_nat(1u);
v_size_x27_2979_ = lean_nat_add(v_size_2958_, v___x_2978_);
lean_dec(v_size_2958_);
lean_inc(v_bkt_2973_);
v___x_2980_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2980_, 0, v_a_2956_);
lean_ctor_set(v___x_2980_, 1, v_b_2957_);
lean_ctor_set(v___x_2980_, 2, v_bkt_2973_);
v_buckets_x27_2981_ = lean_array_uset(v_buckets_2959_, v___x_2972_, v___x_2980_);
v___x_2982_ = lean_unsigned_to_nat(4u);
v___x_2983_ = lean_nat_mul(v_size_x27_2979_, v___x_2982_);
v___x_2984_ = lean_unsigned_to_nat(3u);
v___x_2985_ = lean_nat_div(v___x_2983_, v___x_2984_);
lean_dec(v___x_2983_);
v___x_2986_ = lean_array_get_size(v_buckets_x27_2981_);
v___x_2987_ = lean_nat_dec_le(v___x_2985_, v___x_2986_);
lean_dec(v___x_2985_);
if (v___x_2987_ == 0)
{
lean_object* v_val_2988_; lean_object* v___x_2990_; 
v_val_2988_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_2981_);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v_val_2988_);
lean_ctor_set(v___x_2976_, 0, v_size_x27_2979_);
v___x_2990_ = v___x_2976_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v_size_x27_2979_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_val_2988_);
v___x_2990_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
return v___x_2990_;
}
}
else
{
lean_object* v___x_2993_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v_buckets_x27_2981_);
lean_ctor_set(v___x_2976_, 0, v_size_x27_2979_);
v___x_2993_ = v___x_2976_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_size_x27_2979_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v_buckets_x27_2981_);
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
else
{
lean_dec(v_b_2957_);
lean_dec_ref(v_a_2956_);
return v_m_2955_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object* v_a_2998_, lean_object* v_fallback_2999_, lean_object* v_x_3000_){
_start:
{
if (!lean_is_scalar(v_x_3000_))
{
lean_object* v_key_3001_; lean_object* v_value_3002_; lean_object* v_tail_3003_; uint8_t v___x_3004_; 
v_key_3001_ = lean_ctor_get(v_x_3000_, 0);
v_value_3002_ = lean_ctor_get(v_x_3000_, 1);
v_tail_3003_ = lean_ctor_get(v_x_3000_, 2);
v___x_3004_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3001_, v_a_2998_);
if (v___x_3004_ == 0)
{
v_x_3000_ = v_tail_3003_;
goto _start;
}
else
{
lean_inc(v_value_3002_);
return v_value_3002_;
}
}
else
{
lean_inc(v_fallback_2999_);
return v_fallback_2999_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object* v_a_3006_, lean_object* v_fallback_3007_, lean_object* v_x_3008_){
_start:
{
lean_object* v_res_3009_; 
v_res_3009_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3006_, v_fallback_3007_, v_x_3008_);
lean_dec(v_x_3008_);
lean_dec(v_fallback_3007_);
lean_dec_ref(v_a_3006_);
return v_res_3009_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object* v_m_3010_, lean_object* v_a_3011_, lean_object* v_fallback_3012_){
_start:
{
lean_object* v_buckets_3013_; lean_object* v___x_3014_; uint64_t v___x_3015_; uint64_t v___x_3016_; uint64_t v___x_3017_; uint64_t v_fold_3018_; uint64_t v___x_3019_; uint64_t v___x_3020_; uint64_t v___x_3021_; size_t v___x_3022_; size_t v___x_3023_; size_t v___x_3024_; size_t v___x_3025_; size_t v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v_buckets_3013_ = lean_ctor_get(v_m_3010_, 1);
v___x_3014_ = lean_array_get_size(v_buckets_3013_);
v___x_3015_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3011_);
v___x_3016_ = 32ULL;
v___x_3017_ = lean_uint64_shift_right(v___x_3015_, v___x_3016_);
v_fold_3018_ = lean_uint64_xor(v___x_3015_, v___x_3017_);
v___x_3019_ = 16ULL;
v___x_3020_ = lean_uint64_shift_right(v_fold_3018_, v___x_3019_);
v___x_3021_ = lean_uint64_xor(v_fold_3018_, v___x_3020_);
v___x_3022_ = lean_uint64_to_usize(v___x_3021_);
v___x_3023_ = lean_usize_of_nat(v___x_3014_);
v___x_3024_ = ((size_t)1ULL);
v___x_3025_ = lean_usize_sub(v___x_3023_, v___x_3024_);
v___x_3026_ = lean_usize_land(v___x_3022_, v___x_3025_);
v___x_3027_ = lean_array_uget_borrowed(v_buckets_3013_, v___x_3026_);
v___x_3028_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3011_, v_fallback_3012_, v___x_3027_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object* v_m_3029_, lean_object* v_a_3030_, lean_object* v_fallback_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3029_, v_a_3030_, v_fallback_3031_);
lean_dec(v_fallback_3031_);
lean_dec_ref(v_a_3030_);
lean_dec_ref(v_m_3029_);
return v_res_3032_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3033_ = lean_box(0);
v___x_3034_ = lean_unsigned_to_nat(16u);
v___x_3035_ = lean_mk_array(v___x_3034_, v___x_3033_);
return v___x_3035_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3036_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0);
v___x_3037_ = lean_unsigned_to_nat(0u);
v___x_3038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
lean_ctor_set(v___x_3038_, 1, v___x_3036_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object* v_idMap_3039_, lean_object* v_classesById_3040_, lean_object* v_id_3041_){
_start:
{
lean_object* v_representative_3042_; lean_object* v___x_3043_; lean_object* v_class_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v_class_3047_; lean_object* v___x_3048_; 
lean_inc_ref(v_id_3041_);
v_representative_3042_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_3039_, v_id_3041_);
v___x_3043_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_class_3044_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_classesById_3040_, v_representative_3042_, v___x_3043_);
v___x_3045_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_classesById_3040_, v_representative_3042_);
v___x_3046_ = lean_box(0);
v_class_3047_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_class_3044_, v_id_3041_, v___x_3046_);
v___x_3048_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v___x_3045_, v_representative_3042_, v_class_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object* v_idMap_3049_, lean_object* v_classesById_3050_, lean_object* v_id_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3049_, v_classesById_3050_, v_id_3051_);
lean_dec_ref(v_idMap_3049_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object* v_idMap_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_){
_start:
{
if (!lean_is_scalar(v_a_3054_))
{
lean_object* v_key_3057_; lean_object* v_value_3058_; lean_object* v_tail_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v_key_3057_ = lean_ctor_get(v_a_3054_, 0);
lean_inc(v_key_3057_);
v_value_3058_ = lean_ctor_get(v_a_3054_, 1);
lean_inc(v_value_3058_);
v_tail_3059_ = lean_ctor_get(v_a_3054_, 2);
lean_inc(v_tail_3059_);
lean_dec_ref_known(v_a_3054_, 3);
v___x_3060_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3053_, v_a_3055_, v_key_3057_);
v___x_3061_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3053_, v___x_3060_, v_value_3058_);
v_a_3054_ = v_tail_3059_;
v_a_3055_ = v___x_3061_;
goto _start;
}
else
{
lean_object* v___x_3056_; 
v___x_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3056_, 0, v_a_3055_);
return v___x_3056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object* v_idMap_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v_res_3066_; 
v_res_3066_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3063_, v_a_3064_, v_a_3065_);
lean_dec_ref(v_idMap_3063_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object* v_idMap_3067_, lean_object* v_as_3068_, size_t v_sz_3069_, size_t v_i_3070_, lean_object* v_b_3071_){
_start:
{
uint8_t v___x_3072_; 
v___x_3072_ = lean_usize_dec_lt(v_i_3070_, v_sz_3069_);
if (v___x_3072_ == 0)
{
return v_b_3071_;
}
else
{
lean_object* v_a_3073_; lean_object* v___x_3074_; 
v_a_3073_ = lean_array_uget_borrowed(v_as_3068_, v_i_3070_);
lean_inc(v_a_3073_);
v___x_3074_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3067_, v_a_3073_, v_b_3071_);
if (lean_ptr_tag(v___x_3074_) == 0)
{
lean_object* v_a_3075_; 
v_a_3075_ = lean_ctor_get(v___x_3074_, 0);
lean_inc(v_a_3075_);
lean_dec_ref_known(v___x_3074_, 1);
return v_a_3075_;
}
else
{
lean_object* v_a_3076_; size_t v___x_3077_; size_t v___x_3078_; 
v_a_3076_ = lean_ctor_get(v___x_3074_, 0);
lean_inc(v_a_3076_);
lean_dec_ref_known(v___x_3074_, 1);
v___x_3077_ = ((size_t)1ULL);
v___x_3078_ = lean_usize_add(v_i_3070_, v___x_3077_);
v_i_3070_ = v___x_3078_;
v_b_3071_ = v_a_3076_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object* v_idMap_3080_, lean_object* v_as_3081_, lean_object* v_sz_3082_, lean_object* v_i_3083_, lean_object* v_b_3084_){
_start:
{
size_t v_sz_boxed_3085_; size_t v_i_boxed_3086_; lean_object* v_res_3087_; 
v_sz_boxed_3085_ = lean_unbox_usize(v_sz_3082_);
lean_dec(v_sz_3082_);
v_i_boxed_3086_ = lean_unbox_usize(v_i_3083_);
lean_dec(v_i_3083_);
v_res_3087_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3080_, v_as_3081_, v_sz_boxed_3085_, v_i_boxed_3086_, v_b_3084_);
lean_dec_ref(v_as_3081_);
lean_dec_ref(v_idMap_3080_);
return v_res_3087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object* v_idMap_3088_){
_start:
{
lean_object* v_buckets_3089_; lean_object* v_classesById_3090_; size_t v_sz_3091_; size_t v___x_3092_; lean_object* v___x_3093_; lean_object* v_buckets_3094_; size_t v_sz_3095_; lean_object* v___x_3096_; 
v_buckets_3089_ = lean_ctor_get(v_idMap_3088_, 1);
v_classesById_3090_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_sz_3091_ = lean_array_size(v_buckets_3089_);
v___x_3092_ = ((size_t)0ULL);
v___x_3093_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3088_, v_buckets_3089_, v_sz_3091_, v___x_3092_, v_classesById_3090_);
v_buckets_3094_ = lean_ctor_get(v___x_3093_, 1);
lean_inc_ref(v_buckets_3094_);
lean_dec_ref(v___x_3093_);
v_sz_3095_ = lean_array_size(v_buckets_3094_);
v___x_3096_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_buckets_3094_, v_sz_3095_, v___x_3092_, v_classesById_3090_);
lean_dec_ref(v_buckets_3094_);
return v___x_3096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object* v_idMap_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v_idMap_3097_);
lean_dec_ref(v_idMap_3097_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object* v_00_u03b2_3099_, lean_object* v_m_3100_, lean_object* v_a_3101_, lean_object* v_fallback_3102_){
_start:
{
lean_object* v___x_3103_; 
v___x_3103_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3100_, v_a_3101_, v_fallback_3102_);
return v___x_3103_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object* v_00_u03b2_3104_, lean_object* v_m_3105_, lean_object* v_a_3106_, lean_object* v_fallback_3107_){
_start:
{
lean_object* v_res_3108_; 
v_res_3108_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(v_00_u03b2_3104_, v_m_3105_, v_a_3106_, v_fallback_3107_);
lean_dec(v_fallback_3107_);
lean_dec_ref(v_a_3106_);
lean_dec_ref(v_m_3105_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object* v_00_u03b2_3109_, lean_object* v_m_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v___x_3112_; 
v___x_3112_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_3110_, v_a_3111_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object* v_00_u03b2_3113_, lean_object* v_m_3114_, lean_object* v_a_3115_){
_start:
{
lean_object* v_res_3116_; 
v_res_3116_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(v_00_u03b2_3113_, v_m_3114_, v_a_3115_);
lean_dec_ref(v_a_3115_);
return v_res_3116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object* v_00_u03b2_3117_, lean_object* v_m_3118_, lean_object* v_a_3119_, lean_object* v_b_3120_){
_start:
{
lean_object* v___x_3121_; 
v___x_3121_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_m_3118_, v_a_3119_, v_b_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object* v_00_u03b2_3122_, lean_object* v_m_3123_, lean_object* v_a_3124_, lean_object* v_b_3125_){
_start:
{
lean_object* v___x_3126_; 
v___x_3126_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_m_3123_, v_a_3124_, v_b_3125_);
return v___x_3126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object* v_00_u03b2_3127_, lean_object* v_a_3128_, lean_object* v_fallback_3129_, lean_object* v_x_3130_){
_start:
{
lean_object* v___x_3131_; 
v___x_3131_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3128_, v_fallback_3129_, v_x_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3132_, lean_object* v_a_3133_, lean_object* v_fallback_3134_, lean_object* v_x_3135_){
_start:
{
lean_object* v_res_3136_; 
v_res_3136_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(v_00_u03b2_3132_, v_a_3133_, v_fallback_3134_, v_x_3135_);
lean_dec(v_x_3135_);
lean_dec(v_fallback_3134_);
lean_dec_ref(v_a_3133_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object* v_00_u03b2_3137_, lean_object* v_a_3138_, lean_object* v_x_3139_){
_start:
{
lean_object* v___x_3140_; 
v___x_3140_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3138_, v_x_3139_);
return v___x_3140_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3141_, lean_object* v_a_3142_, lean_object* v_x_3143_){
_start:
{
lean_object* v_res_3144_; 
v_res_3144_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(v_00_u03b2_3141_, v_a_3142_, v_x_3143_);
lean_dec_ref(v_a_3142_);
return v_res_3144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object* v_00_u03b2_3145_, lean_object* v_data_3146_){
_start:
{
lean_object* v___x_3147_; 
v___x_3147_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_data_3146_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object* v_00_u03b2_3148_, lean_object* v_a_3149_, lean_object* v_b_3150_, lean_object* v_x_3151_){
_start:
{
lean_object* v___x_3152_; 
v___x_3152_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_3149_, v_b_3150_, v_x_3151_);
return v___x_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_3153_, lean_object* v_i_3154_, lean_object* v_source_3155_, lean_object* v_target_3156_){
_start:
{
lean_object* v___x_3157_; 
v___x_3157_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v_i_3154_, v_source_3155_, v_target_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object* v_00_u03b2_3158_, lean_object* v_x_3159_, lean_object* v_x_3160_){
_start:
{
lean_object* v___x_3161_; 
v___x_3161_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_x_3159_, v_x_3160_);
return v___x_3161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object* v_id_3162_, lean_object* v_baseId_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v___x_3165_; lean_object* v___x_3166_; uint8_t v___x_3167_; 
v___x_3165_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3164_, v_id_3162_);
v___x_3166_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3164_, v_baseId_3163_);
v___x_3167_ = l_Lean_Lsp_instBEqRefIdent_beq(v___x_3166_, v___x_3165_);
if (v___x_3167_ == 0)
{
lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3168_ = lean_box(0);
v___x_3169_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_3164_, v___x_3165_, v___x_3166_);
v___x_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3168_);
lean_ctor_set(v___x_3170_, 1, v___x_3169_);
return v___x_3170_;
}
else
{
lean_object* v___x_3171_; lean_object* v___x_3172_; 
lean_dec_ref(v___x_3166_);
lean_dec_ref(v___x_3165_);
v___x_3171_ = lean_box(0);
v___x_3172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3172_, 0, v___x_3171_);
lean_ctor_set(v___x_3172_, 1, v_a_3164_);
return v___x_3172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object* v_ci_3173_, lean_object* v_info_3174_, lean_object* v_x_3175_, lean_object* v___y_3176_){
_start:
{
if (lean_ptr_tag(v_info_3174_) == 11)
{
lean_object* v_toCommandContextInfo_3177_; lean_object* v_i_3178_; lean_object* v_env_3179_; lean_object* v___x_3180_; lean_object* v_mainModule_3181_; lean_object* v_id_3182_; lean_object* v_baseId_3183_; uint8_t v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; 
v_toCommandContextInfo_3177_ = lean_ctor_get(v_ci_3173_, 0);
v_i_3178_ = lean_ctor_get(v_info_3174_, 0);
lean_inc_ref(v_i_3178_);
lean_dec_ref_known(v_info_3174_, 1);
v_env_3179_ = lean_ctor_get(v_toCommandContextInfo_3177_, 0);
v___x_3180_ = l_Lean_Environment_header(v_env_3179_);
v_mainModule_3181_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_mainModule_3181_);
lean_dec_ref(v___x_3180_);
v_id_3182_ = lean_ctor_get(v_i_3178_, 1);
lean_inc(v_id_3182_);
v_baseId_3183_ = lean_ctor_get(v_i_3178_, 2);
lean_inc(v_baseId_3183_);
lean_dec_ref(v_i_3178_);
v___x_3184_ = 1;
v___x_3185_ = l_Lean_Name_toString(v_mainModule_3181_, v___x_3184_);
v___x_3186_ = l_Lean_Name_toString(v_id_3182_, v___x_3184_);
lean_inc_ref(v___x_3185_);
v___x_3187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3185_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
v___x_3188_ = l_Lean_Name_toString(v_baseId_3183_, v___x_3184_);
v___x_3189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3185_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
v___x_3190_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v___x_3187_, v___x_3189_, v___y_3176_);
return v___x_3190_;
}
else
{
lean_object* v___x_3191_; lean_object* v___x_3192_; 
lean_dec_ref(v_info_3174_);
v___x_3191_ = lean_box(0);
v___x_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
lean_ctor_set(v___x_3192_, 1, v___y_3176_);
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object* v_ci_3193_, lean_object* v_info_3194_, lean_object* v_x_3195_, lean_object* v___y_3196_){
_start:
{
lean_object* v_res_3197_; 
v_res_3197_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(v_ci_3193_, v_info_3194_, v_x_3195_, v___y_3196_);
lean_dec_ref(v_x_3195_);
lean_dec_ref(v_ci_3193_);
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object* v_x_3198_, lean_object* v_x_3199_, lean_object* v_x_3200_, lean_object* v___y_3201_){
_start:
{
uint8_t v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; 
v___x_3202_ = 1;
v___x_3203_ = lean_box(v___x_3202_);
v___x_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3203_);
lean_ctor_set(v___x_3204_, 1, v___y_3201_);
return v___x_3204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object* v_x_3205_, lean_object* v_x_3206_, lean_object* v_x_3207_, lean_object* v___y_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(v_x_3205_, v_x_3206_, v_x_3207_, v___y_3208_);
lean_dec_ref(v_x_3207_);
lean_dec_ref(v_x_3206_);
lean_dec_ref(v_x_3205_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object* v_msg_3210_, lean_object* v___y_3211_){
_start:
{
lean_object* v___f_3212_; lean_object* v___f_3213_; lean_object* v___f_3214_; lean_object* v___f_3215_; lean_object* v___f_3216_; lean_object* v___f_3217_; lean_object* v___f_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___f_3222_; lean_object* v___f_3223_; lean_object* v___f_3224_; lean_object* v___f_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_1116__overap_3234_; lean_object* v___x_3235_; 
v___f_3212_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__0));
v___f_3213_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__1));
v___f_3214_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__2));
v___f_3215_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__3));
v___f_3216_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__4));
v___f_3217_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__5));
v___f_3218_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__0___closed__6));
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v___f_3212_);
lean_ctor_set(v___x_3219_, 1, v___f_3213_);
v___x_3220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
lean_ctor_set(v___x_3220_, 1, v___f_3214_);
lean_ctor_set(v___x_3220_, 2, v___f_3215_);
lean_ctor_set(v___x_3220_, 3, v___f_3216_);
lean_ctor_set(v___x_3220_, 4, v___f_3217_);
v___x_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set(v___x_3221_, 1, v___f_3218_);
lean_inc_ref_n(v___x_3221_, 6);
v___f_3222_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3222_, 0, v___x_3221_);
v___f_3223_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3223_, 0, v___x_3221_);
v___f_3224_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_3224_, 0, v___x_3221_);
v___f_3225_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_3225_, 0, v___x_3221_);
v___x_3226_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_3226_, 0, lean_box(0));
lean_closure_set(v___x_3226_, 1, lean_box(0));
lean_closure_set(v___x_3226_, 2, v___x_3221_);
v___x_3227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3227_, 0, v___x_3226_);
lean_ctor_set(v___x_3227_, 1, v___f_3222_);
v___x_3228_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_3228_, 0, lean_box(0));
lean_closure_set(v___x_3228_, 1, lean_box(0));
lean_closure_set(v___x_3228_, 2, v___x_3221_);
v___x_3229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3227_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
lean_ctor_set(v___x_3229_, 2, v___f_3223_);
lean_ctor_set(v___x_3229_, 3, v___f_3224_);
lean_ctor_set(v___x_3229_, 4, v___f_3225_);
v___x_3230_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_3230_, 0, lean_box(0));
lean_closure_set(v___x_3230_, 1, lean_box(0));
lean_closure_set(v___x_3230_, 2, v___x_3221_);
v___x_3231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3231_, 0, v___x_3229_);
lean_ctor_set(v___x_3231_, 1, v___x_3230_);
v___x_3232_ = lean_box(0);
v___x_3233_ = l_instInhabitedOfMonad___redArg(v___x_3231_, v___x_3232_);
v___x_1116__overap_3234_ = lean_panic_fn_borrowed(v___x_3233_, v_msg_3210_);
lean_dec(v___x_3233_);
v___x_3235_ = lean_apply_1(v___x_1116__overap_3234_, v___y_3211_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6(lean_object* v_preNode_3236_, lean_object* v_postNode_3237_, lean_object* v___x_3238_, lean_object* v_x_3239_, lean_object* v___y_3240_){
_start:
{
if (lean_ptr_tag(v_x_3239_) == 0)
{
lean_object* v_cs_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; uint8_t v___x_3245_; 
v_cs_3241_ = lean_ctor_get(v_x_3239_, 0);
v___x_3242_ = lean_unsigned_to_nat(0u);
v___x_3243_ = lean_array_get_size(v_cs_3241_);
v___x_3244_ = lean_box(0);
v___x_3245_ = lean_nat_dec_lt(v___x_3242_, v___x_3243_);
if (v___x_3245_ == 0)
{
lean_object* v___x_3246_; 
lean_dec(v___x_3238_);
lean_dec_ref(v_postNode_3237_);
lean_dec_ref(v_preNode_3236_);
v___x_3246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3246_, 0, v___x_3244_);
lean_ctor_set(v___x_3246_, 1, v___y_3240_);
return v___x_3246_;
}
else
{
size_t v___x_3247_; size_t v___x_3248_; lean_object* v___x_3249_; 
v___x_3247_ = ((size_t)0ULL);
v___x_3248_ = lean_usize_of_nat(v___x_3243_);
v___x_3249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7(v_preNode_3236_, v_postNode_3237_, v___x_3238_, v_cs_3241_, v___x_3247_, v___x_3248_, v___x_3244_, v___y_3240_);
return v___x_3249_;
}
}
else
{
lean_object* v_vs_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; uint8_t v___x_3254_; 
v_vs_3250_ = lean_ctor_get(v_x_3239_, 0);
v___x_3251_ = lean_unsigned_to_nat(0u);
v___x_3252_ = lean_array_get_size(v_vs_3250_);
v___x_3253_ = lean_box(0);
v___x_3254_ = lean_nat_dec_lt(v___x_3251_, v___x_3252_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; 
lean_dec(v___x_3238_);
lean_dec_ref(v_postNode_3237_);
lean_dec_ref(v_preNode_3236_);
v___x_3255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3255_, 0, v___x_3253_);
lean_ctor_set(v___x_3255_, 1, v___y_3240_);
return v___x_3255_;
}
else
{
size_t v___x_3256_; size_t v___x_3257_; lean_object* v___x_3258_; 
v___x_3256_ = ((size_t)0ULL);
v___x_3257_ = lean_usize_of_nat(v___x_3252_);
v___x_3258_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3236_, v_postNode_3237_, v___x_3238_, v_vs_3250_, v___x_3256_, v___x_3257_, v___x_3253_, v___y_3240_);
return v___x_3258_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7(lean_object* v_preNode_3259_, lean_object* v_postNode_3260_, lean_object* v___x_3261_, lean_object* v_as_3262_, size_t v_i_3263_, size_t v_stop_3264_, lean_object* v_b_3265_, lean_object* v___y_3266_){
_start:
{
uint8_t v___x_3267_; 
v___x_3267_ = lean_usize_dec_eq(v_i_3263_, v_stop_3264_);
if (v___x_3267_ == 0)
{
lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v_fst_3270_; lean_object* v_snd_3271_; size_t v___x_3272_; size_t v___x_3273_; 
v___x_3268_ = lean_array_uget_borrowed(v_as_3262_, v_i_3263_);
lean_inc(v___x_3261_);
lean_inc_ref(v_postNode_3260_);
lean_inc_ref(v_preNode_3259_);
v___x_3269_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6(v_preNode_3259_, v_postNode_3260_, v___x_3261_, v___x_3268_, v___y_3266_);
v_fst_3270_ = lean_ctor_get(v___x_3269_, 0);
lean_inc(v_fst_3270_);
v_snd_3271_ = lean_ctor_get(v___x_3269_, 1);
lean_inc(v_snd_3271_);
lean_dec_ref(v___x_3269_);
v___x_3272_ = ((size_t)1ULL);
v___x_3273_ = lean_usize_add(v_i_3263_, v___x_3272_);
v_i_3263_ = v___x_3273_;
v_b_3265_ = v_fst_3270_;
v___y_3266_ = v_snd_3271_;
goto _start;
}
else
{
lean_object* v___x_3275_; 
lean_dec(v___x_3261_);
lean_dec_ref(v_postNode_3260_);
lean_dec_ref(v_preNode_3259_);
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v_b_3265_);
lean_ctor_set(v___x_3275_, 1, v___y_3266_);
return v___x_3275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2(lean_object* v_preNode_3276_, lean_object* v_postNode_3277_, lean_object* v___x_3278_, lean_object* v_x_3279_, size_t v_x_3280_, size_t v_x_3281_, lean_object* v___y_3282_){
_start:
{
if (lean_ptr_tag(v_x_3279_) == 0)
{
lean_object* v_cs_3283_; lean_object* v___x_3284_; size_t v___x_3285_; lean_object* v_j_3286_; lean_object* v___x_3287_; size_t v___x_3288_; size_t v___x_3289_; size_t v___x_3290_; size_t v___x_3291_; size_t v___x_3292_; size_t v___x_3293_; lean_object* v___x_3294_; lean_object* v_snd_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3310_; 
v_cs_3283_ = lean_ctor_get(v_x_3279_, 0);
v___x_3284_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0_spec__1_spec__2___closed__0);
v___x_3285_ = lean_usize_shift_right(v_x_3280_, v_x_3281_);
v_j_3286_ = lean_usize_to_nat(v___x_3285_);
v___x_3287_ = lean_array_get_borrowed(v___x_3284_, v_cs_3283_, v_j_3286_);
v___x_3288_ = ((size_t)1ULL);
v___x_3289_ = lean_usize_shift_left(v___x_3288_, v_x_3281_);
v___x_3290_ = lean_usize_sub(v___x_3289_, v___x_3288_);
v___x_3291_ = lean_usize_land(v_x_3280_, v___x_3290_);
v___x_3292_ = ((size_t)5ULL);
v___x_3293_ = lean_usize_sub(v_x_3281_, v___x_3292_);
lean_inc(v___x_3278_);
lean_inc_ref(v_postNode_3277_);
lean_inc_ref(v_preNode_3276_);
v___x_3294_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2(v_preNode_3276_, v_postNode_3277_, v___x_3278_, v___x_3287_, v___x_3291_, v___x_3293_, v___y_3282_);
v_snd_3295_ = lean_ctor_get(v___x_3294_, 1);
v_isSharedCheck_3310_ = !lean_is_exclusive(v___x_3294_);
if (v_isSharedCheck_3310_ == 0)
{
lean_object* v_unused_3311_; 
v_unused_3311_ = lean_ctor_get(v___x_3294_, 0);
lean_dec(v_unused_3311_);
v___x_3297_ = v___x_3294_;
v_isShared_3298_ = v_isSharedCheck_3310_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_snd_3295_);
lean_dec(v___x_3294_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3310_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; uint8_t v___x_3303_; 
v___x_3299_ = lean_unsigned_to_nat(1u);
v___x_3300_ = lean_nat_add(v_j_3286_, v___x_3299_);
lean_dec(v_j_3286_);
v___x_3301_ = lean_array_get_size(v_cs_3283_);
v___x_3302_ = lean_box(0);
v___x_3303_ = lean_nat_dec_lt(v___x_3300_, v___x_3301_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3305_; 
lean_dec(v___x_3300_);
lean_dec(v___x_3278_);
lean_dec_ref(v_postNode_3277_);
lean_dec_ref(v_preNode_3276_);
if (v_isShared_3298_ == 0)
{
lean_ctor_set(v___x_3297_, 0, v___x_3302_);
v___x_3305_ = v___x_3297_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3306_; 
v_reuseFailAlloc_3306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3306_, 0, v___x_3302_);
lean_ctor_set(v_reuseFailAlloc_3306_, 1, v_snd_3295_);
v___x_3305_ = v_reuseFailAlloc_3306_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
return v___x_3305_;
}
}
else
{
size_t v___x_3307_; size_t v___x_3308_; lean_object* v___x_3309_; 
lean_del_object(v___x_3297_);
v___x_3307_ = lean_usize_of_nat(v___x_3300_);
lean_dec(v___x_3300_);
v___x_3308_ = lean_usize_of_nat(v___x_3301_);
v___x_3309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7(v_preNode_3276_, v_postNode_3277_, v___x_3278_, v_cs_3283_, v___x_3307_, v___x_3308_, v___x_3302_, v_snd_3295_);
return v___x_3309_;
}
}
}
else
{
lean_object* v_vs_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; uint8_t v___x_3316_; 
v_vs_3312_ = lean_ctor_get(v_x_3279_, 0);
v___x_3313_ = lean_usize_to_nat(v_x_3280_);
v___x_3314_ = lean_array_get_size(v_vs_3312_);
v___x_3315_ = lean_box(0);
v___x_3316_ = lean_nat_dec_lt(v___x_3313_, v___x_3314_);
if (v___x_3316_ == 0)
{
lean_object* v___x_3317_; 
lean_dec(v___x_3313_);
lean_dec(v___x_3278_);
lean_dec_ref(v_postNode_3277_);
lean_dec_ref(v_preNode_3276_);
v___x_3317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3317_, 0, v___x_3315_);
lean_ctor_set(v___x_3317_, 1, v___y_3282_);
return v___x_3317_;
}
else
{
size_t v___x_3318_; size_t v___x_3319_; lean_object* v___x_3320_; 
v___x_3318_ = lean_usize_of_nat(v___x_3313_);
lean_dec(v___x_3313_);
v___x_3319_ = lean_usize_of_nat(v___x_3314_);
v___x_3320_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3276_, v_postNode_3277_, v___x_3278_, v_vs_3312_, v___x_3318_, v___x_3319_, v___x_3315_, v___y_3282_);
return v___x_3320_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4(lean_object* v_preNode_3321_, lean_object* v_postNode_3322_, lean_object* v___x_3323_, lean_object* v_t_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v_root_3326_; lean_object* v_tail_3327_; lean_object* v___x_3328_; lean_object* v_snd_3329_; lean_object* v___x_3331_; uint8_t v_isShared_3332_; uint8_t v_isSharedCheck_3343_; 
v_root_3326_ = lean_ctor_get(v_t_3324_, 0);
v_tail_3327_ = lean_ctor_get(v_t_3324_, 1);
lean_inc(v___x_3323_);
lean_inc_ref(v_postNode_3322_);
lean_inc_ref(v_preNode_3321_);
v___x_3328_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6(v_preNode_3321_, v_postNode_3322_, v___x_3323_, v_root_3326_, v___y_3325_);
v_snd_3329_ = lean_ctor_get(v___x_3328_, 1);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3343_ == 0)
{
lean_object* v_unused_3344_; 
v_unused_3344_ = lean_ctor_get(v___x_3328_, 0);
lean_dec(v_unused_3344_);
v___x_3331_ = v___x_3328_;
v_isShared_3332_ = v_isSharedCheck_3343_;
goto v_resetjp_3330_;
}
else
{
lean_inc(v_snd_3329_);
lean_dec(v___x_3328_);
v___x_3331_ = lean_box(0);
v_isShared_3332_ = v_isSharedCheck_3343_;
goto v_resetjp_3330_;
}
v_resetjp_3330_:
{
lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; uint8_t v___x_3336_; 
v___x_3333_ = lean_unsigned_to_nat(0u);
v___x_3334_ = lean_array_get_size(v_tail_3327_);
v___x_3335_ = lean_box(0);
v___x_3336_ = lean_nat_dec_lt(v___x_3333_, v___x_3334_);
if (v___x_3336_ == 0)
{
lean_object* v___x_3338_; 
lean_dec(v___x_3323_);
lean_dec_ref(v_postNode_3322_);
lean_dec_ref(v_preNode_3321_);
if (v_isShared_3332_ == 0)
{
lean_ctor_set(v___x_3331_, 0, v___x_3335_);
v___x_3338_ = v___x_3331_;
goto v_reusejp_3337_;
}
else
{
lean_object* v_reuseFailAlloc_3339_; 
v_reuseFailAlloc_3339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3339_, 0, v___x_3335_);
lean_ctor_set(v_reuseFailAlloc_3339_, 1, v_snd_3329_);
v___x_3338_ = v_reuseFailAlloc_3339_;
goto v_reusejp_3337_;
}
v_reusejp_3337_:
{
return v___x_3338_;
}
}
else
{
size_t v___x_3340_; size_t v___x_3341_; lean_object* v___x_3342_; 
lean_del_object(v___x_3331_);
v___x_3340_ = ((size_t)0ULL);
v___x_3341_ = lean_usize_of_nat(v___x_3334_);
v___x_3342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3321_, v_postNode_3322_, v___x_3323_, v_tail_3327_, v___x_3340_, v___x_3341_, v___x_3335_, v_snd_3329_);
return v___x_3342_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1(lean_object* v_preNode_3345_, lean_object* v_postNode_3346_, lean_object* v___x_3347_, lean_object* v_t_3348_, lean_object* v_start_3349_, lean_object* v___y_3350_){
_start:
{
lean_object* v___x_3351_; uint8_t v___x_3352_; 
v___x_3351_ = lean_unsigned_to_nat(0u);
v___x_3352_ = lean_nat_dec_eq(v_start_3349_, v___x_3351_);
if (v___x_3352_ == 0)
{
lean_object* v_root_3353_; lean_object* v_tail_3354_; size_t v_shift_3355_; lean_object* v_tailOff_3356_; uint8_t v___x_3357_; 
v_root_3353_ = lean_ctor_get(v_t_3348_, 0);
v_tail_3354_ = lean_ctor_get(v_t_3348_, 1);
v_shift_3355_ = lean_ctor_get_usize(v_t_3348_, 4);
v_tailOff_3356_ = lean_ctor_get(v_t_3348_, 3);
v___x_3357_ = lean_nat_dec_le(v_tailOff_3356_, v_start_3349_);
if (v___x_3357_ == 0)
{
size_t v___x_3358_; lean_object* v___x_3359_; lean_object* v_snd_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3373_; 
v___x_3358_ = lean_usize_of_nat(v_start_3349_);
lean_inc(v___x_3347_);
lean_inc_ref(v_postNode_3346_);
lean_inc_ref(v_preNode_3345_);
v___x_3359_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2(v_preNode_3345_, v_postNode_3346_, v___x_3347_, v_root_3353_, v___x_3358_, v_shift_3355_, v___y_3350_);
v_snd_3360_ = lean_ctor_get(v___x_3359_, 1);
v_isSharedCheck_3373_ = !lean_is_exclusive(v___x_3359_);
if (v_isSharedCheck_3373_ == 0)
{
lean_object* v_unused_3374_; 
v_unused_3374_ = lean_ctor_get(v___x_3359_, 0);
lean_dec(v_unused_3374_);
v___x_3362_ = v___x_3359_;
v_isShared_3363_ = v_isSharedCheck_3373_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_snd_3360_);
lean_dec(v___x_3359_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3373_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v___x_3364_ = lean_array_get_size(v_tail_3354_);
v___x_3365_ = lean_box(0);
v___x_3366_ = lean_nat_dec_lt(v___x_3351_, v___x_3364_);
if (v___x_3366_ == 0)
{
lean_object* v___x_3368_; 
lean_dec(v___x_3347_);
lean_dec_ref(v_postNode_3346_);
lean_dec_ref(v_preNode_3345_);
if (v_isShared_3363_ == 0)
{
lean_ctor_set(v___x_3362_, 0, v___x_3365_);
v___x_3368_ = v___x_3362_;
goto v_reusejp_3367_;
}
else
{
lean_object* v_reuseFailAlloc_3369_; 
v_reuseFailAlloc_3369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3369_, 0, v___x_3365_);
lean_ctor_set(v_reuseFailAlloc_3369_, 1, v_snd_3360_);
v___x_3368_ = v_reuseFailAlloc_3369_;
goto v_reusejp_3367_;
}
v_reusejp_3367_:
{
return v___x_3368_;
}
}
else
{
size_t v___x_3370_; size_t v___x_3371_; lean_object* v___x_3372_; 
lean_del_object(v___x_3362_);
v___x_3370_ = ((size_t)0ULL);
v___x_3371_ = lean_usize_of_nat(v___x_3364_);
v___x_3372_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3345_, v_postNode_3346_, v___x_3347_, v_tail_3354_, v___x_3370_, v___x_3371_, v___x_3365_, v_snd_3360_);
return v___x_3372_;
}
}
}
else
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; uint8_t v___x_3378_; 
v___x_3375_ = lean_nat_sub(v_start_3349_, v_tailOff_3356_);
v___x_3376_ = lean_array_get_size(v_tail_3354_);
v___x_3377_ = lean_box(0);
v___x_3378_ = lean_nat_dec_lt(v___x_3375_, v___x_3376_);
if (v___x_3378_ == 0)
{
lean_object* v___x_3379_; 
lean_dec(v___x_3375_);
lean_dec(v___x_3347_);
lean_dec_ref(v_postNode_3346_);
lean_dec_ref(v_preNode_3345_);
v___x_3379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3377_);
lean_ctor_set(v___x_3379_, 1, v___y_3350_);
return v___x_3379_;
}
else
{
size_t v___x_3380_; size_t v___x_3381_; lean_object* v___x_3382_; 
v___x_3380_ = lean_usize_of_nat(v___x_3375_);
lean_dec(v___x_3375_);
v___x_3381_ = lean_usize_of_nat(v___x_3376_);
v___x_3382_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3345_, v_postNode_3346_, v___x_3347_, v_tail_3354_, v___x_3380_, v___x_3381_, v___x_3377_, v___y_3350_);
return v___x_3382_;
}
}
}
else
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4(v_preNode_3345_, v_postNode_3346_, v___x_3347_, v_t_3348_, v___y_3350_);
return v___x_3383_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object* v_preNode_3384_, lean_object* v_postNode_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v___y_3388_){
_start:
{
switch(lean_ptr_tag(v_a_3387_))
{
case 0:
{
lean_object* v_i_3389_; lean_object* v_t_3390_; lean_object* v___x_3391_; 
v_i_3389_ = lean_ctor_get(v_a_3387_, 0);
lean_inc_ref(v_i_3389_);
v_t_3390_ = lean_ctor_get(v_a_3387_, 1);
lean_inc_ref(v_t_3390_);
lean_dec_ref_known(v_a_3387_, 2);
v___x_3391_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_3389_, v_a_3386_);
v_a_3386_ = v___x_3391_;
v_a_3387_ = v_t_3390_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_3386_))
{
lean_object* v_i_3395_; lean_object* v_children_3396_; lean_object* v_val_3397_; lean_object* v___x_3398_; lean_object* v_fst_3399_; uint8_t v___x_3400_; 
v_i_3395_ = lean_ctor_get(v_a_3387_, 0);
lean_inc_ref_n(v_i_3395_, 2);
v_children_3396_ = lean_ctor_get(v_a_3387_, 1);
lean_inc_ref_n(v_children_3396_, 2);
lean_dec_ref_known(v_a_3387_, 2);
v_val_3397_ = lean_ctor_get(v_a_3386_, 0);
lean_inc_n(v_val_3397_, 2);
lean_inc_ref(v_preNode_3384_);
v___x_3398_ = lean_apply_4(v_preNode_3384_, v_val_3397_, v_i_3395_, v_children_3396_, v___y_3388_);
v_fst_3399_ = lean_ctor_get(v___x_3398_, 0);
lean_inc(v_fst_3399_);
v___x_3400_ = lean_unbox(v_fst_3399_);
lean_dec(v_fst_3399_);
if (v___x_3400_ == 0)
{
lean_object* v_snd_3401_; lean_object* v___x_3402_; 
lean_dec_ref_known(v_a_3386_, 1);
lean_dec_ref(v_preNode_3384_);
v_snd_3401_ = lean_ctor_get(v___x_3398_, 1);
lean_inc(v_snd_3401_);
lean_dec_ref(v___x_3398_);
v___x_3402_ = lean_apply_4(v_postNode_3385_, v_val_3397_, v_i_3395_, v_children_3396_, v_snd_3401_);
return v___x_3402_;
}
else
{
lean_object* v_snd_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v_snd_3407_; lean_object* v___x_3408_; 
v_snd_3403_ = lean_ctor_get(v___x_3398_, 1);
lean_inc(v_snd_3403_);
lean_dec_ref(v___x_3398_);
v___x_3404_ = l_Lean_Elab_Info_updateContext_x3f(v_a_3386_, v_i_3395_);
v___x_3405_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_3385_);
v___x_3406_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1(v_preNode_3384_, v_postNode_3385_, v___x_3404_, v_children_3396_, v___x_3405_, v_snd_3403_);
v_snd_3407_ = lean_ctor_get(v___x_3406_, 1);
lean_inc(v_snd_3407_);
lean_dec_ref(v___x_3406_);
v___x_3408_ = lean_apply_4(v_postNode_3385_, v_val_3397_, v_i_3395_, v_children_3396_, v_snd_3407_);
return v___x_3408_;
}
}
else
{
lean_object* v___x_3393_; lean_object* v___x_3394_; 
lean_dec_ref_known(v_a_3387_, 2);
lean_dec_ref(v_postNode_3385_);
lean_dec_ref(v_preNode_3384_);
v___x_3393_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_findReferences_spec__0___closed__3);
v___x_3394_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(v___x_3393_, v___y_3388_);
return v___x_3394_;
}
}
case 2:
{
lean_object* v___x_3409_; lean_object* v___x_3410_; 
lean_dec_ref_known(v_a_3387_, 1);
lean_dec(v_a_3386_);
lean_dec_ref(v_postNode_3385_);
lean_dec_ref(v_preNode_3384_);
v___x_3409_ = lean_box(0);
v___x_3410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
lean_ctor_set(v___x_3410_, 1, v___y_3388_);
return v___x_3410_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(lean_object* v_preNode_3411_, lean_object* v_postNode_3412_, lean_object* v___x_3413_, lean_object* v_as_3414_, size_t v_i_3415_, size_t v_stop_3416_, lean_object* v_b_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v___x_3419_; 
v___x_3419_ = lean_usize_dec_eq(v_i_3415_, v_stop_3416_);
if (v___x_3419_ == 0)
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v_fst_3422_; lean_object* v_snd_3423_; size_t v___x_3424_; size_t v___x_3425_; 
v___x_3420_ = lean_array_uget_borrowed(v_as_3414_, v_i_3415_);
lean_inc(v___x_3420_);
lean_inc(v___x_3413_);
lean_inc_ref(v_postNode_3412_);
lean_inc_ref(v_preNode_3411_);
v___x_3421_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v_preNode_3411_, v_postNode_3412_, v___x_3413_, v___x_3420_, v___y_3418_);
v_fst_3422_ = lean_ctor_get(v___x_3421_, 0);
lean_inc(v_fst_3422_);
v_snd_3423_ = lean_ctor_get(v___x_3421_, 1);
lean_inc(v_snd_3423_);
lean_dec_ref(v___x_3421_);
v___x_3424_ = ((size_t)1ULL);
v___x_3425_ = lean_usize_add(v_i_3415_, v___x_3424_);
v_i_3415_ = v___x_3425_;
v_b_3417_ = v_fst_3422_;
v___y_3418_ = v_snd_3423_;
goto _start;
}
else
{
lean_object* v___x_3427_; 
lean_dec(v___x_3413_);
lean_dec_ref(v_postNode_3412_);
lean_dec_ref(v_preNode_3411_);
v___x_3427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3427_, 0, v_b_3417_);
lean_ctor_set(v___x_3427_, 1, v___y_3418_);
return v___x_3427_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3___boxed(lean_object* v_preNode_3428_, lean_object* v_postNode_3429_, lean_object* v___x_3430_, lean_object* v_as_3431_, lean_object* v_i_3432_, lean_object* v_stop_3433_, lean_object* v_b_3434_, lean_object* v___y_3435_){
_start:
{
size_t v_i_boxed_3436_; size_t v_stop_boxed_3437_; lean_object* v_res_3438_; 
v_i_boxed_3436_ = lean_unbox_usize(v_i_3432_);
lean_dec(v_i_3432_);
v_stop_boxed_3437_ = lean_unbox_usize(v_stop_3433_);
lean_dec(v_stop_3433_);
v_res_3438_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__3(v_preNode_3428_, v_postNode_3429_, v___x_3430_, v_as_3431_, v_i_boxed_3436_, v_stop_boxed_3437_, v_b_3434_, v___y_3435_);
lean_dec_ref(v_as_3431_);
return v_res_3438_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7___boxed(lean_object* v_preNode_3439_, lean_object* v_postNode_3440_, lean_object* v___x_3441_, lean_object* v_as_3442_, lean_object* v_i_3443_, lean_object* v_stop_3444_, lean_object* v_b_3445_, lean_object* v___y_3446_){
_start:
{
size_t v_i_boxed_3447_; size_t v_stop_boxed_3448_; lean_object* v_res_3449_; 
v_i_boxed_3447_ = lean_unbox_usize(v_i_3443_);
lean_dec(v_i_3443_);
v_stop_boxed_3448_ = lean_unbox_usize(v_stop_3444_);
lean_dec(v_stop_3444_);
v_res_3449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__7(v_preNode_3439_, v_postNode_3440_, v___x_3441_, v_as_3442_, v_i_boxed_3447_, v_stop_boxed_3448_, v_b_3445_, v___y_3446_);
lean_dec_ref(v_as_3442_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4___boxed(lean_object* v_preNode_3450_, lean_object* v_postNode_3451_, lean_object* v___x_3452_, lean_object* v_t_3453_, lean_object* v___y_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__4(v_preNode_3450_, v_postNode_3451_, v___x_3452_, v_t_3453_, v___y_3454_);
lean_dec_ref(v_t_3453_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6___boxed(lean_object* v_preNode_3456_, lean_object* v_postNode_3457_, lean_object* v___x_3458_, lean_object* v_x_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2_spec__6(v_preNode_3456_, v_postNode_3457_, v___x_3458_, v_x_3459_, v___y_3460_);
lean_dec_ref(v_x_3459_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1___boxed(lean_object* v_preNode_3462_, lean_object* v_postNode_3463_, lean_object* v___x_3464_, lean_object* v_t_3465_, lean_object* v_start_3466_, lean_object* v___y_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1(v_preNode_3462_, v_postNode_3463_, v___x_3464_, v_t_3465_, v_start_3466_, v___y_3467_);
lean_dec(v_start_3466_);
lean_dec_ref(v_t_3465_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2___boxed(lean_object* v_preNode_3469_, lean_object* v_postNode_3470_, lean_object* v___x_3471_, lean_object* v_x_3472_, lean_object* v_x_3473_, lean_object* v_x_3474_, lean_object* v___y_3475_){
_start:
{
size_t v_x_2397__boxed_3476_; size_t v_x_2398__boxed_3477_; lean_object* v_res_3478_; 
v_x_2397__boxed_3476_ = lean_unbox_usize(v_x_3473_);
lean_dec(v_x_3473_);
v_x_2398__boxed_3477_ = lean_unbox_usize(v_x_3474_);
lean_dec(v_x_3474_);
v_res_3478_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__1_spec__2(v_preNode_3469_, v_postNode_3470_, v___x_3471_, v_x_3472_, v_x_2397__boxed_3476_, v_x_2398__boxed_3477_, v___y_3475_);
lean_dec_ref(v_x_3472_);
return v_res_3478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object* v_as_3481_, size_t v_i_3482_, size_t v_stop_3483_, lean_object* v_b_3484_, lean_object* v___y_3485_){
_start:
{
uint8_t v___x_3486_; 
v___x_3486_ = lean_usize_dec_eq(v_i_3482_, v_stop_3483_);
if (v___x_3486_ == 0)
{
lean_object* v___f_3487_; lean_object* v___f_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v_fst_3492_; lean_object* v_snd_3493_; size_t v___x_3494_; size_t v___x_3495_; 
v___f_3487_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0));
v___f_3488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1));
v___x_3489_ = lean_array_uget_borrowed(v_as_3481_, v_i_3482_);
v___x_3490_ = lean_box(0);
lean_inc(v___x_3489_);
v___x_3491_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v___f_3487_, v___f_3488_, v___x_3490_, v___x_3489_, v___y_3485_);
v_fst_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_fst_3492_);
v_snd_3493_ = lean_ctor_get(v___x_3491_, 1);
lean_inc(v_snd_3493_);
lean_dec_ref(v___x_3491_);
v___x_3494_ = ((size_t)1ULL);
v___x_3495_ = lean_usize_add(v_i_3482_, v___x_3494_);
v_i_3482_ = v___x_3495_;
v_b_3484_ = v_fst_3492_;
v___y_3485_ = v_snd_3493_;
goto _start;
}
else
{
lean_object* v___x_3497_; 
v___x_3497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3497_, 0, v_b_3484_);
lean_ctor_set(v___x_3497_, 1, v___y_3485_);
return v___x_3497_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object* v_as_3498_, lean_object* v_i_3499_, lean_object* v_stop_3500_, lean_object* v_b_3501_, lean_object* v___y_3502_){
_start:
{
size_t v_i_boxed_3503_; size_t v_stop_boxed_3504_; lean_object* v_res_3505_; 
v_i_boxed_3503_ = lean_unbox_usize(v_i_3499_);
lean_dec(v_i_3499_);
v_stop_boxed_3504_ = lean_unbox_usize(v_stop_3500_);
lean_dec(v_stop_3500_);
v_res_3505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_as_3498_, v_i_boxed_3503_, v_stop_boxed_3504_, v_b_3501_, v___y_3502_);
lean_dec_ref(v_as_3498_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg(lean_object* v_a_3506_, lean_object* v_x_3507_){
_start:
{
if (!lean_is_scalar(v_x_3507_))
{
lean_object* v_key_3509_; lean_object* v_value_3510_; lean_object* v_tail_3511_; uint8_t v___x_3512_; 
v_key_3509_ = lean_ctor_get(v_x_3507_, 0);
v_value_3510_ = lean_ctor_get(v_x_3507_, 1);
v_tail_3511_ = lean_ctor_get(v_x_3507_, 2);
v___x_3512_ = l_Lean_Lsp_instBEqRange_beq(v_key_3509_, v_a_3506_);
if (v___x_3512_ == 0)
{
v_x_3507_ = v_tail_3511_;
goto _start;
}
else
{
lean_object* v___x_3514_; 
lean_inc(v_value_3510_);
v___x_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3514_, 0, v_value_3510_);
return v___x_3514_;
}
}
else
{
lean_object* v___x_3508_; 
v___x_3508_ = lean_box(0);
return v___x_3508_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg___boxed(lean_object* v_a_3515_, lean_object* v_x_3516_){
_start:
{
lean_object* v_res_3517_; 
v_res_3517_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg(v_a_3515_, v_x_3516_);
lean_dec(v_x_3516_);
lean_dec_ref(v_a_3515_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object* v_m_3518_, lean_object* v_a_3519_){
_start:
{
lean_object* v_buckets_3520_; lean_object* v___x_3521_; uint64_t v___x_3522_; uint64_t v___x_3523_; uint64_t v___x_3524_; uint64_t v_fold_3525_; uint64_t v___x_3526_; uint64_t v___x_3527_; uint64_t v___x_3528_; size_t v___x_3529_; size_t v___x_3530_; size_t v___x_3531_; size_t v___x_3532_; size_t v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v_buckets_3520_ = lean_ctor_get(v_m_3518_, 1);
v___x_3521_ = lean_array_get_size(v_buckets_3520_);
v___x_3522_ = l_Lean_Lsp_instHashableRange_hash(v_a_3519_);
v___x_3523_ = 32ULL;
v___x_3524_ = lean_uint64_shift_right(v___x_3522_, v___x_3523_);
v_fold_3525_ = lean_uint64_xor(v___x_3522_, v___x_3524_);
v___x_3526_ = 16ULL;
v___x_3527_ = lean_uint64_shift_right(v_fold_3525_, v___x_3526_);
v___x_3528_ = lean_uint64_xor(v_fold_3525_, v___x_3527_);
v___x_3529_ = lean_uint64_to_usize(v___x_3528_);
v___x_3530_ = lean_usize_of_nat(v___x_3521_);
v___x_3531_ = ((size_t)1ULL);
v___x_3532_ = lean_usize_sub(v___x_3530_, v___x_3531_);
v___x_3533_ = lean_usize_land(v___x_3529_, v___x_3532_);
v___x_3534_ = lean_array_uget_borrowed(v_buckets_3520_, v___x_3533_);
v___x_3535_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg(v_a_3519_, v___x_3534_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object* v_m_3536_, lean_object* v_a_3537_){
_start:
{
lean_object* v_res_3538_; 
v_res_3538_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3536_, v_a_3537_);
lean_dec_ref(v_a_3537_);
lean_dec_ref(v_m_3536_);
return v_res_3538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object* v_posMap_3539_, lean_object* v_as_3540_, size_t v_sz_3541_, size_t v_i_3542_, lean_object* v_b_3543_, lean_object* v___y_3544_){
_start:
{
lean_object* v_a_3546_; lean_object* v_snd_3547_; uint8_t v___x_3551_; 
v___x_3551_ = lean_usize_dec_lt(v_i_3542_, v_sz_3541_);
if (v___x_3551_ == 0)
{
lean_object* v___x_3552_; 
v___x_3552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3552_, 0, v_b_3543_);
lean_ctor_set(v___x_3552_, 1, v___y_3544_);
return v___x_3552_;
}
else
{
lean_object* v_a_3553_; lean_object* v_ident_3554_; lean_object* v_range_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; 
v_a_3553_ = lean_array_uget_borrowed(v_as_3540_, v_i_3542_);
v_ident_3554_ = lean_ctor_get(v_a_3553_, 0);
v_range_3555_ = lean_ctor_get(v_a_3553_, 2);
v___x_3556_ = lean_box(0);
v___x_3557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_posMap_3539_, v_range_3555_);
if (lean_obj_tag(v___x_3557_) == 1)
{
lean_object* v_val_3558_; lean_object* v___x_3559_; lean_object* v_snd_3560_; 
v_val_3558_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_val_3558_);
lean_dec_ref_known(v___x_3557_, 1);
lean_inc_ref(v_ident_3554_);
v___x_3559_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v_val_3558_, v_ident_3554_, v___y_3544_);
v_snd_3560_ = lean_ctor_get(v___x_3559_, 1);
lean_inc(v_snd_3560_);
lean_dec_ref(v___x_3559_);
v_a_3546_ = v___x_3556_;
v_snd_3547_ = v_snd_3560_;
goto v___jp_3545_;
}
else
{
lean_dec(v___x_3557_);
v_a_3546_ = v___x_3556_;
v_snd_3547_ = v___y_3544_;
goto v___jp_3545_;
}
}
v___jp_3545_:
{
size_t v___x_3548_; size_t v___x_3549_; 
v___x_3548_ = ((size_t)1ULL);
v___x_3549_ = lean_usize_add(v_i_3542_, v___x_3548_);
v_i_3542_ = v___x_3549_;
v_b_3543_ = v_a_3546_;
v___y_3544_ = v_snd_3547_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object* v_posMap_3561_, lean_object* v_as_3562_, lean_object* v_sz_3563_, lean_object* v_i_3564_, lean_object* v_b_3565_, lean_object* v___y_3566_){
_start:
{
size_t v_sz_boxed_3567_; size_t v_i_boxed_3568_; lean_object* v_res_3569_; 
v_sz_boxed_3567_ = lean_unbox_usize(v_sz_3563_);
lean_dec(v_sz_3563_);
v_i_boxed_3568_ = lean_unbox_usize(v_i_3564_);
lean_dec(v_i_3564_);
v_res_3569_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3561_, v_as_3562_, v_sz_boxed_3567_, v_i_boxed_3568_, v_b_3565_, v___y_3566_);
lean_dec_ref(v_as_3562_);
lean_dec_ref(v_posMap_3561_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object* v_trees_3570_, lean_object* v_refs_3571_, lean_object* v_posMap_3572_){
_start:
{
lean_object* v___x_3573_; size_t v_sz_3574_; size_t v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v_snd_3579_; lean_object* v___x_3580_; uint8_t v___x_3581_; 
v___x_3573_ = lean_box(0);
v_sz_3574_ = lean_array_size(v_refs_3571_);
v___x_3575_ = ((size_t)0ULL);
v___x_3576_ = lean_unsigned_to_nat(0u);
v___x_3577_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v___x_3578_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3572_, v_refs_3571_, v_sz_3574_, v___x_3575_, v___x_3573_, v___x_3577_);
v_snd_3579_ = lean_ctor_get(v___x_3578_, 1);
lean_inc(v_snd_3579_);
lean_dec_ref(v___x_3578_);
v___x_3580_ = lean_array_get_size(v_trees_3570_);
v___x_3581_ = lean_nat_dec_lt(v___x_3576_, v___x_3580_);
if (v___x_3581_ == 0)
{
return v_snd_3579_;
}
else
{
size_t v___x_3582_; lean_object* v___x_3583_; lean_object* v_snd_3584_; 
v___x_3582_ = lean_usize_of_nat(v___x_3580_);
v___x_3583_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_trees_3570_, v___x_3575_, v___x_3582_, v___x_3573_, v_snd_3579_);
v_snd_3584_ = lean_ctor_get(v___x_3583_, 1);
lean_inc(v_snd_3584_);
lean_dec_ref(v___x_3583_);
return v_snd_3584_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object* v_trees_3585_, lean_object* v_refs_3586_, lean_object* v_posMap_3587_){
_start:
{
lean_object* v_res_3588_; 
v_res_3588_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3585_, v_refs_3586_, v_posMap_3587_);
lean_dec_ref(v_posMap_3587_);
lean_dec_ref(v_refs_3586_);
lean_dec_ref(v_trees_3585_);
return v_res_3588_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object* v_00_u03b2_3589_, lean_object* v_m_3590_, lean_object* v_a_3591_){
_start:
{
lean_object* v___x_3592_; 
v___x_3592_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3590_, v_a_3591_);
return v___x_3592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object* v_00_u03b2_3593_, lean_object* v_m_3594_, lean_object* v_a_3595_){
_start:
{
lean_object* v_res_3596_; 
v_res_3596_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(v_00_u03b2_3593_, v_m_3594_, v_a_3595_);
lean_dec_ref(v_a_3595_);
lean_dec_ref(v_m_3594_);
return v_res_3596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3(lean_object* v_00_u03b2_3597_, lean_object* v_a_3598_, lean_object* v_x_3599_){
_start:
{
lean_object* v___x_3600_; 
v___x_3600_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___redArg(v_a_3598_, v_x_3599_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3___boxed(lean_object* v_00_u03b2_3601_, lean_object* v_a_3602_, lean_object* v_x_3603_){
_start:
{
lean_object* v_res_3604_; 
v_res_3604_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__3(v_00_u03b2_3601_, v_a_3602_, v_x_3603_);
lean_dec(v_x_3603_);
lean_dec_ref(v_a_3602_);
return v_res_3604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object* v_a_3605_, lean_object* v_b_3606_, lean_object* v_x_3607_){
_start:
{
if (!lean_is_scalar(v_x_3607_))
{
lean_object* v_key_3608_; lean_object* v_value_3609_; lean_object* v_tail_3610_; lean_object* v___x_3612_; uint8_t v_isShared_3613_; uint8_t v_isSharedCheck_3622_; 
v_key_3608_ = lean_ctor_get(v_x_3607_, 0);
v_value_3609_ = lean_ctor_get(v_x_3607_, 1);
v_tail_3610_ = lean_ctor_get(v_x_3607_, 2);
v_isSharedCheck_3622_ = !lean_is_exclusive(v_x_3607_);
if (v_isSharedCheck_3622_ == 0)
{
v___x_3612_ = v_x_3607_;
v_isShared_3613_ = v_isSharedCheck_3622_;
goto v_resetjp_3611_;
}
else
{
lean_inc(v_tail_3610_);
lean_inc(v_value_3609_);
lean_inc(v_key_3608_);
lean_dec(v_x_3607_);
v___x_3612_ = lean_box(0);
v_isShared_3613_ = v_isSharedCheck_3622_;
goto v_resetjp_3611_;
}
v_resetjp_3611_:
{
uint8_t v___x_3614_; 
v___x_3614_ = l_Lean_Lsp_instBEqRange_beq(v_key_3608_, v_a_3605_);
if (v___x_3614_ == 0)
{
lean_object* v___x_3615_; lean_object* v___x_3617_; 
v___x_3615_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3605_, v_b_3606_, v_tail_3610_);
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 2, v___x_3615_);
v___x_3617_ = v___x_3612_;
goto v_reusejp_3616_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v_key_3608_);
lean_ctor_set(v_reuseFailAlloc_3618_, 1, v_value_3609_);
lean_ctor_set(v_reuseFailAlloc_3618_, 2, v___x_3615_);
v___x_3617_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3616_;
}
v_reusejp_3616_:
{
return v___x_3617_;
}
}
else
{
lean_object* v___x_3620_; 
lean_dec(v_value_3609_);
lean_dec(v_key_3608_);
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 1, v_b_3606_);
lean_ctor_set(v___x_3612_, 0, v_a_3605_);
v___x_3620_ = v___x_3612_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3621_; 
v_reuseFailAlloc_3621_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3621_, 0, v_a_3605_);
lean_ctor_set(v_reuseFailAlloc_3621_, 1, v_b_3606_);
lean_ctor_set(v_reuseFailAlloc_3621_, 2, v_tail_3610_);
v___x_3620_ = v_reuseFailAlloc_3621_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
return v___x_3620_;
}
}
}
}
else
{
lean_dec(v_b_3606_);
lean_dec_ref(v_a_3605_);
return v_x_3607_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_3623_, lean_object* v_x_3624_){
_start:
{
if (!lean_is_scalar(v_x_3624_))
{
lean_object* v_key_3625_; lean_object* v_value_3626_; lean_object* v_tail_3627_; lean_object* v___x_3629_; uint8_t v_isShared_3630_; uint8_t v_isSharedCheck_3650_; 
v_key_3625_ = lean_ctor_get(v_x_3624_, 0);
v_value_3626_ = lean_ctor_get(v_x_3624_, 1);
v_tail_3627_ = lean_ctor_get(v_x_3624_, 2);
v_isSharedCheck_3650_ = !lean_is_exclusive(v_x_3624_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3629_ = v_x_3624_;
v_isShared_3630_ = v_isSharedCheck_3650_;
goto v_resetjp_3628_;
}
else
{
lean_inc(v_tail_3627_);
lean_inc(v_value_3626_);
lean_inc(v_key_3625_);
lean_dec(v_x_3624_);
v___x_3629_ = lean_box(0);
v_isShared_3630_ = v_isSharedCheck_3650_;
goto v_resetjp_3628_;
}
v_resetjp_3628_:
{
lean_object* v___x_3631_; uint64_t v___x_3632_; uint64_t v___x_3633_; uint64_t v___x_3634_; uint64_t v_fold_3635_; uint64_t v___x_3636_; uint64_t v___x_3637_; uint64_t v___x_3638_; size_t v___x_3639_; size_t v___x_3640_; size_t v___x_3641_; size_t v___x_3642_; size_t v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3646_; 
v___x_3631_ = lean_array_get_size(v_x_3623_);
v___x_3632_ = l_Lean_Lsp_instHashableRange_hash(v_key_3625_);
v___x_3633_ = 32ULL;
v___x_3634_ = lean_uint64_shift_right(v___x_3632_, v___x_3633_);
v_fold_3635_ = lean_uint64_xor(v___x_3632_, v___x_3634_);
v___x_3636_ = 16ULL;
v___x_3637_ = lean_uint64_shift_right(v_fold_3635_, v___x_3636_);
v___x_3638_ = lean_uint64_xor(v_fold_3635_, v___x_3637_);
v___x_3639_ = lean_uint64_to_usize(v___x_3638_);
v___x_3640_ = lean_usize_of_nat(v___x_3631_);
v___x_3641_ = ((size_t)1ULL);
v___x_3642_ = lean_usize_sub(v___x_3640_, v___x_3641_);
v___x_3643_ = lean_usize_land(v___x_3639_, v___x_3642_);
v___x_3644_ = lean_array_uget_borrowed(v_x_3623_, v___x_3643_);
lean_inc(v___x_3644_);
if (v_isShared_3630_ == 0)
{
lean_ctor_set(v___x_3629_, 2, v___x_3644_);
v___x_3646_ = v___x_3629_;
goto v_reusejp_3645_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_key_3625_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_value_3626_);
lean_ctor_set(v_reuseFailAlloc_3649_, 2, v___x_3644_);
v___x_3646_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3645_;
}
v_reusejp_3645_:
{
lean_object* v___x_3647_; 
v___x_3647_ = lean_array_uset(v_x_3623_, v___x_3643_, v___x_3646_);
v_x_3623_ = v___x_3647_;
v_x_3624_ = v_tail_3627_;
goto _start;
}
}
}
else
{
return v_x_3623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object* v_i_3651_, lean_object* v_source_3652_, lean_object* v_target_3653_){
_start:
{
lean_object* v___x_3654_; uint8_t v___x_3655_; 
v___x_3654_ = lean_array_get_size(v_source_3652_);
v___x_3655_ = lean_nat_dec_lt(v_i_3651_, v___x_3654_);
if (v___x_3655_ == 0)
{
lean_dec_ref(v_source_3652_);
lean_dec(v_i_3651_);
return v_target_3653_;
}
else
{
lean_object* v_xs_3656_; lean_object* v_es_3657_; lean_object* v___x_3658_; lean_object* v_source_3659_; lean_object* v_target_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v_xs_3656_ = lean_ensure_exclusive_array(v_source_3652_);
v_es_3657_ = lean_array_fget_borrowed(v_xs_3656_, v_i_3651_);
v___x_3658_ = lean_box(0);
v_source_3659_ = lean_array_fset_exclusive_no_dec(v_xs_3656_, v_i_3651_, v___x_3658_);
v_target_3660_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_3653_, v_es_3657_);
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = lean_nat_add(v_i_3651_, v___x_3661_);
lean_dec(v_i_3651_);
v_i_3651_ = v___x_3662_;
v_source_3652_ = v_source_3659_;
v_target_3653_ = v_target_3660_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_3664_){
_start:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v_nbuckets_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3665_ = lean_array_get_size(v_data_3664_);
v___x_3666_ = lean_unsigned_to_nat(2u);
v_nbuckets_3667_ = lean_nat_mul(v___x_3665_, v___x_3666_);
v___x_3668_ = lean_unsigned_to_nat(0u);
v___x_3669_ = lean_box(0);
v___x_3670_ = lean_mk_array(v_nbuckets_3667_, v___x_3669_);
v___x_3671_ = lean_array_propagate_mark(v_data_3664_, v___x_3670_);
v___x_3672_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_3668_, v_data_3664_, v___x_3671_);
return v___x_3672_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_3673_, lean_object* v_x_3674_){
_start:
{
if (!lean_is_scalar(v_x_3674_))
{
lean_object* v_key_3676_; lean_object* v_tail_3677_; uint8_t v___x_3678_; 
v_key_3676_ = lean_ctor_get(v_x_3674_, 0);
v_tail_3677_ = lean_ctor_get(v_x_3674_, 2);
v___x_3678_ = l_Lean_Lsp_instBEqRange_beq(v_key_3676_, v_a_3673_);
if (v___x_3678_ == 0)
{
v_x_3674_ = v_tail_3677_;
goto _start;
}
else
{
return v___x_3678_;
}
}
else
{
uint8_t v___x_3675_; 
v___x_3675_ = 0;
return v___x_3675_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_3680_, lean_object* v_x_3681_){
_start:
{
uint8_t v_res_3682_; lean_object* v_r_3683_; 
v_res_3682_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3680_, v_x_3681_);
lean_dec(v_x_3681_);
lean_dec_ref(v_a_3680_);
v_r_3683_ = lean_box(v_res_3682_);
return v_r_3683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_3684_, lean_object* v_a_3685_, lean_object* v_b_3686_){
_start:
{
lean_object* v_size_3687_; lean_object* v_buckets_3688_; lean_object* v___x_3690_; uint8_t v_isShared_3691_; uint8_t v_isSharedCheck_3731_; 
v_size_3687_ = lean_ctor_get(v_m_3684_, 0);
v_buckets_3688_ = lean_ctor_get(v_m_3684_, 1);
v_isSharedCheck_3731_ = !lean_is_exclusive(v_m_3684_);
if (v_isSharedCheck_3731_ == 0)
{
v___x_3690_ = v_m_3684_;
v_isShared_3691_ = v_isSharedCheck_3731_;
goto v_resetjp_3689_;
}
else
{
lean_inc(v_buckets_3688_);
lean_inc(v_size_3687_);
lean_dec(v_m_3684_);
v___x_3690_ = lean_box(0);
v_isShared_3691_ = v_isSharedCheck_3731_;
goto v_resetjp_3689_;
}
v_resetjp_3689_:
{
lean_object* v___x_3692_; uint64_t v___x_3693_; uint64_t v___x_3694_; uint64_t v___x_3695_; uint64_t v_fold_3696_; uint64_t v___x_3697_; uint64_t v___x_3698_; uint64_t v___x_3699_; size_t v___x_3700_; size_t v___x_3701_; size_t v___x_3702_; size_t v___x_3703_; size_t v___x_3704_; lean_object* v_bkt_3705_; uint8_t v___x_3706_; 
v___x_3692_ = lean_array_get_size(v_buckets_3688_);
v___x_3693_ = l_Lean_Lsp_instHashableRange_hash(v_a_3685_);
v___x_3694_ = 32ULL;
v___x_3695_ = lean_uint64_shift_right(v___x_3693_, v___x_3694_);
v_fold_3696_ = lean_uint64_xor(v___x_3693_, v___x_3695_);
v___x_3697_ = 16ULL;
v___x_3698_ = lean_uint64_shift_right(v_fold_3696_, v___x_3697_);
v___x_3699_ = lean_uint64_xor(v_fold_3696_, v___x_3698_);
v___x_3700_ = lean_uint64_to_usize(v___x_3699_);
v___x_3701_ = lean_usize_of_nat(v___x_3692_);
v___x_3702_ = ((size_t)1ULL);
v___x_3703_ = lean_usize_sub(v___x_3701_, v___x_3702_);
v___x_3704_ = lean_usize_land(v___x_3700_, v___x_3703_);
v_bkt_3705_ = lean_array_uget_borrowed(v_buckets_3688_, v___x_3704_);
v___x_3706_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3685_, v_bkt_3705_);
if (v___x_3706_ == 0)
{
lean_object* v___x_3707_; lean_object* v_size_x27_3708_; lean_object* v___x_3709_; lean_object* v_buckets_x27_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; uint8_t v___x_3716_; 
v___x_3707_ = lean_unsigned_to_nat(1u);
v_size_x27_3708_ = lean_nat_add(v_size_3687_, v___x_3707_);
lean_dec(v_size_3687_);
lean_inc(v_bkt_3705_);
v___x_3709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3709_, 0, v_a_3685_);
lean_ctor_set(v___x_3709_, 1, v_b_3686_);
lean_ctor_set(v___x_3709_, 2, v_bkt_3705_);
v_buckets_x27_3710_ = lean_array_uset(v_buckets_3688_, v___x_3704_, v___x_3709_);
v___x_3711_ = lean_unsigned_to_nat(4u);
v___x_3712_ = lean_nat_mul(v_size_x27_3708_, v___x_3711_);
v___x_3713_ = lean_unsigned_to_nat(3u);
v___x_3714_ = lean_nat_div(v___x_3712_, v___x_3713_);
lean_dec(v___x_3712_);
v___x_3715_ = lean_array_get_size(v_buckets_x27_3710_);
v___x_3716_ = lean_nat_dec_le(v___x_3714_, v___x_3715_);
lean_dec(v___x_3714_);
if (v___x_3716_ == 0)
{
lean_object* v_val_3717_; lean_object* v___x_3719_; 
v_val_3717_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_3710_);
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 1, v_val_3717_);
lean_ctor_set(v___x_3690_, 0, v_size_x27_3708_);
v___x_3719_ = v___x_3690_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v_size_x27_3708_);
lean_ctor_set(v_reuseFailAlloc_3720_, 1, v_val_3717_);
v___x_3719_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
return v___x_3719_;
}
}
else
{
lean_object* v___x_3722_; 
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 1, v_buckets_x27_3710_);
lean_ctor_set(v___x_3690_, 0, v_size_x27_3708_);
v___x_3722_ = v___x_3690_;
goto v_reusejp_3721_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v_size_x27_3708_);
lean_ctor_set(v_reuseFailAlloc_3723_, 1, v_buckets_x27_3710_);
v___x_3722_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3721_;
}
v_reusejp_3721_:
{
return v___x_3722_;
}
}
}
else
{
lean_object* v___x_3724_; lean_object* v_buckets_x27_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3729_; 
lean_inc(v_bkt_3705_);
v___x_3724_ = lean_box(0);
v_buckets_x27_3725_ = lean_array_uset(v_buckets_3688_, v___x_3704_, v___x_3724_);
v___x_3726_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3685_, v_b_3686_, v_bkt_3705_);
v___x_3727_ = lean_array_uset(v_buckets_x27_3725_, v___x_3704_, v___x_3726_);
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 1, v___x_3727_);
v___x_3729_ = v___x_3690_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v_size_3687_);
lean_ctor_set(v_reuseFailAlloc_3730_, 1, v___x_3727_);
v___x_3729_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
return v___x_3729_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_3732_, size_t v_sz_3733_, size_t v_i_3734_, lean_object* v_b_3735_){
_start:
{
lean_object* v_a_3737_; uint8_t v___x_3741_; 
v___x_3741_ = lean_usize_dec_lt(v_i_3734_, v_sz_3733_);
if (v___x_3741_ == 0)
{
return v_b_3735_;
}
else
{
lean_object* v_a_3742_; uint8_t v_isBinder_3743_; 
v_a_3742_ = lean_array_uget_borrowed(v_as_3732_, v_i_3734_);
v_isBinder_3743_ = lean_ctor_get_uint8(v_a_3742_, sizeof(void*)*6);
if (v_isBinder_3743_ == 1)
{
lean_object* v_ident_3744_; lean_object* v_range_3745_; lean_object* v___x_3746_; 
v_ident_3744_ = lean_ctor_get(v_a_3742_, 0);
v_range_3745_ = lean_ctor_get(v_a_3742_, 2);
lean_inc_ref(v_ident_3744_);
lean_inc_ref(v_range_3745_);
v___x_3746_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_3735_, v_range_3745_, v_ident_3744_);
v_a_3737_ = v___x_3746_;
goto v___jp_3736_;
}
else
{
v_a_3737_ = v_b_3735_;
goto v___jp_3736_;
}
}
v___jp_3736_:
{
size_t v___x_3738_; size_t v___x_3739_; 
v___x_3738_ = ((size_t)1ULL);
v___x_3739_ = lean_usize_add(v_i_3734_, v___x_3738_);
v_i_3734_ = v___x_3739_;
v_b_3735_ = v_a_3737_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_3747_, lean_object* v_sz_3748_, lean_object* v_i_3749_, lean_object* v_b_3750_){
_start:
{
size_t v_sz_boxed_3751_; size_t v_i_boxed_3752_; lean_object* v_res_3753_; 
v_sz_boxed_3751_ = lean_unbox_usize(v_sz_3748_);
lean_dec(v_sz_3748_);
v_i_boxed_3752_ = lean_unbox_usize(v_i_3749_);
lean_dec(v_i_3749_);
v_res_3753_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_3747_, v_sz_boxed_3751_, v_i_boxed_3752_, v_b_3750_);
lean_dec_ref(v_as_3747_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_3754_, lean_object* v_as_3755_, size_t v_sz_3756_, size_t v_i_3757_, lean_object* v_b_3758_){
_start:
{
lean_object* v_a_3760_; uint8_t v___x_3764_; 
v___x_3764_ = lean_usize_dec_lt(v_i_3757_, v_sz_3756_);
if (v___x_3764_ == 0)
{
return v_b_3758_;
}
else
{
lean_object* v_a_3765_; lean_object* v_ident_3766_; lean_object* v_range_3767_; lean_object* v_stx_3768_; lean_object* v_ci_3769_; lean_object* v_info_3770_; uint8_t v_isBinder_3771_; uint8_t v___x_3772_; 
v_a_3765_ = lean_array_uget(v_as_3755_, v_i_3757_);
v_ident_3766_ = lean_ctor_get(v_a_3765_, 0);
v_range_3767_ = lean_ctor_get(v_a_3765_, 2);
v_stx_3768_ = lean_ctor_get(v_a_3765_, 3);
v_ci_3769_ = lean_ctor_get(v_a_3765_, 4);
v_info_3770_ = lean_ctor_get(v_a_3765_, 5);
v_isBinder_3771_ = lean_ctor_get_uint8(v_a_3765_, sizeof(void*)*6);
v___x_3772_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_3754_, v_ident_3766_);
if (v___x_3772_ == 0)
{
lean_object* v___x_3773_; 
v___x_3773_ = lean_array_push(v_b_3758_, v_a_3765_);
v_a_3760_ = v___x_3773_;
goto v___jp_3759_;
}
else
{
lean_object* v___x_3775_; uint8_t v_isShared_3776_; uint8_t v_isSharedCheck_3785_; 
lean_inc_ref(v_info_3770_);
lean_inc_ref(v_ci_3769_);
lean_inc(v_stx_3768_);
lean_inc_ref(v_range_3767_);
lean_inc_ref(v_ident_3766_);
v_isSharedCheck_3785_ = !lean_is_exclusive(v_a_3765_);
if (v_isSharedCheck_3785_ == 0)
{
lean_object* v_unused_3786_; lean_object* v_unused_3787_; lean_object* v_unused_3788_; lean_object* v_unused_3789_; lean_object* v_unused_3790_; lean_object* v_unused_3791_; 
v_unused_3786_ = lean_ctor_get(v_a_3765_, 5);
lean_dec(v_unused_3786_);
v_unused_3787_ = lean_ctor_get(v_a_3765_, 4);
lean_dec(v_unused_3787_);
v_unused_3788_ = lean_ctor_get(v_a_3765_, 3);
lean_dec(v_unused_3788_);
v_unused_3789_ = lean_ctor_get(v_a_3765_, 2);
lean_dec(v_unused_3789_);
v_unused_3790_ = lean_ctor_get(v_a_3765_, 1);
lean_dec(v_unused_3790_);
v_unused_3791_ = lean_ctor_get(v_a_3765_, 0);
lean_dec(v_unused_3791_);
v___x_3775_ = v_a_3765_;
v_isShared_3776_ = v_isSharedCheck_3785_;
goto v_resetjp_3774_;
}
else
{
lean_dec(v_a_3765_);
v___x_3775_ = lean_box(0);
v_isShared_3776_ = v_isSharedCheck_3785_;
goto v_resetjp_3774_;
}
v_resetjp_3774_:
{
lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3782_; 
lean_inc_ref(v_ident_3766_);
v___x_3777_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_3754_, v_ident_3766_);
v___x_3778_ = lean_unsigned_to_nat(1u);
v___x_3779_ = lean_mk_empty_array_with_capacity(v___x_3778_);
v___x_3780_ = lean_array_push(v___x_3779_, v_ident_3766_);
if (v_isShared_3776_ == 0)
{
lean_ctor_set(v___x_3775_, 1, v___x_3780_);
lean_ctor_set(v___x_3775_, 0, v___x_3777_);
v___x_3782_ = v___x_3775_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v___x_3777_);
lean_ctor_set(v_reuseFailAlloc_3784_, 1, v___x_3780_);
lean_ctor_set(v_reuseFailAlloc_3784_, 2, v_range_3767_);
lean_ctor_set(v_reuseFailAlloc_3784_, 3, v_stx_3768_);
lean_ctor_set(v_reuseFailAlloc_3784_, 4, v_ci_3769_);
lean_ctor_set(v_reuseFailAlloc_3784_, 5, v_info_3770_);
lean_ctor_set_uint8(v_reuseFailAlloc_3784_, sizeof(void*)*6, v_isBinder_3771_);
v___x_3782_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
lean_object* v___x_3783_; 
v___x_3783_ = lean_array_push(v_b_3758_, v___x_3782_);
v_a_3760_ = v___x_3783_;
goto v___jp_3759_;
}
}
}
}
v___jp_3759_:
{
size_t v___x_3761_; size_t v___x_3762_; 
v___x_3761_ = ((size_t)1ULL);
v___x_3762_ = lean_usize_add(v_i_3757_, v___x_3761_);
v_i_3757_ = v___x_3762_;
v_b_3758_ = v_a_3760_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_3792_, lean_object* v_as_3793_, lean_object* v_sz_3794_, lean_object* v_i_3795_, lean_object* v_b_3796_){
_start:
{
size_t v_sz_boxed_3797_; size_t v_i_boxed_3798_; lean_object* v_res_3799_; 
v_sz_boxed_3797_ = lean_unbox_usize(v_sz_3794_);
lean_dec(v_sz_3794_);
v_i_boxed_3798_ = lean_unbox_usize(v_i_3795_);
lean_dec(v_i_3795_);
v_res_3799_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3792_, v_as_3793_, v_sz_boxed_3797_, v_i_boxed_3798_, v_b_3796_);
lean_dec_ref(v_as_3793_);
lean_dec_ref(v___x_3792_);
return v_res_3799_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; 
v___x_3800_ = lean_box(0);
v___x_3801_ = lean_unsigned_to_nat(16u);
v___x_3802_ = lean_mk_array(v___x_3801_, v___x_3800_);
return v___x_3802_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v_posMap_3805_; 
v___x_3803_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_3804_ = lean_unsigned_to_nat(0u);
v_posMap_3805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_3805_, 0, v___x_3804_);
lean_ctor_set(v_posMap_3805_, 1, v___x_3803_);
return v_posMap_3805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_3806_, lean_object* v_refs_3807_){
_start:
{
lean_object* v_posMap_3808_; size_t v_sz_3809_; size_t v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
v_posMap_3808_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_3809_ = lean_array_size(v_refs_3807_);
v___x_3810_ = ((size_t)0ULL);
v___x_3811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_3807_, v_sz_3809_, v___x_3810_, v_posMap_3808_);
v___x_3812_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3806_, v_refs_3807_, v___x_3811_);
lean_dec_ref(v___x_3811_);
v___x_3813_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_3812_);
lean_dec_ref(v___x_3812_);
v___x_3814_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3815_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3813_, v_refs_3807_, v_sz_3809_, v___x_3810_, v___x_3814_);
lean_dec_ref(v___x_3813_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_3816_, lean_object* v_refs_3817_){
_start:
{
lean_object* v_res_3818_; 
v_res_3818_ = l_Lean_Server_combineIdents(v_trees_3816_, v_refs_3817_);
lean_dec_ref(v_refs_3817_);
lean_dec_ref(v_trees_3816_);
return v_res_3818_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_3819_, lean_object* v_m_3820_, lean_object* v_a_3821_, lean_object* v_b_3822_){
_start:
{
lean_object* v___x_3823_; 
v___x_3823_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_3820_, v_a_3821_, v_b_3822_);
return v___x_3823_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_3824_, lean_object* v_a_3825_, lean_object* v_x_3826_){
_start:
{
uint8_t v___x_3827_; 
v___x_3827_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3825_, v_x_3826_);
return v___x_3827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3828_, lean_object* v_a_3829_, lean_object* v_x_3830_){
_start:
{
uint8_t v_res_3831_; lean_object* v_r_3832_; 
v_res_3831_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_3828_, v_a_3829_, v_x_3830_);
lean_dec(v_x_3830_);
lean_dec_ref(v_a_3829_);
v_r_3832_ = lean_box(v_res_3831_);
return v_r_3832_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_3833_, lean_object* v_data_3834_){
_start:
{
lean_object* v___x_3835_; 
v___x_3835_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_3834_);
return v___x_3835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_3836_, lean_object* v_a_3837_, lean_object* v_b_3838_, lean_object* v_x_3839_){
_start:
{
lean_object* v___x_3840_; 
v___x_3840_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3837_, v_b_3838_, v_x_3839_);
return v___x_3840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3841_, lean_object* v_i_3842_, lean_object* v_source_3843_, lean_object* v_target_3844_){
_start:
{
lean_object* v___x_3845_; 
v___x_3845_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_3842_, v_source_3843_, v_target_3844_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_3846_, lean_object* v_x_3847_, lean_object* v_x_3848_){
_start:
{
lean_object* v___x_3849_; 
v___x_3849_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_3847_, v_x_3848_);
return v___x_3849_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_dedupReferences___lam__0(lean_object* v_x1_3850_, lean_object* v_x2_3851_){
_start:
{
lean_object* v_range_3852_; lean_object* v_range_3853_; uint8_t v___x_3854_; 
v_range_3852_ = lean_ctor_get(v_x1_3850_, 2);
v_range_3853_ = lean_ctor_get(v_x2_3851_, 2);
v___x_3854_ = l_Lean_Lsp_instOrdRange_ord(v_range_3852_, v_range_3853_);
if (v___x_3854_ == 0)
{
uint8_t v___x_3855_; 
v___x_3855_ = 1;
return v___x_3855_;
}
else
{
uint8_t v___x_3856_; 
v___x_3856_ = 0;
return v___x_3856_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___lam__0___boxed(lean_object* v_x1_3857_, lean_object* v_x2_3858_){
_start:
{
uint8_t v_res_3859_; lean_object* v_r_3860_; 
v_res_3859_ = l_Lean_Server_dedupReferences___lam__0(v_x1_3857_, v_x2_3858_);
lean_dec_ref(v_x2_3858_);
lean_dec_ref(v_x1_3857_);
v_r_3860_ = lean_box(v_res_3859_);
return v_r_3860_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_3861_, lean_object* v_x1_3862_, lean_object* v_x2_3863_){
_start:
{
lean_object* v_range_3864_; lean_object* v_range_3865_; uint8_t v___x_3866_; 
v_range_3864_ = lean_ctor_get(v_x1_3862_, 2);
v_range_3865_ = lean_ctor_get(v_x2_3863_, 2);
v___x_3866_ = l_Lean_Lsp_instOrdRange_ord(v_range_3864_, v_range_3865_);
if (v___x_3866_ == 0)
{
return v___x_3861_;
}
else
{
uint8_t v___x_3867_; 
v___x_3867_ = 0;
return v___x_3867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_3868_, lean_object* v_x1_3869_, lean_object* v_x2_3870_){
_start:
{
uint8_t v___x_1749__boxed_3871_; uint8_t v_res_3872_; lean_object* v_r_3873_; 
v___x_1749__boxed_3871_ = lean_unbox(v___x_3868_);
v_res_3872_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_1749__boxed_3871_, v_x1_3869_, v_x2_3870_);
lean_dec_ref(v_x2_3870_);
lean_dec_ref(v_x1_3869_);
v_r_3873_ = lean_box(v_res_3872_);
return v_r_3873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_as_3874_, size_t v_lo_3875_, size_t v_hi_3876_, size_t v_i_3877_, size_t v_k_3878_){
_start:
{
uint8_t v___x_3879_; 
v___x_3879_ = lean_usize_dec_lt(v_k_3878_, v_hi_3876_);
if (v___x_3879_ == 0)
{
uint8_t v___x_3880_; 
v___x_3880_ = lean_usize_dec_eq(v_lo_3875_, v_hi_3876_);
if (v___x_3880_ == 0)
{
lean_object* v_as_3881_; uint8_t v___x_3882_; 
v_as_3881_ = lean_array_uswap(v_as_3874_, v_i_3877_, v_hi_3876_);
v___x_3882_ = lean_usize_dec_le(v_hi_3876_, v_i_3877_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; size_t v___x_3884_; size_t v___x_3885_; 
v___x_3883_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_as_3881_, v_lo_3875_, v_i_3877_, v_lo_3875_, v_lo_3875_);
v___x_3884_ = ((size_t)1ULL);
v___x_3885_ = lean_usize_add(v_i_3877_, v___x_3884_);
v_as_3874_ = v___x_3883_;
v_lo_3875_ = v___x_3885_;
v_i_3877_ = v___x_3885_;
v_k_3878_ = v___x_3885_;
goto _start;
}
else
{
return v_as_3881_;
}
}
else
{
return v_as_3874_;
}
}
else
{
lean_object* v___y_3888_; uint8_t v___x_3900_; 
v___x_3900_ = lean_usize_dec_eq(v_k_3878_, v_lo_3875_);
if (v___x_3900_ == 0)
{
v___y_3888_ = v_as_3874_;
goto v___jp_3887_;
}
else
{
size_t v___x_3901_; size_t v___x_3902_; size_t v___x_3903_; size_t v_mid_3904_; lean_object* v___y_3906_; lean_object* v___y_3912_; lean_object* v___x_3917_; lean_object* v___x_3918_; uint8_t v___x_3919_; 
v___x_3901_ = lean_usize_sub(v_hi_3876_, v_lo_3875_);
v___x_3902_ = ((size_t)1ULL);
v___x_3903_ = lean_usize_shift_right(v___x_3901_, v___x_3902_);
v_mid_3904_ = lean_usize_add(v_lo_3875_, v___x_3903_);
v___x_3917_ = lean_array_uget_borrowed(v_as_3874_, v_mid_3904_);
v___x_3918_ = lean_array_uget_borrowed(v_as_3874_, v_lo_3875_);
v___x_3919_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3879_, v___x_3917_, v___x_3918_);
if (v___x_3919_ == 0)
{
v___y_3912_ = v_as_3874_;
goto v___jp_3911_;
}
else
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_array_uswap(v_as_3874_, v_lo_3875_, v_mid_3904_);
v___y_3912_ = v___x_3920_;
goto v___jp_3911_;
}
v___jp_3905_:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; uint8_t v___x_3909_; 
v___x_3907_ = lean_array_uget_borrowed(v___y_3906_, v_mid_3904_);
v___x_3908_ = lean_array_uget_borrowed(v___y_3906_, v_hi_3876_);
v___x_3909_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3879_, v___x_3907_, v___x_3908_);
if (v___x_3909_ == 0)
{
v___y_3888_ = v___y_3906_;
goto v___jp_3887_;
}
else
{
lean_object* v___x_3910_; 
v___x_3910_ = lean_array_uswap(v___y_3906_, v_mid_3904_, v_hi_3876_);
v___y_3888_ = v___x_3910_;
goto v___jp_3887_;
}
}
v___jp_3911_:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; uint8_t v___x_3915_; 
v___x_3913_ = lean_array_uget_borrowed(v___y_3912_, v_hi_3876_);
v___x_3914_ = lean_array_uget_borrowed(v___y_3912_, v_lo_3875_);
v___x_3915_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3879_, v___x_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
v___y_3906_ = v___y_3912_;
goto v___jp_3905_;
}
else
{
lean_object* v___x_3916_; 
v___x_3916_ = lean_array_uswap(v___y_3912_, v_lo_3875_, v_hi_3876_);
v___y_3906_ = v___x_3916_;
goto v___jp_3905_;
}
}
}
v___jp_3887_:
{
lean_object* v___x_3889_; lean_object* v___x_3890_; uint8_t v___x_3891_; 
v___x_3889_ = lean_array_uget_borrowed(v___y_3888_, v_k_3878_);
v___x_3890_ = lean_array_uget_borrowed(v___y_3888_, v_hi_3876_);
v___x_3891_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3879_, v___x_3889_, v___x_3890_);
if (v___x_3891_ == 0)
{
size_t v___x_3892_; size_t v___x_3893_; 
v___x_3892_ = ((size_t)1ULL);
v___x_3893_ = lean_usize_add(v_k_3878_, v___x_3892_);
v_as_3874_ = v___y_3888_;
v_k_3878_ = v___x_3893_;
goto _start;
}
else
{
lean_object* v___x_3895_; size_t v___x_3896_; size_t v___x_3897_; size_t v___x_3898_; 
v___x_3895_ = lean_array_uswap(v___y_3888_, v_i_3877_, v_k_3878_);
v___x_3896_ = ((size_t)1ULL);
v___x_3897_ = lean_usize_add(v_i_3877_, v___x_3896_);
v___x_3898_ = lean_usize_add(v_k_3878_, v___x_3896_);
v_as_3874_ = v___x_3895_;
v_i_3877_ = v___x_3897_;
v_k_3878_ = v___x_3898_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_as_3921_, lean_object* v_lo_3922_, lean_object* v_hi_3923_, lean_object* v_i_3924_, lean_object* v_k_3925_){
_start:
{
size_t v_lo_boxed_3926_; size_t v_hi_boxed_3927_; size_t v_i_boxed_3928_; size_t v_k_boxed_3929_; lean_object* v_res_3930_; 
v_lo_boxed_3926_ = lean_unbox_usize(v_lo_3922_);
lean_dec(v_lo_3922_);
v_hi_boxed_3927_ = lean_unbox_usize(v_hi_3923_);
lean_dec(v_hi_3923_);
v_i_boxed_3928_ = lean_unbox_usize(v_i_3924_);
lean_dec(v_i_3924_);
v_k_boxed_3929_ = lean_unbox_usize(v_k_3925_);
lean_dec(v_k_3925_);
v_res_3930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_as_3921_, v_lo_boxed_3926_, v_hi_boxed_3927_, v_i_boxed_3928_, v_k_boxed_3929_);
return v_res_3930_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2(lean_object* v_x_3931_, lean_object* v_x_3932_){
_start:
{
if (!lean_is_scalar(v_x_3931_))
{
if (!lean_is_scalar(v_x_3932_))
{
lean_object* v_val_3936_; uint8_t v___x_3937_; 
v_val_3936_ = lean_ctor_get(v_x_3932_, 0);
v___x_3937_ = lean_unbox(v_val_3936_);
if (v___x_3937_ == 0)
{
lean_object* v_val_3938_; uint8_t v___x_3939_; 
v_val_3938_ = lean_ctor_get(v_x_3931_, 0);
v___x_3939_ = lean_unbox(v_val_3938_);
if (v___x_3939_ == 0)
{
uint8_t v___x_3940_; 
v___x_3940_ = 1;
return v___x_3940_;
}
else
{
uint8_t v___x_3941_; 
v___x_3941_ = lean_unbox(v_val_3936_);
return v___x_3941_;
}
}
else
{
lean_object* v_val_3942_; uint8_t v___x_3943_; 
v_val_3942_ = lean_ctor_get(v_x_3931_, 0);
v___x_3943_ = lean_unbox(v_val_3942_);
return v___x_3943_;
}
}
else
{
uint8_t v___x_3935_; 
v___x_3935_ = 0;
return v___x_3935_;
}
}
else
{
if (!lean_is_scalar(v_x_3932_))
{
uint8_t v___x_3934_; 
v___x_3934_ = 0;
return v___x_3934_;
}
else
{
uint8_t v___x_3933_; 
v___x_3933_ = 1;
return v___x_3933_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2___boxed(lean_object* v_x_3944_, lean_object* v_x_3945_){
_start:
{
uint8_t v_res_3946_; lean_object* v_r_3947_; 
v_res_3946_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2(v_x_3944_, v_x_3945_);
lean_dec(v_x_3945_);
lean_dec(v_x_3944_);
v_r_3947_ = lean_box(v_res_3946_);
return v_r_3947_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(lean_object* v_a_3948_, lean_object* v_x_3949_){
_start:
{
if (!lean_is_scalar(v_x_3949_))
{
lean_object* v_key_3951_; lean_object* v_tail_3952_; lean_object* v_fst_3953_; lean_object* v_snd_3954_; lean_object* v_fst_3955_; lean_object* v_snd_3956_; uint8_t v___x_3957_; 
v_key_3951_ = lean_ctor_get(v_x_3949_, 0);
v_tail_3952_ = lean_ctor_get(v_x_3949_, 2);
v_fst_3953_ = lean_ctor_get(v_key_3951_, 0);
v_snd_3954_ = lean_ctor_get(v_key_3951_, 1);
v_fst_3955_ = lean_ctor_get(v_a_3948_, 0);
v_snd_3956_ = lean_ctor_get(v_a_3948_, 1);
v___x_3957_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_3953_, v_fst_3955_);
if (v___x_3957_ == 0)
{
v_x_3949_ = v_tail_3952_;
goto _start;
}
else
{
lean_object* v_fst_3959_; lean_object* v_snd_3960_; lean_object* v_fst_3961_; lean_object* v_snd_3962_; uint8_t v___x_3963_; 
v_fst_3959_ = lean_ctor_get(v_snd_3954_, 0);
v_snd_3960_ = lean_ctor_get(v_snd_3954_, 1);
v_fst_3961_ = lean_ctor_get(v_snd_3956_, 0);
v_snd_3962_ = lean_ctor_get(v_snd_3956_, 1);
v___x_3963_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2(v_fst_3959_, v_fst_3961_);
if (v___x_3963_ == 0)
{
v_x_3949_ = v_tail_3952_;
goto _start;
}
else
{
uint8_t v___x_3965_; 
v___x_3965_ = l_Lean_Lsp_instBEqRange_beq(v_snd_3960_, v_snd_3962_);
if (v___x_3965_ == 0)
{
v_x_3949_ = v_tail_3952_;
goto _start;
}
else
{
return v___x_3965_;
}
}
}
}
else
{
uint8_t v___x_3950_; 
v___x_3950_ = 0;
return v___x_3950_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg___boxed(lean_object* v_a_3967_, lean_object* v_x_3968_){
_start:
{
uint8_t v_res_3969_; lean_object* v_r_3970_; 
v_res_3969_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(v_a_3967_, v_x_3968_);
lean_dec(v_x_3968_);
lean_dec_ref(v_a_3967_);
v_r_3970_ = lean_box(v_res_3969_);
return v_r_3970_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___lam__0(lean_object* v_a_3971_, lean_object* v_x_3972_){
_start:
{
if (!lean_is_scalar(v_x_3972_))
{
lean_object* v_val_3974_; lean_object* v___x_3976_; uint8_t v_isShared_3977_; uint8_t v_isSharedCheck_4002_; 
v_val_3974_ = lean_ctor_get(v_x_3972_, 0);
v_isSharedCheck_4002_ = !lean_is_exclusive(v_x_3972_);
if (v_isSharedCheck_4002_ == 0)
{
v___x_3976_ = v_x_3972_;
v_isShared_3977_ = v_isSharedCheck_4002_;
goto v_resetjp_3975_;
}
else
{
lean_inc(v_val_3974_);
lean_dec(v_x_3972_);
v___x_3976_ = lean_box(0);
v_isShared_3977_ = v_isSharedCheck_4002_;
goto v_resetjp_3975_;
}
v_resetjp_3975_:
{
lean_object* v_ident_3978_; lean_object* v_aliases_3979_; lean_object* v_range_3980_; lean_object* v_stx_3981_; lean_object* v_ci_3982_; lean_object* v_info_3983_; uint8_t v_isBinder_3984_; lean_object* v_aliases_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3996_; 
v_ident_3978_ = lean_ctor_get(v_val_3974_, 0);
lean_inc_ref(v_ident_3978_);
v_aliases_3979_ = lean_ctor_get(v_val_3974_, 1);
lean_inc_ref(v_aliases_3979_);
v_range_3980_ = lean_ctor_get(v_val_3974_, 2);
lean_inc_ref(v_range_3980_);
v_stx_3981_ = lean_ctor_get(v_val_3974_, 3);
lean_inc(v_stx_3981_);
v_ci_3982_ = lean_ctor_get(v_val_3974_, 4);
lean_inc_ref(v_ci_3982_);
v_info_3983_ = lean_ctor_get(v_val_3974_, 5);
lean_inc_ref(v_info_3983_);
v_isBinder_3984_ = lean_ctor_get_uint8(v_val_3974_, sizeof(void*)*6);
lean_dec(v_val_3974_);
v_aliases_3985_ = lean_ctor_get(v_a_3971_, 1);
v_isSharedCheck_3996_ = !lean_is_exclusive(v_a_3971_);
if (v_isSharedCheck_3996_ == 0)
{
lean_object* v_unused_3997_; lean_object* v_unused_3998_; lean_object* v_unused_3999_; lean_object* v_unused_4000_; lean_object* v_unused_4001_; 
v_unused_3997_ = lean_ctor_get(v_a_3971_, 5);
lean_dec(v_unused_3997_);
v_unused_3998_ = lean_ctor_get(v_a_3971_, 4);
lean_dec(v_unused_3998_);
v_unused_3999_ = lean_ctor_get(v_a_3971_, 3);
lean_dec(v_unused_3999_);
v_unused_4000_ = lean_ctor_get(v_a_3971_, 2);
lean_dec(v_unused_4000_);
v_unused_4001_ = lean_ctor_get(v_a_3971_, 0);
lean_dec(v_unused_4001_);
v___x_3987_ = v_a_3971_;
v_isShared_3988_ = v_isSharedCheck_3996_;
goto v_resetjp_3986_;
}
else
{
lean_inc(v_aliases_3985_);
lean_dec(v_a_3971_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_3996_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v___x_3989_; lean_object* v___x_3991_; 
v___x_3989_ = l_Array_append___redArg(v_aliases_3979_, v_aliases_3985_);
lean_dec_ref(v_aliases_3985_);
if (v_isShared_3988_ == 0)
{
lean_ctor_set(v___x_3987_, 5, v_info_3983_);
lean_ctor_set(v___x_3987_, 4, v_ci_3982_);
lean_ctor_set(v___x_3987_, 3, v_stx_3981_);
lean_ctor_set(v___x_3987_, 2, v_range_3980_);
lean_ctor_set(v___x_3987_, 1, v___x_3989_);
lean_ctor_set(v___x_3987_, 0, v_ident_3978_);
v___x_3991_ = v___x_3987_;
goto v_reusejp_3990_;
}
else
{
lean_object* v_reuseFailAlloc_3995_; 
v_reuseFailAlloc_3995_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3995_, 0, v_ident_3978_);
lean_ctor_set(v_reuseFailAlloc_3995_, 1, v___x_3989_);
lean_ctor_set(v_reuseFailAlloc_3995_, 2, v_range_3980_);
lean_ctor_set(v_reuseFailAlloc_3995_, 3, v_stx_3981_);
lean_ctor_set(v_reuseFailAlloc_3995_, 4, v_ci_3982_);
lean_ctor_set(v_reuseFailAlloc_3995_, 5, v_info_3983_);
v___x_3991_ = v_reuseFailAlloc_3995_;
goto v_reusejp_3990_;
}
v_reusejp_3990_:
{
lean_object* v___x_3993_; 
lean_ctor_set_uint8(v___x_3991_, sizeof(void*)*6, v_isBinder_3984_);
if (v_isShared_3977_ == 0)
{
lean_ctor_set(v___x_3976_, 0, v___x_3991_);
v___x_3993_ = v___x_3976_;
goto v_reusejp_3992_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v___x_3991_);
v___x_3993_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3992_;
}
v_reusejp_3992_:
{
return v___x_3993_;
}
}
}
}
}
else
{
lean_object* v___x_3973_; 
v___x_3973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3973_, 0, v_a_3971_);
return v___x_3973_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_x_4005_){
_start:
{
if (!lean_is_scalar(v_x_4005_))
{
lean_object* v_key_4010_; lean_object* v_value_4011_; lean_object* v_tail_4012_; lean_object* v___x_4014_; uint8_t v_isShared_4015_; uint8_t v_isSharedCheck_4036_; 
v_key_4010_ = lean_ctor_get(v_x_4005_, 0);
v_value_4011_ = lean_ctor_get(v_x_4005_, 1);
v_tail_4012_ = lean_ctor_get(v_x_4005_, 2);
v_isSharedCheck_4036_ = !lean_is_exclusive(v_x_4005_);
if (v_isSharedCheck_4036_ == 0)
{
v___x_4014_ = v_x_4005_;
v_isShared_4015_ = v_isSharedCheck_4036_;
goto v_resetjp_4013_;
}
else
{
lean_inc(v_tail_4012_);
lean_inc(v_value_4011_);
lean_inc(v_key_4010_);
lean_dec(v_x_4005_);
v___x_4014_ = lean_box(0);
v_isShared_4015_ = v_isSharedCheck_4036_;
goto v_resetjp_4013_;
}
v_resetjp_4013_:
{
lean_object* v_fst_4021_; lean_object* v_snd_4022_; lean_object* v_fst_4023_; lean_object* v_snd_4024_; uint8_t v___x_4025_; 
v_fst_4021_ = lean_ctor_get(v_key_4010_, 0);
v_snd_4022_ = lean_ctor_get(v_key_4010_, 1);
v_fst_4023_ = lean_ctor_get(v_a_4004_, 0);
v_snd_4024_ = lean_ctor_get(v_a_4004_, 1);
v___x_4025_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4021_, v_fst_4023_);
if (v___x_4025_ == 0)
{
goto v___jp_4016_;
}
else
{
lean_object* v_fst_4026_; lean_object* v_snd_4027_; lean_object* v_fst_4028_; lean_object* v_snd_4029_; uint8_t v___x_4030_; 
v_fst_4026_ = lean_ctor_get(v_snd_4022_, 0);
v_snd_4027_ = lean_ctor_get(v_snd_4022_, 1);
v_fst_4028_ = lean_ctor_get(v_snd_4024_, 0);
v_snd_4029_ = lean_ctor_get(v_snd_4024_, 1);
v___x_4030_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1_spec__2(v_fst_4026_, v_fst_4028_);
if (v___x_4030_ == 0)
{
goto v___jp_4016_;
}
else
{
uint8_t v___x_4031_; 
v___x_4031_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4027_, v_snd_4029_);
if (v___x_4031_ == 0)
{
goto v___jp_4016_;
}
else
{
lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v_val_4034_; lean_object* v___x_4035_; 
lean_del_object(v___x_4014_);
lean_dec(v_key_4010_);
v___x_4032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4032_, 0, v_value_4011_);
v___x_4033_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___lam__0(v_a_4003_, v___x_4032_);
v_val_4034_ = lean_ctor_get(v___x_4033_, 0);
lean_inc(v_val_4034_);
lean_dec(v___x_4033_);
v___x_4035_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4035_, 0, v_a_4004_);
lean_ctor_set(v___x_4035_, 1, v_val_4034_);
lean_ctor_set(v___x_4035_, 2, v_tail_4012_);
return v___x_4035_;
}
}
}
v___jp_4016_:
{
lean_object* v_tail_4017_; lean_object* v___x_4019_; 
v_tail_4017_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(v_a_4003_, v_a_4004_, v_tail_4012_);
if (v_isShared_4015_ == 0)
{
lean_ctor_set(v___x_4014_, 2, v_tail_4017_);
v___x_4019_ = v___x_4014_;
goto v_reusejp_4018_;
}
else
{
lean_object* v_reuseFailAlloc_4020_; 
v_reuseFailAlloc_4020_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4020_, 0, v_key_4010_);
lean_ctor_set(v_reuseFailAlloc_4020_, 1, v_value_4011_);
lean_ctor_set(v_reuseFailAlloc_4020_, 2, v_tail_4017_);
v___x_4019_ = v_reuseFailAlloc_4020_;
goto v_reusejp_4018_;
}
v_reusejp_4018_:
{
return v___x_4019_;
}
}
}
}
else
{
lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v_val_4008_; lean_object* v___x_4009_; 
v___x_4006_ = lean_box(0);
v___x_4007_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___lam__0(v_a_4003_, v___x_4006_);
v_val_4008_ = lean_ctor_get(v___x_4007_, 0);
lean_inc(v_val_4008_);
lean_dec(v___x_4007_);
v___x_4009_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4009_, 0, v_a_4004_);
lean_ctor_set(v___x_4009_, 1, v_val_4008_);
lean_ctor_set(v___x_4009_, 2, v_x_4005_);
return v___x_4009_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8___redArg(lean_object* v_x_4037_, lean_object* v_x_4038_){
_start:
{
if (!lean_is_scalar(v_x_4038_))
{
lean_object* v_key_4039_; lean_object* v_snd_4040_; lean_object* v_value_4041_; lean_object* v_tail_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4082_; 
v_key_4039_ = lean_ctor_get(v_x_4038_, 0);
lean_inc(v_key_4039_);
v_snd_4040_ = lean_ctor_get(v_key_4039_, 1);
v_value_4041_ = lean_ctor_get(v_x_4038_, 1);
v_tail_4042_ = lean_ctor_get(v_x_4038_, 2);
v_isSharedCheck_4082_ = !lean_is_exclusive(v_x_4038_);
if (v_isSharedCheck_4082_ == 0)
{
lean_object* v_unused_4083_; 
v_unused_4083_ = lean_ctor_get(v_x_4038_, 0);
lean_dec(v_unused_4083_);
v___x_4044_ = v_x_4038_;
v_isShared_4045_ = v_isSharedCheck_4082_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_tail_4042_);
lean_inc(v_value_4041_);
lean_dec(v_x_4038_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4082_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
lean_object* v_fst_4046_; lean_object* v_fst_4047_; lean_object* v_snd_4048_; lean_object* v___x_4049_; uint64_t v___x_4050_; uint64_t v___y_4052_; uint64_t v___y_4074_; 
v_fst_4046_ = lean_ctor_get(v_key_4039_, 0);
v_fst_4047_ = lean_ctor_get(v_snd_4040_, 0);
v_snd_4048_ = lean_ctor_get(v_snd_4040_, 1);
v___x_4049_ = lean_array_get_size(v_x_4037_);
v___x_4050_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4046_);
if (!lean_is_scalar(v_fst_4047_))
{
lean_object* v_val_4078_; uint8_t v___x_4079_; 
v_val_4078_ = lean_ctor_get(v_fst_4047_, 0);
v___x_4079_ = lean_unbox(v_val_4078_);
if (v___x_4079_ == 0)
{
uint64_t v___x_4080_; 
v___x_4080_ = 13ULL;
v___y_4074_ = v___x_4080_;
goto v___jp_4073_;
}
else
{
uint64_t v___x_4081_; 
v___x_4081_ = 11ULL;
v___y_4074_ = v___x_4081_;
goto v___jp_4073_;
}
}
else
{
uint64_t v___x_4077_; 
v___x_4077_ = 11ULL;
v___y_4052_ = v___x_4077_;
goto v___jp_4051_;
}
v___jp_4051_:
{
uint64_t v___x_4053_; uint64_t v___x_4054_; uint64_t v___x_4055_; uint64_t v___x_4056_; uint64_t v___x_4057_; uint64_t v_fold_4058_; uint64_t v___x_4059_; uint64_t v___x_4060_; uint64_t v___x_4061_; size_t v___x_4062_; size_t v___x_4063_; size_t v___x_4064_; size_t v___x_4065_; size_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4069_; 
v___x_4053_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4048_);
v___x_4054_ = lean_uint64_mix_hash(v___y_4052_, v___x_4053_);
v___x_4055_ = lean_uint64_mix_hash(v___x_4050_, v___x_4054_);
v___x_4056_ = 32ULL;
v___x_4057_ = lean_uint64_shift_right(v___x_4055_, v___x_4056_);
v_fold_4058_ = lean_uint64_xor(v___x_4055_, v___x_4057_);
v___x_4059_ = 16ULL;
v___x_4060_ = lean_uint64_shift_right(v_fold_4058_, v___x_4059_);
v___x_4061_ = lean_uint64_xor(v_fold_4058_, v___x_4060_);
v___x_4062_ = lean_uint64_to_usize(v___x_4061_);
v___x_4063_ = lean_usize_of_nat(v___x_4049_);
v___x_4064_ = ((size_t)1ULL);
v___x_4065_ = lean_usize_sub(v___x_4063_, v___x_4064_);
v___x_4066_ = lean_usize_land(v___x_4062_, v___x_4065_);
v___x_4067_ = lean_array_uget_borrowed(v_x_4037_, v___x_4066_);
lean_inc(v___x_4067_);
if (v_isShared_4045_ == 0)
{
lean_ctor_set(v___x_4044_, 2, v___x_4067_);
v___x_4069_ = v___x_4044_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4072_; 
v_reuseFailAlloc_4072_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4072_, 0, v_key_4039_);
lean_ctor_set(v_reuseFailAlloc_4072_, 1, v_value_4041_);
lean_ctor_set(v_reuseFailAlloc_4072_, 2, v___x_4067_);
v___x_4069_ = v_reuseFailAlloc_4072_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
lean_object* v___x_4070_; 
v___x_4070_ = lean_array_uset(v_x_4037_, v___x_4066_, v___x_4069_);
v_x_4037_ = v___x_4070_;
v_x_4038_ = v_tail_4042_;
goto _start;
}
}
v___jp_4073_:
{
uint64_t v___x_4075_; uint64_t v___x_4076_; 
v___x_4075_ = 13ULL;
v___x_4076_ = lean_uint64_mix_hash(v___y_4074_, v___x_4075_);
v___y_4052_ = v___x_4076_;
goto v___jp_4051_;
}
}
}
else
{
return v_x_4037_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4___redArg(lean_object* v_i_4084_, lean_object* v_source_4085_, lean_object* v_target_4086_){
_start:
{
lean_object* v___x_4087_; uint8_t v___x_4088_; 
v___x_4087_ = lean_array_get_size(v_source_4085_);
v___x_4088_ = lean_nat_dec_lt(v_i_4084_, v___x_4087_);
if (v___x_4088_ == 0)
{
lean_dec_ref(v_source_4085_);
lean_dec(v_i_4084_);
return v_target_4086_;
}
else
{
lean_object* v_xs_4089_; lean_object* v_es_4090_; lean_object* v___x_4091_; lean_object* v_source_4092_; lean_object* v_target_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; 
v_xs_4089_ = lean_ensure_exclusive_array(v_source_4085_);
v_es_4090_ = lean_array_fget_borrowed(v_xs_4089_, v_i_4084_);
v___x_4091_ = lean_box(0);
v_source_4092_ = lean_array_fset_exclusive_no_dec(v_xs_4089_, v_i_4084_, v___x_4091_);
v_target_4093_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8___redArg(v_target_4086_, v_es_4090_);
v___x_4094_ = lean_unsigned_to_nat(1u);
v___x_4095_ = lean_nat_add(v_i_4084_, v___x_4094_);
lean_dec(v_i_4084_);
v_i_4084_ = v___x_4095_;
v_source_4085_ = v_source_4092_;
v_target_4086_ = v_target_4093_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_data_4097_){
_start:
{
lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v_nbuckets_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; 
v___x_4098_ = lean_array_get_size(v_data_4097_);
v___x_4099_ = lean_unsigned_to_nat(2u);
v_nbuckets_4100_ = lean_nat_mul(v___x_4098_, v___x_4099_);
v___x_4101_ = lean_unsigned_to_nat(0u);
v___x_4102_ = lean_box(0);
v___x_4103_ = lean_mk_array(v_nbuckets_4100_, v___x_4102_);
v___x_4104_ = lean_array_propagate_mark(v_data_4097_, v___x_4103_);
v___x_4105_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4___redArg(v___x_4101_, v_data_4097_, v___x_4104_);
return v___x_4105_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_4106_, lean_object* v_m_4107_, lean_object* v_a_4108_){
_start:
{
size_t v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; lean_object* v_snd_4116_; lean_object* v_size_4117_; lean_object* v_buckets_4118_; lean_object* v___x_4120_; uint8_t v_isShared_4121_; uint8_t v_isSharedCheck_4177_; 
v_snd_4116_ = lean_ctor_get(v_a_4108_, 1);
v_size_4117_ = lean_ctor_get(v_m_4107_, 0);
v_buckets_4118_ = lean_ctor_get(v_m_4107_, 1);
v_isSharedCheck_4177_ = !lean_is_exclusive(v_m_4107_);
if (v_isSharedCheck_4177_ == 0)
{
v___x_4120_ = v_m_4107_;
v_isShared_4121_ = v_isSharedCheck_4177_;
goto v_resetjp_4119_;
}
else
{
lean_inc(v_buckets_4118_);
lean_inc(v_size_4117_);
lean_dec(v_m_4107_);
v___x_4120_ = lean_box(0);
v_isShared_4121_ = v_isSharedCheck_4177_;
goto v_resetjp_4119_;
}
v___jp_4109_:
{
lean_object* v___x_4114_; lean_object* v___x_4115_; 
v___x_4114_ = lean_array_uset(v___y_4112_, v___y_4110_, v___y_4111_);
v___x_4115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4115_, 0, v___y_4113_);
lean_ctor_set(v___x_4115_, 1, v___x_4114_);
return v___x_4115_;
}
v_resetjp_4119_:
{
lean_object* v_fst_4122_; lean_object* v_fst_4123_; lean_object* v_snd_4124_; lean_object* v___x_4125_; uint64_t v___x_4126_; uint64_t v___y_4128_; uint64_t v___y_4169_; 
v_fst_4122_ = lean_ctor_get(v_a_4108_, 0);
v_fst_4123_ = lean_ctor_get(v_snd_4116_, 0);
v_snd_4124_ = lean_ctor_get(v_snd_4116_, 1);
v___x_4125_ = lean_array_get_size(v_buckets_4118_);
v___x_4126_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4122_);
if (!lean_is_scalar(v_fst_4123_))
{
lean_object* v_val_4173_; uint8_t v___x_4174_; 
v_val_4173_ = lean_ctor_get(v_fst_4123_, 0);
v___x_4174_ = lean_unbox(v_val_4173_);
if (v___x_4174_ == 0)
{
uint64_t v___x_4175_; 
v___x_4175_ = 13ULL;
v___y_4169_ = v___x_4175_;
goto v___jp_4168_;
}
else
{
uint64_t v___x_4176_; 
v___x_4176_ = 11ULL;
v___y_4169_ = v___x_4176_;
goto v___jp_4168_;
}
}
else
{
uint64_t v___x_4172_; 
v___x_4172_ = 11ULL;
v___y_4128_ = v___x_4172_;
goto v___jp_4127_;
}
v___jp_4127_:
{
uint64_t v___x_4129_; uint64_t v___x_4130_; uint64_t v___x_4131_; uint64_t v___x_4132_; uint64_t v___x_4133_; uint64_t v_fold_4134_; uint64_t v___x_4135_; uint64_t v___x_4136_; uint64_t v___x_4137_; size_t v___x_4138_; size_t v___x_4139_; size_t v___x_4140_; size_t v___x_4141_; size_t v___x_4142_; lean_object* v_bkt_4143_; uint8_t v___x_4144_; 
v___x_4129_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4124_);
v___x_4130_ = lean_uint64_mix_hash(v___y_4128_, v___x_4129_);
v___x_4131_ = lean_uint64_mix_hash(v___x_4126_, v___x_4130_);
v___x_4132_ = 32ULL;
v___x_4133_ = lean_uint64_shift_right(v___x_4131_, v___x_4132_);
v_fold_4134_ = lean_uint64_xor(v___x_4131_, v___x_4133_);
v___x_4135_ = 16ULL;
v___x_4136_ = lean_uint64_shift_right(v_fold_4134_, v___x_4135_);
v___x_4137_ = lean_uint64_xor(v_fold_4134_, v___x_4136_);
v___x_4138_ = lean_uint64_to_usize(v___x_4137_);
v___x_4139_ = lean_usize_of_nat(v___x_4125_);
v___x_4140_ = ((size_t)1ULL);
v___x_4141_ = lean_usize_sub(v___x_4139_, v___x_4140_);
v___x_4142_ = lean_usize_land(v___x_4138_, v___x_4141_);
v_bkt_4143_ = lean_array_uget_borrowed(v_buckets_4118_, v___x_4142_);
v___x_4144_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(v_a_4108_, v_bkt_4143_);
if (v___x_4144_ == 0)
{
lean_object* v___x_4145_; lean_object* v_size_x27_4146_; lean_object* v___x_4147_; lean_object* v_buckets_x27_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; uint8_t v___x_4154_; 
v___x_4145_ = lean_unsigned_to_nat(1u);
v_size_x27_4146_ = lean_nat_add(v_size_4117_, v___x_4145_);
lean_dec(v_size_4117_);
lean_inc(v_bkt_4143_);
v___x_4147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4147_, 0, v_a_4108_);
lean_ctor_set(v___x_4147_, 1, v_a_4106_);
lean_ctor_set(v___x_4147_, 2, v_bkt_4143_);
v_buckets_x27_4148_ = lean_array_uset(v_buckets_4118_, v___x_4142_, v___x_4147_);
v___x_4149_ = lean_unsigned_to_nat(4u);
v___x_4150_ = lean_nat_mul(v_size_x27_4146_, v___x_4149_);
v___x_4151_ = lean_unsigned_to_nat(3u);
v___x_4152_ = lean_nat_div(v___x_4150_, v___x_4151_);
lean_dec(v___x_4150_);
v___x_4153_ = lean_array_get_size(v_buckets_x27_4148_);
v___x_4154_ = lean_nat_dec_le(v___x_4152_, v___x_4153_);
lean_dec(v___x_4152_);
if (v___x_4154_ == 0)
{
lean_object* v_val_4155_; lean_object* v___x_4157_; 
v_val_4155_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_buckets_x27_4148_);
if (v_isShared_4121_ == 0)
{
lean_ctor_set(v___x_4120_, 1, v_val_4155_);
lean_ctor_set(v___x_4120_, 0, v_size_x27_4146_);
v___x_4157_ = v___x_4120_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v_size_x27_4146_);
lean_ctor_set(v_reuseFailAlloc_4158_, 1, v_val_4155_);
v___x_4157_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
return v___x_4157_;
}
}
else
{
lean_object* v___x_4160_; 
if (v_isShared_4121_ == 0)
{
lean_ctor_set(v___x_4120_, 1, v_buckets_x27_4148_);
lean_ctor_set(v___x_4120_, 0, v_size_x27_4146_);
v___x_4160_ = v___x_4120_;
goto v_reusejp_4159_;
}
else
{
lean_object* v_reuseFailAlloc_4161_; 
v_reuseFailAlloc_4161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4161_, 0, v_size_x27_4146_);
lean_ctor_set(v_reuseFailAlloc_4161_, 1, v_buckets_x27_4148_);
v___x_4160_ = v_reuseFailAlloc_4161_;
goto v_reusejp_4159_;
}
v_reusejp_4159_:
{
return v___x_4160_;
}
}
}
else
{
lean_object* v___x_4162_; lean_object* v_buckets_x27_4163_; lean_object* v_bkt_x27_4164_; uint8_t v___x_4165_; 
lean_inc(v_bkt_4143_);
lean_del_object(v___x_4120_);
v___x_4162_ = lean_box(0);
v_buckets_x27_4163_ = lean_array_uset(v_buckets_4118_, v___x_4142_, v___x_4162_);
lean_inc_ref(v_a_4108_);
v_bkt_x27_4164_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(v_a_4106_, v_a_4108_, v_bkt_4143_);
v___x_4165_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(v_a_4108_, v_bkt_x27_4164_);
lean_dec_ref(v_a_4108_);
if (v___x_4165_ == 0)
{
lean_object* v___x_4166_; lean_object* v___x_4167_; 
v___x_4166_ = lean_unsigned_to_nat(1u);
v___x_4167_ = lean_nat_sub(v_size_4117_, v___x_4166_);
lean_dec(v_size_4117_);
v___y_4110_ = v___x_4142_;
v___y_4111_ = v_bkt_x27_4164_;
v___y_4112_ = v_buckets_x27_4163_;
v___y_4113_ = v___x_4167_;
goto v___jp_4109_;
}
else
{
v___y_4110_ = v___x_4142_;
v___y_4111_ = v_bkt_x27_4164_;
v___y_4112_ = v_buckets_x27_4163_;
v___y_4113_ = v_size_4117_;
goto v___jp_4109_;
}
}
}
v___jp_4168_:
{
uint64_t v___x_4170_; uint64_t v___x_4171_; 
v___x_4170_ = 13ULL;
v___x_4171_ = lean_uint64_mix_hash(v___y_4169_, v___x_4170_);
v___y_4128_ = v___x_4171_;
goto v___jp_4127_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_4178_, lean_object* v_as_4179_, size_t v_sz_4180_, size_t v_i_4181_, lean_object* v_b_4182_){
_start:
{
uint8_t v___x_4183_; 
v___x_4183_ = lean_usize_dec_lt(v_i_4181_, v_sz_4180_);
if (v___x_4183_ == 0)
{
return v_b_4182_;
}
else
{
lean_object* v_a_4184_; lean_object* v___y_4186_; 
v_a_4184_ = lean_array_uget_borrowed(v_as_4179_, v_i_4181_);
if (v_allowSimultaneousBinderUse_4178_ == 0)
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_box(0);
v___y_4186_ = v___x_4195_;
goto v___jp_4185_;
}
else
{
uint8_t v_isBinder_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; 
v_isBinder_4196_ = lean_ctor_get_uint8(v_a_4184_, sizeof(void*)*6);
v___x_4197_ = lean_box(v_isBinder_4196_);
v___x_4198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4198_, 0, v___x_4197_);
v___y_4186_ = v___x_4198_;
goto v___jp_4185_;
}
v___jp_4185_:
{
lean_object* v_ident_4187_; lean_object* v_range_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; size_t v___x_4192_; size_t v___x_4193_; 
v_ident_4187_ = lean_ctor_get(v_a_4184_, 0);
v_range_4188_ = lean_ctor_get(v_a_4184_, 2);
lean_inc_ref(v_range_4188_);
v___x_4189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4189_, 0, v___y_4186_);
lean_ctor_set(v___x_4189_, 1, v_range_4188_);
lean_inc_ref(v_ident_4187_);
v___x_4190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4190_, 0, v_ident_4187_);
lean_ctor_set(v___x_4190_, 1, v___x_4189_);
lean_inc(v_a_4184_);
v___x_4191_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_4184_, v_b_4182_, v___x_4190_);
v___x_4192_ = ((size_t)1ULL);
v___x_4193_ = lean_usize_add(v_i_4181_, v___x_4192_);
v_i_4181_ = v___x_4193_;
v_b_4182_ = v___x_4191_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_4199_, lean_object* v_as_4200_, lean_object* v_sz_4201_, lean_object* v_i_4202_, lean_object* v_b_4203_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4204_; size_t v_sz_boxed_4205_; size_t v_i_boxed_4206_; lean_object* v_res_4207_; 
v_allowSimultaneousBinderUse_boxed_4204_ = lean_unbox(v_allowSimultaneousBinderUse_4199_);
v_sz_boxed_4205_ = lean_unbox_usize(v_sz_4201_);
lean_dec(v_sz_4201_);
v_i_boxed_4206_ = lean_unbox_usize(v_i_4202_);
lean_dec(v_i_4202_);
v_res_4207_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_4204_, v_as_4200_, v_sz_boxed_4205_, v_i_boxed_4206_, v_b_4203_);
lean_dec_ref(v_as_4200_);
return v_res_4207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_4208_, lean_object* v_x_4209_){
_start:
{
if (!lean_is_scalar(v_x_4209_))
{
lean_object* v_value_4210_; lean_object* v_tail_4211_; lean_object* v___x_4212_; 
v_value_4210_ = lean_ctor_get(v_x_4209_, 1);
lean_inc(v_value_4210_);
v_tail_4211_ = lean_ctor_get(v_x_4209_, 2);
lean_inc(v_tail_4211_);
lean_dec_ref_known(v_x_4209_, 3);
v___x_4212_ = lean_array_push(v_x_4208_, v_value_4210_);
v_x_4208_ = v___x_4212_;
v_x_4209_ = v_tail_4211_;
goto _start;
}
else
{
return v_x_4208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_4214_, size_t v_i_4215_, size_t v_stop_4216_, lean_object* v_b_4217_){
_start:
{
uint8_t v___x_4218_; 
v___x_4218_ = lean_usize_dec_eq(v_i_4215_, v_stop_4216_);
if (v___x_4218_ == 0)
{
lean_object* v___x_4219_; lean_object* v___x_4220_; size_t v___x_4221_; size_t v___x_4222_; 
v___x_4219_ = lean_array_uget_borrowed(v_as_4214_, v_i_4215_);
lean_inc(v___x_4219_);
v___x_4220_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_4217_, v___x_4219_);
v___x_4221_ = ((size_t)1ULL);
v___x_4222_ = lean_usize_add(v_i_4215_, v___x_4221_);
v_i_4215_ = v___x_4222_;
v_b_4217_ = v___x_4220_;
goto _start;
}
else
{
return v_b_4217_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_4224_, lean_object* v_i_4225_, lean_object* v_stop_4226_, lean_object* v_b_4227_){
_start:
{
size_t v_i_boxed_4228_; size_t v_stop_boxed_4229_; lean_object* v_res_4230_; 
v_i_boxed_4228_ = lean_unbox_usize(v_i_4225_);
lean_dec(v_i_4225_);
v_stop_boxed_4229_ = lean_unbox_usize(v_stop_4226_);
lean_dec(v_stop_4226_);
v_res_4230_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_4224_, v_i_boxed_4228_, v_stop_boxed_4229_, v_b_4227_);
lean_dec_ref(v_as_4224_);
return v_res_4230_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; 
v___x_4231_ = lean_box(0);
v___x_4232_ = lean_unsigned_to_nat(16u);
v___x_4233_ = lean_mk_array(v___x_4232_, v___x_4231_);
return v___x_4233_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v_refsByIdAndRange_4236_; 
v___x_4234_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_4235_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_4236_, 0, v___x_4235_);
lean_ctor_set(v_refsByIdAndRange_4236_, 1, v___x_4234_);
return v_refsByIdAndRange_4236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_4238_, uint8_t v_allowSimultaneousBinderUse_4239_){
_start:
{
lean_object* v___x_4240_; lean_object* v_refsByIdAndRange_4241_; size_t v_sz_4242_; size_t v___x_4243_; lean_object* v___x_4244_; lean_object* v_buckets_4245_; lean_object* v___f_4246_; lean_object* v___y_4248_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4251_; lean_object* v___y_4260_; lean_object* v___y_4261_; lean_object* v___y_4262_; lean_object* v___y_4263_; lean_object* v___y_4266_; lean_object* v___x_4272_; lean_object* v___x_4273_; uint8_t v___x_4274_; 
v___x_4240_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4241_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_4242_ = lean_array_size(v_refs_4238_);
v___x_4243_ = ((size_t)0ULL);
v___x_4244_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_4239_, v_refs_4238_, v_sz_4242_, v___x_4243_, v_refsByIdAndRange_4241_);
v_buckets_4245_ = lean_ctor_get(v___x_4244_, 1);
lean_inc_ref(v_buckets_4245_);
lean_dec_ref(v___x_4244_);
v___f_4246_ = ((lean_object*)(l_Lean_Server_dedupReferences___closed__2));
v___x_4272_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4273_ = lean_array_get_size(v_buckets_4245_);
v___x_4274_ = lean_nat_dec_lt(v___x_4240_, v___x_4273_);
if (v___x_4274_ == 0)
{
lean_dec_ref(v_buckets_4245_);
v___y_4266_ = v___x_4272_;
goto v___jp_4265_;
}
else
{
size_t v___x_4275_; lean_object* v___x_4276_; 
v___x_4275_ = lean_usize_of_nat(v___x_4273_);
v___x_4276_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_4245_, v___x_4243_, v___x_4275_, v___x_4272_);
lean_dec_ref(v_buckets_4245_);
v___y_4266_ = v___x_4276_;
goto v___jp_4265_;
}
v___jp_4247_:
{
size_t v___x_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
v___x_4252_ = lean_usize_of_nat(v___y_4248_);
v___x_4253_ = lean_usize_to_nat(v___x_4252_);
v___x_4254_ = lean_nat_dec_eq(v___x_4253_, v___y_4248_);
lean_dec(v___x_4253_);
if (v___x_4254_ == 0)
{
lean_object* v___x_4255_; 
v___x_4255_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_4246_, v___y_4248_, v___y_4250_, v___y_4249_, v___y_4251_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_4251_);
lean_dec(v___y_4248_);
return v___x_4255_;
}
else
{
size_t v_lo_4256_; size_t v_hi_4257_; lean_object* v___x_4258_; 
lean_dec(v___y_4248_);
v_lo_4256_ = lean_usize_of_nat(v___y_4249_);
lean_dec(v___y_4249_);
v_hi_4257_ = lean_usize_of_nat(v___y_4251_);
lean_dec(v___y_4251_);
v___x_4258_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4250_, v_lo_4256_, v_hi_4257_, v_lo_4256_, v_lo_4256_);
return v___x_4258_;
}
}
v___jp_4259_:
{
uint8_t v___x_4264_; 
v___x_4264_ = lean_nat_dec_le(v___y_4263_, v___y_4262_);
if (v___x_4264_ == 0)
{
lean_dec(v___y_4262_);
lean_inc(v___y_4263_);
v___y_4248_ = v___y_4260_;
v___y_4249_ = v___y_4263_;
v___y_4250_ = v___y_4261_;
v___y_4251_ = v___y_4263_;
goto v___jp_4247_;
}
else
{
v___y_4248_ = v___y_4260_;
v___y_4249_ = v___y_4263_;
v___y_4250_ = v___y_4261_;
v___y_4251_ = v___y_4262_;
goto v___jp_4247_;
}
}
v___jp_4265_:
{
lean_object* v___x_4267_; uint8_t v___x_4268_; 
v___x_4267_ = lean_array_get_size(v___y_4266_);
v___x_4268_ = lean_nat_dec_eq(v___x_4267_, v___x_4240_);
if (v___x_4268_ == 0)
{
lean_object* v___x_4269_; lean_object* v___x_4270_; uint8_t v___x_4271_; 
v___x_4269_ = lean_unsigned_to_nat(1u);
v___x_4270_ = lean_nat_sub(v___x_4267_, v___x_4269_);
v___x_4271_ = lean_nat_dec_le(v___x_4240_, v___x_4270_);
if (v___x_4271_ == 0)
{
lean_inc(v___x_4270_);
v___y_4260_ = v___x_4267_;
v___y_4261_ = v___y_4266_;
v___y_4262_ = v___x_4270_;
v___y_4263_ = v___x_4270_;
goto v___jp_4259_;
}
else
{
v___y_4260_ = v___x_4267_;
v___y_4261_ = v___y_4266_;
v___y_4262_ = v___x_4270_;
v___y_4263_ = v___x_4240_;
goto v___jp_4259_;
}
}
else
{
return v___y_4266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_4277_, lean_object* v_allowSimultaneousBinderUse_4278_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4279_; lean_object* v_res_4280_; 
v_allowSimultaneousBinderUse_boxed_4279_ = lean_unbox(v_allowSimultaneousBinderUse_4278_);
v_res_4280_ = l_Lean_Server_dedupReferences(v_refs_4277_, v_allowSimultaneousBinderUse_boxed_4279_);
lean_dec_ref(v_refs_4277_);
return v_res_4280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_4281_, lean_object* v_as_4282_, size_t v_lo_4283_, size_t v_hi_4284_, size_t v_i_4285_, size_t v_k_4286_, lean_object* v_hli_4287_, lean_object* v_hik_4288_, lean_object* v_hkh_4289_, lean_object* v_hhn_4290_){
_start:
{
lean_object* v___x_4291_; 
v___x_4291_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_as_4282_, v_lo_4283_, v_hi_4284_, v_i_4285_, v_k_4286_);
return v___x_4291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_4292_, lean_object* v_as_4293_, lean_object* v_lo_4294_, lean_object* v_hi_4295_, lean_object* v_i_4296_, lean_object* v_k_4297_, lean_object* v_hli_4298_, lean_object* v_hik_4299_, lean_object* v_hkh_4300_, lean_object* v_hhn_4301_){
_start:
{
size_t v_lo_boxed_4302_; size_t v_hi_boxed_4303_; size_t v_i_boxed_4304_; size_t v_k_boxed_4305_; lean_object* v_res_4306_; 
v_lo_boxed_4302_ = lean_unbox_usize(v_lo_4294_);
lean_dec(v_lo_4294_);
v_hi_boxed_4303_ = lean_unbox_usize(v_hi_4295_);
lean_dec(v_hi_4295_);
v_i_boxed_4304_ = lean_unbox_usize(v_i_4296_);
lean_dec(v_i_4296_);
v_k_boxed_4305_ = lean_unbox_usize(v_k_4297_);
lean_dec(v_k_4297_);
v_res_4306_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_4292_, v_as_4293_, v_lo_boxed_4302_, v_hi_boxed_4303_, v_i_boxed_4304_, v_k_boxed_4305_, v_hli_4298_, v_hik_4299_, v_hkh_4300_, v_hhn_4301_);
lean_dec(v_n_4292_);
return v_res_4306_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1(lean_object* v_00_u03b2_4307_, lean_object* v_a_4308_, lean_object* v_x_4309_){
_start:
{
uint8_t v___x_4310_; 
v___x_4310_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___redArg(v_a_4308_, v_x_4309_);
return v___x_4310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1___boxed(lean_object* v_00_u03b2_4311_, lean_object* v_a_4312_, lean_object* v_x_4313_){
_start:
{
uint8_t v_res_4314_; lean_object* v_r_4315_; 
v_res_4314_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__1(v_00_u03b2_4311_, v_a_4312_, v_x_4313_);
lean_dec(v_x_4313_);
lean_dec_ref(v_a_4312_);
v_r_4315_ = lean_box(v_res_4314_);
return v_r_4315_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_4316_, lean_object* v_data_4317_){
_start:
{
lean_object* v___x_4318_; 
v___x_4318_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_data_4317_);
return v___x_4318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_4319_, lean_object* v_i_4320_, lean_object* v_source_4321_, lean_object* v_target_4322_){
_start:
{
lean_object* v___x_4323_; 
v___x_4323_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4___redArg(v_i_4320_, v_source_4321_, v_target_4322_);
return v___x_4323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_4324_, lean_object* v_x_4325_, lean_object* v_x_4326_){
_start:
{
lean_object* v___x_4327_; 
v___x_4327_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__4_spec__8___redArg(v_x_4325_, v_x_4326_);
return v___x_4327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_4328_, size_t v_i_4329_, size_t v_stop_4330_, lean_object* v_b_4331_){
_start:
{
uint8_t v___x_4332_; 
v___x_4332_ = lean_usize_dec_eq(v_i_4329_, v_stop_4330_);
if (v___x_4332_ == 0)
{
lean_object* v___x_4333_; lean_object* v___x_4334_; size_t v___x_4335_; size_t v___x_4336_; 
v___x_4333_ = lean_array_uget_borrowed(v_as_4328_, v_i_4329_);
lean_inc(v___x_4333_);
v___x_4334_ = l_Lean_Server_ModuleRefs_addRef(v_b_4331_, v___x_4333_);
v___x_4335_ = ((size_t)1ULL);
v___x_4336_ = lean_usize_add(v_i_4329_, v___x_4335_);
v_i_4329_ = v___x_4336_;
v_b_4331_ = v___x_4334_;
goto _start;
}
else
{
return v_b_4331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_4338_, lean_object* v_i_4339_, lean_object* v_stop_4340_, lean_object* v_b_4341_){
_start:
{
size_t v_i_boxed_4342_; size_t v_stop_boxed_4343_; lean_object* v_res_4344_; 
v_i_boxed_4342_ = lean_unbox_usize(v_i_4339_);
lean_dec(v_i_4339_);
v_stop_boxed_4343_ = lean_unbox_usize(v_stop_4340_);
lean_dec(v_stop_4340_);
v_res_4344_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_4338_, v_i_boxed_4342_, v_stop_boxed_4343_, v_b_4341_);
lean_dec_ref(v_as_4338_);
return v_res_4344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_4345_, size_t v_i_4346_, size_t v_stop_4347_, lean_object* v_b_4348_){
_start:
{
lean_object* v___y_4350_; uint8_t v___x_4354_; 
v___x_4354_ = lean_usize_dec_eq(v_i_4346_, v_stop_4347_);
if (v___x_4354_ == 0)
{
lean_object* v___x_4355_; lean_object* v_ident_4356_; 
v___x_4355_ = lean_array_uget_borrowed(v_as_4345_, v_i_4346_);
v_ident_4356_ = lean_ctor_get(v___x_4355_, 0);
if (lean_ptr_tag(v_ident_4356_) == 1)
{
v___y_4350_ = v_b_4348_;
goto v___jp_4349_;
}
else
{
lean_object* v___x_4357_; 
lean_inc(v___x_4355_);
v___x_4357_ = lean_array_push(v_b_4348_, v___x_4355_);
v___y_4350_ = v___x_4357_;
goto v___jp_4349_;
}
}
else
{
return v_b_4348_;
}
v___jp_4349_:
{
size_t v___x_4351_; size_t v___x_4352_; 
v___x_4351_ = ((size_t)1ULL);
v___x_4352_ = lean_usize_add(v_i_4346_, v___x_4351_);
v_i_4346_ = v___x_4352_;
v_b_4348_ = v___y_4350_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_4358_, lean_object* v_i_4359_, lean_object* v_stop_4360_, lean_object* v_b_4361_){
_start:
{
size_t v_i_boxed_4362_; size_t v_stop_boxed_4363_; lean_object* v_res_4364_; 
v_i_boxed_4362_ = lean_unbox_usize(v_i_4359_);
lean_dec(v_i_4359_);
v_stop_boxed_4363_ = lean_unbox_usize(v_stop_4360_);
lean_dec(v_stop_4360_);
v_res_4364_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_4358_, v_i_boxed_4362_, v_stop_boxed_4363_, v_b_4361_);
lean_dec_ref(v_as_4358_);
return v_res_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_4365_, lean_object* v_trees_4366_, uint8_t v_localVars_4367_, uint8_t v_allowSimultaneousBinderUse_4368_){
_start:
{
lean_object* v_refs_4370_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v_refs_4380_; 
v___x_4378_ = l_Lean_Server_findReferences(v_text_4365_, v_trees_4366_);
v___x_4379_ = l_Lean_Server_combineIdents(v_trees_4366_, v___x_4378_);
lean_dec_ref(v___x_4378_);
v_refs_4380_ = l_Lean_Server_dedupReferences(v___x_4379_, v_allowSimultaneousBinderUse_4368_);
lean_dec_ref(v___x_4379_);
if (v_localVars_4367_ == 0)
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; uint8_t v___x_4384_; 
v___x_4381_ = lean_unsigned_to_nat(0u);
v___x_4382_ = lean_array_get_size(v_refs_4380_);
v___x_4383_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4384_ = lean_nat_dec_lt(v___x_4381_, v___x_4382_);
if (v___x_4384_ == 0)
{
lean_dec_ref(v_refs_4380_);
v_refs_4370_ = v___x_4383_;
goto v___jp_4369_;
}
else
{
size_t v___x_4385_; size_t v___x_4386_; lean_object* v___x_4387_; 
v___x_4385_ = ((size_t)0ULL);
v___x_4386_ = lean_usize_of_nat(v___x_4382_);
v___x_4387_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_4380_, v___x_4385_, v___x_4386_, v___x_4383_);
lean_dec_ref(v_refs_4380_);
v_refs_4370_ = v___x_4387_;
goto v___jp_4369_;
}
}
else
{
v_refs_4370_ = v_refs_4380_;
goto v___jp_4369_;
}
v___jp_4369_:
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4371_ = lean_box(1);
v___x_4372_ = lean_unsigned_to_nat(0u);
v___x_4373_ = lean_array_get_size(v_refs_4370_);
v___x_4374_ = lean_nat_dec_lt(v___x_4372_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_dec_ref(v_refs_4370_);
return v___x_4371_;
}
else
{
size_t v___x_4375_; size_t v___x_4376_; lean_object* v___x_4377_; 
v___x_4375_ = ((size_t)0ULL);
v___x_4376_ = lean_usize_of_nat(v___x_4373_);
v___x_4377_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_4370_, v___x_4375_, v___x_4376_, v___x_4371_);
lean_dec_ref(v_refs_4370_);
return v___x_4377_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_4388_, lean_object* v_trees_4389_, lean_object* v_localVars_4390_, lean_object* v_allowSimultaneousBinderUse_4391_){
_start:
{
uint8_t v_localVars_boxed_4392_; uint8_t v_allowSimultaneousBinderUse_boxed_4393_; lean_object* v_res_4394_; 
v_localVars_boxed_4392_ = lean_unbox(v_localVars_4390_);
v_allowSimultaneousBinderUse_boxed_4393_ = lean_unbox(v_allowSimultaneousBinderUse_4391_);
v_res_4394_ = l_Lean_Server_findModuleRefs(v_text_4388_, v_trees_4389_, v_localVars_boxed_4392_, v_allowSimultaneousBinderUse_boxed_4393_);
lean_dec_ref(v_trees_4389_);
return v_res_4394_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_4402_, uint8_t v_a_4403_){
_start:
{
switch(v_a_4402_)
{
case 0:
{
if (v_a_4403_ == 1)
{
uint8_t v___x_4404_; 
v___x_4404_ = 2;
return v___x_4404_;
}
else
{
return v_a_4403_;
}
}
case 1:
{
if (v_a_4403_ == 0)
{
uint8_t v___x_4405_; 
v___x_4405_ = 2;
return v___x_4405_;
}
else
{
return v_a_4403_;
}
}
case 2:
{
return v_a_4402_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_4406_, lean_object* v_a_4407_){
_start:
{
uint8_t v_a_46__boxed_4408_; uint8_t v_a_47__boxed_4409_; uint8_t v_res_4410_; lean_object* v_r_4411_; 
v_a_46__boxed_4408_ = lean_unbox(v_a_4406_);
v_a_47__boxed_4409_ = lean_unbox(v_a_4407_);
v_res_4410_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_4408_, v_a_47__boxed_4409_);
v_r_4411_ = lean_box(v_res_4410_);
return v_r_4411_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_4412_, lean_object* v_identicalImports_4413_, lean_object* v_a_4414_, lean_object* v_b_4415_){
_start:
{
uint8_t v___x_4416_; 
v___x_4416_ = lean_nat_dec_lt(v_a_4414_, v_upperBound_4412_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; 
lean_dec(v_a_4414_);
v___x_4417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4417_, 0, v_b_4415_);
return v___x_4417_;
}
else
{
lean_object* v_module_4418_; lean_object* v_uri_4419_; uint8_t v_isAll_4420_; uint8_t v_isPrivate_4421_; uint8_t v_metaKind_4422_; lean_object* v___x_4423_; lean_object* v_module_4424_; lean_object* v_uri_4425_; uint8_t v_isAll_4426_; uint8_t v_isPrivate_4427_; uint8_t v_metaKind_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4448_; 
v_module_4418_ = lean_ctor_get(v_b_4415_, 0);
lean_inc(v_module_4418_);
v_uri_4419_ = lean_ctor_get(v_b_4415_, 1);
lean_inc_ref(v_uri_4419_);
v_isAll_4420_ = lean_ctor_get_uint8(v_b_4415_, sizeof(void*)*2);
v_isPrivate_4421_ = lean_ctor_get_uint8(v_b_4415_, sizeof(void*)*2 + 1);
v_metaKind_4422_ = lean_ctor_get_uint8(v_b_4415_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_4415_);
v___x_4423_ = lean_array_fget(v_identicalImports_4413_, v_a_4414_);
v_module_4424_ = lean_ctor_get(v___x_4423_, 0);
v_uri_4425_ = lean_ctor_get(v___x_4423_, 1);
v_isAll_4426_ = lean_ctor_get_uint8(v___x_4423_, sizeof(void*)*2);
v_isPrivate_4427_ = lean_ctor_get_uint8(v___x_4423_, sizeof(void*)*2 + 1);
v_metaKind_4428_ = lean_ctor_get_uint8(v___x_4423_, sizeof(void*)*2 + 2);
v_isSharedCheck_4448_ = !lean_is_exclusive(v___x_4423_);
if (v_isSharedCheck_4448_ == 0)
{
v___x_4430_ = v___x_4423_;
v_isShared_4431_ = v_isSharedCheck_4448_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_uri_4425_);
lean_inc(v_module_4424_);
lean_dec(v___x_4423_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4448_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
uint8_t v___y_4433_; uint8_t v___y_4434_; uint8_t v___y_4443_; uint8_t v___x_4444_; 
v___x_4444_ = lean_name_eq(v_module_4418_, v_module_4424_);
lean_dec(v_module_4424_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; 
lean_del_object(v___x_4430_);
lean_dec_ref(v_uri_4425_);
lean_dec_ref(v_uri_4419_);
lean_dec(v_module_4418_);
lean_dec(v_a_4414_);
v___x_4445_ = lean_box(0);
return v___x_4445_;
}
else
{
uint8_t v___x_4446_; 
v___x_4446_ = lean_string_dec_eq(v_uri_4419_, v_uri_4425_);
lean_dec_ref(v_uri_4425_);
if (v___x_4446_ == 0)
{
lean_object* v___x_4447_; 
lean_del_object(v___x_4430_);
lean_dec_ref(v_uri_4419_);
lean_dec(v_module_4418_);
lean_dec(v_a_4414_);
v___x_4447_ = lean_box(0);
return v___x_4447_;
}
else
{
if (v_isAll_4420_ == 0)
{
v___y_4443_ = v_isAll_4426_;
goto v___jp_4442_;
}
else
{
v___y_4443_ = v___x_4416_;
goto v___jp_4442_;
}
}
}
v___jp_4432_:
{
uint8_t v___x_4435_; lean_object* v___x_4437_; 
v___x_4435_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_4422_, v_metaKind_4428_);
if (v_isShared_4431_ == 0)
{
lean_ctor_set(v___x_4430_, 1, v_uri_4419_);
lean_ctor_set(v___x_4430_, 0, v_module_4418_);
v___x_4437_ = v___x_4430_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4441_; 
v_reuseFailAlloc_4441_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4441_, 0, v_module_4418_);
lean_ctor_set(v_reuseFailAlloc_4441_, 1, v_uri_4419_);
v___x_4437_ = v_reuseFailAlloc_4441_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
lean_object* v___x_4438_; lean_object* v___x_4439_; 
lean_ctor_set_uint8(v___x_4437_, sizeof(void*)*2, v___y_4433_);
lean_ctor_set_uint8(v___x_4437_, sizeof(void*)*2 + 1, v___y_4434_);
lean_ctor_set_uint8(v___x_4437_, sizeof(void*)*2 + 2, v___x_4435_);
v___x_4438_ = lean_unsigned_to_nat(1u);
v___x_4439_ = lean_nat_add(v_a_4414_, v___x_4438_);
lean_dec(v_a_4414_);
v_a_4414_ = v___x_4439_;
v_b_4415_ = v___x_4437_;
goto _start;
}
}
v___jp_4442_:
{
if (v_isPrivate_4421_ == 0)
{
v___y_4433_ = v___y_4443_;
v___y_4434_ = v_isPrivate_4421_;
goto v___jp_4432_;
}
else
{
v___y_4433_ = v___y_4443_;
v___y_4434_ = v_isPrivate_4427_;
goto v___jp_4432_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_4449_, lean_object* v_identicalImports_4450_, lean_object* v_a_4451_, lean_object* v_b_4452_){
_start:
{
lean_object* v_res_4453_; 
v_res_4453_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4449_, v_identicalImports_4450_, v_a_4451_, v_b_4452_);
lean_dec_ref(v_identicalImports_4450_);
lean_dec(v_upperBound_4449_);
return v_res_4453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_4454_){
_start:
{
lean_object* v___x_4455_; lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4455_ = lean_unsigned_to_nat(0u);
v___x_4456_ = lean_array_get_size(v_identicalImports_4454_);
v___x_4457_ = lean_nat_dec_lt(v___x_4455_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; 
v___x_4458_ = lean_box(0);
return v___x_4458_;
}
else
{
lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; 
v___x_4459_ = lean_unsigned_to_nat(1u);
v___x_4460_ = lean_array_fget_borrowed(v_identicalImports_4454_, v___x_4455_);
lean_inc(v___x_4460_);
v___x_4461_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_4456_, v_identicalImports_4454_, v___x_4459_, v___x_4460_);
return v___x_4461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_4462_){
_start:
{
lean_object* v_res_4463_; 
v_res_4463_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_4462_);
lean_dec_ref(v_identicalImports_4462_);
return v_res_4463_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_4464_, lean_object* v_identicalImports_4465_, lean_object* v_inst_4466_, lean_object* v_R_4467_, lean_object* v_a_4468_, lean_object* v_b_4469_, lean_object* v_c_4470_){
_start:
{
lean_object* v___x_4471_; 
v___x_4471_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4464_, v_identicalImports_4465_, v_a_4468_, v_b_4469_);
return v___x_4471_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_4472_, lean_object* v_identicalImports_4473_, lean_object* v_inst_4474_, lean_object* v_R_4475_, lean_object* v_a_4476_, lean_object* v_b_4477_, lean_object* v_c_4478_){
_start:
{
lean_object* v_res_4479_; 
v_res_4479_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_4472_, v_identicalImports_4473_, v_inst_4474_, v_R_4475_, v_a_4476_, v_b_4477_, v_c_4478_);
lean_dec_ref(v_identicalImports_4473_);
lean_dec(v_upperBound_4472_);
return v_res_4479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_4486_){
_start:
{
lean_object* v_module_4487_; 
v_module_4487_ = lean_ctor_get(v_x_4486_, 0);
lean_inc(v_module_4487_);
return v_module_4487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_4488_){
_start:
{
lean_object* v_res_4489_; 
v_res_4489_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_4488_);
lean_dec_ref(v_x_4488_);
return v_res_4489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_4490_, lean_object* v_x_4491_){
_start:
{
if (!lean_is_scalar(v_x_4491_))
{
lean_object* v_key_4492_; lean_object* v_value_4493_; lean_object* v_tail_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; 
v_key_4492_ = lean_ctor_get(v_x_4491_, 0);
v_value_4493_ = lean_ctor_get(v_x_4491_, 1);
v_tail_4494_ = lean_ctor_get(v_x_4491_, 2);
lean_inc(v_value_4493_);
lean_inc(v_key_4492_);
v___x_4495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4495_, 0, v_key_4492_);
lean_ctor_set(v___x_4495_, 1, v_value_4493_);
v___x_4496_ = lean_array_push(v_x_4490_, v___x_4495_);
v_x_4490_ = v___x_4496_;
v_x_4491_ = v_tail_4494_;
goto _start;
}
else
{
return v_x_4490_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_4498_, lean_object* v_x_4499_){
_start:
{
lean_object* v_res_4500_; 
v_res_4500_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_4498_, v_x_4499_);
lean_dec(v_x_4499_);
return v_res_4500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_4501_, size_t v_i_4502_, size_t v_stop_4503_, lean_object* v_b_4504_){
_start:
{
uint8_t v___x_4505_; 
v___x_4505_ = lean_usize_dec_eq(v_i_4502_, v_stop_4503_);
if (v___x_4505_ == 0)
{
lean_object* v___x_4506_; lean_object* v___x_4507_; size_t v___x_4508_; size_t v___x_4509_; 
v___x_4506_ = lean_array_uget_borrowed(v_as_4501_, v_i_4502_);
v___x_4507_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_4504_, v___x_4506_);
v___x_4508_ = ((size_t)1ULL);
v___x_4509_ = lean_usize_add(v_i_4502_, v___x_4508_);
v_i_4502_ = v___x_4509_;
v_b_4504_ = v___x_4507_;
goto _start;
}
else
{
return v_b_4504_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_4511_, lean_object* v_i_4512_, lean_object* v_stop_4513_, lean_object* v_b_4514_){
_start:
{
size_t v_i_boxed_4515_; size_t v_stop_boxed_4516_; lean_object* v_res_4517_; 
v_i_boxed_4515_ = lean_unbox_usize(v_i_4512_);
lean_dec(v_i_4512_);
v_stop_boxed_4516_ = lean_unbox_usize(v_stop_4513_);
lean_dec(v_stop_4513_);
v_res_4517_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_4511_, v_i_boxed_4515_, v_stop_boxed_4516_, v_b_4514_);
lean_dec_ref(v_as_4511_);
return v_res_4517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_4518_, size_t v_i_4519_, size_t v_stop_4520_, lean_object* v_b_4521_){
_start:
{
lean_object* v_a_4524_; uint8_t v___x_4529_; 
v___x_4529_ = lean_usize_dec_eq(v_i_4519_, v_stop_4520_);
if (v___x_4529_ == 0)
{
lean_object* v___x_4530_; lean_object* v_module_4531_; uint8_t v_isPrivate_4532_; uint8_t v_isAll_4533_; uint8_t v_isMeta_4534_; lean_object* v_module_4535_; lean_object* v___y_4536_; uint8_t v___y_4537_; 
v___x_4530_ = lean_array_uget_borrowed(v_as_4518_, v_i_4519_);
v_module_4531_ = lean_ctor_get(v___x_4530_, 0);
v_isPrivate_4532_ = lean_ctor_get_uint8(v___x_4530_, sizeof(void*)*1);
v_isAll_4533_ = lean_ctor_get_uint8(v___x_4530_, sizeof(void*)*1 + 1);
v_isMeta_4534_ = lean_ctor_get_uint8(v___x_4530_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_4531_);
v_module_4535_ = l_String_toName(v_module_4531_);
lean_inc(v_module_4535_);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_module_4535_);
v___y_4536_ = _res.v0;
v___y_4537_ = _res.v1;
}
if (v___y_4537_ == 0)
{
if (lean_obj_tag(v___y_4536_) == 1)
{
lean_object* v_val_4538_; uint8_t v___y_4540_; 
v_val_4538_ = lean_ctor_get(v___y_4536_, 0);
lean_inc(v_val_4538_);
lean_dec_ref_known(v___y_4536_, 1);
if (v_isMeta_4534_ == 0)
{
uint8_t v___x_4543_; 
v___x_4543_ = 0;
v___y_4540_ = v___x_4543_;
goto v___jp_4539_;
}
else
{
uint8_t v___x_4544_; 
v___x_4544_ = 1;
v___y_4540_ = v___x_4544_;
goto v___jp_4539_;
}
v___jp_4539_:
{
lean_object* v___x_4541_; lean_object* v___x_4542_; 
v___x_4541_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4541_, 0, v_module_4535_);
lean_ctor_set(v___x_4541_, 1, v_val_4538_);
lean_ctor_set_uint8(v___x_4541_, sizeof(void*)*2, v_isAll_4533_);
lean_ctor_set_uint8(v___x_4541_, sizeof(void*)*2 + 1, v_isPrivate_4532_);
lean_ctor_set_uint8(v___x_4541_, sizeof(void*)*2 + 2, v___y_4540_);
v___x_4542_ = lean_array_push(v_b_4521_, v___x_4541_);
v_a_4524_ = v___x_4542_;
goto v___jp_4523_;
}
}
else
{
lean_dec(v___y_4536_);
lean_dec(v_module_4535_);
v_a_4524_ = v_b_4521_;
goto v___jp_4523_;
}
}
else
{
uint8_t v_tag_4545_; 
lean_dec(v_module_4535_);
lean_dec_ref(v_b_4521_);
v_tag_4545_ = 1;
struct lean_results_1 _res = {v___y_4536_, v_tag_4545_};
return _res;
}
}
else
{
uint8_t v_tag_4546_; 
v_tag_4546_ = 0;
struct lean_results_1 _res = {v_b_4521_, v_tag_4546_};
return _res;
}
v___jp_4523_:
{
size_t v___x_4525_; size_t v___x_4526_; 
v___x_4525_ = ((size_t)1ULL);
v___x_4526_ = lean_usize_add(v_i_4519_, v___x_4525_);
v_i_4519_ = v___x_4526_;
v_b_4521_ = v_a_4524_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_4547_, lean_object* v_i_4548_, lean_object* v_stop_4549_, lean_object* v_b_4550_, lean_object* v___y_4551_){
_start:
{
size_t v_i_boxed_4552_; size_t v_stop_boxed_4553_; lean_object* v_res_4554_; 
v_i_boxed_4552_ = lean_unbox_usize(v_i_4548_);
lean_dec(v_i_4548_);
v_stop_boxed_4553_ = lean_unbox_usize(v_stop_4549_);
lean_dec(v_stop_4549_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4547_, v_i_boxed_4552_, v_stop_boxed_4553_, v_b_4550_);
v_res_4554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4554_, 0, _res.v0);
}
lean_dec_ref(v_as_4547_);
return v_res_4554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_4555_, lean_object* v_start_4556_, lean_object* v_stop_4557_){
_start:
{
lean_object* v___x_4559_; uint8_t v___x_4560_; 
v___x_4559_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_4560_ = lean_nat_dec_lt(v_start_4556_, v_stop_4557_);
if (v___x_4560_ == 0)
{
uint8_t v_tag_4561_; 
v_tag_4561_ = 0;
struct lean_results_1 _res = {v___x_4559_, v_tag_4561_};
return _res;
}
else
{
lean_object* v___x_4562_; uint8_t v___x_4563_; 
v___x_4562_ = lean_array_get_size(v_as_4555_);
v___x_4563_ = lean_nat_dec_le(v_stop_4557_, v___x_4562_);
if (v___x_4563_ == 0)
{
uint8_t v___x_4564_; 
v___x_4564_ = lean_nat_dec_lt(v_start_4556_, v___x_4562_);
if (v___x_4564_ == 0)
{
uint8_t v_tag_4565_; 
v_tag_4565_ = 0;
struct lean_results_1 _res = {v___x_4559_, v_tag_4565_};
return _res;
}
else
{
size_t v___x_4566_; size_t v___x_4567_; 
v___x_4566_ = lean_usize_of_nat(v_start_4556_);
v___x_4567_ = lean_usize_of_nat(v___x_4562_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4555_, v___x_4566_, v___x_4567_, v___x_4559_);
}
}
else
{
size_t v___x_4570_; size_t v___x_4571_; 
v___x_4570_ = lean_usize_of_nat(v_start_4556_);
v___x_4571_ = lean_usize_of_nat(v_stop_4557_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4555_, v___x_4570_, v___x_4571_, v___x_4559_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_4574_, lean_object* v_start_4575_, lean_object* v_stop_4576_, lean_object* v___y_4577_){
_start:
{
lean_object* v_res_4578_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_4574_, v_start_4575_, v_stop_4576_);
v_res_4578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4578_, 0, _res.v0);
}
lean_dec(v_stop_4576_);
lean_dec(v_start_4575_);
lean_dec_ref(v_as_4574_);
return v_res_4578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_4579_, lean_object* v_v_4580_, lean_object* v_t_4581_){
_start:
{
if (!lean_is_scalar(v_t_4581_))
{
lean_object* v_size_4582_; lean_object* v_k_4583_; lean_object* v_v_4584_; lean_object* v_l_4585_; lean_object* v_r_4586_; lean_object* v___x_4588_; uint8_t v_isShared_4589_; uint8_t v_isSharedCheck_4848_; 
v_size_4582_ = lean_ctor_get(v_t_4581_, 0);
v_k_4583_ = lean_ctor_get(v_t_4581_, 1);
v_v_4584_ = lean_ctor_get(v_t_4581_, 2);
v_l_4585_ = lean_ctor_get(v_t_4581_, 3);
v_r_4586_ = lean_ctor_get(v_t_4581_, 4);
v_isSharedCheck_4848_ = !lean_is_exclusive(v_t_4581_);
if (v_isSharedCheck_4848_ == 0)
{
v___x_4588_ = v_t_4581_;
v_isShared_4589_ = v_isSharedCheck_4848_;
goto v_resetjp_4587_;
}
else
{
lean_inc(v_r_4586_);
lean_inc(v_l_4585_);
lean_inc(v_v_4584_);
lean_inc(v_k_4583_);
lean_inc(v_size_4582_);
lean_dec(v_t_4581_);
v___x_4588_ = lean_box(0);
v_isShared_4589_ = v_isSharedCheck_4848_;
goto v_resetjp_4587_;
}
v_resetjp_4587_:
{
uint8_t v___x_4590_; 
v___x_4590_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4579_, v_k_4583_);
switch(v___x_4590_)
{
case 0:
{
lean_object* v_impl_4591_; lean_object* v___x_4592_; 
lean_dec(v_size_4582_);
v_impl_4591_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4579_, v_v_4580_, v_l_4585_);
v___x_4592_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4586_))
{
lean_object* v_size_4593_; lean_object* v_size_4594_; lean_object* v_k_4595_; lean_object* v_v_4596_; lean_object* v_l_4597_; lean_object* v_r_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; uint8_t v___x_4601_; 
v_size_4593_ = lean_ctor_get(v_r_4586_, 0);
v_size_4594_ = lean_ctor_get(v_impl_4591_, 0);
v_k_4595_ = lean_ctor_get(v_impl_4591_, 1);
v_v_4596_ = lean_ctor_get(v_impl_4591_, 2);
v_l_4597_ = lean_ctor_get(v_impl_4591_, 3);
v_r_4598_ = lean_ctor_get(v_impl_4591_, 4);
lean_inc(v_r_4598_);
v___x_4599_ = lean_unsigned_to_nat(3u);
v___x_4600_ = lean_nat_mul(v___x_4599_, v_size_4593_);
v___x_4601_ = lean_nat_dec_lt(v___x_4600_, v_size_4594_);
lean_dec(v___x_4600_);
if (v___x_4601_ == 0)
{
lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4605_; 
lean_dec(v_r_4598_);
v___x_4602_ = lean_nat_add(v___x_4592_, v_size_4594_);
v___x_4603_ = lean_nat_add(v___x_4602_, v_size_4593_);
lean_dec(v___x_4602_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 3, v_impl_4591_);
lean_ctor_set(v___x_4588_, 0, v___x_4603_);
v___x_4605_ = v___x_4588_;
goto v_reusejp_4604_;
}
else
{
lean_object* v_reuseFailAlloc_4606_; 
v_reuseFailAlloc_4606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4606_, 0, v___x_4603_);
lean_ctor_set(v_reuseFailAlloc_4606_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4606_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4606_, 3, v_impl_4591_);
lean_ctor_set(v_reuseFailAlloc_4606_, 4, v_r_4586_);
v___x_4605_ = v_reuseFailAlloc_4606_;
goto v_reusejp_4604_;
}
v_reusejp_4604_:
{
return v___x_4605_;
}
}
else
{
lean_object* v___x_4608_; uint8_t v_isShared_4609_; uint8_t v_isSharedCheck_4663_; 
lean_inc(v_l_4597_);
lean_inc(v_v_4596_);
lean_inc(v_k_4595_);
lean_inc(v_size_4594_);
v_isSharedCheck_4663_ = !lean_is_exclusive(v_impl_4591_);
if (v_isSharedCheck_4663_ == 0)
{
lean_object* v_unused_4664_; lean_object* v_unused_4665_; lean_object* v_unused_4666_; lean_object* v_unused_4667_; lean_object* v_unused_4668_; 
v_unused_4664_ = lean_ctor_get(v_impl_4591_, 4);
lean_dec(v_unused_4664_);
v_unused_4665_ = lean_ctor_get(v_impl_4591_, 3);
lean_dec(v_unused_4665_);
v_unused_4666_ = lean_ctor_get(v_impl_4591_, 2);
lean_dec(v_unused_4666_);
v_unused_4667_ = lean_ctor_get(v_impl_4591_, 1);
lean_dec(v_unused_4667_);
v_unused_4668_ = lean_ctor_get(v_impl_4591_, 0);
lean_dec(v_unused_4668_);
v___x_4608_ = v_impl_4591_;
v_isShared_4609_ = v_isSharedCheck_4663_;
goto v_resetjp_4607_;
}
else
{
lean_dec(v_impl_4591_);
v___x_4608_ = lean_box(0);
v_isShared_4609_ = v_isSharedCheck_4663_;
goto v_resetjp_4607_;
}
v_resetjp_4607_:
{
lean_object* v_size_4610_; lean_object* v_size_4611_; lean_object* v_k_4612_; lean_object* v_v_4613_; lean_object* v_l_4614_; lean_object* v_r_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; uint8_t v___x_4618_; 
v_size_4610_ = lean_ctor_get(v_l_4597_, 0);
v_size_4611_ = lean_ctor_get(v_r_4598_, 0);
v_k_4612_ = lean_ctor_get(v_r_4598_, 1);
v_v_4613_ = lean_ctor_get(v_r_4598_, 2);
v_l_4614_ = lean_ctor_get(v_r_4598_, 3);
v_r_4615_ = lean_ctor_get(v_r_4598_, 4);
v___x_4616_ = lean_unsigned_to_nat(2u);
v___x_4617_ = lean_nat_mul(v___x_4616_, v_size_4610_);
v___x_4618_ = lean_nat_dec_lt(v_size_4611_, v___x_4617_);
lean_dec(v___x_4617_);
if (v___x_4618_ == 0)
{
lean_object* v___x_4620_; uint8_t v_isShared_4621_; uint8_t v_isSharedCheck_4647_; 
lean_inc(v_r_4615_);
lean_inc(v_l_4614_);
lean_inc(v_v_4613_);
lean_inc(v_k_4612_);
v_isSharedCheck_4647_ = !lean_is_exclusive(v_r_4598_);
if (v_isSharedCheck_4647_ == 0)
{
lean_object* v_unused_4648_; lean_object* v_unused_4649_; lean_object* v_unused_4650_; lean_object* v_unused_4651_; lean_object* v_unused_4652_; 
v_unused_4648_ = lean_ctor_get(v_r_4598_, 4);
lean_dec(v_unused_4648_);
v_unused_4649_ = lean_ctor_get(v_r_4598_, 3);
lean_dec(v_unused_4649_);
v_unused_4650_ = lean_ctor_get(v_r_4598_, 2);
lean_dec(v_unused_4650_);
v_unused_4651_ = lean_ctor_get(v_r_4598_, 1);
lean_dec(v_unused_4651_);
v_unused_4652_ = lean_ctor_get(v_r_4598_, 0);
lean_dec(v_unused_4652_);
v___x_4620_ = v_r_4598_;
v_isShared_4621_ = v_isSharedCheck_4647_;
goto v_resetjp_4619_;
}
else
{
lean_dec(v_r_4598_);
v___x_4620_ = lean_box(0);
v_isShared_4621_ = v_isSharedCheck_4647_;
goto v_resetjp_4619_;
}
v_resetjp_4619_:
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___y_4625_; lean_object* v___y_4626_; lean_object* v___y_4627_; lean_object* v___x_4635_; lean_object* v___y_4637_; 
v___x_4622_ = lean_nat_add(v___x_4592_, v_size_4594_);
lean_dec(v_size_4594_);
v___x_4623_ = lean_nat_add(v___x_4622_, v_size_4593_);
lean_dec(v___x_4622_);
v___x_4635_ = lean_nat_add(v___x_4592_, v_size_4610_);
if (!lean_is_scalar(v_l_4614_))
{
lean_object* v_size_4645_; 
v_size_4645_ = lean_ctor_get(v_l_4614_, 0);
lean_inc(v_size_4645_);
v___y_4637_ = v_size_4645_;
goto v___jp_4636_;
}
else
{
lean_object* v___x_4646_; 
v___x_4646_ = lean_unsigned_to_nat(0u);
v___y_4637_ = v___x_4646_;
goto v___jp_4636_;
}
v___jp_4624_:
{
lean_object* v___x_4628_; lean_object* v___x_4630_; 
v___x_4628_ = lean_nat_add(v___y_4625_, v___y_4627_);
lean_dec(v___y_4627_);
lean_dec(v___y_4625_);
if (v_isShared_4621_ == 0)
{
lean_ctor_set(v___x_4620_, 4, v_r_4586_);
lean_ctor_set(v___x_4620_, 3, v_r_4615_);
lean_ctor_set(v___x_4620_, 2, v_v_4584_);
lean_ctor_set(v___x_4620_, 1, v_k_4583_);
lean_ctor_set(v___x_4620_, 0, v___x_4628_);
v___x_4630_ = v___x_4620_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v___x_4628_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4634_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4634_, 3, v_r_4615_);
lean_ctor_set(v_reuseFailAlloc_4634_, 4, v_r_4586_);
v___x_4630_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
lean_object* v___x_4632_; 
if (v_isShared_4609_ == 0)
{
lean_ctor_set(v___x_4608_, 4, v___x_4630_);
lean_ctor_set(v___x_4608_, 3, v___y_4626_);
lean_ctor_set(v___x_4608_, 2, v_v_4613_);
lean_ctor_set(v___x_4608_, 1, v_k_4612_);
lean_ctor_set(v___x_4608_, 0, v___x_4623_);
v___x_4632_ = v___x_4608_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4633_; 
v_reuseFailAlloc_4633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4633_, 0, v___x_4623_);
lean_ctor_set(v_reuseFailAlloc_4633_, 1, v_k_4612_);
lean_ctor_set(v_reuseFailAlloc_4633_, 2, v_v_4613_);
lean_ctor_set(v_reuseFailAlloc_4633_, 3, v___y_4626_);
lean_ctor_set(v_reuseFailAlloc_4633_, 4, v___x_4630_);
v___x_4632_ = v_reuseFailAlloc_4633_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
return v___x_4632_;
}
}
}
v___jp_4636_:
{
lean_object* v___x_4638_; lean_object* v___x_4640_; 
v___x_4638_ = lean_nat_add(v___x_4635_, v___y_4637_);
lean_dec(v___y_4637_);
lean_dec(v___x_4635_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_l_4614_);
lean_ctor_set(v___x_4588_, 3, v_l_4597_);
lean_ctor_set(v___x_4588_, 2, v_v_4596_);
lean_ctor_set(v___x_4588_, 1, v_k_4595_);
lean_ctor_set(v___x_4588_, 0, v___x_4638_);
v___x_4640_ = v___x_4588_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4644_; 
v_reuseFailAlloc_4644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4644_, 0, v___x_4638_);
lean_ctor_set(v_reuseFailAlloc_4644_, 1, v_k_4595_);
lean_ctor_set(v_reuseFailAlloc_4644_, 2, v_v_4596_);
lean_ctor_set(v_reuseFailAlloc_4644_, 3, v_l_4597_);
lean_ctor_set(v_reuseFailAlloc_4644_, 4, v_l_4614_);
v___x_4640_ = v_reuseFailAlloc_4644_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
lean_object* v___x_4641_; 
v___x_4641_ = lean_nat_add(v___x_4592_, v_size_4593_);
if (!lean_is_scalar(v_r_4615_))
{
lean_object* v_size_4642_; 
v_size_4642_ = lean_ctor_get(v_r_4615_, 0);
lean_inc(v_size_4642_);
v___y_4625_ = v___x_4641_;
v___y_4626_ = v___x_4640_;
v___y_4627_ = v_size_4642_;
goto v___jp_4624_;
}
else
{
lean_object* v___x_4643_; 
v___x_4643_ = lean_unsigned_to_nat(0u);
v___y_4625_ = v___x_4641_;
v___y_4626_ = v___x_4640_;
v___y_4627_ = v___x_4643_;
goto v___jp_4624_;
}
}
}
}
}
else
{
lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4658_; 
v___x_4653_ = lean_nat_add(v___x_4592_, v_size_4594_);
lean_dec(v_size_4594_);
v___x_4654_ = lean_nat_add(v___x_4653_, v_size_4593_);
lean_dec(v___x_4653_);
v___x_4655_ = lean_nat_add(v___x_4592_, v_size_4593_);
v___x_4656_ = lean_nat_add(v___x_4655_, v_size_4611_);
lean_dec(v___x_4655_);
if (v_isShared_4609_ == 0)
{
lean_ctor_set(v___x_4608_, 4, v_r_4586_);
lean_ctor_set(v___x_4608_, 3, v_r_4598_);
lean_ctor_set(v___x_4608_, 2, v_v_4584_);
lean_ctor_set(v___x_4608_, 1, v_k_4583_);
lean_ctor_set(v___x_4608_, 0, v___x_4656_);
v___x_4658_ = v___x_4608_;
goto v_reusejp_4657_;
}
else
{
lean_object* v_reuseFailAlloc_4662_; 
v_reuseFailAlloc_4662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4662_, 0, v___x_4656_);
lean_ctor_set(v_reuseFailAlloc_4662_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4662_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4662_, 3, v_r_4598_);
lean_ctor_set(v_reuseFailAlloc_4662_, 4, v_r_4586_);
v___x_4658_ = v_reuseFailAlloc_4662_;
goto v_reusejp_4657_;
}
v_reusejp_4657_:
{
lean_object* v___x_4660_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v___x_4658_);
lean_ctor_set(v___x_4588_, 3, v_l_4597_);
lean_ctor_set(v___x_4588_, 2, v_v_4596_);
lean_ctor_set(v___x_4588_, 1, v_k_4595_);
lean_ctor_set(v___x_4588_, 0, v___x_4654_);
v___x_4660_ = v___x_4588_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4661_; 
v_reuseFailAlloc_4661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4661_, 0, v___x_4654_);
lean_ctor_set(v_reuseFailAlloc_4661_, 1, v_k_4595_);
lean_ctor_set(v_reuseFailAlloc_4661_, 2, v_v_4596_);
lean_ctor_set(v_reuseFailAlloc_4661_, 3, v_l_4597_);
lean_ctor_set(v_reuseFailAlloc_4661_, 4, v___x_4658_);
v___x_4660_ = v_reuseFailAlloc_4661_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
return v___x_4660_;
}
}
}
}
}
}
else
{
lean_object* v_l_4669_; 
v_l_4669_ = lean_ctor_get(v_impl_4591_, 3);
if (!lean_is_scalar(v_l_4669_))
{
lean_object* v_r_4670_; lean_object* v_k_4671_; lean_object* v_v_4672_; lean_object* v___x_4674_; uint8_t v_isShared_4675_; uint8_t v_isSharedCheck_4683_; 
lean_inc_ref(v_l_4669_);
v_r_4670_ = lean_ctor_get(v_impl_4591_, 4);
v_k_4671_ = lean_ctor_get(v_impl_4591_, 1);
v_v_4672_ = lean_ctor_get(v_impl_4591_, 2);
v_isSharedCheck_4683_ = !lean_is_exclusive(v_impl_4591_);
if (v_isSharedCheck_4683_ == 0)
{
lean_object* v_unused_4684_; lean_object* v_unused_4685_; 
v_unused_4684_ = lean_ctor_get(v_impl_4591_, 3);
lean_dec(v_unused_4684_);
v_unused_4685_ = lean_ctor_get(v_impl_4591_, 0);
lean_dec(v_unused_4685_);
v___x_4674_ = v_impl_4591_;
v_isShared_4675_ = v_isSharedCheck_4683_;
goto v_resetjp_4673_;
}
else
{
lean_inc(v_r_4670_);
lean_inc(v_v_4672_);
lean_inc(v_k_4671_);
lean_dec(v_impl_4591_);
v___x_4674_ = lean_box(0);
v_isShared_4675_ = v_isSharedCheck_4683_;
goto v_resetjp_4673_;
}
v_resetjp_4673_:
{
lean_object* v___x_4676_; lean_object* v___x_4678_; 
v___x_4676_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4670_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 3, v_r_4670_);
lean_ctor_set(v___x_4674_, 2, v_v_4584_);
lean_ctor_set(v___x_4674_, 1, v_k_4583_);
lean_ctor_set(v___x_4674_, 0, v___x_4592_);
v___x_4678_ = v___x_4674_;
goto v_reusejp_4677_;
}
else
{
lean_object* v_reuseFailAlloc_4682_; 
v_reuseFailAlloc_4682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4682_, 0, v___x_4592_);
lean_ctor_set(v_reuseFailAlloc_4682_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4682_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4682_, 3, v_r_4670_);
lean_ctor_set(v_reuseFailAlloc_4682_, 4, v_r_4670_);
v___x_4678_ = v_reuseFailAlloc_4682_;
goto v_reusejp_4677_;
}
v_reusejp_4677_:
{
lean_object* v___x_4680_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v___x_4678_);
lean_ctor_set(v___x_4588_, 3, v_l_4669_);
lean_ctor_set(v___x_4588_, 2, v_v_4672_);
lean_ctor_set(v___x_4588_, 1, v_k_4671_);
lean_ctor_set(v___x_4588_, 0, v___x_4676_);
v___x_4680_ = v___x_4588_;
goto v_reusejp_4679_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v___x_4676_);
lean_ctor_set(v_reuseFailAlloc_4681_, 1, v_k_4671_);
lean_ctor_set(v_reuseFailAlloc_4681_, 2, v_v_4672_);
lean_ctor_set(v_reuseFailAlloc_4681_, 3, v_l_4669_);
lean_ctor_set(v_reuseFailAlloc_4681_, 4, v___x_4678_);
v___x_4680_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4679_;
}
v_reusejp_4679_:
{
return v___x_4680_;
}
}
}
}
else
{
lean_object* v_r_4686_; 
v_r_4686_ = lean_ctor_get(v_impl_4591_, 4);
lean_inc(v_r_4686_);
if (!lean_is_scalar(v_r_4686_))
{
lean_object* v_k_4687_; lean_object* v_v_4688_; lean_object* v___x_4690_; uint8_t v_isShared_4691_; uint8_t v_isSharedCheck_4711_; 
lean_inc(v_l_4669_);
v_k_4687_ = lean_ctor_get(v_impl_4591_, 1);
v_v_4688_ = lean_ctor_get(v_impl_4591_, 2);
v_isSharedCheck_4711_ = !lean_is_exclusive(v_impl_4591_);
if (v_isSharedCheck_4711_ == 0)
{
lean_object* v_unused_4712_; lean_object* v_unused_4713_; lean_object* v_unused_4714_; 
v_unused_4712_ = lean_ctor_get(v_impl_4591_, 4);
lean_dec(v_unused_4712_);
v_unused_4713_ = lean_ctor_get(v_impl_4591_, 3);
lean_dec(v_unused_4713_);
v_unused_4714_ = lean_ctor_get(v_impl_4591_, 0);
lean_dec(v_unused_4714_);
v___x_4690_ = v_impl_4591_;
v_isShared_4691_ = v_isSharedCheck_4711_;
goto v_resetjp_4689_;
}
else
{
lean_inc(v_v_4688_);
lean_inc(v_k_4687_);
lean_dec(v_impl_4591_);
v___x_4690_ = lean_box(0);
v_isShared_4691_ = v_isSharedCheck_4711_;
goto v_resetjp_4689_;
}
v_resetjp_4689_:
{
lean_object* v_k_4692_; lean_object* v_v_4693_; lean_object* v___x_4695_; uint8_t v_isShared_4696_; uint8_t v_isSharedCheck_4707_; 
v_k_4692_ = lean_ctor_get(v_r_4686_, 1);
v_v_4693_ = lean_ctor_get(v_r_4686_, 2);
v_isSharedCheck_4707_ = !lean_is_exclusive(v_r_4686_);
if (v_isSharedCheck_4707_ == 0)
{
lean_object* v_unused_4708_; lean_object* v_unused_4709_; lean_object* v_unused_4710_; 
v_unused_4708_ = lean_ctor_get(v_r_4686_, 4);
lean_dec(v_unused_4708_);
v_unused_4709_ = lean_ctor_get(v_r_4686_, 3);
lean_dec(v_unused_4709_);
v_unused_4710_ = lean_ctor_get(v_r_4686_, 0);
lean_dec(v_unused_4710_);
v___x_4695_ = v_r_4686_;
v_isShared_4696_ = v_isSharedCheck_4707_;
goto v_resetjp_4694_;
}
else
{
lean_inc(v_v_4693_);
lean_inc(v_k_4692_);
lean_dec(v_r_4686_);
v___x_4695_ = lean_box(0);
v_isShared_4696_ = v_isSharedCheck_4707_;
goto v_resetjp_4694_;
}
v_resetjp_4694_:
{
lean_object* v___x_4697_; lean_object* v___x_4699_; 
v___x_4697_ = lean_unsigned_to_nat(3u);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 4, v_l_4669_);
lean_ctor_set(v___x_4695_, 3, v_l_4669_);
lean_ctor_set(v___x_4695_, 2, v_v_4688_);
lean_ctor_set(v___x_4695_, 1, v_k_4687_);
lean_ctor_set(v___x_4695_, 0, v___x_4592_);
v___x_4699_ = v___x_4695_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4706_; 
v_reuseFailAlloc_4706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4706_, 0, v___x_4592_);
lean_ctor_set(v_reuseFailAlloc_4706_, 1, v_k_4687_);
lean_ctor_set(v_reuseFailAlloc_4706_, 2, v_v_4688_);
lean_ctor_set(v_reuseFailAlloc_4706_, 3, v_l_4669_);
lean_ctor_set(v_reuseFailAlloc_4706_, 4, v_l_4669_);
v___x_4699_ = v_reuseFailAlloc_4706_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
lean_object* v___x_4701_; 
if (v_isShared_4691_ == 0)
{
lean_ctor_set(v___x_4690_, 4, v_l_4669_);
lean_ctor_set(v___x_4690_, 2, v_v_4584_);
lean_ctor_set(v___x_4690_, 1, v_k_4583_);
lean_ctor_set(v___x_4690_, 0, v___x_4592_);
v___x_4701_ = v___x_4690_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4705_; 
v_reuseFailAlloc_4705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4705_, 0, v___x_4592_);
lean_ctor_set(v_reuseFailAlloc_4705_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4705_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4705_, 3, v_l_4669_);
lean_ctor_set(v_reuseFailAlloc_4705_, 4, v_l_4669_);
v___x_4701_ = v_reuseFailAlloc_4705_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
lean_object* v___x_4703_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v___x_4701_);
lean_ctor_set(v___x_4588_, 3, v___x_4699_);
lean_ctor_set(v___x_4588_, 2, v_v_4693_);
lean_ctor_set(v___x_4588_, 1, v_k_4692_);
lean_ctor_set(v___x_4588_, 0, v___x_4697_);
v___x_4703_ = v___x_4588_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v___x_4697_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v_k_4692_);
lean_ctor_set(v_reuseFailAlloc_4704_, 2, v_v_4693_);
lean_ctor_set(v_reuseFailAlloc_4704_, 3, v___x_4699_);
lean_ctor_set(v_reuseFailAlloc_4704_, 4, v___x_4701_);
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
}
}
else
{
lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4715_ = lean_unsigned_to_nat(2u);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_r_4686_);
lean_ctor_set(v___x_4588_, 3, v_impl_4591_);
lean_ctor_set(v___x_4588_, 0, v___x_4715_);
v___x_4717_ = v___x_4588_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4718_; 
v_reuseFailAlloc_4718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4718_, 0, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4718_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4718_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4718_, 3, v_impl_4591_);
lean_ctor_set(v_reuseFailAlloc_4718_, 4, v_r_4686_);
v___x_4717_ = v_reuseFailAlloc_4718_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
return v___x_4717_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4720_; 
lean_dec(v_v_4584_);
lean_dec(v_k_4583_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 2, v_v_4580_);
lean_ctor_set(v___x_4588_, 1, v_k_4579_);
v___x_4720_ = v___x_4588_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v_size_4582_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4579_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4580_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v_l_4585_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_r_4586_);
v___x_4720_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
return v___x_4720_;
}
}
case 2:
{
lean_object* v_impl_4722_; lean_object* v___x_4723_; 
lean_dec(v_size_4582_);
v_impl_4722_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4579_, v_v_4580_, v_r_4586_);
v___x_4723_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4585_))
{
lean_object* v_size_4724_; lean_object* v_size_4725_; lean_object* v_k_4726_; lean_object* v_v_4727_; lean_object* v_l_4728_; lean_object* v_r_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; uint8_t v___x_4732_; 
v_size_4724_ = lean_ctor_get(v_l_4585_, 0);
v_size_4725_ = lean_ctor_get(v_impl_4722_, 0);
v_k_4726_ = lean_ctor_get(v_impl_4722_, 1);
v_v_4727_ = lean_ctor_get(v_impl_4722_, 2);
v_l_4728_ = lean_ctor_get(v_impl_4722_, 3);
lean_inc(v_l_4728_);
v_r_4729_ = lean_ctor_get(v_impl_4722_, 4);
v___x_4730_ = lean_unsigned_to_nat(3u);
v___x_4731_ = lean_nat_mul(v___x_4730_, v_size_4724_);
v___x_4732_ = lean_nat_dec_lt(v___x_4731_, v_size_4725_);
lean_dec(v___x_4731_);
if (v___x_4732_ == 0)
{
lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4736_; 
lean_dec(v_l_4728_);
v___x_4733_ = lean_nat_add(v___x_4723_, v_size_4724_);
v___x_4734_ = lean_nat_add(v___x_4733_, v_size_4725_);
lean_dec(v___x_4733_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_impl_4722_);
lean_ctor_set(v___x_4588_, 0, v___x_4734_);
v___x_4736_ = v___x_4588_;
goto v_reusejp_4735_;
}
else
{
lean_object* v_reuseFailAlloc_4737_; 
v_reuseFailAlloc_4737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4737_, 0, v___x_4734_);
lean_ctor_set(v_reuseFailAlloc_4737_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4737_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4737_, 3, v_l_4585_);
lean_ctor_set(v_reuseFailAlloc_4737_, 4, v_impl_4722_);
v___x_4736_ = v_reuseFailAlloc_4737_;
goto v_reusejp_4735_;
}
v_reusejp_4735_:
{
return v___x_4736_;
}
}
else
{
lean_object* v___x_4739_; uint8_t v_isShared_4740_; uint8_t v_isSharedCheck_4792_; 
lean_inc(v_r_4729_);
lean_inc(v_v_4727_);
lean_inc(v_k_4726_);
lean_inc(v_size_4725_);
v_isSharedCheck_4792_ = !lean_is_exclusive(v_impl_4722_);
if (v_isSharedCheck_4792_ == 0)
{
lean_object* v_unused_4793_; lean_object* v_unused_4794_; lean_object* v_unused_4795_; lean_object* v_unused_4796_; lean_object* v_unused_4797_; 
v_unused_4793_ = lean_ctor_get(v_impl_4722_, 4);
lean_dec(v_unused_4793_);
v_unused_4794_ = lean_ctor_get(v_impl_4722_, 3);
lean_dec(v_unused_4794_);
v_unused_4795_ = lean_ctor_get(v_impl_4722_, 2);
lean_dec(v_unused_4795_);
v_unused_4796_ = lean_ctor_get(v_impl_4722_, 1);
lean_dec(v_unused_4796_);
v_unused_4797_ = lean_ctor_get(v_impl_4722_, 0);
lean_dec(v_unused_4797_);
v___x_4739_ = v_impl_4722_;
v_isShared_4740_ = v_isSharedCheck_4792_;
goto v_resetjp_4738_;
}
else
{
lean_dec(v_impl_4722_);
v___x_4739_ = lean_box(0);
v_isShared_4740_ = v_isSharedCheck_4792_;
goto v_resetjp_4738_;
}
v_resetjp_4738_:
{
lean_object* v_size_4741_; lean_object* v_k_4742_; lean_object* v_v_4743_; lean_object* v_l_4744_; lean_object* v_r_4745_; lean_object* v_size_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; uint8_t v___x_4749_; 
v_size_4741_ = lean_ctor_get(v_l_4728_, 0);
v_k_4742_ = lean_ctor_get(v_l_4728_, 1);
v_v_4743_ = lean_ctor_get(v_l_4728_, 2);
v_l_4744_ = lean_ctor_get(v_l_4728_, 3);
v_r_4745_ = lean_ctor_get(v_l_4728_, 4);
v_size_4746_ = lean_ctor_get(v_r_4729_, 0);
v___x_4747_ = lean_unsigned_to_nat(2u);
v___x_4748_ = lean_nat_mul(v___x_4747_, v_size_4746_);
v___x_4749_ = lean_nat_dec_lt(v_size_4741_, v___x_4748_);
lean_dec(v___x_4748_);
if (v___x_4749_ == 0)
{
lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4777_; 
lean_inc(v_r_4745_);
lean_inc(v_l_4744_);
lean_inc(v_v_4743_);
lean_inc(v_k_4742_);
v_isSharedCheck_4777_ = !lean_is_exclusive(v_l_4728_);
if (v_isSharedCheck_4777_ == 0)
{
lean_object* v_unused_4778_; lean_object* v_unused_4779_; lean_object* v_unused_4780_; lean_object* v_unused_4781_; lean_object* v_unused_4782_; 
v_unused_4778_ = lean_ctor_get(v_l_4728_, 4);
lean_dec(v_unused_4778_);
v_unused_4779_ = lean_ctor_get(v_l_4728_, 3);
lean_dec(v_unused_4779_);
v_unused_4780_ = lean_ctor_get(v_l_4728_, 2);
lean_dec(v_unused_4780_);
v_unused_4781_ = lean_ctor_get(v_l_4728_, 1);
lean_dec(v_unused_4781_);
v_unused_4782_ = lean_ctor_get(v_l_4728_, 0);
lean_dec(v_unused_4782_);
v___x_4751_ = v_l_4728_;
v_isShared_4752_ = v_isSharedCheck_4777_;
goto v_resetjp_4750_;
}
else
{
lean_dec(v_l_4728_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4777_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___y_4756_; lean_object* v___y_4757_; lean_object* v___y_4758_; lean_object* v___y_4767_; 
v___x_4753_ = lean_nat_add(v___x_4723_, v_size_4724_);
v___x_4754_ = lean_nat_add(v___x_4753_, v_size_4725_);
lean_dec(v_size_4725_);
if (!lean_is_scalar(v_l_4744_))
{
lean_object* v_size_4775_; 
v_size_4775_ = lean_ctor_get(v_l_4744_, 0);
lean_inc(v_size_4775_);
v___y_4767_ = v_size_4775_;
goto v___jp_4766_;
}
else
{
lean_object* v___x_4776_; 
v___x_4776_ = lean_unsigned_to_nat(0u);
v___y_4767_ = v___x_4776_;
goto v___jp_4766_;
}
v___jp_4755_:
{
lean_object* v___x_4759_; lean_object* v___x_4761_; 
v___x_4759_ = lean_nat_add(v___y_4756_, v___y_4758_);
lean_dec(v___y_4758_);
lean_dec(v___y_4756_);
if (v_isShared_4752_ == 0)
{
lean_ctor_set(v___x_4751_, 4, v_r_4729_);
lean_ctor_set(v___x_4751_, 3, v_r_4745_);
lean_ctor_set(v___x_4751_, 2, v_v_4727_);
lean_ctor_set(v___x_4751_, 1, v_k_4726_);
lean_ctor_set(v___x_4751_, 0, v___x_4759_);
v___x_4761_ = v___x_4751_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4765_; 
v_reuseFailAlloc_4765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4765_, 0, v___x_4759_);
lean_ctor_set(v_reuseFailAlloc_4765_, 1, v_k_4726_);
lean_ctor_set(v_reuseFailAlloc_4765_, 2, v_v_4727_);
lean_ctor_set(v_reuseFailAlloc_4765_, 3, v_r_4745_);
lean_ctor_set(v_reuseFailAlloc_4765_, 4, v_r_4729_);
v___x_4761_ = v_reuseFailAlloc_4765_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
lean_object* v___x_4763_; 
if (v_isShared_4740_ == 0)
{
lean_ctor_set(v___x_4739_, 4, v___x_4761_);
lean_ctor_set(v___x_4739_, 3, v___y_4757_);
lean_ctor_set(v___x_4739_, 2, v_v_4743_);
lean_ctor_set(v___x_4739_, 1, v_k_4742_);
lean_ctor_set(v___x_4739_, 0, v___x_4754_);
v___x_4763_ = v___x_4739_;
goto v_reusejp_4762_;
}
else
{
lean_object* v_reuseFailAlloc_4764_; 
v_reuseFailAlloc_4764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4764_, 0, v___x_4754_);
lean_ctor_set(v_reuseFailAlloc_4764_, 1, v_k_4742_);
lean_ctor_set(v_reuseFailAlloc_4764_, 2, v_v_4743_);
lean_ctor_set(v_reuseFailAlloc_4764_, 3, v___y_4757_);
lean_ctor_set(v_reuseFailAlloc_4764_, 4, v___x_4761_);
v___x_4763_ = v_reuseFailAlloc_4764_;
goto v_reusejp_4762_;
}
v_reusejp_4762_:
{
return v___x_4763_;
}
}
}
v___jp_4766_:
{
lean_object* v___x_4768_; lean_object* v___x_4770_; 
v___x_4768_ = lean_nat_add(v___x_4753_, v___y_4767_);
lean_dec(v___y_4767_);
lean_dec(v___x_4753_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_l_4744_);
lean_ctor_set(v___x_4588_, 0, v___x_4768_);
v___x_4770_ = v___x_4588_;
goto v_reusejp_4769_;
}
else
{
lean_object* v_reuseFailAlloc_4774_; 
v_reuseFailAlloc_4774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4774_, 0, v___x_4768_);
lean_ctor_set(v_reuseFailAlloc_4774_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4774_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4774_, 3, v_l_4585_);
lean_ctor_set(v_reuseFailAlloc_4774_, 4, v_l_4744_);
v___x_4770_ = v_reuseFailAlloc_4774_;
goto v_reusejp_4769_;
}
v_reusejp_4769_:
{
lean_object* v___x_4771_; 
v___x_4771_ = lean_nat_add(v___x_4723_, v_size_4746_);
if (!lean_is_scalar(v_r_4745_))
{
lean_object* v_size_4772_; 
v_size_4772_ = lean_ctor_get(v_r_4745_, 0);
lean_inc(v_size_4772_);
v___y_4756_ = v___x_4771_;
v___y_4757_ = v___x_4770_;
v___y_4758_ = v_size_4772_;
goto v___jp_4755_;
}
else
{
lean_object* v___x_4773_; 
v___x_4773_ = lean_unsigned_to_nat(0u);
v___y_4756_ = v___x_4771_;
v___y_4757_ = v___x_4770_;
v___y_4758_ = v___x_4773_;
goto v___jp_4755_;
}
}
}
}
}
else
{
lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; lean_object* v___x_4787_; 
v___x_4783_ = lean_nat_add(v___x_4723_, v_size_4724_);
v___x_4784_ = lean_nat_add(v___x_4783_, v_size_4725_);
lean_dec(v_size_4725_);
v___x_4785_ = lean_nat_add(v___x_4783_, v_size_4741_);
lean_dec(v___x_4783_);
if (v_isShared_4740_ == 0)
{
lean_ctor_set(v___x_4739_, 4, v_l_4728_);
lean_ctor_set(v___x_4739_, 3, v_l_4585_);
lean_ctor_set(v___x_4739_, 2, v_v_4584_);
lean_ctor_set(v___x_4739_, 1, v_k_4583_);
lean_ctor_set(v___x_4739_, 0, v___x_4785_);
v___x_4787_ = v___x_4739_;
goto v_reusejp_4786_;
}
else
{
lean_object* v_reuseFailAlloc_4791_; 
v_reuseFailAlloc_4791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4791_, 0, v___x_4785_);
lean_ctor_set(v_reuseFailAlloc_4791_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4791_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4791_, 3, v_l_4585_);
lean_ctor_set(v_reuseFailAlloc_4791_, 4, v_l_4728_);
v___x_4787_ = v_reuseFailAlloc_4791_;
goto v_reusejp_4786_;
}
v_reusejp_4786_:
{
lean_object* v___x_4789_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_r_4729_);
lean_ctor_set(v___x_4588_, 3, v___x_4787_);
lean_ctor_set(v___x_4588_, 2, v_v_4727_);
lean_ctor_set(v___x_4588_, 1, v_k_4726_);
lean_ctor_set(v___x_4588_, 0, v___x_4784_);
v___x_4789_ = v___x_4588_;
goto v_reusejp_4788_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v___x_4784_);
lean_ctor_set(v_reuseFailAlloc_4790_, 1, v_k_4726_);
lean_ctor_set(v_reuseFailAlloc_4790_, 2, v_v_4727_);
lean_ctor_set(v_reuseFailAlloc_4790_, 3, v___x_4787_);
lean_ctor_set(v_reuseFailAlloc_4790_, 4, v_r_4729_);
v___x_4789_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4788_;
}
v_reusejp_4788_:
{
return v___x_4789_;
}
}
}
}
}
}
else
{
lean_object* v_l_4798_; 
v_l_4798_ = lean_ctor_get(v_impl_4722_, 3);
lean_inc(v_l_4798_);
if (!lean_is_scalar(v_l_4798_))
{
lean_object* v_r_4799_; lean_object* v_k_4800_; lean_object* v_v_4801_; lean_object* v___x_4803_; uint8_t v_isShared_4804_; uint8_t v_isSharedCheck_4824_; 
v_r_4799_ = lean_ctor_get(v_impl_4722_, 4);
v_k_4800_ = lean_ctor_get(v_impl_4722_, 1);
v_v_4801_ = lean_ctor_get(v_impl_4722_, 2);
v_isSharedCheck_4824_ = !lean_is_exclusive(v_impl_4722_);
if (v_isSharedCheck_4824_ == 0)
{
lean_object* v_unused_4825_; lean_object* v_unused_4826_; 
v_unused_4825_ = lean_ctor_get(v_impl_4722_, 3);
lean_dec(v_unused_4825_);
v_unused_4826_ = lean_ctor_get(v_impl_4722_, 0);
lean_dec(v_unused_4826_);
v___x_4803_ = v_impl_4722_;
v_isShared_4804_ = v_isSharedCheck_4824_;
goto v_resetjp_4802_;
}
else
{
lean_inc(v_r_4799_);
lean_inc(v_v_4801_);
lean_inc(v_k_4800_);
lean_dec(v_impl_4722_);
v___x_4803_ = lean_box(0);
v_isShared_4804_ = v_isSharedCheck_4824_;
goto v_resetjp_4802_;
}
v_resetjp_4802_:
{
lean_object* v_k_4805_; lean_object* v_v_4806_; lean_object* v___x_4808_; uint8_t v_isShared_4809_; uint8_t v_isSharedCheck_4820_; 
v_k_4805_ = lean_ctor_get(v_l_4798_, 1);
v_v_4806_ = lean_ctor_get(v_l_4798_, 2);
v_isSharedCheck_4820_ = !lean_is_exclusive(v_l_4798_);
if (v_isSharedCheck_4820_ == 0)
{
lean_object* v_unused_4821_; lean_object* v_unused_4822_; lean_object* v_unused_4823_; 
v_unused_4821_ = lean_ctor_get(v_l_4798_, 4);
lean_dec(v_unused_4821_);
v_unused_4822_ = lean_ctor_get(v_l_4798_, 3);
lean_dec(v_unused_4822_);
v_unused_4823_ = lean_ctor_get(v_l_4798_, 0);
lean_dec(v_unused_4823_);
v___x_4808_ = v_l_4798_;
v_isShared_4809_ = v_isSharedCheck_4820_;
goto v_resetjp_4807_;
}
else
{
lean_inc(v_v_4806_);
lean_inc(v_k_4805_);
lean_dec(v_l_4798_);
v___x_4808_ = lean_box(0);
v_isShared_4809_ = v_isSharedCheck_4820_;
goto v_resetjp_4807_;
}
v_resetjp_4807_:
{
lean_object* v___x_4810_; lean_object* v___x_4812_; 
v___x_4810_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4799_, 2);
if (v_isShared_4809_ == 0)
{
lean_ctor_set(v___x_4808_, 4, v_r_4799_);
lean_ctor_set(v___x_4808_, 3, v_r_4799_);
lean_ctor_set(v___x_4808_, 2, v_v_4584_);
lean_ctor_set(v___x_4808_, 1, v_k_4583_);
lean_ctor_set(v___x_4808_, 0, v___x_4723_);
v___x_4812_ = v___x_4808_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4819_; 
v_reuseFailAlloc_4819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4819_, 0, v___x_4723_);
lean_ctor_set(v_reuseFailAlloc_4819_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4819_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4819_, 3, v_r_4799_);
lean_ctor_set(v_reuseFailAlloc_4819_, 4, v_r_4799_);
v___x_4812_ = v_reuseFailAlloc_4819_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
lean_object* v___x_4814_; 
lean_inc(v_r_4799_);
if (v_isShared_4804_ == 0)
{
lean_ctor_set(v___x_4803_, 3, v_r_4799_);
lean_ctor_set(v___x_4803_, 0, v___x_4723_);
v___x_4814_ = v___x_4803_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4723_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v_k_4800_);
lean_ctor_set(v_reuseFailAlloc_4818_, 2, v_v_4801_);
lean_ctor_set(v_reuseFailAlloc_4818_, 3, v_r_4799_);
lean_ctor_set(v_reuseFailAlloc_4818_, 4, v_r_4799_);
v___x_4814_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
lean_object* v___x_4816_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v___x_4814_);
lean_ctor_set(v___x_4588_, 3, v___x_4812_);
lean_ctor_set(v___x_4588_, 2, v_v_4806_);
lean_ctor_set(v___x_4588_, 1, v_k_4805_);
lean_ctor_set(v___x_4588_, 0, v___x_4810_);
v___x_4816_ = v___x_4588_;
goto v_reusejp_4815_;
}
else
{
lean_object* v_reuseFailAlloc_4817_; 
v_reuseFailAlloc_4817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4817_, 0, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4817_, 1, v_k_4805_);
lean_ctor_set(v_reuseFailAlloc_4817_, 2, v_v_4806_);
lean_ctor_set(v_reuseFailAlloc_4817_, 3, v___x_4812_);
lean_ctor_set(v_reuseFailAlloc_4817_, 4, v___x_4814_);
v___x_4816_ = v_reuseFailAlloc_4817_;
goto v_reusejp_4815_;
}
v_reusejp_4815_:
{
return v___x_4816_;
}
}
}
}
}
}
else
{
lean_object* v_r_4827_; 
v_r_4827_ = lean_ctor_get(v_impl_4722_, 4);
lean_inc(v_r_4827_);
if (!lean_is_scalar(v_r_4827_))
{
lean_object* v_k_4828_; lean_object* v_v_4829_; lean_object* v___x_4831_; uint8_t v_isShared_4832_; uint8_t v_isSharedCheck_4840_; 
v_k_4828_ = lean_ctor_get(v_impl_4722_, 1);
v_v_4829_ = lean_ctor_get(v_impl_4722_, 2);
v_isSharedCheck_4840_ = !lean_is_exclusive(v_impl_4722_);
if (v_isSharedCheck_4840_ == 0)
{
lean_object* v_unused_4841_; lean_object* v_unused_4842_; lean_object* v_unused_4843_; 
v_unused_4841_ = lean_ctor_get(v_impl_4722_, 4);
lean_dec(v_unused_4841_);
v_unused_4842_ = lean_ctor_get(v_impl_4722_, 3);
lean_dec(v_unused_4842_);
v_unused_4843_ = lean_ctor_get(v_impl_4722_, 0);
lean_dec(v_unused_4843_);
v___x_4831_ = v_impl_4722_;
v_isShared_4832_ = v_isSharedCheck_4840_;
goto v_resetjp_4830_;
}
else
{
lean_inc(v_v_4829_);
lean_inc(v_k_4828_);
lean_dec(v_impl_4722_);
v___x_4831_ = lean_box(0);
v_isShared_4832_ = v_isSharedCheck_4840_;
goto v_resetjp_4830_;
}
v_resetjp_4830_:
{
lean_object* v___x_4833_; lean_object* v___x_4835_; 
v___x_4833_ = lean_unsigned_to_nat(3u);
if (v_isShared_4832_ == 0)
{
lean_ctor_set(v___x_4831_, 4, v_l_4798_);
lean_ctor_set(v___x_4831_, 2, v_v_4584_);
lean_ctor_set(v___x_4831_, 1, v_k_4583_);
lean_ctor_set(v___x_4831_, 0, v___x_4723_);
v___x_4835_ = v___x_4831_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4839_; 
v_reuseFailAlloc_4839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4839_, 0, v___x_4723_);
lean_ctor_set(v_reuseFailAlloc_4839_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4839_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4839_, 3, v_l_4798_);
lean_ctor_set(v_reuseFailAlloc_4839_, 4, v_l_4798_);
v___x_4835_ = v_reuseFailAlloc_4839_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
lean_object* v___x_4837_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_r_4827_);
lean_ctor_set(v___x_4588_, 3, v___x_4835_);
lean_ctor_set(v___x_4588_, 2, v_v_4829_);
lean_ctor_set(v___x_4588_, 1, v_k_4828_);
lean_ctor_set(v___x_4588_, 0, v___x_4833_);
v___x_4837_ = v___x_4588_;
goto v_reusejp_4836_;
}
else
{
lean_object* v_reuseFailAlloc_4838_; 
v_reuseFailAlloc_4838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4838_, 0, v___x_4833_);
lean_ctor_set(v_reuseFailAlloc_4838_, 1, v_k_4828_);
lean_ctor_set(v_reuseFailAlloc_4838_, 2, v_v_4829_);
lean_ctor_set(v_reuseFailAlloc_4838_, 3, v___x_4835_);
lean_ctor_set(v_reuseFailAlloc_4838_, 4, v_r_4827_);
v___x_4837_ = v_reuseFailAlloc_4838_;
goto v_reusejp_4836_;
}
v_reusejp_4836_:
{
return v___x_4837_;
}
}
}
}
else
{
lean_object* v___x_4844_; lean_object* v___x_4846_; 
v___x_4844_ = lean_unsigned_to_nat(2u);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_impl_4722_);
lean_ctor_set(v___x_4588_, 3, v_r_4827_);
lean_ctor_set(v___x_4588_, 0, v___x_4844_);
v___x_4846_ = v___x_4588_;
goto v_reusejp_4845_;
}
else
{
lean_object* v_reuseFailAlloc_4847_; 
v_reuseFailAlloc_4847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4847_, 0, v___x_4844_);
lean_ctor_set(v_reuseFailAlloc_4847_, 1, v_k_4583_);
lean_ctor_set(v_reuseFailAlloc_4847_, 2, v_v_4584_);
lean_ctor_set(v_reuseFailAlloc_4847_, 3, v_r_4827_);
lean_ctor_set(v_reuseFailAlloc_4847_, 4, v_impl_4722_);
v___x_4846_ = v_reuseFailAlloc_4847_;
goto v_reusejp_4845_;
}
v_reusejp_4845_:
{
return v___x_4846_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_4849_; lean_object* v___x_4850_; 
v___x_4849_ = lean_unsigned_to_nat(1u);
v___x_4850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4850_, 0, v___x_4849_);
lean_ctor_set(v___x_4850_, 1, v_k_4579_);
lean_ctor_set(v___x_4850_, 2, v_v_4580_);
lean_ctor_set(v___x_4850_, 3, v_t_4581_);
lean_ctor_set(v___x_4850_, 4, v_t_4581_);
return v___x_4850_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_4851_, size_t v_sz_4852_, size_t v_i_4853_, lean_object* v_b_4854_){
_start:
{
uint8_t v___x_4855_; 
v___x_4855_ = lean_usize_dec_lt(v_i_4853_, v_sz_4852_);
if (v___x_4855_ == 0)
{
return v_b_4854_;
}
else
{
lean_object* v_a_4856_; lean_object* v_fst_4857_; lean_object* v_snd_4858_; lean_object* v_r_4859_; size_t v___x_4860_; size_t v___x_4861_; 
v_a_4856_ = lean_array_uget_borrowed(v_as_4851_, v_i_4853_);
v_fst_4857_ = lean_ctor_get(v_a_4856_, 0);
v_snd_4858_ = lean_ctor_get(v_a_4856_, 1);
lean_inc(v_snd_4858_);
lean_inc(v_fst_4857_);
v_r_4859_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_4857_, v_snd_4858_, v_b_4854_);
v___x_4860_ = ((size_t)1ULL);
v___x_4861_ = lean_usize_add(v_i_4853_, v___x_4860_);
v_i_4853_ = v___x_4861_;
v_b_4854_ = v_r_4859_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_4863_, lean_object* v_sz_4864_, lean_object* v_i_4865_, lean_object* v_b_4866_){
_start:
{
size_t v_sz_boxed_4867_; size_t v_i_boxed_4868_; lean_object* v_res_4869_; 
v_sz_boxed_4867_ = lean_unbox_usize(v_sz_4864_);
lean_dec(v_sz_4864_);
v_i_boxed_4868_ = lean_unbox_usize(v_i_4865_);
lean_dec(v_i_4865_);
v_res_4869_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_4863_, v_sz_boxed_4867_, v_i_boxed_4868_, v_b_4866_);
lean_dec_ref(v_as_4863_);
return v_res_4869_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_4872_, lean_object* v_x_4873_){
_start:
{
lean_object* v___y_4875_; 
if (!lean_is_scalar(v_x_4873_))
{
lean_object* v_val_4879_; 
v_val_4879_ = lean_ctor_get(v_x_4873_, 0);
lean_inc(v_val_4879_);
lean_dec_ref_known(v_x_4873_, 1);
v___y_4875_ = v_val_4879_;
goto v___jp_4874_;
}
else
{
lean_object* v___x_4878_; 
v___x_4878_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_4875_ = v___x_4878_;
goto v___jp_4874_;
}
v___jp_4874_:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; 
v___x_4876_ = lean_array_push(v___y_4875_, v_a_4872_);
v___x_4877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4877_, 0, v___x_4876_);
return v___x_4877_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_4880_, lean_object* v_a_4881_, lean_object* v_x_4882_){
_start:
{
if (!lean_is_scalar(v_x_4882_))
{
lean_object* v_key_4887_; lean_object* v_value_4888_; lean_object* v_tail_4889_; lean_object* v___x_4891_; uint8_t v_isShared_4892_; uint8_t v_isSharedCheck_4904_; 
v_key_4887_ = lean_ctor_get(v_x_4882_, 0);
v_value_4888_ = lean_ctor_get(v_x_4882_, 1);
v_tail_4889_ = lean_ctor_get(v_x_4882_, 2);
v_isSharedCheck_4904_ = !lean_is_exclusive(v_x_4882_);
if (v_isSharedCheck_4904_ == 0)
{
v___x_4891_ = v_x_4882_;
v_isShared_4892_ = v_isSharedCheck_4904_;
goto v_resetjp_4890_;
}
else
{
lean_inc(v_tail_4889_);
lean_inc(v_value_4888_);
lean_inc(v_key_4887_);
lean_dec(v_x_4882_);
v___x_4891_ = lean_box(0);
v_isShared_4892_ = v_isSharedCheck_4904_;
goto v_resetjp_4890_;
}
v_resetjp_4890_:
{
uint8_t v___x_4893_; 
v___x_4893_ = lean_name_eq(v_key_4887_, v_a_4881_);
if (v___x_4893_ == 0)
{
lean_object* v_tail_4894_; lean_object* v___x_4896_; 
v_tail_4894_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4880_, v_a_4881_, v_tail_4889_);
if (v_isShared_4892_ == 0)
{
lean_ctor_set(v___x_4891_, 2, v_tail_4894_);
v___x_4896_ = v___x_4891_;
goto v_reusejp_4895_;
}
else
{
lean_object* v_reuseFailAlloc_4897_; 
v_reuseFailAlloc_4897_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4897_, 0, v_key_4887_);
lean_ctor_set(v_reuseFailAlloc_4897_, 1, v_value_4888_);
lean_ctor_set(v_reuseFailAlloc_4897_, 2, v_tail_4894_);
v___x_4896_ = v_reuseFailAlloc_4897_;
goto v_reusejp_4895_;
}
v_reusejp_4895_:
{
return v___x_4896_;
}
}
else
{
lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v_val_4900_; lean_object* v___x_4902_; 
lean_dec(v_key_4887_);
v___x_4898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4898_, 0, v_value_4888_);
v___x_4899_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4880_, v___x_4898_);
v_val_4900_ = lean_ctor_get(v___x_4899_, 0);
lean_inc(v_val_4900_);
lean_dec(v___x_4899_);
if (v_isShared_4892_ == 0)
{
lean_ctor_set(v___x_4891_, 1, v_val_4900_);
lean_ctor_set(v___x_4891_, 0, v_a_4881_);
v___x_4902_ = v___x_4891_;
goto v_reusejp_4901_;
}
else
{
lean_object* v_reuseFailAlloc_4903_; 
v_reuseFailAlloc_4903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4903_, 0, v_a_4881_);
lean_ctor_set(v_reuseFailAlloc_4903_, 1, v_val_4900_);
lean_ctor_set(v_reuseFailAlloc_4903_, 2, v_tail_4889_);
v___x_4902_ = v_reuseFailAlloc_4903_;
goto v_reusejp_4901_;
}
v_reusejp_4901_:
{
return v___x_4902_;
}
}
}
}
else
{
lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v_val_4885_; lean_object* v___x_4886_; 
v___x_4883_ = lean_box(0);
v___x_4884_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4880_, v___x_4883_);
v_val_4885_ = lean_ctor_get(v___x_4884_, 0);
lean_inc(v_val_4885_);
lean_dec(v___x_4884_);
v___x_4886_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4886_, 0, v_a_4881_);
lean_ctor_set(v___x_4886_, 1, v_val_4885_);
lean_ctor_set(v___x_4886_, 2, v_x_4882_);
return v___x_4886_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_4905_, lean_object* v_x_4906_){
_start:
{
if (!lean_is_scalar(v_x_4906_))
{
lean_object* v_key_4907_; lean_object* v_value_4908_; lean_object* v_tail_4909_; lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4935_; 
v_key_4907_ = lean_ctor_get(v_x_4906_, 0);
v_value_4908_ = lean_ctor_get(v_x_4906_, 1);
v_tail_4909_ = lean_ctor_get(v_x_4906_, 2);
v_isSharedCheck_4935_ = !lean_is_exclusive(v_x_4906_);
if (v_isSharedCheck_4935_ == 0)
{
v___x_4911_ = v_x_4906_;
v_isShared_4912_ = v_isSharedCheck_4935_;
goto v_resetjp_4910_;
}
else
{
lean_inc(v_tail_4909_);
lean_inc(v_value_4908_);
lean_inc(v_key_4907_);
lean_dec(v_x_4906_);
v___x_4911_ = lean_box(0);
v_isShared_4912_ = v_isSharedCheck_4935_;
goto v_resetjp_4910_;
}
v_resetjp_4910_:
{
lean_object* v___x_4913_; uint64_t v___y_4915_; 
v___x_4913_ = lean_array_get_size(v_x_4905_);
if (lean_obj_tag(v_key_4907_) == 0)
{
uint64_t v___x_4933_; 
v___x_4933_ = 1723ULL;
v___y_4915_ = v___x_4933_;
goto v___jp_4914_;
}
else
{
uint64_t v_hash_4934_; 
v_hash_4934_ = lean_ctor_get_uint64(v_key_4907_, sizeof(void*)*2);
v___y_4915_ = v_hash_4934_;
goto v___jp_4914_;
}
v___jp_4914_:
{
uint64_t v___x_4916_; uint64_t v___x_4917_; uint64_t v_fold_4918_; uint64_t v___x_4919_; uint64_t v___x_4920_; uint64_t v___x_4921_; size_t v___x_4922_; size_t v___x_4923_; size_t v___x_4924_; size_t v___x_4925_; size_t v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4929_; 
v___x_4916_ = 32ULL;
v___x_4917_ = lean_uint64_shift_right(v___y_4915_, v___x_4916_);
v_fold_4918_ = lean_uint64_xor(v___y_4915_, v___x_4917_);
v___x_4919_ = 16ULL;
v___x_4920_ = lean_uint64_shift_right(v_fold_4918_, v___x_4919_);
v___x_4921_ = lean_uint64_xor(v_fold_4918_, v___x_4920_);
v___x_4922_ = lean_uint64_to_usize(v___x_4921_);
v___x_4923_ = lean_usize_of_nat(v___x_4913_);
v___x_4924_ = ((size_t)1ULL);
v___x_4925_ = lean_usize_sub(v___x_4923_, v___x_4924_);
v___x_4926_ = lean_usize_land(v___x_4922_, v___x_4925_);
v___x_4927_ = lean_array_uget_borrowed(v_x_4905_, v___x_4926_);
lean_inc(v___x_4927_);
if (v_isShared_4912_ == 0)
{
lean_ctor_set(v___x_4911_, 2, v___x_4927_);
v___x_4929_ = v___x_4911_;
goto v_reusejp_4928_;
}
else
{
lean_object* v_reuseFailAlloc_4932_; 
v_reuseFailAlloc_4932_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4932_, 0, v_key_4907_);
lean_ctor_set(v_reuseFailAlloc_4932_, 1, v_value_4908_);
lean_ctor_set(v_reuseFailAlloc_4932_, 2, v___x_4927_);
v___x_4929_ = v_reuseFailAlloc_4932_;
goto v_reusejp_4928_;
}
v_reusejp_4928_:
{
lean_object* v___x_4930_; 
v___x_4930_ = lean_array_uset(v_x_4905_, v___x_4926_, v___x_4929_);
v_x_4905_ = v___x_4930_;
v_x_4906_ = v_tail_4909_;
goto _start;
}
}
}
}
else
{
return v_x_4905_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_4936_, lean_object* v_source_4937_, lean_object* v_target_4938_){
_start:
{
lean_object* v___x_4939_; uint8_t v___x_4940_; 
v___x_4939_ = lean_array_get_size(v_source_4937_);
v___x_4940_ = lean_nat_dec_lt(v_i_4936_, v___x_4939_);
if (v___x_4940_ == 0)
{
lean_dec_ref(v_source_4937_);
lean_dec(v_i_4936_);
return v_target_4938_;
}
else
{
lean_object* v_xs_4941_; lean_object* v_es_4942_; lean_object* v___x_4943_; lean_object* v_source_4944_; lean_object* v_target_4945_; lean_object* v___x_4946_; lean_object* v___x_4947_; 
v_xs_4941_ = lean_ensure_exclusive_array(v_source_4937_);
v_es_4942_ = lean_array_fget_borrowed(v_xs_4941_, v_i_4936_);
v___x_4943_ = lean_box(0);
v_source_4944_ = lean_array_fset_exclusive_no_dec(v_xs_4941_, v_i_4936_, v___x_4943_);
v_target_4945_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_4938_, v_es_4942_);
v___x_4946_ = lean_unsigned_to_nat(1u);
v___x_4947_ = lean_nat_add(v_i_4936_, v___x_4946_);
lean_dec(v_i_4936_);
v_i_4936_ = v___x_4947_;
v_source_4937_ = v_source_4944_;
v_target_4938_ = v_target_4945_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_4949_){
_start:
{
lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v_nbuckets_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; 
v___x_4950_ = lean_array_get_size(v_data_4949_);
v___x_4951_ = lean_unsigned_to_nat(2u);
v_nbuckets_4952_ = lean_nat_mul(v___x_4950_, v___x_4951_);
v___x_4953_ = lean_unsigned_to_nat(0u);
v___x_4954_ = lean_box(0);
v___x_4955_ = lean_mk_array(v_nbuckets_4952_, v___x_4954_);
v___x_4956_ = lean_array_propagate_mark(v_data_4949_, v___x_4955_);
v___x_4957_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_4953_, v_data_4949_, v___x_4956_);
return v___x_4957_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_4958_, lean_object* v_x_4959_){
_start:
{
if (!lean_is_scalar(v_x_4959_))
{
lean_object* v_key_4961_; lean_object* v_tail_4962_; uint8_t v___x_4963_; 
v_key_4961_ = lean_ctor_get(v_x_4959_, 0);
v_tail_4962_ = lean_ctor_get(v_x_4959_, 2);
v___x_4963_ = lean_name_eq(v_key_4961_, v_a_4958_);
if (v___x_4963_ == 0)
{
v_x_4959_ = v_tail_4962_;
goto _start;
}
else
{
return v___x_4963_;
}
}
else
{
uint8_t v___x_4960_; 
v___x_4960_ = 0;
return v___x_4960_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_4965_, lean_object* v_x_4966_){
_start:
{
uint8_t v_res_4967_; lean_object* v_r_4968_; 
v_res_4967_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_4965_, v_x_4966_);
lean_dec(v_x_4966_);
lean_dec(v_a_4965_);
v_r_4968_ = lean_box(v_res_4967_);
return v_r_4968_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_4969_, lean_object* v_m_4970_, lean_object* v_a_4971_){
_start:
{
size_t v___y_4973_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v___y_4976_; lean_object* v_size_4979_; lean_object* v_buckets_4980_; lean_object* v___x_4982_; uint8_t v_isShared_4983_; uint8_t v_isSharedCheck_5027_; 
v_size_4979_ = lean_ctor_get(v_m_4970_, 0);
v_buckets_4980_ = lean_ctor_get(v_m_4970_, 1);
v_isSharedCheck_5027_ = !lean_is_exclusive(v_m_4970_);
if (v_isSharedCheck_5027_ == 0)
{
v___x_4982_ = v_m_4970_;
v_isShared_4983_ = v_isSharedCheck_5027_;
goto v_resetjp_4981_;
}
else
{
lean_inc(v_buckets_4980_);
lean_inc(v_size_4979_);
lean_dec(v_m_4970_);
v___x_4982_ = lean_box(0);
v_isShared_4983_ = v_isSharedCheck_5027_;
goto v_resetjp_4981_;
}
v___jp_4972_:
{
lean_object* v___x_4977_; lean_object* v___x_4978_; 
v___x_4977_ = lean_array_uset(v___y_4975_, v___y_4973_, v___y_4974_);
v___x_4978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4978_, 0, v___y_4976_);
lean_ctor_set(v___x_4978_, 1, v___x_4977_);
return v___x_4978_;
}
v_resetjp_4981_:
{
lean_object* v___x_4984_; uint64_t v___y_4986_; 
v___x_4984_ = lean_array_get_size(v_buckets_4980_);
if (lean_obj_tag(v_a_4971_) == 0)
{
uint64_t v___x_5025_; 
v___x_5025_ = 1723ULL;
v___y_4986_ = v___x_5025_;
goto v___jp_4985_;
}
else
{
uint64_t v_hash_5026_; 
v_hash_5026_ = lean_ctor_get_uint64(v_a_4971_, sizeof(void*)*2);
v___y_4986_ = v_hash_5026_;
goto v___jp_4985_;
}
v___jp_4985_:
{
uint64_t v___x_4987_; uint64_t v___x_4988_; uint64_t v_fold_4989_; uint64_t v___x_4990_; uint64_t v___x_4991_; uint64_t v___x_4992_; size_t v___x_4993_; size_t v___x_4994_; size_t v___x_4995_; size_t v___x_4996_; size_t v___x_4997_; lean_object* v_bkt_4998_; uint8_t v___x_4999_; 
v___x_4987_ = 32ULL;
v___x_4988_ = lean_uint64_shift_right(v___y_4986_, v___x_4987_);
v_fold_4989_ = lean_uint64_xor(v___y_4986_, v___x_4988_);
v___x_4990_ = 16ULL;
v___x_4991_ = lean_uint64_shift_right(v_fold_4989_, v___x_4990_);
v___x_4992_ = lean_uint64_xor(v_fold_4989_, v___x_4991_);
v___x_4993_ = lean_uint64_to_usize(v___x_4992_);
v___x_4994_ = lean_usize_of_nat(v___x_4984_);
v___x_4995_ = ((size_t)1ULL);
v___x_4996_ = lean_usize_sub(v___x_4994_, v___x_4995_);
v___x_4997_ = lean_usize_land(v___x_4993_, v___x_4996_);
v_bkt_4998_ = lean_array_uget_borrowed(v_buckets_4980_, v___x_4997_);
v___x_4999_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_4971_, v_bkt_4998_);
if (v___x_4999_ == 0)
{
lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v_size_x27_5003_; lean_object* v___x_5004_; lean_object* v_buckets_x27_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; uint8_t v___x_5011_; 
v___x_5000_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_5001_ = lean_array_push(v___x_5000_, v_a_4969_);
v___x_5002_ = lean_unsigned_to_nat(1u);
v_size_x27_5003_ = lean_nat_add(v_size_4979_, v___x_5002_);
lean_dec(v_size_4979_);
lean_inc(v_bkt_4998_);
v___x_5004_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5004_, 0, v_a_4971_);
lean_ctor_set(v___x_5004_, 1, v___x_5001_);
lean_ctor_set(v___x_5004_, 2, v_bkt_4998_);
v_buckets_x27_5005_ = lean_array_uset(v_buckets_4980_, v___x_4997_, v___x_5004_);
v___x_5006_ = lean_unsigned_to_nat(4u);
v___x_5007_ = lean_nat_mul(v_size_x27_5003_, v___x_5006_);
v___x_5008_ = lean_unsigned_to_nat(3u);
v___x_5009_ = lean_nat_div(v___x_5007_, v___x_5008_);
lean_dec(v___x_5007_);
v___x_5010_ = lean_array_get_size(v_buckets_x27_5005_);
v___x_5011_ = lean_nat_dec_le(v___x_5009_, v___x_5010_);
lean_dec(v___x_5009_);
if (v___x_5011_ == 0)
{
lean_object* v_val_5012_; lean_object* v___x_5014_; 
v_val_5012_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_5005_);
if (v_isShared_4983_ == 0)
{
lean_ctor_set(v___x_4982_, 1, v_val_5012_);
lean_ctor_set(v___x_4982_, 0, v_size_x27_5003_);
v___x_5014_ = v___x_4982_;
goto v_reusejp_5013_;
}
else
{
lean_object* v_reuseFailAlloc_5015_; 
v_reuseFailAlloc_5015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5015_, 0, v_size_x27_5003_);
lean_ctor_set(v_reuseFailAlloc_5015_, 1, v_val_5012_);
v___x_5014_ = v_reuseFailAlloc_5015_;
goto v_reusejp_5013_;
}
v_reusejp_5013_:
{
return v___x_5014_;
}
}
else
{
lean_object* v___x_5017_; 
if (v_isShared_4983_ == 0)
{
lean_ctor_set(v___x_4982_, 1, v_buckets_x27_5005_);
lean_ctor_set(v___x_4982_, 0, v_size_x27_5003_);
v___x_5017_ = v___x_4982_;
goto v_reusejp_5016_;
}
else
{
lean_object* v_reuseFailAlloc_5018_; 
v_reuseFailAlloc_5018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5018_, 0, v_size_x27_5003_);
lean_ctor_set(v_reuseFailAlloc_5018_, 1, v_buckets_x27_5005_);
v___x_5017_ = v_reuseFailAlloc_5018_;
goto v_reusejp_5016_;
}
v_reusejp_5016_:
{
return v___x_5017_;
}
}
}
else
{
lean_object* v___x_5019_; lean_object* v_buckets_x27_5020_; lean_object* v_bkt_x27_5021_; uint8_t v___x_5022_; 
lean_inc(v_bkt_4998_);
lean_del_object(v___x_4982_);
v___x_5019_ = lean_box(0);
v_buckets_x27_5020_ = lean_array_uset(v_buckets_4980_, v___x_4997_, v___x_5019_);
lean_inc(v_a_4971_);
v_bkt_x27_5021_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4969_, v_a_4971_, v_bkt_4998_);
v___x_5022_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_4971_, v_bkt_x27_5021_);
lean_dec(v_a_4971_);
if (v___x_5022_ == 0)
{
lean_object* v___x_5023_; lean_object* v___x_5024_; 
v___x_5023_ = lean_unsigned_to_nat(1u);
v___x_5024_ = lean_nat_sub(v_size_4979_, v___x_5023_);
lean_dec(v_size_4979_);
v___y_4973_ = v___x_4997_;
v___y_4974_ = v_bkt_x27_5021_;
v___y_4975_ = v_buckets_x27_5020_;
v___y_4976_ = v___x_5024_;
goto v___jp_4972_;
}
else
{
v___y_4973_ = v___x_4997_;
v___y_4974_ = v_bkt_x27_5021_;
v___y_4975_ = v_buckets_x27_5020_;
v___y_4976_ = v_size_4979_;
goto v___jp_4972_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_5028_, lean_object* v_as_5029_, size_t v_sz_5030_, size_t v_i_5031_, lean_object* v_b_5032_){
_start:
{
uint8_t v___x_5033_; 
v___x_5033_ = lean_usize_dec_lt(v_i_5031_, v_sz_5030_);
if (v___x_5033_ == 0)
{
lean_dec_ref(v_key_5028_);
return v_b_5032_;
}
else
{
lean_object* v_a_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; size_t v___x_5037_; size_t v___x_5038_; 
v_a_5034_ = lean_array_uget_borrowed(v_as_5029_, v_i_5031_);
lean_inc_ref(v_key_5028_);
lean_inc_n(v_a_5034_, 2);
v___x_5035_ = lean_apply_1(v_key_5028_, v_a_5034_);
v___x_5036_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5034_, v_b_5032_, v___x_5035_);
v___x_5037_ = ((size_t)1ULL);
v___x_5038_ = lean_usize_add(v_i_5031_, v___x_5037_);
v_i_5031_ = v___x_5038_;
v_b_5032_ = v___x_5036_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_5040_, lean_object* v_as_5041_, lean_object* v_sz_5042_, lean_object* v_i_5043_, lean_object* v_b_5044_){
_start:
{
size_t v_sz_boxed_5045_; size_t v_i_boxed_5046_; lean_object* v_res_5047_; 
v_sz_boxed_5045_ = lean_unbox_usize(v_sz_5042_);
lean_dec(v_sz_5042_);
v_i_boxed_5046_ = lean_unbox_usize(v_i_5043_);
lean_dec(v_i_5043_);
v_res_5047_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5040_, v_as_5041_, v_sz_boxed_5045_, v_i_boxed_5046_, v_b_5044_);
lean_dec_ref(v_as_5041_);
return v_res_5047_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
v___x_5048_ = lean_box(0);
v___x_5049_ = lean_unsigned_to_nat(16u);
v___x_5050_ = lean_mk_array(v___x_5049_, v___x_5048_);
return v___x_5050_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v_groups_5053_; 
v___x_5051_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_5052_ = lean_unsigned_to_nat(0u);
v_groups_5053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5053_, 0, v___x_5052_);
lean_ctor_set(v_groups_5053_, 1, v___x_5051_);
return v_groups_5053_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_5054_, lean_object* v_xs_5055_){
_start:
{
lean_object* v_groups_5056_; size_t v_sz_5057_; size_t v___x_5058_; lean_object* v___x_5059_; 
v_groups_5056_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_5057_ = lean_array_size(v_xs_5055_);
v___x_5058_ = ((size_t)0ULL);
v___x_5059_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5054_, v_xs_5055_, v_sz_5057_, v___x_5058_, v_groups_5056_);
return v___x_5059_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_5060_, lean_object* v_xs_5061_){
_start:
{
lean_object* v_res_5062_; 
v_res_5062_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5060_, v_xs_5061_);
lean_dec_ref(v_xs_5061_);
return v_res_5062_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_5064_){
_start:
{
lean_object* v___f_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; lean_object* v___y_5069_; uint8_t v___y_5070_; 
v___f_5066_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_5067_ = lean_unsigned_to_nat(0u);
v___x_5068_ = lean_array_get_size(v_infos_5064_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_5064_, v___x_5067_, v___x_5068_);
v___y_5069_ = _res.v0;
v___y_5070_ = _res.v1;
}
if (v___y_5070_ == 0)
{
lean_object* v___y_5072_; lean_object* v___x_5079_; lean_object* v_size_5080_; lean_object* v_buckets_5081_; lean_object* v___x_5082_; lean_object* v___x_5083_; uint8_t v___x_5084_; 
v___x_5079_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_5066_, v___y_5069_);
v_size_5080_ = lean_ctor_get(v___x_5079_, 0);
lean_inc(v_size_5080_);
v_buckets_5081_ = lean_ctor_get(v___x_5079_, 1);
lean_inc_ref(v_buckets_5081_);
lean_dec_ref(v___x_5079_);
v___x_5082_ = lean_mk_empty_array_with_capacity(v_size_5080_);
lean_dec(v_size_5080_);
v___x_5083_ = lean_array_get_size(v_buckets_5081_);
v___x_5084_ = lean_nat_dec_lt(v___x_5067_, v___x_5083_);
if (v___x_5084_ == 0)
{
lean_dec_ref(v_buckets_5081_);
v___y_5072_ = v___x_5082_;
goto v___jp_5071_;
}
else
{
size_t v___x_5085_; size_t v___x_5086_; lean_object* v___x_5087_; 
v___x_5085_ = ((size_t)0ULL);
v___x_5086_ = lean_usize_of_nat(v___x_5083_);
v___x_5087_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_5081_, v___x_5085_, v___x_5086_, v___x_5082_);
lean_dec_ref(v_buckets_5081_);
v___y_5072_ = v___x_5087_;
goto v___jp_5071_;
}
v___jp_5071_:
{
lean_object* v_r_5073_; size_t v_sz_5074_; size_t v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; uint8_t v_tag_5078_; 
v_r_5073_ = lean_box(1);
v_sz_5074_ = lean_array_size(v___y_5072_);
v___x_5075_ = ((size_t)0ULL);
v___x_5076_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_5072_, v_sz_5074_, v___x_5075_, v_r_5073_);
lean_dec_ref(v___y_5072_);
v___x_5077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5077_, 0, v___y_5069_);
lean_ctor_set(v___x_5077_, 1, v___x_5076_);
v_tag_5078_ = 0;
struct lean_results_1 _res = {v___x_5077_, v_tag_5078_};
return _res;
}
}
else
{
uint8_t v_tag_5088_; 
v_tag_5088_ = 1;
struct lean_results_1 _res = {v___y_5069_, v_tag_5088_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_5089_, lean_object* v_a_5090_){
_start:
{
lean_object* v_res_5091_; 
{
struct lean_results_1 _res = l_Lean_Server_DirectImports_convertImportInfos(v_infos_5089_);
v_res_5091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5091_, 0, _res.v0);
}
lean_dec_ref(v_infos_5089_);
return v_res_5091_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_5092_, lean_object* v_k_5093_, lean_object* v_v_5094_, lean_object* v_t_5095_, lean_object* v_hl_5096_){
_start:
{
lean_object* v___x_5097_; 
v___x_5097_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5093_, v_v_5094_, v_t_5095_);
return v___x_5097_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_5098_, lean_object* v_key_5099_, lean_object* v_xs_5100_){
_start:
{
lean_object* v___x_5101_; 
v___x_5101_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5099_, v_xs_5100_);
return v___x_5101_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_5102_, lean_object* v_key_5103_, lean_object* v_xs_5104_){
_start:
{
lean_object* v_res_5105_; 
v_res_5105_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_5102_, v_key_5103_, v_xs_5104_);
lean_dec_ref(v_xs_5104_);
return v_res_5105_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_5106_, lean_object* v_a_5107_, lean_object* v_m_5108_, lean_object* v_a_5109_){
_start:
{
lean_object* v___x_5110_; 
v___x_5110_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5107_, v_m_5108_, v_a_5109_);
return v___x_5110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_5111_, lean_object* v_key_5112_, lean_object* v_as_5113_, size_t v_sz_5114_, size_t v_i_5115_, lean_object* v_b_5116_){
_start:
{
lean_object* v___x_5117_; 
v___x_5117_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5112_, v_as_5113_, v_sz_5114_, v_i_5115_, v_b_5116_);
return v___x_5117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_5118_, lean_object* v_key_5119_, lean_object* v_as_5120_, lean_object* v_sz_5121_, lean_object* v_i_5122_, lean_object* v_b_5123_){
_start:
{
size_t v_sz_boxed_5124_; size_t v_i_boxed_5125_; lean_object* v_res_5126_; 
v_sz_boxed_5124_ = lean_unbox_usize(v_sz_5121_);
lean_dec(v_sz_5121_);
v_i_boxed_5125_ = lean_unbox_usize(v_i_5122_);
lean_dec(v_i_5122_);
v_res_5126_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_5118_, v_key_5119_, v_as_5120_, v_sz_boxed_5124_, v_i_boxed_5125_, v_b_5123_);
lean_dec_ref(v_as_5120_);
return v_res_5126_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_5127_, lean_object* v_a_5128_, lean_object* v_x_5129_){
_start:
{
uint8_t v___x_5130_; 
v___x_5130_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5128_, v_x_5129_);
return v___x_5130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_5131_, lean_object* v_a_5132_, lean_object* v_x_5133_){
_start:
{
uint8_t v_res_5134_; lean_object* v_r_5135_; 
v_res_5134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_5131_, v_a_5132_, v_x_5133_);
lean_dec(v_x_5133_);
lean_dec(v_a_5132_);
v_r_5135_ = lean_box(v_res_5134_);
return v_r_5135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_5136_, lean_object* v_data_5137_){
_start:
{
lean_object* v___x_5138_; 
v___x_5138_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_5137_);
return v___x_5138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_5139_, lean_object* v_a_5140_, lean_object* v_a_5141_, lean_object* v_x_5142_){
_start:
{
lean_object* v___x_5143_; 
v___x_5143_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5140_, v_a_5141_, v_x_5142_);
return v___x_5143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_5144_, lean_object* v_i_5145_, lean_object* v_source_5146_, lean_object* v_target_5147_){
_start:
{
lean_object* v___x_5148_; 
v___x_5148_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_5145_, v_source_5146_, v_target_5147_);
return v___x_5148_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_5149_, lean_object* v_x_5150_, lean_object* v_x_5151_){
_start:
{
lean_object* v___x_5152_; 
v___x_5152_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_5150_, v_x_5151_);
return v___x_5152_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_5153_){
_start:
{
lean_object* v_isSetupFailure_x3f_5154_; 
v_isSetupFailure_x3f_5154_ = lean_ctor_get(v_i_5153_, 3);
if (!lean_is_scalar(v_isSetupFailure_x3f_5154_))
{
lean_object* v_val_5156_; uint8_t v___x_5157_; 
v_val_5156_ = lean_ctor_get(v_isSetupFailure_x3f_5154_, 0);
v___x_5157_ = lean_unbox(v_val_5156_);
if (v___x_5157_ == 0)
{
uint8_t v___x_5158_; 
v___x_5158_ = 1;
return v___x_5158_;
}
else
{
uint8_t v___x_5159_; 
v___x_5159_ = 0;
return v___x_5159_;
}
}
else
{
uint8_t v___x_5155_; 
v___x_5155_ = 0;
return v___x_5155_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_5160_){
_start:
{
uint8_t v_res_5161_; lean_object* v_r_5162_; 
v_res_5161_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_5160_);
lean_dec_ref(v_i_5160_);
v_r_5162_ = lean_box(v_res_5161_);
return v_r_5162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_addIlean(lean_object* v_self_5168_, lean_object* v_path_5169_, lean_object* v_ilean_5170_){
_start:
{
lean_object* v_module_5172_; lean_object* v_directImports_5173_; lean_object* v_references_5174_; lean_object* v_decls_5175_; lean_object* v___x_5177_; uint8_t v_isShared_5178_; uint8_t v_isSharedCheck_5201_; 
v_module_5172_ = lean_ctor_get(v_ilean_5170_, 1);
v_directImports_5173_ = lean_ctor_get(v_ilean_5170_, 2);
v_references_5174_ = lean_ctor_get(v_ilean_5170_, 3);
v_decls_5175_ = lean_ctor_get(v_ilean_5170_, 4);
v_isSharedCheck_5201_ = !lean_is_exclusive(v_ilean_5170_);
if (v_isSharedCheck_5201_ == 0)
{
lean_object* v_unused_5202_; 
v_unused_5202_ = lean_ctor_get(v_ilean_5170_, 0);
lean_dec(v_unused_5202_);
v___x_5177_ = v_ilean_5170_;
v_isShared_5178_ = v_isSharedCheck_5201_;
goto v_resetjp_5176_;
}
else
{
lean_inc(v_decls_5175_);
lean_inc(v_references_5174_);
lean_inc(v_directImports_5173_);
lean_inc(v_module_5172_);
lean_dec(v_ilean_5170_);
v___x_5177_ = lean_box(0);
v_isShared_5178_ = v_isSharedCheck_5201_;
goto v_resetjp_5176_;
}
v_resetjp_5176_:
{
lean_object* v___y_5179_; uint8_t v___y_5180_; 
lean_inc(v_module_5172_);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_module_5172_);
v___y_5179_ = _res.v0;
v___y_5180_ = _res.v1;
}
if (v___y_5180_ == 0)
{
if (lean_obj_tag(v___y_5179_) == 1)
{
lean_object* v_val_5181_; lean_object* v___y_5182_; uint8_t v___y_5183_; 
v_val_5181_ = lean_ctor_get(v___y_5179_, 0);
lean_inc(v_val_5181_);
lean_dec_ref_known(v___y_5179_, 1);
{
struct lean_results_1 _res = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_5173_);
v___y_5182_ = _res.v0;
v___y_5183_ = _res.v1;
}
lean_dec_ref(v_directImports_5173_);
if (v___y_5183_ == 0)
{
lean_object* v_ileans_5184_; lean_object* v_workers_5185_; lean_object* v___x_5187_; uint8_t v_isShared_5188_; uint8_t v_isSharedCheck_5197_; 
v_ileans_5184_ = lean_ctor_get(v_self_5168_, 0);
v_workers_5185_ = lean_ctor_get(v_self_5168_, 1);
v_isSharedCheck_5197_ = !lean_is_exclusive(v_self_5168_);
if (v_isSharedCheck_5197_ == 0)
{
v___x_5187_ = v_self_5168_;
v_isShared_5188_ = v_isSharedCheck_5197_;
goto v_resetjp_5186_;
}
else
{
lean_inc(v_workers_5185_);
lean_inc(v_ileans_5184_);
lean_dec(v_self_5168_);
v___x_5187_ = lean_box(0);
v_isShared_5188_ = v_isSharedCheck_5197_;
goto v_resetjp_5186_;
}
v_resetjp_5186_:
{
lean_object* v___x_5190_; 
if (v_isShared_5178_ == 0)
{
lean_ctor_set(v___x_5177_, 2, v___y_5182_);
lean_ctor_set(v___x_5177_, 1, v_path_5169_);
lean_ctor_set(v___x_5177_, 0, v_val_5181_);
v___x_5190_ = v___x_5177_;
goto v_reusejp_5189_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v_val_5181_);
lean_ctor_set(v_reuseFailAlloc_5196_, 1, v_path_5169_);
lean_ctor_set(v_reuseFailAlloc_5196_, 2, v___y_5182_);
lean_ctor_set(v_reuseFailAlloc_5196_, 3, v_references_5174_);
lean_ctor_set(v_reuseFailAlloc_5196_, 4, v_decls_5175_);
v___x_5190_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5189_;
}
v_reusejp_5189_:
{
lean_object* v___x_5191_; lean_object* v___x_5193_; 
v___x_5191_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_5172_, v___x_5190_, v_ileans_5184_);
if (v_isShared_5188_ == 0)
{
lean_ctor_set(v___x_5187_, 0, v___x_5191_);
v___x_5193_ = v___x_5187_;
goto v_reusejp_5192_;
}
else
{
lean_object* v_reuseFailAlloc_5195_; 
v_reuseFailAlloc_5195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5195_, 0, v___x_5191_);
lean_ctor_set(v_reuseFailAlloc_5195_, 1, v_workers_5185_);
v___x_5193_ = v_reuseFailAlloc_5195_;
goto v_reusejp_5192_;
}
v_reusejp_5192_:
{
uint8_t v_tag_5194_; 
v_tag_5194_ = 0;
struct lean_results_1 _res = {v___x_5193_, v_tag_5194_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5198_; 
lean_dec(v_val_5181_);
lean_del_object(v___x_5177_);
lean_dec(v_decls_5175_);
lean_dec(v_references_5174_);
lean_dec(v_module_5172_);
lean_dec_ref(v_path_5169_);
lean_dec_ref(v_self_5168_);
v_tag_5198_ = 1;
struct lean_results_1 _res = {v___y_5182_, v_tag_5198_};
return _res;
}
}
else
{
uint8_t v_tag_5199_; 
lean_dec(v___y_5179_);
lean_del_object(v___x_5177_);
lean_dec(v_decls_5175_);
lean_dec(v_references_5174_);
lean_dec_ref(v_directImports_5173_);
lean_dec(v_module_5172_);
lean_dec_ref(v_path_5169_);
v_tag_5199_ = 0;
struct lean_results_1 _res = {v_self_5168_, v_tag_5199_};
return _res;
}
}
else
{
uint8_t v_tag_5200_; 
lean_del_object(v___x_5177_);
lean_dec(v_decls_5175_);
lean_dec(v_references_5174_);
lean_dec_ref(v_directImports_5173_);
lean_dec(v_module_5172_);
lean_dec_ref(v_path_5169_);
lean_dec_ref(v_self_5168_);
v_tag_5200_ = 1;
struct lean_results_1 _res = {v___y_5179_, v_tag_5200_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_5203_, lean_object* v_path_5204_, lean_object* v_ilean_5205_, lean_object* v_a_5206_){
_start:
{
lean_object* v_res_5207_; 
{
struct lean_results_1 _res = l_Lean_Server_References_addIlean(v_self_5203_, v_path_5204_, v_ilean_5205_);
v_res_5207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5207_, 0, _res.v0);
}
return v_res_5207_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_5208_, lean_object* v_t_5209_){
_start:
{
if (!lean_is_scalar(v_t_5209_))
{
lean_object* v_v_5210_; lean_object* v_k_5211_; lean_object* v_l_5212_; lean_object* v_r_5213_; lean_object* v_ileanPath_5214_; uint8_t v___x_5215_; 
v_v_5210_ = lean_ctor_get(v_t_5209_, 2);
lean_inc(v_v_5210_);
v_k_5211_ = lean_ctor_get(v_t_5209_, 1);
lean_inc(v_k_5211_);
v_l_5212_ = lean_ctor_get(v_t_5209_, 3);
lean_inc(v_l_5212_);
v_r_5213_ = lean_ctor_get(v_t_5209_, 4);
lean_inc(v_r_5213_);
lean_dec_ref_known(v_t_5209_, 5);
v_ileanPath_5214_ = lean_ctor_get(v_v_5210_, 1);
v___x_5215_ = lean_string_dec_eq(v_ileanPath_5214_, v_path_5208_);
if (v___x_5215_ == 0)
{
lean_object* v_impl_5216_; lean_object* v_impl_5217_; lean_object* v___x_5218_; 
lean_dec(v_k_5211_);
lean_dec(v_v_5210_);
v_impl_5216_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5208_, v_l_5212_);
v_impl_5217_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5208_, v_r_5213_);
v___x_5218_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_5216_, v_impl_5217_);
return v___x_5218_;
}
else
{
lean_object* v_impl_5219_; lean_object* v_impl_5220_; lean_object* v___x_5221_; 
v_impl_5219_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5208_, v_l_5212_);
v_impl_5220_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5208_, v_r_5213_);
v___x_5221_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_5211_, v_v_5210_, v_impl_5219_, v_impl_5220_);
return v___x_5221_;
}
}
else
{
return v_t_5209_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_5222_, lean_object* v_t_5223_){
_start:
{
lean_object* v_res_5224_; 
v_res_5224_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5222_, v_t_5223_);
lean_dec_ref(v_path_5222_);
return v_res_5224_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_5225_, lean_object* v_t_5226_){
_start:
{
if (!lean_is_scalar(v_t_5226_))
{
lean_object* v_k_5227_; lean_object* v_v_5228_; lean_object* v_l_5229_; lean_object* v_r_5230_; lean_object* v___x_5232_; uint8_t v_isShared_5233_; uint8_t v_isSharedCheck_5857_; 
v_k_5227_ = lean_ctor_get(v_t_5226_, 1);
v_v_5228_ = lean_ctor_get(v_t_5226_, 2);
v_l_5229_ = lean_ctor_get(v_t_5226_, 3);
v_r_5230_ = lean_ctor_get(v_t_5226_, 4);
v_isSharedCheck_5857_ = !lean_is_exclusive(v_t_5226_);
if (v_isSharedCheck_5857_ == 0)
{
lean_object* v_unused_5858_; 
v_unused_5858_ = lean_ctor_get(v_t_5226_, 0);
lean_dec(v_unused_5858_);
v___x_5232_ = v_t_5226_;
v_isShared_5233_ = v_isSharedCheck_5857_;
goto v_resetjp_5231_;
}
else
{
lean_inc(v_r_5230_);
lean_inc(v_l_5229_);
lean_inc(v_v_5228_);
lean_inc(v_k_5227_);
lean_dec(v_t_5226_);
v___x_5232_ = lean_box(0);
v_isShared_5233_ = v_isSharedCheck_5857_;
goto v_resetjp_5231_;
}
v_resetjp_5231_:
{
uint8_t v___x_5234_; 
v___x_5234_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5225_, v_k_5227_);
switch(v___x_5234_)
{
case 0:
{
lean_object* v_impl_5235_; lean_object* v___x_5236_; 
v_impl_5235_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5225_, v_l_5229_);
v___x_5236_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5235_))
{
if (!lean_is_scalar(v_r_5230_))
{
lean_object* v_size_5237_; lean_object* v_size_5238_; lean_object* v_k_5239_; lean_object* v_v_5240_; lean_object* v_l_5241_; lean_object* v_r_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; uint8_t v___x_5245_; 
v_size_5237_ = lean_ctor_get(v_impl_5235_, 0);
v_size_5238_ = lean_ctor_get(v_r_5230_, 0);
v_k_5239_ = lean_ctor_get(v_r_5230_, 1);
v_v_5240_ = lean_ctor_get(v_r_5230_, 2);
v_l_5241_ = lean_ctor_get(v_r_5230_, 3);
lean_inc(v_l_5241_);
v_r_5242_ = lean_ctor_get(v_r_5230_, 4);
v___x_5243_ = lean_unsigned_to_nat(3u);
v___x_5244_ = lean_nat_mul(v___x_5243_, v_size_5237_);
v___x_5245_ = lean_nat_dec_lt(v___x_5244_, v_size_5238_);
lean_dec(v___x_5244_);
if (v___x_5245_ == 0)
{
lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5249_; 
lean_dec(v_l_5241_);
v___x_5246_ = lean_nat_add(v___x_5236_, v_size_5237_);
v___x_5247_ = lean_nat_add(v___x_5246_, v_size_5238_);
lean_dec(v___x_5246_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 3, v_impl_5235_);
lean_ctor_set(v___x_5232_, 0, v___x_5247_);
v___x_5249_ = v___x_5232_;
goto v_reusejp_5248_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v___x_5247_);
lean_ctor_set(v_reuseFailAlloc_5250_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5250_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5250_, 3, v_impl_5235_);
lean_ctor_set(v_reuseFailAlloc_5250_, 4, v_r_5230_);
v___x_5249_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5248_;
}
v_reusejp_5248_:
{
return v___x_5249_;
}
}
else
{
lean_object* v___x_5252_; uint8_t v_isShared_5253_; uint8_t v_isSharedCheck_5305_; 
lean_inc(v_r_5242_);
lean_inc(v_v_5240_);
lean_inc(v_k_5239_);
lean_inc(v_size_5238_);
v_isSharedCheck_5305_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5305_ == 0)
{
lean_object* v_unused_5306_; lean_object* v_unused_5307_; lean_object* v_unused_5308_; lean_object* v_unused_5309_; lean_object* v_unused_5310_; 
v_unused_5306_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5306_);
v_unused_5307_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5307_);
v_unused_5308_ = lean_ctor_get(v_r_5230_, 2);
lean_dec(v_unused_5308_);
v_unused_5309_ = lean_ctor_get(v_r_5230_, 1);
lean_dec(v_unused_5309_);
v_unused_5310_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5310_);
v___x_5252_ = v_r_5230_;
v_isShared_5253_ = v_isSharedCheck_5305_;
goto v_resetjp_5251_;
}
else
{
lean_dec(v_r_5230_);
v___x_5252_ = lean_box(0);
v_isShared_5253_ = v_isSharedCheck_5305_;
goto v_resetjp_5251_;
}
v_resetjp_5251_:
{
lean_object* v_size_5254_; lean_object* v_k_5255_; lean_object* v_v_5256_; lean_object* v_l_5257_; lean_object* v_r_5258_; lean_object* v_size_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; uint8_t v___x_5262_; 
v_size_5254_ = lean_ctor_get(v_l_5241_, 0);
v_k_5255_ = lean_ctor_get(v_l_5241_, 1);
v_v_5256_ = lean_ctor_get(v_l_5241_, 2);
v_l_5257_ = lean_ctor_get(v_l_5241_, 3);
v_r_5258_ = lean_ctor_get(v_l_5241_, 4);
v_size_5259_ = lean_ctor_get(v_r_5242_, 0);
v___x_5260_ = lean_unsigned_to_nat(2u);
v___x_5261_ = lean_nat_mul(v___x_5260_, v_size_5259_);
v___x_5262_ = lean_nat_dec_lt(v_size_5254_, v___x_5261_);
lean_dec(v___x_5261_);
if (v___x_5262_ == 0)
{
lean_object* v___x_5264_; uint8_t v_isShared_5265_; uint8_t v_isSharedCheck_5290_; 
lean_inc(v_r_5258_);
lean_inc(v_l_5257_);
lean_inc(v_v_5256_);
lean_inc(v_k_5255_);
v_isSharedCheck_5290_ = !lean_is_exclusive(v_l_5241_);
if (v_isSharedCheck_5290_ == 0)
{
lean_object* v_unused_5291_; lean_object* v_unused_5292_; lean_object* v_unused_5293_; lean_object* v_unused_5294_; lean_object* v_unused_5295_; 
v_unused_5291_ = lean_ctor_get(v_l_5241_, 4);
lean_dec(v_unused_5291_);
v_unused_5292_ = lean_ctor_get(v_l_5241_, 3);
lean_dec(v_unused_5292_);
v_unused_5293_ = lean_ctor_get(v_l_5241_, 2);
lean_dec(v_unused_5293_);
v_unused_5294_ = lean_ctor_get(v_l_5241_, 1);
lean_dec(v_unused_5294_);
v_unused_5295_ = lean_ctor_get(v_l_5241_, 0);
lean_dec(v_unused_5295_);
v___x_5264_ = v_l_5241_;
v_isShared_5265_ = v_isSharedCheck_5290_;
goto v_resetjp_5263_;
}
else
{
lean_dec(v_l_5241_);
v___x_5264_ = lean_box(0);
v_isShared_5265_ = v_isSharedCheck_5290_;
goto v_resetjp_5263_;
}
v_resetjp_5263_:
{
lean_object* v___x_5266_; lean_object* v___x_5267_; lean_object* v___y_5269_; lean_object* v___y_5270_; lean_object* v___y_5271_; lean_object* v___y_5280_; 
v___x_5266_ = lean_nat_add(v___x_5236_, v_size_5237_);
v___x_5267_ = lean_nat_add(v___x_5266_, v_size_5238_);
lean_dec(v_size_5238_);
if (!lean_is_scalar(v_l_5257_))
{
lean_object* v_size_5288_; 
v_size_5288_ = lean_ctor_get(v_l_5257_, 0);
lean_inc(v_size_5288_);
v___y_5280_ = v_size_5288_;
goto v___jp_5279_;
}
else
{
lean_object* v___x_5289_; 
v___x_5289_ = lean_unsigned_to_nat(0u);
v___y_5280_ = v___x_5289_;
goto v___jp_5279_;
}
v___jp_5268_:
{
lean_object* v___x_5272_; lean_object* v___x_5274_; 
v___x_5272_ = lean_nat_add(v___y_5269_, v___y_5271_);
lean_dec(v___y_5271_);
lean_dec(v___y_5269_);
if (v_isShared_5265_ == 0)
{
lean_ctor_set(v___x_5264_, 4, v_r_5242_);
lean_ctor_set(v___x_5264_, 3, v_r_5258_);
lean_ctor_set(v___x_5264_, 2, v_v_5240_);
lean_ctor_set(v___x_5264_, 1, v_k_5239_);
lean_ctor_set(v___x_5264_, 0, v___x_5272_);
v___x_5274_ = v___x_5264_;
goto v_reusejp_5273_;
}
else
{
lean_object* v_reuseFailAlloc_5278_; 
v_reuseFailAlloc_5278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5278_, 0, v___x_5272_);
lean_ctor_set(v_reuseFailAlloc_5278_, 1, v_k_5239_);
lean_ctor_set(v_reuseFailAlloc_5278_, 2, v_v_5240_);
lean_ctor_set(v_reuseFailAlloc_5278_, 3, v_r_5258_);
lean_ctor_set(v_reuseFailAlloc_5278_, 4, v_r_5242_);
v___x_5274_ = v_reuseFailAlloc_5278_;
goto v_reusejp_5273_;
}
v_reusejp_5273_:
{
lean_object* v___x_5276_; 
if (v_isShared_5253_ == 0)
{
lean_ctor_set(v___x_5252_, 4, v___x_5274_);
lean_ctor_set(v___x_5252_, 3, v___y_5270_);
lean_ctor_set(v___x_5252_, 2, v_v_5256_);
lean_ctor_set(v___x_5252_, 1, v_k_5255_);
lean_ctor_set(v___x_5252_, 0, v___x_5267_);
v___x_5276_ = v___x_5252_;
goto v_reusejp_5275_;
}
else
{
lean_object* v_reuseFailAlloc_5277_; 
v_reuseFailAlloc_5277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5277_, 0, v___x_5267_);
lean_ctor_set(v_reuseFailAlloc_5277_, 1, v_k_5255_);
lean_ctor_set(v_reuseFailAlloc_5277_, 2, v_v_5256_);
lean_ctor_set(v_reuseFailAlloc_5277_, 3, v___y_5270_);
lean_ctor_set(v_reuseFailAlloc_5277_, 4, v___x_5274_);
v___x_5276_ = v_reuseFailAlloc_5277_;
goto v_reusejp_5275_;
}
v_reusejp_5275_:
{
return v___x_5276_;
}
}
}
v___jp_5279_:
{
lean_object* v___x_5281_; lean_object* v___x_5283_; 
v___x_5281_ = lean_nat_add(v___x_5266_, v___y_5280_);
lean_dec(v___y_5280_);
lean_dec(v___x_5266_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_l_5257_);
lean_ctor_set(v___x_5232_, 3, v_impl_5235_);
lean_ctor_set(v___x_5232_, 0, v___x_5281_);
v___x_5283_ = v___x_5232_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5287_; 
v_reuseFailAlloc_5287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5287_, 0, v___x_5281_);
lean_ctor_set(v_reuseFailAlloc_5287_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5287_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5287_, 3, v_impl_5235_);
lean_ctor_set(v_reuseFailAlloc_5287_, 4, v_l_5257_);
v___x_5283_ = v_reuseFailAlloc_5287_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
lean_object* v___x_5284_; 
v___x_5284_ = lean_nat_add(v___x_5236_, v_size_5259_);
if (!lean_is_scalar(v_r_5258_))
{
lean_object* v_size_5285_; 
v_size_5285_ = lean_ctor_get(v_r_5258_, 0);
lean_inc(v_size_5285_);
v___y_5269_ = v___x_5284_;
v___y_5270_ = v___x_5283_;
v___y_5271_ = v_size_5285_;
goto v___jp_5268_;
}
else
{
lean_object* v___x_5286_; 
v___x_5286_ = lean_unsigned_to_nat(0u);
v___y_5269_ = v___x_5284_;
v___y_5270_ = v___x_5283_;
v___y_5271_ = v___x_5286_;
goto v___jp_5268_;
}
}
}
}
}
else
{
lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5300_; 
v___x_5296_ = lean_nat_add(v___x_5236_, v_size_5237_);
v___x_5297_ = lean_nat_add(v___x_5296_, v_size_5238_);
lean_dec(v_size_5238_);
v___x_5298_ = lean_nat_add(v___x_5296_, v_size_5254_);
lean_dec(v___x_5296_);
if (v_isShared_5253_ == 0)
{
lean_ctor_set(v___x_5252_, 4, v_l_5241_);
lean_ctor_set(v___x_5252_, 3, v_impl_5235_);
lean_ctor_set(v___x_5252_, 2, v_v_5228_);
lean_ctor_set(v___x_5252_, 1, v_k_5227_);
lean_ctor_set(v___x_5252_, 0, v___x_5298_);
v___x_5300_ = v___x_5252_;
goto v_reusejp_5299_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v___x_5298_);
lean_ctor_set(v_reuseFailAlloc_5304_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5304_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5304_, 3, v_impl_5235_);
lean_ctor_set(v_reuseFailAlloc_5304_, 4, v_l_5241_);
v___x_5300_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5299_;
}
v_reusejp_5299_:
{
lean_object* v___x_5302_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_r_5242_);
lean_ctor_set(v___x_5232_, 3, v___x_5300_);
lean_ctor_set(v___x_5232_, 2, v_v_5240_);
lean_ctor_set(v___x_5232_, 1, v_k_5239_);
lean_ctor_set(v___x_5232_, 0, v___x_5297_);
v___x_5302_ = v___x_5232_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5303_; 
v_reuseFailAlloc_5303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5303_, 0, v___x_5297_);
lean_ctor_set(v_reuseFailAlloc_5303_, 1, v_k_5239_);
lean_ctor_set(v_reuseFailAlloc_5303_, 2, v_v_5240_);
lean_ctor_set(v_reuseFailAlloc_5303_, 3, v___x_5300_);
lean_ctor_set(v_reuseFailAlloc_5303_, 4, v_r_5242_);
v___x_5302_ = v_reuseFailAlloc_5303_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
return v___x_5302_;
}
}
}
}
}
}
else
{
lean_object* v_size_5311_; lean_object* v___x_5312_; lean_object* v___x_5314_; 
v_size_5311_ = lean_ctor_get(v_impl_5235_, 0);
v___x_5312_ = lean_nat_add(v___x_5236_, v_size_5311_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 3, v_impl_5235_);
lean_ctor_set(v___x_5232_, 0, v___x_5312_);
v___x_5314_ = v___x_5232_;
goto v_reusejp_5313_;
}
else
{
lean_object* v_reuseFailAlloc_5315_; 
v_reuseFailAlloc_5315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5315_, 0, v___x_5312_);
lean_ctor_set(v_reuseFailAlloc_5315_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5315_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5315_, 3, v_impl_5235_);
lean_ctor_set(v_reuseFailAlloc_5315_, 4, v_r_5230_);
v___x_5314_ = v_reuseFailAlloc_5315_;
goto v_reusejp_5313_;
}
v_reusejp_5313_:
{
return v___x_5314_;
}
}
}
else
{
if (!lean_is_scalar(v_r_5230_))
{
lean_object* v_l_5316_; 
v_l_5316_ = lean_ctor_get(v_r_5230_, 3);
lean_inc(v_l_5316_);
if (!lean_is_scalar(v_l_5316_))
{
lean_object* v_r_5317_; 
v_r_5317_ = lean_ctor_get(v_r_5230_, 4);
lean_inc(v_r_5317_);
if (!lean_is_scalar(v_r_5317_))
{
lean_object* v_size_5318_; lean_object* v_k_5319_; lean_object* v_v_5320_; lean_object* v___x_5322_; uint8_t v_isShared_5323_; uint8_t v_isSharedCheck_5333_; 
v_size_5318_ = lean_ctor_get(v_r_5230_, 0);
v_k_5319_ = lean_ctor_get(v_r_5230_, 1);
v_v_5320_ = lean_ctor_get(v_r_5230_, 2);
v_isSharedCheck_5333_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5333_ == 0)
{
lean_object* v_unused_5334_; lean_object* v_unused_5335_; 
v_unused_5334_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5334_);
v_unused_5335_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5335_);
v___x_5322_ = v_r_5230_;
v_isShared_5323_ = v_isSharedCheck_5333_;
goto v_resetjp_5321_;
}
else
{
lean_inc(v_v_5320_);
lean_inc(v_k_5319_);
lean_inc(v_size_5318_);
lean_dec(v_r_5230_);
v___x_5322_ = lean_box(0);
v_isShared_5323_ = v_isSharedCheck_5333_;
goto v_resetjp_5321_;
}
v_resetjp_5321_:
{
lean_object* v_size_5324_; lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5328_; 
v_size_5324_ = lean_ctor_get(v_l_5316_, 0);
v___x_5325_ = lean_nat_add(v___x_5236_, v_size_5318_);
lean_dec(v_size_5318_);
v___x_5326_ = lean_nat_add(v___x_5236_, v_size_5324_);
if (v_isShared_5323_ == 0)
{
lean_ctor_set(v___x_5322_, 4, v_l_5316_);
lean_ctor_set(v___x_5322_, 3, v_impl_5235_);
lean_ctor_set(v___x_5322_, 2, v_v_5228_);
lean_ctor_set(v___x_5322_, 1, v_k_5227_);
lean_ctor_set(v___x_5322_, 0, v___x_5326_);
v___x_5328_ = v___x_5322_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5332_; 
v_reuseFailAlloc_5332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5332_, 0, v___x_5326_);
lean_ctor_set(v_reuseFailAlloc_5332_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5332_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5332_, 3, v_impl_5235_);
lean_ctor_set(v_reuseFailAlloc_5332_, 4, v_l_5316_);
v___x_5328_ = v_reuseFailAlloc_5332_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
lean_object* v___x_5330_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_r_5317_);
lean_ctor_set(v___x_5232_, 3, v___x_5328_);
lean_ctor_set(v___x_5232_, 2, v_v_5320_);
lean_ctor_set(v___x_5232_, 1, v_k_5319_);
lean_ctor_set(v___x_5232_, 0, v___x_5325_);
v___x_5330_ = v___x_5232_;
goto v_reusejp_5329_;
}
else
{
lean_object* v_reuseFailAlloc_5331_; 
v_reuseFailAlloc_5331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5331_, 0, v___x_5325_);
lean_ctor_set(v_reuseFailAlloc_5331_, 1, v_k_5319_);
lean_ctor_set(v_reuseFailAlloc_5331_, 2, v_v_5320_);
lean_ctor_set(v_reuseFailAlloc_5331_, 3, v___x_5328_);
lean_ctor_set(v_reuseFailAlloc_5331_, 4, v_r_5317_);
v___x_5330_ = v_reuseFailAlloc_5331_;
goto v_reusejp_5329_;
}
v_reusejp_5329_:
{
return v___x_5330_;
}
}
}
}
else
{
lean_object* v_k_5336_; lean_object* v_v_5337_; lean_object* v___x_5339_; uint8_t v_isShared_5340_; uint8_t v_isSharedCheck_5360_; 
v_k_5336_ = lean_ctor_get(v_r_5230_, 1);
v_v_5337_ = lean_ctor_get(v_r_5230_, 2);
v_isSharedCheck_5360_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5360_ == 0)
{
lean_object* v_unused_5361_; lean_object* v_unused_5362_; lean_object* v_unused_5363_; 
v_unused_5361_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5361_);
v_unused_5362_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5362_);
v_unused_5363_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5363_);
v___x_5339_ = v_r_5230_;
v_isShared_5340_ = v_isSharedCheck_5360_;
goto v_resetjp_5338_;
}
else
{
lean_inc(v_v_5337_);
lean_inc(v_k_5336_);
lean_dec(v_r_5230_);
v___x_5339_ = lean_box(0);
v_isShared_5340_ = v_isSharedCheck_5360_;
goto v_resetjp_5338_;
}
v_resetjp_5338_:
{
lean_object* v_k_5341_; lean_object* v_v_5342_; lean_object* v___x_5344_; uint8_t v_isShared_5345_; uint8_t v_isSharedCheck_5356_; 
v_k_5341_ = lean_ctor_get(v_l_5316_, 1);
v_v_5342_ = lean_ctor_get(v_l_5316_, 2);
v_isSharedCheck_5356_ = !lean_is_exclusive(v_l_5316_);
if (v_isSharedCheck_5356_ == 0)
{
lean_object* v_unused_5357_; lean_object* v_unused_5358_; lean_object* v_unused_5359_; 
v_unused_5357_ = lean_ctor_get(v_l_5316_, 4);
lean_dec(v_unused_5357_);
v_unused_5358_ = lean_ctor_get(v_l_5316_, 3);
lean_dec(v_unused_5358_);
v_unused_5359_ = lean_ctor_get(v_l_5316_, 0);
lean_dec(v_unused_5359_);
v___x_5344_ = v_l_5316_;
v_isShared_5345_ = v_isSharedCheck_5356_;
goto v_resetjp_5343_;
}
else
{
lean_inc(v_v_5342_);
lean_inc(v_k_5341_);
lean_dec(v_l_5316_);
v___x_5344_ = lean_box(0);
v_isShared_5345_ = v_isSharedCheck_5356_;
goto v_resetjp_5343_;
}
v_resetjp_5343_:
{
lean_object* v___x_5346_; lean_object* v___x_5348_; 
v___x_5346_ = lean_unsigned_to_nat(3u);
if (v_isShared_5345_ == 0)
{
lean_ctor_set(v___x_5344_, 4, v_r_5317_);
lean_ctor_set(v___x_5344_, 3, v_r_5317_);
lean_ctor_set(v___x_5344_, 2, v_v_5228_);
lean_ctor_set(v___x_5344_, 1, v_k_5227_);
lean_ctor_set(v___x_5344_, 0, v___x_5236_);
v___x_5348_ = v___x_5344_;
goto v_reusejp_5347_;
}
else
{
lean_object* v_reuseFailAlloc_5355_; 
v_reuseFailAlloc_5355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5355_, 0, v___x_5236_);
lean_ctor_set(v_reuseFailAlloc_5355_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5355_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5355_, 3, v_r_5317_);
lean_ctor_set(v_reuseFailAlloc_5355_, 4, v_r_5317_);
v___x_5348_ = v_reuseFailAlloc_5355_;
goto v_reusejp_5347_;
}
v_reusejp_5347_:
{
lean_object* v___x_5350_; 
if (v_isShared_5340_ == 0)
{
lean_ctor_set(v___x_5339_, 3, v_r_5317_);
lean_ctor_set(v___x_5339_, 0, v___x_5236_);
v___x_5350_ = v___x_5339_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5354_; 
v_reuseFailAlloc_5354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5354_, 0, v___x_5236_);
lean_ctor_set(v_reuseFailAlloc_5354_, 1, v_k_5336_);
lean_ctor_set(v_reuseFailAlloc_5354_, 2, v_v_5337_);
lean_ctor_set(v_reuseFailAlloc_5354_, 3, v_r_5317_);
lean_ctor_set(v_reuseFailAlloc_5354_, 4, v_r_5317_);
v___x_5350_ = v_reuseFailAlloc_5354_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
lean_object* v___x_5352_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5350_);
lean_ctor_set(v___x_5232_, 3, v___x_5348_);
lean_ctor_set(v___x_5232_, 2, v_v_5342_);
lean_ctor_set(v___x_5232_, 1, v_k_5341_);
lean_ctor_set(v___x_5232_, 0, v___x_5346_);
v___x_5352_ = v___x_5232_;
goto v_reusejp_5351_;
}
else
{
lean_object* v_reuseFailAlloc_5353_; 
v_reuseFailAlloc_5353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5353_, 0, v___x_5346_);
lean_ctor_set(v_reuseFailAlloc_5353_, 1, v_k_5341_);
lean_ctor_set(v_reuseFailAlloc_5353_, 2, v_v_5342_);
lean_ctor_set(v_reuseFailAlloc_5353_, 3, v___x_5348_);
lean_ctor_set(v_reuseFailAlloc_5353_, 4, v___x_5350_);
v___x_5352_ = v_reuseFailAlloc_5353_;
goto v_reusejp_5351_;
}
v_reusejp_5351_:
{
return v___x_5352_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_5364_; 
v_r_5364_ = lean_ctor_get(v_r_5230_, 4);
lean_inc(v_r_5364_);
if (!lean_is_scalar(v_r_5364_))
{
lean_object* v_k_5365_; lean_object* v_v_5366_; lean_object* v___x_5368_; uint8_t v_isShared_5369_; uint8_t v_isSharedCheck_5377_; 
v_k_5365_ = lean_ctor_get(v_r_5230_, 1);
v_v_5366_ = lean_ctor_get(v_r_5230_, 2);
v_isSharedCheck_5377_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5377_ == 0)
{
lean_object* v_unused_5378_; lean_object* v_unused_5379_; lean_object* v_unused_5380_; 
v_unused_5378_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5378_);
v_unused_5379_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5379_);
v_unused_5380_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5380_);
v___x_5368_ = v_r_5230_;
v_isShared_5369_ = v_isSharedCheck_5377_;
goto v_resetjp_5367_;
}
else
{
lean_inc(v_v_5366_);
lean_inc(v_k_5365_);
lean_dec(v_r_5230_);
v___x_5368_ = lean_box(0);
v_isShared_5369_ = v_isSharedCheck_5377_;
goto v_resetjp_5367_;
}
v_resetjp_5367_:
{
lean_object* v___x_5370_; lean_object* v___x_5372_; 
v___x_5370_ = lean_unsigned_to_nat(3u);
if (v_isShared_5369_ == 0)
{
lean_ctor_set(v___x_5368_, 4, v_l_5316_);
lean_ctor_set(v___x_5368_, 2, v_v_5228_);
lean_ctor_set(v___x_5368_, 1, v_k_5227_);
lean_ctor_set(v___x_5368_, 0, v___x_5236_);
v___x_5372_ = v___x_5368_;
goto v_reusejp_5371_;
}
else
{
lean_object* v_reuseFailAlloc_5376_; 
v_reuseFailAlloc_5376_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5376_, 0, v___x_5236_);
lean_ctor_set(v_reuseFailAlloc_5376_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5376_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5376_, 3, v_l_5316_);
lean_ctor_set(v_reuseFailAlloc_5376_, 4, v_l_5316_);
v___x_5372_ = v_reuseFailAlloc_5376_;
goto v_reusejp_5371_;
}
v_reusejp_5371_:
{
lean_object* v___x_5374_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_r_5364_);
lean_ctor_set(v___x_5232_, 3, v___x_5372_);
lean_ctor_set(v___x_5232_, 2, v_v_5366_);
lean_ctor_set(v___x_5232_, 1, v_k_5365_);
lean_ctor_set(v___x_5232_, 0, v___x_5370_);
v___x_5374_ = v___x_5232_;
goto v_reusejp_5373_;
}
else
{
lean_object* v_reuseFailAlloc_5375_; 
v_reuseFailAlloc_5375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5375_, 0, v___x_5370_);
lean_ctor_set(v_reuseFailAlloc_5375_, 1, v_k_5365_);
lean_ctor_set(v_reuseFailAlloc_5375_, 2, v_v_5366_);
lean_ctor_set(v_reuseFailAlloc_5375_, 3, v___x_5372_);
lean_ctor_set(v_reuseFailAlloc_5375_, 4, v_r_5364_);
v___x_5374_ = v_reuseFailAlloc_5375_;
goto v_reusejp_5373_;
}
v_reusejp_5373_:
{
return v___x_5374_;
}
}
}
}
else
{
lean_object* v_size_5381_; lean_object* v_k_5382_; lean_object* v_v_5383_; lean_object* v___x_5385_; uint8_t v_isShared_5386_; uint8_t v_isSharedCheck_5394_; 
v_size_5381_ = lean_ctor_get(v_r_5230_, 0);
v_k_5382_ = lean_ctor_get(v_r_5230_, 1);
v_v_5383_ = lean_ctor_get(v_r_5230_, 2);
v_isSharedCheck_5394_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5394_ == 0)
{
lean_object* v_unused_5395_; lean_object* v_unused_5396_; 
v_unused_5395_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5395_);
v_unused_5396_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5396_);
v___x_5385_ = v_r_5230_;
v_isShared_5386_ = v_isSharedCheck_5394_;
goto v_resetjp_5384_;
}
else
{
lean_inc(v_v_5383_);
lean_inc(v_k_5382_);
lean_inc(v_size_5381_);
lean_dec(v_r_5230_);
v___x_5385_ = lean_box(0);
v_isShared_5386_ = v_isSharedCheck_5394_;
goto v_resetjp_5384_;
}
v_resetjp_5384_:
{
lean_object* v___x_5388_; 
if (v_isShared_5386_ == 0)
{
lean_ctor_set(v___x_5385_, 3, v_r_5364_);
v___x_5388_ = v___x_5385_;
goto v_reusejp_5387_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v_size_5381_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v_k_5382_);
lean_ctor_set(v_reuseFailAlloc_5393_, 2, v_v_5383_);
lean_ctor_set(v_reuseFailAlloc_5393_, 3, v_r_5364_);
lean_ctor_set(v_reuseFailAlloc_5393_, 4, v_r_5364_);
v___x_5388_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5387_;
}
v_reusejp_5387_:
{
lean_object* v___x_5389_; lean_object* v___x_5391_; 
v___x_5389_ = lean_unsigned_to_nat(2u);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5388_);
lean_ctor_set(v___x_5232_, 3, v_r_5364_);
lean_ctor_set(v___x_5232_, 0, v___x_5389_);
v___x_5391_ = v___x_5232_;
goto v_reusejp_5390_;
}
else
{
lean_object* v_reuseFailAlloc_5392_; 
v_reuseFailAlloc_5392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5392_, 0, v___x_5389_);
lean_ctor_set(v_reuseFailAlloc_5392_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5392_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5392_, 3, v_r_5364_);
lean_ctor_set(v_reuseFailAlloc_5392_, 4, v___x_5388_);
v___x_5391_ = v_reuseFailAlloc_5392_;
goto v_reusejp_5390_;
}
v_reusejp_5390_:
{
return v___x_5391_;
}
}
}
}
}
}
else
{
lean_object* v___x_5398_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 3, v_r_5230_);
lean_ctor_set(v___x_5232_, 0, v___x_5236_);
v___x_5398_ = v___x_5232_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v___x_5236_);
lean_ctor_set(v_reuseFailAlloc_5399_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5399_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5399_, 3, v_r_5230_);
lean_ctor_set(v_reuseFailAlloc_5399_, 4, v_r_5230_);
v___x_5398_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
return v___x_5398_;
}
}
}
}
case 1:
{
lean_del_object(v___x_5232_);
lean_dec(v_v_5228_);
lean_dec(v_k_5227_);
if (!lean_is_scalar(v_l_5229_))
{
if (!lean_is_scalar(v_r_5230_))
{
lean_object* v_size_5400_; lean_object* v_k_5401_; lean_object* v_v_5402_; lean_object* v_l_5403_; lean_object* v_r_5404_; lean_object* v_size_5405_; lean_object* v_k_5406_; lean_object* v_v_5407_; lean_object* v_l_5408_; lean_object* v_r_5409_; lean_object* v___x_5410_; uint8_t v___x_5411_; 
v_size_5400_ = lean_ctor_get(v_l_5229_, 0);
v_k_5401_ = lean_ctor_get(v_l_5229_, 1);
v_v_5402_ = lean_ctor_get(v_l_5229_, 2);
v_l_5403_ = lean_ctor_get(v_l_5229_, 3);
v_r_5404_ = lean_ctor_get(v_l_5229_, 4);
lean_inc(v_r_5404_);
v_size_5405_ = lean_ctor_get(v_r_5230_, 0);
v_k_5406_ = lean_ctor_get(v_r_5230_, 1);
v_v_5407_ = lean_ctor_get(v_r_5230_, 2);
v_l_5408_ = lean_ctor_get(v_r_5230_, 3);
lean_inc(v_l_5408_);
v_r_5409_ = lean_ctor_get(v_r_5230_, 4);
v___x_5410_ = lean_unsigned_to_nat(1u);
v___x_5411_ = lean_nat_dec_lt(v_size_5400_, v_size_5405_);
if (v___x_5411_ == 0)
{
lean_object* v___x_5413_; uint8_t v_isShared_5414_; uint8_t v_isSharedCheck_5547_; 
lean_inc(v_l_5403_);
lean_inc(v_v_5402_);
lean_inc(v_k_5401_);
v_isSharedCheck_5547_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5547_ == 0)
{
lean_object* v_unused_5548_; lean_object* v_unused_5549_; lean_object* v_unused_5550_; lean_object* v_unused_5551_; lean_object* v_unused_5552_; 
v_unused_5548_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5548_);
v_unused_5549_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5549_);
v_unused_5550_ = lean_ctor_get(v_l_5229_, 2);
lean_dec(v_unused_5550_);
v_unused_5551_ = lean_ctor_get(v_l_5229_, 1);
lean_dec(v_unused_5551_);
v_unused_5552_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5552_);
v___x_5413_ = v_l_5229_;
v_isShared_5414_ = v_isSharedCheck_5547_;
goto v_resetjp_5412_;
}
else
{
lean_dec(v_l_5229_);
v___x_5413_ = lean_box(0);
v_isShared_5414_ = v_isSharedCheck_5547_;
goto v_resetjp_5412_;
}
v_resetjp_5412_:
{
lean_object* v___x_5415_; lean_object* v_tree_5416_; 
v___x_5415_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_5401_, v_v_5402_, v_l_5403_, v_r_5404_);
v_tree_5416_ = lean_ctor_get(v___x_5415_, 2);
if (!lean_is_scalar(v_tree_5416_))
{
lean_object* v_k_5417_; lean_object* v_v_5418_; lean_object* v_size_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; uint8_t v___x_5422_; 
lean_inc_ref(v_tree_5416_);
v_k_5417_ = lean_ctor_get(v___x_5415_, 0);
lean_inc(v_k_5417_);
v_v_5418_ = lean_ctor_get(v___x_5415_, 1);
lean_inc(v_v_5418_);
lean_dec_ref(v___x_5415_);
v_size_5419_ = lean_ctor_get(v_tree_5416_, 0);
v___x_5420_ = lean_unsigned_to_nat(3u);
v___x_5421_ = lean_nat_mul(v___x_5420_, v_size_5419_);
v___x_5422_ = lean_nat_dec_lt(v___x_5421_, v_size_5405_);
lean_dec(v___x_5421_);
if (v___x_5422_ == 0)
{
lean_object* v___x_5423_; lean_object* v___x_5424_; lean_object* v___x_5426_; 
lean_dec(v_l_5408_);
v___x_5423_ = lean_nat_add(v___x_5410_, v_size_5419_);
v___x_5424_ = lean_nat_add(v___x_5423_, v_size_5405_);
lean_dec(v___x_5423_);
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v_r_5230_);
lean_ctor_set(v___x_5413_, 3, v_tree_5416_);
lean_ctor_set(v___x_5413_, 2, v_v_5418_);
lean_ctor_set(v___x_5413_, 1, v_k_5417_);
lean_ctor_set(v___x_5413_, 0, v___x_5424_);
v___x_5426_ = v___x_5413_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5427_; 
v_reuseFailAlloc_5427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5427_, 0, v___x_5424_);
lean_ctor_set(v_reuseFailAlloc_5427_, 1, v_k_5417_);
lean_ctor_set(v_reuseFailAlloc_5427_, 2, v_v_5418_);
lean_ctor_set(v_reuseFailAlloc_5427_, 3, v_tree_5416_);
lean_ctor_set(v_reuseFailAlloc_5427_, 4, v_r_5230_);
v___x_5426_ = v_reuseFailAlloc_5427_;
goto v_reusejp_5425_;
}
v_reusejp_5425_:
{
return v___x_5426_;
}
}
else
{
lean_object* v___x_5429_; uint8_t v_isShared_5430_; uint8_t v_isSharedCheck_5482_; 
lean_inc(v_r_5409_);
lean_inc(v_v_5407_);
lean_inc(v_k_5406_);
lean_inc(v_size_5405_);
v_isSharedCheck_5482_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5482_ == 0)
{
lean_object* v_unused_5483_; lean_object* v_unused_5484_; lean_object* v_unused_5485_; lean_object* v_unused_5486_; lean_object* v_unused_5487_; 
v_unused_5483_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5483_);
v_unused_5484_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5484_);
v_unused_5485_ = lean_ctor_get(v_r_5230_, 2);
lean_dec(v_unused_5485_);
v_unused_5486_ = lean_ctor_get(v_r_5230_, 1);
lean_dec(v_unused_5486_);
v_unused_5487_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5487_);
v___x_5429_ = v_r_5230_;
v_isShared_5430_ = v_isSharedCheck_5482_;
goto v_resetjp_5428_;
}
else
{
lean_dec(v_r_5230_);
v___x_5429_ = lean_box(0);
v_isShared_5430_ = v_isSharedCheck_5482_;
goto v_resetjp_5428_;
}
v_resetjp_5428_:
{
lean_object* v_size_5431_; lean_object* v_k_5432_; lean_object* v_v_5433_; lean_object* v_l_5434_; lean_object* v_r_5435_; lean_object* v_size_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; uint8_t v___x_5439_; 
v_size_5431_ = lean_ctor_get(v_l_5408_, 0);
v_k_5432_ = lean_ctor_get(v_l_5408_, 1);
v_v_5433_ = lean_ctor_get(v_l_5408_, 2);
v_l_5434_ = lean_ctor_get(v_l_5408_, 3);
v_r_5435_ = lean_ctor_get(v_l_5408_, 4);
v_size_5436_ = lean_ctor_get(v_r_5409_, 0);
v___x_5437_ = lean_unsigned_to_nat(2u);
v___x_5438_ = lean_nat_mul(v___x_5437_, v_size_5436_);
v___x_5439_ = lean_nat_dec_lt(v_size_5431_, v___x_5438_);
lean_dec(v___x_5438_);
if (v___x_5439_ == 0)
{
lean_object* v___x_5441_; uint8_t v_isShared_5442_; uint8_t v_isSharedCheck_5467_; 
lean_inc(v_r_5435_);
lean_inc(v_l_5434_);
lean_inc(v_v_5433_);
lean_inc(v_k_5432_);
v_isSharedCheck_5467_ = !lean_is_exclusive(v_l_5408_);
if (v_isSharedCheck_5467_ == 0)
{
lean_object* v_unused_5468_; lean_object* v_unused_5469_; lean_object* v_unused_5470_; lean_object* v_unused_5471_; lean_object* v_unused_5472_; 
v_unused_5468_ = lean_ctor_get(v_l_5408_, 4);
lean_dec(v_unused_5468_);
v_unused_5469_ = lean_ctor_get(v_l_5408_, 3);
lean_dec(v_unused_5469_);
v_unused_5470_ = lean_ctor_get(v_l_5408_, 2);
lean_dec(v_unused_5470_);
v_unused_5471_ = lean_ctor_get(v_l_5408_, 1);
lean_dec(v_unused_5471_);
v_unused_5472_ = lean_ctor_get(v_l_5408_, 0);
lean_dec(v_unused_5472_);
v___x_5441_ = v_l_5408_;
v_isShared_5442_ = v_isSharedCheck_5467_;
goto v_resetjp_5440_;
}
else
{
lean_dec(v_l_5408_);
v___x_5441_ = lean_box(0);
v_isShared_5442_ = v_isSharedCheck_5467_;
goto v_resetjp_5440_;
}
v_resetjp_5440_:
{
lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___y_5446_; lean_object* v___y_5447_; lean_object* v___y_5448_; lean_object* v___y_5457_; 
v___x_5443_ = lean_nat_add(v___x_5410_, v_size_5419_);
v___x_5444_ = lean_nat_add(v___x_5443_, v_size_5405_);
lean_dec(v_size_5405_);
if (!lean_is_scalar(v_l_5434_))
{
lean_object* v_size_5465_; 
v_size_5465_ = lean_ctor_get(v_l_5434_, 0);
lean_inc(v_size_5465_);
v___y_5457_ = v_size_5465_;
goto v___jp_5456_;
}
else
{
lean_object* v___x_5466_; 
v___x_5466_ = lean_unsigned_to_nat(0u);
v___y_5457_ = v___x_5466_;
goto v___jp_5456_;
}
v___jp_5445_:
{
lean_object* v___x_5449_; lean_object* v___x_5451_; 
v___x_5449_ = lean_nat_add(v___y_5446_, v___y_5448_);
lean_dec(v___y_5448_);
lean_dec(v___y_5446_);
if (v_isShared_5442_ == 0)
{
lean_ctor_set(v___x_5441_, 4, v_r_5409_);
lean_ctor_set(v___x_5441_, 3, v_r_5435_);
lean_ctor_set(v___x_5441_, 2, v_v_5407_);
lean_ctor_set(v___x_5441_, 1, v_k_5406_);
lean_ctor_set(v___x_5441_, 0, v___x_5449_);
v___x_5451_ = v___x_5441_;
goto v_reusejp_5450_;
}
else
{
lean_object* v_reuseFailAlloc_5455_; 
v_reuseFailAlloc_5455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5455_, 0, v___x_5449_);
lean_ctor_set(v_reuseFailAlloc_5455_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5455_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5455_, 3, v_r_5435_);
lean_ctor_set(v_reuseFailAlloc_5455_, 4, v_r_5409_);
v___x_5451_ = v_reuseFailAlloc_5455_;
goto v_reusejp_5450_;
}
v_reusejp_5450_:
{
lean_object* v___x_5453_; 
if (v_isShared_5430_ == 0)
{
lean_ctor_set(v___x_5429_, 4, v___x_5451_);
lean_ctor_set(v___x_5429_, 3, v___y_5447_);
lean_ctor_set(v___x_5429_, 2, v_v_5433_);
lean_ctor_set(v___x_5429_, 1, v_k_5432_);
lean_ctor_set(v___x_5429_, 0, v___x_5444_);
v___x_5453_ = v___x_5429_;
goto v_reusejp_5452_;
}
else
{
lean_object* v_reuseFailAlloc_5454_; 
v_reuseFailAlloc_5454_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5454_, 0, v___x_5444_);
lean_ctor_set(v_reuseFailAlloc_5454_, 1, v_k_5432_);
lean_ctor_set(v_reuseFailAlloc_5454_, 2, v_v_5433_);
lean_ctor_set(v_reuseFailAlloc_5454_, 3, v___y_5447_);
lean_ctor_set(v_reuseFailAlloc_5454_, 4, v___x_5451_);
v___x_5453_ = v_reuseFailAlloc_5454_;
goto v_reusejp_5452_;
}
v_reusejp_5452_:
{
return v___x_5453_;
}
}
}
v___jp_5456_:
{
lean_object* v___x_5458_; lean_object* v___x_5460_; 
v___x_5458_ = lean_nat_add(v___x_5443_, v___y_5457_);
lean_dec(v___y_5457_);
lean_dec(v___x_5443_);
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v_l_5434_);
lean_ctor_set(v___x_5413_, 3, v_tree_5416_);
lean_ctor_set(v___x_5413_, 2, v_v_5418_);
lean_ctor_set(v___x_5413_, 1, v_k_5417_);
lean_ctor_set(v___x_5413_, 0, v___x_5458_);
v___x_5460_ = v___x_5413_;
goto v_reusejp_5459_;
}
else
{
lean_object* v_reuseFailAlloc_5464_; 
v_reuseFailAlloc_5464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5464_, 0, v___x_5458_);
lean_ctor_set(v_reuseFailAlloc_5464_, 1, v_k_5417_);
lean_ctor_set(v_reuseFailAlloc_5464_, 2, v_v_5418_);
lean_ctor_set(v_reuseFailAlloc_5464_, 3, v_tree_5416_);
lean_ctor_set(v_reuseFailAlloc_5464_, 4, v_l_5434_);
v___x_5460_ = v_reuseFailAlloc_5464_;
goto v_reusejp_5459_;
}
v_reusejp_5459_:
{
lean_object* v___x_5461_; 
v___x_5461_ = lean_nat_add(v___x_5410_, v_size_5436_);
if (!lean_is_scalar(v_r_5435_))
{
lean_object* v_size_5462_; 
v_size_5462_ = lean_ctor_get(v_r_5435_, 0);
lean_inc(v_size_5462_);
v___y_5446_ = v___x_5461_;
v___y_5447_ = v___x_5460_;
v___y_5448_ = v_size_5462_;
goto v___jp_5445_;
}
else
{
lean_object* v___x_5463_; 
v___x_5463_ = lean_unsigned_to_nat(0u);
v___y_5446_ = v___x_5461_;
v___y_5447_ = v___x_5460_;
v___y_5448_ = v___x_5463_;
goto v___jp_5445_;
}
}
}
}
}
else
{
lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5477_; 
v___x_5473_ = lean_nat_add(v___x_5410_, v_size_5419_);
v___x_5474_ = lean_nat_add(v___x_5473_, v_size_5405_);
lean_dec(v_size_5405_);
v___x_5475_ = lean_nat_add(v___x_5473_, v_size_5431_);
lean_dec(v___x_5473_);
if (v_isShared_5430_ == 0)
{
lean_ctor_set(v___x_5429_, 4, v_l_5408_);
lean_ctor_set(v___x_5429_, 3, v_tree_5416_);
lean_ctor_set(v___x_5429_, 2, v_v_5418_);
lean_ctor_set(v___x_5429_, 1, v_k_5417_);
lean_ctor_set(v___x_5429_, 0, v___x_5475_);
v___x_5477_ = v___x_5429_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5481_; 
v_reuseFailAlloc_5481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5481_, 0, v___x_5475_);
lean_ctor_set(v_reuseFailAlloc_5481_, 1, v_k_5417_);
lean_ctor_set(v_reuseFailAlloc_5481_, 2, v_v_5418_);
lean_ctor_set(v_reuseFailAlloc_5481_, 3, v_tree_5416_);
lean_ctor_set(v_reuseFailAlloc_5481_, 4, v_l_5408_);
v___x_5477_ = v_reuseFailAlloc_5481_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
lean_object* v___x_5479_; 
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v_r_5409_);
lean_ctor_set(v___x_5413_, 3, v___x_5477_);
lean_ctor_set(v___x_5413_, 2, v_v_5407_);
lean_ctor_set(v___x_5413_, 1, v_k_5406_);
lean_ctor_set(v___x_5413_, 0, v___x_5474_);
v___x_5479_ = v___x_5413_;
goto v_reusejp_5478_;
}
else
{
lean_object* v_reuseFailAlloc_5480_; 
v_reuseFailAlloc_5480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5480_, 0, v___x_5474_);
lean_ctor_set(v_reuseFailAlloc_5480_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5480_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5480_, 3, v___x_5477_);
lean_ctor_set(v_reuseFailAlloc_5480_, 4, v_r_5409_);
v___x_5479_ = v_reuseFailAlloc_5480_;
goto v_reusejp_5478_;
}
v_reusejp_5478_:
{
return v___x_5479_;
}
}
}
}
}
}
else
{
lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5541_; 
lean_inc(v_r_5409_);
lean_inc(v_v_5407_);
lean_inc(v_k_5406_);
lean_inc(v_size_5405_);
v_isSharedCheck_5541_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5541_ == 0)
{
lean_object* v_unused_5542_; lean_object* v_unused_5543_; lean_object* v_unused_5544_; lean_object* v_unused_5545_; lean_object* v_unused_5546_; 
v_unused_5542_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5542_);
v_unused_5543_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5543_);
v_unused_5544_ = lean_ctor_get(v_r_5230_, 2);
lean_dec(v_unused_5544_);
v_unused_5545_ = lean_ctor_get(v_r_5230_, 1);
lean_dec(v_unused_5545_);
v_unused_5546_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5546_);
v___x_5489_ = v_r_5230_;
v_isShared_5490_ = v_isSharedCheck_5541_;
goto v_resetjp_5488_;
}
else
{
lean_dec(v_r_5230_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5541_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
if (!lean_is_scalar(v_l_5408_))
{
if (!lean_is_scalar(v_r_5409_))
{
lean_object* v_k_5491_; lean_object* v_v_5492_; lean_object* v_size_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5497_; 
lean_inc(v_tree_5416_);
v_k_5491_ = lean_ctor_get(v___x_5415_, 0);
lean_inc(v_k_5491_);
v_v_5492_ = lean_ctor_get(v___x_5415_, 1);
lean_inc(v_v_5492_);
lean_dec_ref(v___x_5415_);
v_size_5493_ = lean_ctor_get(v_l_5408_, 0);
v___x_5494_ = lean_nat_add(v___x_5410_, v_size_5405_);
lean_dec(v_size_5405_);
v___x_5495_ = lean_nat_add(v___x_5410_, v_size_5493_);
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 4, v_l_5408_);
lean_ctor_set(v___x_5489_, 3, v_tree_5416_);
lean_ctor_set(v___x_5489_, 2, v_v_5492_);
lean_ctor_set(v___x_5489_, 1, v_k_5491_);
lean_ctor_set(v___x_5489_, 0, v___x_5495_);
v___x_5497_ = v___x_5489_;
goto v_reusejp_5496_;
}
else
{
lean_object* v_reuseFailAlloc_5501_; 
v_reuseFailAlloc_5501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5501_, 0, v___x_5495_);
lean_ctor_set(v_reuseFailAlloc_5501_, 1, v_k_5491_);
lean_ctor_set(v_reuseFailAlloc_5501_, 2, v_v_5492_);
lean_ctor_set(v_reuseFailAlloc_5501_, 3, v_tree_5416_);
lean_ctor_set(v_reuseFailAlloc_5501_, 4, v_l_5408_);
v___x_5497_ = v_reuseFailAlloc_5501_;
goto v_reusejp_5496_;
}
v_reusejp_5496_:
{
lean_object* v___x_5499_; 
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v_r_5409_);
lean_ctor_set(v___x_5413_, 3, v___x_5497_);
lean_ctor_set(v___x_5413_, 2, v_v_5407_);
lean_ctor_set(v___x_5413_, 1, v_k_5406_);
lean_ctor_set(v___x_5413_, 0, v___x_5494_);
v___x_5499_ = v___x_5413_;
goto v_reusejp_5498_;
}
else
{
lean_object* v_reuseFailAlloc_5500_; 
v_reuseFailAlloc_5500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5500_, 0, v___x_5494_);
lean_ctor_set(v_reuseFailAlloc_5500_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5500_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5500_, 3, v___x_5497_);
lean_ctor_set(v_reuseFailAlloc_5500_, 4, v_r_5409_);
v___x_5499_ = v_reuseFailAlloc_5500_;
goto v_reusejp_5498_;
}
v_reusejp_5498_:
{
return v___x_5499_;
}
}
}
else
{
lean_object* v_k_5502_; lean_object* v_v_5503_; lean_object* v_k_5504_; lean_object* v_v_5505_; lean_object* v___x_5507_; uint8_t v_isShared_5508_; uint8_t v_isSharedCheck_5519_; 
lean_dec(v_size_5405_);
v_k_5502_ = lean_ctor_get(v___x_5415_, 0);
lean_inc(v_k_5502_);
v_v_5503_ = lean_ctor_get(v___x_5415_, 1);
lean_inc(v_v_5503_);
lean_dec_ref(v___x_5415_);
v_k_5504_ = lean_ctor_get(v_l_5408_, 1);
v_v_5505_ = lean_ctor_get(v_l_5408_, 2);
v_isSharedCheck_5519_ = !lean_is_exclusive(v_l_5408_);
if (v_isSharedCheck_5519_ == 0)
{
lean_object* v_unused_5520_; lean_object* v_unused_5521_; lean_object* v_unused_5522_; 
v_unused_5520_ = lean_ctor_get(v_l_5408_, 4);
lean_dec(v_unused_5520_);
v_unused_5521_ = lean_ctor_get(v_l_5408_, 3);
lean_dec(v_unused_5521_);
v_unused_5522_ = lean_ctor_get(v_l_5408_, 0);
lean_dec(v_unused_5522_);
v___x_5507_ = v_l_5408_;
v_isShared_5508_ = v_isSharedCheck_5519_;
goto v_resetjp_5506_;
}
else
{
lean_inc(v_v_5505_);
lean_inc(v_k_5504_);
lean_dec(v_l_5408_);
v___x_5507_ = lean_box(0);
v_isShared_5508_ = v_isSharedCheck_5519_;
goto v_resetjp_5506_;
}
v_resetjp_5506_:
{
lean_object* v___x_5509_; lean_object* v___x_5511_; 
v___x_5509_ = lean_unsigned_to_nat(3u);
if (v_isShared_5508_ == 0)
{
lean_ctor_set(v___x_5507_, 4, v_r_5409_);
lean_ctor_set(v___x_5507_, 3, v_r_5409_);
lean_ctor_set(v___x_5507_, 2, v_v_5503_);
lean_ctor_set(v___x_5507_, 1, v_k_5502_);
lean_ctor_set(v___x_5507_, 0, v___x_5410_);
v___x_5511_ = v___x_5507_;
goto v_reusejp_5510_;
}
else
{
lean_object* v_reuseFailAlloc_5518_; 
v_reuseFailAlloc_5518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5518_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5518_, 1, v_k_5502_);
lean_ctor_set(v_reuseFailAlloc_5518_, 2, v_v_5503_);
lean_ctor_set(v_reuseFailAlloc_5518_, 3, v_r_5409_);
lean_ctor_set(v_reuseFailAlloc_5518_, 4, v_r_5409_);
v___x_5511_ = v_reuseFailAlloc_5518_;
goto v_reusejp_5510_;
}
v_reusejp_5510_:
{
lean_object* v___x_5513_; 
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 3, v_r_5409_);
lean_ctor_set(v___x_5489_, 0, v___x_5410_);
v___x_5513_ = v___x_5489_;
goto v_reusejp_5512_;
}
else
{
lean_object* v_reuseFailAlloc_5517_; 
v_reuseFailAlloc_5517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5517_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5517_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5517_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5517_, 3, v_r_5409_);
lean_ctor_set(v_reuseFailAlloc_5517_, 4, v_r_5409_);
v___x_5513_ = v_reuseFailAlloc_5517_;
goto v_reusejp_5512_;
}
v_reusejp_5512_:
{
lean_object* v___x_5515_; 
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v___x_5513_);
lean_ctor_set(v___x_5413_, 3, v___x_5511_);
lean_ctor_set(v___x_5413_, 2, v_v_5505_);
lean_ctor_set(v___x_5413_, 1, v_k_5504_);
lean_ctor_set(v___x_5413_, 0, v___x_5509_);
v___x_5515_ = v___x_5413_;
goto v_reusejp_5514_;
}
else
{
lean_object* v_reuseFailAlloc_5516_; 
v_reuseFailAlloc_5516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5516_, 0, v___x_5509_);
lean_ctor_set(v_reuseFailAlloc_5516_, 1, v_k_5504_);
lean_ctor_set(v_reuseFailAlloc_5516_, 2, v_v_5505_);
lean_ctor_set(v_reuseFailAlloc_5516_, 3, v___x_5511_);
lean_ctor_set(v_reuseFailAlloc_5516_, 4, v___x_5513_);
v___x_5515_ = v_reuseFailAlloc_5516_;
goto v_reusejp_5514_;
}
v_reusejp_5514_:
{
return v___x_5515_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_5409_))
{
lean_object* v_k_5523_; lean_object* v_v_5524_; lean_object* v___x_5525_; lean_object* v___x_5527_; 
lean_dec(v_size_5405_);
v_k_5523_ = lean_ctor_get(v___x_5415_, 0);
lean_inc(v_k_5523_);
v_v_5524_ = lean_ctor_get(v___x_5415_, 1);
lean_inc(v_v_5524_);
lean_dec_ref(v___x_5415_);
v___x_5525_ = lean_unsigned_to_nat(3u);
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 4, v_l_5408_);
lean_ctor_set(v___x_5489_, 2, v_v_5524_);
lean_ctor_set(v___x_5489_, 1, v_k_5523_);
lean_ctor_set(v___x_5489_, 0, v___x_5410_);
v___x_5527_ = v___x_5489_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5531_; 
v_reuseFailAlloc_5531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5531_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5531_, 1, v_k_5523_);
lean_ctor_set(v_reuseFailAlloc_5531_, 2, v_v_5524_);
lean_ctor_set(v_reuseFailAlloc_5531_, 3, v_l_5408_);
lean_ctor_set(v_reuseFailAlloc_5531_, 4, v_l_5408_);
v___x_5527_ = v_reuseFailAlloc_5531_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
lean_object* v___x_5529_; 
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v_r_5409_);
lean_ctor_set(v___x_5413_, 3, v___x_5527_);
lean_ctor_set(v___x_5413_, 2, v_v_5407_);
lean_ctor_set(v___x_5413_, 1, v_k_5406_);
lean_ctor_set(v___x_5413_, 0, v___x_5525_);
v___x_5529_ = v___x_5413_;
goto v_reusejp_5528_;
}
else
{
lean_object* v_reuseFailAlloc_5530_; 
v_reuseFailAlloc_5530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5530_, 0, v___x_5525_);
lean_ctor_set(v_reuseFailAlloc_5530_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5530_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5530_, 3, v___x_5527_);
lean_ctor_set(v_reuseFailAlloc_5530_, 4, v_r_5409_);
v___x_5529_ = v_reuseFailAlloc_5530_;
goto v_reusejp_5528_;
}
v_reusejp_5528_:
{
return v___x_5529_;
}
}
}
else
{
lean_object* v_k_5532_; lean_object* v_v_5533_; lean_object* v___x_5535_; 
v_k_5532_ = lean_ctor_get(v___x_5415_, 0);
lean_inc(v_k_5532_);
v_v_5533_ = lean_ctor_get(v___x_5415_, 1);
lean_inc(v_v_5533_);
lean_dec_ref(v___x_5415_);
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 3, v_r_5409_);
v___x_5535_ = v___x_5489_;
goto v_reusejp_5534_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_size_5405_);
lean_ctor_set(v_reuseFailAlloc_5540_, 1, v_k_5406_);
lean_ctor_set(v_reuseFailAlloc_5540_, 2, v_v_5407_);
lean_ctor_set(v_reuseFailAlloc_5540_, 3, v_r_5409_);
lean_ctor_set(v_reuseFailAlloc_5540_, 4, v_r_5409_);
v___x_5535_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5534_;
}
v_reusejp_5534_:
{
lean_object* v___x_5536_; lean_object* v___x_5538_; 
v___x_5536_ = lean_unsigned_to_nat(2u);
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 4, v___x_5535_);
lean_ctor_set(v___x_5413_, 3, v_r_5409_);
lean_ctor_set(v___x_5413_, 2, v_v_5533_);
lean_ctor_set(v___x_5413_, 1, v_k_5532_);
lean_ctor_set(v___x_5413_, 0, v___x_5536_);
v___x_5538_ = v___x_5413_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v___x_5536_);
lean_ctor_set(v_reuseFailAlloc_5539_, 1, v_k_5532_);
lean_ctor_set(v_reuseFailAlloc_5539_, 2, v_v_5533_);
lean_ctor_set(v_reuseFailAlloc_5539_, 3, v_r_5409_);
lean_ctor_set(v_reuseFailAlloc_5539_, 4, v___x_5535_);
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
}
}
}
}
else
{
lean_object* v___x_5554_; uint8_t v_isShared_5555_; uint8_t v_isSharedCheck_5696_; 
lean_inc(v_r_5409_);
lean_inc(v_v_5407_);
lean_inc(v_k_5406_);
v_isSharedCheck_5696_ = !lean_is_exclusive(v_r_5230_);
if (v_isSharedCheck_5696_ == 0)
{
lean_object* v_unused_5697_; lean_object* v_unused_5698_; lean_object* v_unused_5699_; lean_object* v_unused_5700_; lean_object* v_unused_5701_; 
v_unused_5697_ = lean_ctor_get(v_r_5230_, 4);
lean_dec(v_unused_5697_);
v_unused_5698_ = lean_ctor_get(v_r_5230_, 3);
lean_dec(v_unused_5698_);
v_unused_5699_ = lean_ctor_get(v_r_5230_, 2);
lean_dec(v_unused_5699_);
v_unused_5700_ = lean_ctor_get(v_r_5230_, 1);
lean_dec(v_unused_5700_);
v_unused_5701_ = lean_ctor_get(v_r_5230_, 0);
lean_dec(v_unused_5701_);
v___x_5554_ = v_r_5230_;
v_isShared_5555_ = v_isSharedCheck_5696_;
goto v_resetjp_5553_;
}
else
{
lean_dec(v_r_5230_);
v___x_5554_ = lean_box(0);
v_isShared_5555_ = v_isSharedCheck_5696_;
goto v_resetjp_5553_;
}
v_resetjp_5553_:
{
lean_object* v___x_5556_; lean_object* v_tree_5557_; 
v___x_5556_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_5406_, v_v_5407_, v_l_5408_, v_r_5409_);
v_tree_5557_ = lean_ctor_get(v___x_5556_, 2);
if (!lean_is_scalar(v_tree_5557_))
{
lean_object* v_k_5558_; lean_object* v_v_5559_; lean_object* v_size_5560_; lean_object* v___x_5561_; lean_object* v___x_5562_; uint8_t v___x_5563_; 
lean_inc_ref(v_tree_5557_);
v_k_5558_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_k_5558_);
v_v_5559_ = lean_ctor_get(v___x_5556_, 1);
lean_inc(v_v_5559_);
lean_dec_ref(v___x_5556_);
v_size_5560_ = lean_ctor_get(v_tree_5557_, 0);
v___x_5561_ = lean_unsigned_to_nat(3u);
v___x_5562_ = lean_nat_mul(v___x_5561_, v_size_5560_);
v___x_5563_ = lean_nat_dec_lt(v___x_5562_, v_size_5400_);
lean_dec(v___x_5562_);
if (v___x_5563_ == 0)
{
lean_object* v___x_5564_; lean_object* v___x_5565_; lean_object* v___x_5567_; 
lean_dec(v_r_5404_);
v___x_5564_ = lean_nat_add(v___x_5410_, v_size_5400_);
v___x_5565_ = lean_nat_add(v___x_5564_, v_size_5560_);
lean_dec(v___x_5564_);
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_tree_5557_);
lean_ctor_set(v___x_5554_, 3, v_l_5229_);
lean_ctor_set(v___x_5554_, 2, v_v_5559_);
lean_ctor_set(v___x_5554_, 1, v_k_5558_);
lean_ctor_set(v___x_5554_, 0, v___x_5565_);
v___x_5567_ = v___x_5554_;
goto v_reusejp_5566_;
}
else
{
lean_object* v_reuseFailAlloc_5568_; 
v_reuseFailAlloc_5568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5568_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5568_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5568_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5568_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5568_, 4, v_tree_5557_);
v___x_5567_ = v_reuseFailAlloc_5568_;
goto v_reusejp_5566_;
}
v_reusejp_5566_:
{
return v___x_5567_;
}
}
else
{
lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5625_; 
lean_inc(v_l_5403_);
lean_inc(v_v_5402_);
lean_inc(v_k_5401_);
lean_inc(v_size_5400_);
v_isSharedCheck_5625_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5625_ == 0)
{
lean_object* v_unused_5626_; lean_object* v_unused_5627_; lean_object* v_unused_5628_; lean_object* v_unused_5629_; lean_object* v_unused_5630_; 
v_unused_5626_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5626_);
v_unused_5627_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5627_);
v_unused_5628_ = lean_ctor_get(v_l_5229_, 2);
lean_dec(v_unused_5628_);
v_unused_5629_ = lean_ctor_get(v_l_5229_, 1);
lean_dec(v_unused_5629_);
v_unused_5630_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5630_);
v___x_5570_ = v_l_5229_;
v_isShared_5571_ = v_isSharedCheck_5625_;
goto v_resetjp_5569_;
}
else
{
lean_dec(v_l_5229_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5625_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v_size_5572_; lean_object* v_size_5573_; lean_object* v_k_5574_; lean_object* v_v_5575_; lean_object* v_l_5576_; lean_object* v_r_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; uint8_t v___x_5580_; 
v_size_5572_ = lean_ctor_get(v_l_5403_, 0);
v_size_5573_ = lean_ctor_get(v_r_5404_, 0);
v_k_5574_ = lean_ctor_get(v_r_5404_, 1);
v_v_5575_ = lean_ctor_get(v_r_5404_, 2);
v_l_5576_ = lean_ctor_get(v_r_5404_, 3);
v_r_5577_ = lean_ctor_get(v_r_5404_, 4);
v___x_5578_ = lean_unsigned_to_nat(2u);
v___x_5579_ = lean_nat_mul(v___x_5578_, v_size_5572_);
v___x_5580_ = lean_nat_dec_lt(v_size_5573_, v___x_5579_);
lean_dec(v___x_5579_);
if (v___x_5580_ == 0)
{
lean_object* v___x_5582_; uint8_t v_isShared_5583_; uint8_t v_isSharedCheck_5609_; 
lean_inc(v_r_5577_);
lean_inc(v_l_5576_);
lean_inc(v_v_5575_);
lean_inc(v_k_5574_);
v_isSharedCheck_5609_ = !lean_is_exclusive(v_r_5404_);
if (v_isSharedCheck_5609_ == 0)
{
lean_object* v_unused_5610_; lean_object* v_unused_5611_; lean_object* v_unused_5612_; lean_object* v_unused_5613_; lean_object* v_unused_5614_; 
v_unused_5610_ = lean_ctor_get(v_r_5404_, 4);
lean_dec(v_unused_5610_);
v_unused_5611_ = lean_ctor_get(v_r_5404_, 3);
lean_dec(v_unused_5611_);
v_unused_5612_ = lean_ctor_get(v_r_5404_, 2);
lean_dec(v_unused_5612_);
v_unused_5613_ = lean_ctor_get(v_r_5404_, 1);
lean_dec(v_unused_5613_);
v_unused_5614_ = lean_ctor_get(v_r_5404_, 0);
lean_dec(v_unused_5614_);
v___x_5582_ = v_r_5404_;
v_isShared_5583_ = v_isSharedCheck_5609_;
goto v_resetjp_5581_;
}
else
{
lean_dec(v_r_5404_);
v___x_5582_ = lean_box(0);
v_isShared_5583_ = v_isSharedCheck_5609_;
goto v_resetjp_5581_;
}
v_resetjp_5581_:
{
lean_object* v___x_5584_; lean_object* v___x_5585_; lean_object* v___y_5587_; lean_object* v___y_5588_; lean_object* v___y_5589_; lean_object* v___x_5597_; lean_object* v___y_5599_; 
v___x_5584_ = lean_nat_add(v___x_5410_, v_size_5400_);
lean_dec(v_size_5400_);
v___x_5585_ = lean_nat_add(v___x_5584_, v_size_5560_);
lean_dec(v___x_5584_);
v___x_5597_ = lean_nat_add(v___x_5410_, v_size_5572_);
if (!lean_is_scalar(v_l_5576_))
{
lean_object* v_size_5607_; 
v_size_5607_ = lean_ctor_get(v_l_5576_, 0);
lean_inc(v_size_5607_);
v___y_5599_ = v_size_5607_;
goto v___jp_5598_;
}
else
{
lean_object* v___x_5608_; 
v___x_5608_ = lean_unsigned_to_nat(0u);
v___y_5599_ = v___x_5608_;
goto v___jp_5598_;
}
v___jp_5586_:
{
lean_object* v___x_5590_; lean_object* v___x_5592_; 
v___x_5590_ = lean_nat_add(v___y_5588_, v___y_5589_);
lean_dec(v___y_5589_);
lean_dec(v___y_5588_);
if (v_isShared_5583_ == 0)
{
lean_ctor_set(v___x_5582_, 4, v_tree_5557_);
lean_ctor_set(v___x_5582_, 3, v_r_5577_);
lean_ctor_set(v___x_5582_, 2, v_v_5559_);
lean_ctor_set(v___x_5582_, 1, v_k_5558_);
lean_ctor_set(v___x_5582_, 0, v___x_5590_);
v___x_5592_ = v___x_5582_;
goto v_reusejp_5591_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v___x_5590_);
lean_ctor_set(v_reuseFailAlloc_5596_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5596_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5596_, 3, v_r_5577_);
lean_ctor_set(v_reuseFailAlloc_5596_, 4, v_tree_5557_);
v___x_5592_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5591_;
}
v_reusejp_5591_:
{
lean_object* v___x_5594_; 
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v___x_5592_);
lean_ctor_set(v___x_5554_, 3, v___y_5587_);
lean_ctor_set(v___x_5554_, 2, v_v_5575_);
lean_ctor_set(v___x_5554_, 1, v_k_5574_);
lean_ctor_set(v___x_5554_, 0, v___x_5585_);
v___x_5594_ = v___x_5554_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5595_; 
v_reuseFailAlloc_5595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5595_, 0, v___x_5585_);
lean_ctor_set(v_reuseFailAlloc_5595_, 1, v_k_5574_);
lean_ctor_set(v_reuseFailAlloc_5595_, 2, v_v_5575_);
lean_ctor_set(v_reuseFailAlloc_5595_, 3, v___y_5587_);
lean_ctor_set(v_reuseFailAlloc_5595_, 4, v___x_5592_);
v___x_5594_ = v_reuseFailAlloc_5595_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
return v___x_5594_;
}
}
}
v___jp_5598_:
{
lean_object* v___x_5600_; lean_object* v___x_5602_; 
v___x_5600_ = lean_nat_add(v___x_5597_, v___y_5599_);
lean_dec(v___y_5599_);
lean_dec(v___x_5597_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 4, v_l_5576_);
lean_ctor_set(v___x_5570_, 0, v___x_5600_);
v___x_5602_ = v___x_5570_;
goto v_reusejp_5601_;
}
else
{
lean_object* v_reuseFailAlloc_5606_; 
v_reuseFailAlloc_5606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5606_, 0, v___x_5600_);
lean_ctor_set(v_reuseFailAlloc_5606_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5606_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5606_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5606_, 4, v_l_5576_);
v___x_5602_ = v_reuseFailAlloc_5606_;
goto v_reusejp_5601_;
}
v_reusejp_5601_:
{
lean_object* v___x_5603_; 
v___x_5603_ = lean_nat_add(v___x_5410_, v_size_5560_);
if (!lean_is_scalar(v_r_5577_))
{
lean_object* v_size_5604_; 
v_size_5604_ = lean_ctor_get(v_r_5577_, 0);
lean_inc(v_size_5604_);
v___y_5587_ = v___x_5602_;
v___y_5588_ = v___x_5603_;
v___y_5589_ = v_size_5604_;
goto v___jp_5586_;
}
else
{
lean_object* v___x_5605_; 
v___x_5605_ = lean_unsigned_to_nat(0u);
v___y_5587_ = v___x_5602_;
v___y_5588_ = v___x_5603_;
v___y_5589_ = v___x_5605_;
goto v___jp_5586_;
}
}
}
}
}
else
{
lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; lean_object* v___x_5620_; 
v___x_5615_ = lean_nat_add(v___x_5410_, v_size_5400_);
lean_dec(v_size_5400_);
v___x_5616_ = lean_nat_add(v___x_5615_, v_size_5560_);
lean_dec(v___x_5615_);
v___x_5617_ = lean_nat_add(v___x_5410_, v_size_5560_);
v___x_5618_ = lean_nat_add(v___x_5617_, v_size_5573_);
lean_dec(v___x_5617_);
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_tree_5557_);
lean_ctor_set(v___x_5554_, 3, v_r_5404_);
lean_ctor_set(v___x_5554_, 2, v_v_5559_);
lean_ctor_set(v___x_5554_, 1, v_k_5558_);
lean_ctor_set(v___x_5554_, 0, v___x_5618_);
v___x_5620_ = v___x_5554_;
goto v_reusejp_5619_;
}
else
{
lean_object* v_reuseFailAlloc_5624_; 
v_reuseFailAlloc_5624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5624_, 0, v___x_5618_);
lean_ctor_set(v_reuseFailAlloc_5624_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5624_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5624_, 3, v_r_5404_);
lean_ctor_set(v_reuseFailAlloc_5624_, 4, v_tree_5557_);
v___x_5620_ = v_reuseFailAlloc_5624_;
goto v_reusejp_5619_;
}
v_reusejp_5619_:
{
lean_object* v___x_5622_; 
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 4, v___x_5620_);
lean_ctor_set(v___x_5570_, 0, v___x_5616_);
v___x_5622_ = v___x_5570_;
goto v_reusejp_5621_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v___x_5616_);
lean_ctor_set(v_reuseFailAlloc_5623_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5623_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5623_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5623_, 4, v___x_5620_);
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
}
}
else
{
if (!lean_is_scalar(v_l_5403_))
{
lean_object* v___x_5632_; uint8_t v_isShared_5633_; uint8_t v_isSharedCheck_5654_; 
lean_inc_ref(v_l_5403_);
lean_inc(v_v_5402_);
lean_inc(v_k_5401_);
lean_inc(v_size_5400_);
v_isSharedCheck_5654_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5654_ == 0)
{
lean_object* v_unused_5655_; lean_object* v_unused_5656_; lean_object* v_unused_5657_; lean_object* v_unused_5658_; lean_object* v_unused_5659_; 
v_unused_5655_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5655_);
v_unused_5656_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5656_);
v_unused_5657_ = lean_ctor_get(v_l_5229_, 2);
lean_dec(v_unused_5657_);
v_unused_5658_ = lean_ctor_get(v_l_5229_, 1);
lean_dec(v_unused_5658_);
v_unused_5659_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5659_);
v___x_5632_ = v_l_5229_;
v_isShared_5633_ = v_isSharedCheck_5654_;
goto v_resetjp_5631_;
}
else
{
lean_dec(v_l_5229_);
v___x_5632_ = lean_box(0);
v_isShared_5633_ = v_isSharedCheck_5654_;
goto v_resetjp_5631_;
}
v_resetjp_5631_:
{
if (!lean_is_scalar(v_r_5404_))
{
lean_object* v_k_5634_; lean_object* v_v_5635_; lean_object* v_size_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v___x_5640_; 
lean_inc(v_tree_5557_);
v_k_5634_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_k_5634_);
v_v_5635_ = lean_ctor_get(v___x_5556_, 1);
lean_inc(v_v_5635_);
lean_dec_ref(v___x_5556_);
v_size_5636_ = lean_ctor_get(v_r_5404_, 0);
v___x_5637_ = lean_nat_add(v___x_5410_, v_size_5400_);
lean_dec(v_size_5400_);
v___x_5638_ = lean_nat_add(v___x_5410_, v_size_5636_);
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_tree_5557_);
lean_ctor_set(v___x_5554_, 3, v_r_5404_);
lean_ctor_set(v___x_5554_, 2, v_v_5635_);
lean_ctor_set(v___x_5554_, 1, v_k_5634_);
lean_ctor_set(v___x_5554_, 0, v___x_5638_);
v___x_5640_ = v___x_5554_;
goto v_reusejp_5639_;
}
else
{
lean_object* v_reuseFailAlloc_5644_; 
v_reuseFailAlloc_5644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5644_, 0, v___x_5638_);
lean_ctor_set(v_reuseFailAlloc_5644_, 1, v_k_5634_);
lean_ctor_set(v_reuseFailAlloc_5644_, 2, v_v_5635_);
lean_ctor_set(v_reuseFailAlloc_5644_, 3, v_r_5404_);
lean_ctor_set(v_reuseFailAlloc_5644_, 4, v_tree_5557_);
v___x_5640_ = v_reuseFailAlloc_5644_;
goto v_reusejp_5639_;
}
v_reusejp_5639_:
{
lean_object* v___x_5642_; 
if (v_isShared_5633_ == 0)
{
lean_ctor_set(v___x_5632_, 4, v___x_5640_);
lean_ctor_set(v___x_5632_, 0, v___x_5637_);
v___x_5642_ = v___x_5632_;
goto v_reusejp_5641_;
}
else
{
lean_object* v_reuseFailAlloc_5643_; 
v_reuseFailAlloc_5643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5643_, 0, v___x_5637_);
lean_ctor_set(v_reuseFailAlloc_5643_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5643_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5643_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5643_, 4, v___x_5640_);
v___x_5642_ = v_reuseFailAlloc_5643_;
goto v_reusejp_5641_;
}
v_reusejp_5641_:
{
return v___x_5642_;
}
}
}
else
{
lean_object* v_k_5645_; lean_object* v_v_5646_; lean_object* v___x_5647_; lean_object* v___x_5649_; 
lean_dec(v_size_5400_);
v_k_5645_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_k_5645_);
v_v_5646_ = lean_ctor_get(v___x_5556_, 1);
lean_inc(v_v_5646_);
lean_dec_ref(v___x_5556_);
v___x_5647_ = lean_unsigned_to_nat(3u);
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_r_5404_);
lean_ctor_set(v___x_5554_, 3, v_r_5404_);
lean_ctor_set(v___x_5554_, 2, v_v_5646_);
lean_ctor_set(v___x_5554_, 1, v_k_5645_);
lean_ctor_set(v___x_5554_, 0, v___x_5410_);
v___x_5649_ = v___x_5554_;
goto v_reusejp_5648_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5653_, 1, v_k_5645_);
lean_ctor_set(v_reuseFailAlloc_5653_, 2, v_v_5646_);
lean_ctor_set(v_reuseFailAlloc_5653_, 3, v_r_5404_);
lean_ctor_set(v_reuseFailAlloc_5653_, 4, v_r_5404_);
v___x_5649_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5648_;
}
v_reusejp_5648_:
{
lean_object* v___x_5651_; 
if (v_isShared_5633_ == 0)
{
lean_ctor_set(v___x_5632_, 4, v___x_5649_);
lean_ctor_set(v___x_5632_, 0, v___x_5647_);
v___x_5651_ = v___x_5632_;
goto v_reusejp_5650_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5647_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5652_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5652_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5652_, 4, v___x_5649_);
v___x_5651_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5650_;
}
v_reusejp_5650_:
{
return v___x_5651_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_5404_))
{
lean_object* v___x_5661_; uint8_t v_isShared_5662_; uint8_t v_isSharedCheck_5684_; 
lean_inc(v_l_5403_);
lean_inc(v_v_5402_);
lean_inc(v_k_5401_);
v_isSharedCheck_5684_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5684_ == 0)
{
lean_object* v_unused_5685_; lean_object* v_unused_5686_; lean_object* v_unused_5687_; lean_object* v_unused_5688_; lean_object* v_unused_5689_; 
v_unused_5685_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5685_);
v_unused_5686_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5686_);
v_unused_5687_ = lean_ctor_get(v_l_5229_, 2);
lean_dec(v_unused_5687_);
v_unused_5688_ = lean_ctor_get(v_l_5229_, 1);
lean_dec(v_unused_5688_);
v_unused_5689_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5689_);
v___x_5661_ = v_l_5229_;
v_isShared_5662_ = v_isSharedCheck_5684_;
goto v_resetjp_5660_;
}
else
{
lean_dec(v_l_5229_);
v___x_5661_ = lean_box(0);
v_isShared_5662_ = v_isSharedCheck_5684_;
goto v_resetjp_5660_;
}
v_resetjp_5660_:
{
lean_object* v_k_5663_; lean_object* v_v_5664_; lean_object* v_k_5665_; lean_object* v_v_5666_; lean_object* v___x_5668_; uint8_t v_isShared_5669_; uint8_t v_isSharedCheck_5680_; 
v_k_5663_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_k_5663_);
v_v_5664_ = lean_ctor_get(v___x_5556_, 1);
lean_inc(v_v_5664_);
lean_dec_ref(v___x_5556_);
v_k_5665_ = lean_ctor_get(v_r_5404_, 1);
v_v_5666_ = lean_ctor_get(v_r_5404_, 2);
v_isSharedCheck_5680_ = !lean_is_exclusive(v_r_5404_);
if (v_isSharedCheck_5680_ == 0)
{
lean_object* v_unused_5681_; lean_object* v_unused_5682_; lean_object* v_unused_5683_; 
v_unused_5681_ = lean_ctor_get(v_r_5404_, 4);
lean_dec(v_unused_5681_);
v_unused_5682_ = lean_ctor_get(v_r_5404_, 3);
lean_dec(v_unused_5682_);
v_unused_5683_ = lean_ctor_get(v_r_5404_, 0);
lean_dec(v_unused_5683_);
v___x_5668_ = v_r_5404_;
v_isShared_5669_ = v_isSharedCheck_5680_;
goto v_resetjp_5667_;
}
else
{
lean_inc(v_v_5666_);
lean_inc(v_k_5665_);
lean_dec(v_r_5404_);
v___x_5668_ = lean_box(0);
v_isShared_5669_ = v_isSharedCheck_5680_;
goto v_resetjp_5667_;
}
v_resetjp_5667_:
{
lean_object* v___x_5670_; lean_object* v___x_5672_; 
v___x_5670_ = lean_unsigned_to_nat(3u);
if (v_isShared_5669_ == 0)
{
lean_ctor_set(v___x_5668_, 4, v_l_5403_);
lean_ctor_set(v___x_5668_, 3, v_l_5403_);
lean_ctor_set(v___x_5668_, 2, v_v_5402_);
lean_ctor_set(v___x_5668_, 1, v_k_5401_);
lean_ctor_set(v___x_5668_, 0, v___x_5410_);
v___x_5672_ = v___x_5668_;
goto v_reusejp_5671_;
}
else
{
lean_object* v_reuseFailAlloc_5679_; 
v_reuseFailAlloc_5679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5679_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5679_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5679_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5679_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5679_, 4, v_l_5403_);
v___x_5672_ = v_reuseFailAlloc_5679_;
goto v_reusejp_5671_;
}
v_reusejp_5671_:
{
lean_object* v___x_5674_; 
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_l_5403_);
lean_ctor_set(v___x_5554_, 3, v_l_5403_);
lean_ctor_set(v___x_5554_, 2, v_v_5664_);
lean_ctor_set(v___x_5554_, 1, v_k_5663_);
lean_ctor_set(v___x_5554_, 0, v___x_5410_);
v___x_5674_ = v___x_5554_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5678_; 
v_reuseFailAlloc_5678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5678_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5678_, 1, v_k_5663_);
lean_ctor_set(v_reuseFailAlloc_5678_, 2, v_v_5664_);
lean_ctor_set(v_reuseFailAlloc_5678_, 3, v_l_5403_);
lean_ctor_set(v_reuseFailAlloc_5678_, 4, v_l_5403_);
v___x_5674_ = v_reuseFailAlloc_5678_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
lean_object* v___x_5676_; 
if (v_isShared_5662_ == 0)
{
lean_ctor_set(v___x_5661_, 4, v___x_5674_);
lean_ctor_set(v___x_5661_, 3, v___x_5672_);
lean_ctor_set(v___x_5661_, 2, v_v_5666_);
lean_ctor_set(v___x_5661_, 1, v_k_5665_);
lean_ctor_set(v___x_5661_, 0, v___x_5670_);
v___x_5676_ = v___x_5661_;
goto v_reusejp_5675_;
}
else
{
lean_object* v_reuseFailAlloc_5677_; 
v_reuseFailAlloc_5677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5677_, 0, v___x_5670_);
lean_ctor_set(v_reuseFailAlloc_5677_, 1, v_k_5665_);
lean_ctor_set(v_reuseFailAlloc_5677_, 2, v_v_5666_);
lean_ctor_set(v_reuseFailAlloc_5677_, 3, v___x_5672_);
lean_ctor_set(v_reuseFailAlloc_5677_, 4, v___x_5674_);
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
}
else
{
lean_object* v_k_5690_; lean_object* v_v_5691_; lean_object* v___x_5692_; lean_object* v___x_5694_; 
v_k_5690_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_k_5690_);
v_v_5691_ = lean_ctor_get(v___x_5556_, 1);
lean_inc(v_v_5691_);
lean_dec_ref(v___x_5556_);
v___x_5692_ = lean_unsigned_to_nat(2u);
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v_r_5404_);
lean_ctor_set(v___x_5554_, 3, v_l_5229_);
lean_ctor_set(v___x_5554_, 2, v_v_5691_);
lean_ctor_set(v___x_5554_, 1, v_k_5690_);
lean_ctor_set(v___x_5554_, 0, v___x_5692_);
v___x_5694_ = v___x_5554_;
goto v_reusejp_5693_;
}
else
{
lean_object* v_reuseFailAlloc_5695_; 
v_reuseFailAlloc_5695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5695_, 0, v___x_5692_);
lean_ctor_set(v_reuseFailAlloc_5695_, 1, v_k_5690_);
lean_ctor_set(v_reuseFailAlloc_5695_, 2, v_v_5691_);
lean_ctor_set(v_reuseFailAlloc_5695_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5695_, 4, v_r_5404_);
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
}
}
else
{
return v_l_5229_;
}
}
else
{
return v_r_5230_;
}
}
case 2:
{
lean_object* v_impl_5702_; lean_object* v___x_5703_; 
v_impl_5702_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5225_, v_r_5230_);
v___x_5703_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5702_))
{
if (!lean_is_scalar(v_l_5229_))
{
lean_object* v_size_5704_; lean_object* v_size_5705_; lean_object* v_k_5706_; lean_object* v_v_5707_; lean_object* v_l_5708_; lean_object* v_r_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; uint8_t v___x_5712_; 
v_size_5704_ = lean_ctor_get(v_impl_5702_, 0);
v_size_5705_ = lean_ctor_get(v_l_5229_, 0);
v_k_5706_ = lean_ctor_get(v_l_5229_, 1);
v_v_5707_ = lean_ctor_get(v_l_5229_, 2);
v_l_5708_ = lean_ctor_get(v_l_5229_, 3);
v_r_5709_ = lean_ctor_get(v_l_5229_, 4);
lean_inc(v_r_5709_);
v___x_5710_ = lean_unsigned_to_nat(3u);
v___x_5711_ = lean_nat_mul(v___x_5710_, v_size_5704_);
v___x_5712_ = lean_nat_dec_lt(v___x_5711_, v_size_5705_);
lean_dec(v___x_5711_);
if (v___x_5712_ == 0)
{
lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5716_; 
lean_dec(v_r_5709_);
v___x_5713_ = lean_nat_add(v___x_5703_, v_size_5705_);
v___x_5714_ = lean_nat_add(v___x_5713_, v_size_5704_);
lean_dec(v___x_5713_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_impl_5702_);
lean_ctor_set(v___x_5232_, 0, v___x_5714_);
v___x_5716_ = v___x_5232_;
goto v_reusejp_5715_;
}
else
{
lean_object* v_reuseFailAlloc_5717_; 
v_reuseFailAlloc_5717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5717_, 0, v___x_5714_);
lean_ctor_set(v_reuseFailAlloc_5717_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5717_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5717_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5717_, 4, v_impl_5702_);
v___x_5716_ = v_reuseFailAlloc_5717_;
goto v_reusejp_5715_;
}
v_reusejp_5715_:
{
return v___x_5716_;
}
}
else
{
lean_object* v___x_5719_; uint8_t v_isShared_5720_; uint8_t v_isSharedCheck_5774_; 
lean_inc(v_l_5708_);
lean_inc(v_v_5707_);
lean_inc(v_k_5706_);
lean_inc(v_size_5705_);
v_isSharedCheck_5774_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5774_ == 0)
{
lean_object* v_unused_5775_; lean_object* v_unused_5776_; lean_object* v_unused_5777_; lean_object* v_unused_5778_; lean_object* v_unused_5779_; 
v_unused_5775_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5775_);
v_unused_5776_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5776_);
v_unused_5777_ = lean_ctor_get(v_l_5229_, 2);
lean_dec(v_unused_5777_);
v_unused_5778_ = lean_ctor_get(v_l_5229_, 1);
lean_dec(v_unused_5778_);
v_unused_5779_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5779_);
v___x_5719_ = v_l_5229_;
v_isShared_5720_ = v_isSharedCheck_5774_;
goto v_resetjp_5718_;
}
else
{
lean_dec(v_l_5229_);
v___x_5719_ = lean_box(0);
v_isShared_5720_ = v_isSharedCheck_5774_;
goto v_resetjp_5718_;
}
v_resetjp_5718_:
{
lean_object* v_size_5721_; lean_object* v_size_5722_; lean_object* v_k_5723_; lean_object* v_v_5724_; lean_object* v_l_5725_; lean_object* v_r_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; uint8_t v___x_5729_; 
v_size_5721_ = lean_ctor_get(v_l_5708_, 0);
v_size_5722_ = lean_ctor_get(v_r_5709_, 0);
v_k_5723_ = lean_ctor_get(v_r_5709_, 1);
v_v_5724_ = lean_ctor_get(v_r_5709_, 2);
v_l_5725_ = lean_ctor_get(v_r_5709_, 3);
v_r_5726_ = lean_ctor_get(v_r_5709_, 4);
v___x_5727_ = lean_unsigned_to_nat(2u);
v___x_5728_ = lean_nat_mul(v___x_5727_, v_size_5721_);
v___x_5729_ = lean_nat_dec_lt(v_size_5722_, v___x_5728_);
lean_dec(v___x_5728_);
if (v___x_5729_ == 0)
{
lean_object* v___x_5731_; uint8_t v_isShared_5732_; uint8_t v_isSharedCheck_5758_; 
lean_inc(v_r_5726_);
lean_inc(v_l_5725_);
lean_inc(v_v_5724_);
lean_inc(v_k_5723_);
v_isSharedCheck_5758_ = !lean_is_exclusive(v_r_5709_);
if (v_isSharedCheck_5758_ == 0)
{
lean_object* v_unused_5759_; lean_object* v_unused_5760_; lean_object* v_unused_5761_; lean_object* v_unused_5762_; lean_object* v_unused_5763_; 
v_unused_5759_ = lean_ctor_get(v_r_5709_, 4);
lean_dec(v_unused_5759_);
v_unused_5760_ = lean_ctor_get(v_r_5709_, 3);
lean_dec(v_unused_5760_);
v_unused_5761_ = lean_ctor_get(v_r_5709_, 2);
lean_dec(v_unused_5761_);
v_unused_5762_ = lean_ctor_get(v_r_5709_, 1);
lean_dec(v_unused_5762_);
v_unused_5763_ = lean_ctor_get(v_r_5709_, 0);
lean_dec(v_unused_5763_);
v___x_5731_ = v_r_5709_;
v_isShared_5732_ = v_isSharedCheck_5758_;
goto v_resetjp_5730_;
}
else
{
lean_dec(v_r_5709_);
v___x_5731_ = lean_box(0);
v_isShared_5732_ = v_isSharedCheck_5758_;
goto v_resetjp_5730_;
}
v_resetjp_5730_:
{
lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___x_5746_; lean_object* v___y_5748_; 
v___x_5733_ = lean_nat_add(v___x_5703_, v_size_5705_);
lean_dec(v_size_5705_);
v___x_5734_ = lean_nat_add(v___x_5733_, v_size_5704_);
lean_dec(v___x_5733_);
v___x_5746_ = lean_nat_add(v___x_5703_, v_size_5721_);
if (!lean_is_scalar(v_l_5725_))
{
lean_object* v_size_5756_; 
v_size_5756_ = lean_ctor_get(v_l_5725_, 0);
lean_inc(v_size_5756_);
v___y_5748_ = v_size_5756_;
goto v___jp_5747_;
}
else
{
lean_object* v___x_5757_; 
v___x_5757_ = lean_unsigned_to_nat(0u);
v___y_5748_ = v___x_5757_;
goto v___jp_5747_;
}
v___jp_5735_:
{
lean_object* v___x_5739_; lean_object* v___x_5741_; 
v___x_5739_ = lean_nat_add(v___y_5736_, v___y_5738_);
lean_dec(v___y_5738_);
lean_dec(v___y_5736_);
if (v_isShared_5732_ == 0)
{
lean_ctor_set(v___x_5731_, 4, v_impl_5702_);
lean_ctor_set(v___x_5731_, 3, v_r_5726_);
lean_ctor_set(v___x_5731_, 2, v_v_5228_);
lean_ctor_set(v___x_5731_, 1, v_k_5227_);
lean_ctor_set(v___x_5731_, 0, v___x_5739_);
v___x_5741_ = v___x_5731_;
goto v_reusejp_5740_;
}
else
{
lean_object* v_reuseFailAlloc_5745_; 
v_reuseFailAlloc_5745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5745_, 0, v___x_5739_);
lean_ctor_set(v_reuseFailAlloc_5745_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5745_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5745_, 3, v_r_5726_);
lean_ctor_set(v_reuseFailAlloc_5745_, 4, v_impl_5702_);
v___x_5741_ = v_reuseFailAlloc_5745_;
goto v_reusejp_5740_;
}
v_reusejp_5740_:
{
lean_object* v___x_5743_; 
if (v_isShared_5720_ == 0)
{
lean_ctor_set(v___x_5719_, 4, v___x_5741_);
lean_ctor_set(v___x_5719_, 3, v___y_5737_);
lean_ctor_set(v___x_5719_, 2, v_v_5724_);
lean_ctor_set(v___x_5719_, 1, v_k_5723_);
lean_ctor_set(v___x_5719_, 0, v___x_5734_);
v___x_5743_ = v___x_5719_;
goto v_reusejp_5742_;
}
else
{
lean_object* v_reuseFailAlloc_5744_; 
v_reuseFailAlloc_5744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5744_, 0, v___x_5734_);
lean_ctor_set(v_reuseFailAlloc_5744_, 1, v_k_5723_);
lean_ctor_set(v_reuseFailAlloc_5744_, 2, v_v_5724_);
lean_ctor_set(v_reuseFailAlloc_5744_, 3, v___y_5737_);
lean_ctor_set(v_reuseFailAlloc_5744_, 4, v___x_5741_);
v___x_5743_ = v_reuseFailAlloc_5744_;
goto v_reusejp_5742_;
}
v_reusejp_5742_:
{
return v___x_5743_;
}
}
}
v___jp_5747_:
{
lean_object* v___x_5749_; lean_object* v___x_5751_; 
v___x_5749_ = lean_nat_add(v___x_5746_, v___y_5748_);
lean_dec(v___y_5748_);
lean_dec(v___x_5746_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_l_5725_);
lean_ctor_set(v___x_5232_, 3, v_l_5708_);
lean_ctor_set(v___x_5232_, 2, v_v_5707_);
lean_ctor_set(v___x_5232_, 1, v_k_5706_);
lean_ctor_set(v___x_5232_, 0, v___x_5749_);
v___x_5751_ = v___x_5232_;
goto v_reusejp_5750_;
}
else
{
lean_object* v_reuseFailAlloc_5755_; 
v_reuseFailAlloc_5755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5755_, 0, v___x_5749_);
lean_ctor_set(v_reuseFailAlloc_5755_, 1, v_k_5706_);
lean_ctor_set(v_reuseFailAlloc_5755_, 2, v_v_5707_);
lean_ctor_set(v_reuseFailAlloc_5755_, 3, v_l_5708_);
lean_ctor_set(v_reuseFailAlloc_5755_, 4, v_l_5725_);
v___x_5751_ = v_reuseFailAlloc_5755_;
goto v_reusejp_5750_;
}
v_reusejp_5750_:
{
lean_object* v___x_5752_; 
v___x_5752_ = lean_nat_add(v___x_5703_, v_size_5704_);
if (!lean_is_scalar(v_r_5726_))
{
lean_object* v_size_5753_; 
v_size_5753_ = lean_ctor_get(v_r_5726_, 0);
lean_inc(v_size_5753_);
v___y_5736_ = v___x_5752_;
v___y_5737_ = v___x_5751_;
v___y_5738_ = v_size_5753_;
goto v___jp_5735_;
}
else
{
lean_object* v___x_5754_; 
v___x_5754_ = lean_unsigned_to_nat(0u);
v___y_5736_ = v___x_5752_;
v___y_5737_ = v___x_5751_;
v___y_5738_ = v___x_5754_;
goto v___jp_5735_;
}
}
}
}
}
else
{
lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5769_; 
v___x_5764_ = lean_nat_add(v___x_5703_, v_size_5705_);
lean_dec(v_size_5705_);
v___x_5765_ = lean_nat_add(v___x_5764_, v_size_5704_);
lean_dec(v___x_5764_);
v___x_5766_ = lean_nat_add(v___x_5703_, v_size_5704_);
v___x_5767_ = lean_nat_add(v___x_5766_, v_size_5722_);
lean_dec(v___x_5766_);
if (v_isShared_5720_ == 0)
{
lean_ctor_set(v___x_5719_, 4, v_impl_5702_);
lean_ctor_set(v___x_5719_, 3, v_r_5709_);
lean_ctor_set(v___x_5719_, 2, v_v_5228_);
lean_ctor_set(v___x_5719_, 1, v_k_5227_);
lean_ctor_set(v___x_5719_, 0, v___x_5767_);
v___x_5769_ = v___x_5719_;
goto v_reusejp_5768_;
}
else
{
lean_object* v_reuseFailAlloc_5773_; 
v_reuseFailAlloc_5773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5773_, 0, v___x_5767_);
lean_ctor_set(v_reuseFailAlloc_5773_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5773_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5773_, 3, v_r_5709_);
lean_ctor_set(v_reuseFailAlloc_5773_, 4, v_impl_5702_);
v___x_5769_ = v_reuseFailAlloc_5773_;
goto v_reusejp_5768_;
}
v_reusejp_5768_:
{
lean_object* v___x_5771_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5769_);
lean_ctor_set(v___x_5232_, 3, v_l_5708_);
lean_ctor_set(v___x_5232_, 2, v_v_5707_);
lean_ctor_set(v___x_5232_, 1, v_k_5706_);
lean_ctor_set(v___x_5232_, 0, v___x_5765_);
v___x_5771_ = v___x_5232_;
goto v_reusejp_5770_;
}
else
{
lean_object* v_reuseFailAlloc_5772_; 
v_reuseFailAlloc_5772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5772_, 0, v___x_5765_);
lean_ctor_set(v_reuseFailAlloc_5772_, 1, v_k_5706_);
lean_ctor_set(v_reuseFailAlloc_5772_, 2, v_v_5707_);
lean_ctor_set(v_reuseFailAlloc_5772_, 3, v_l_5708_);
lean_ctor_set(v_reuseFailAlloc_5772_, 4, v___x_5769_);
v___x_5771_ = v_reuseFailAlloc_5772_;
goto v_reusejp_5770_;
}
v_reusejp_5770_:
{
return v___x_5771_;
}
}
}
}
}
}
else
{
lean_object* v_size_5780_; lean_object* v___x_5781_; lean_object* v___x_5783_; 
v_size_5780_ = lean_ctor_get(v_impl_5702_, 0);
v___x_5781_ = lean_nat_add(v___x_5703_, v_size_5780_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_impl_5702_);
lean_ctor_set(v___x_5232_, 0, v___x_5781_);
v___x_5783_ = v___x_5232_;
goto v_reusejp_5782_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v___x_5781_);
lean_ctor_set(v_reuseFailAlloc_5784_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5784_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5784_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5784_, 4, v_impl_5702_);
v___x_5783_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5782_;
}
v_reusejp_5782_:
{
return v___x_5783_;
}
}
}
else
{
if (!lean_is_scalar(v_l_5229_))
{
lean_object* v_l_5785_; 
v_l_5785_ = lean_ctor_get(v_l_5229_, 3);
if (!lean_is_scalar(v_l_5785_))
{
lean_object* v_r_5786_; 
lean_inc_ref(v_l_5785_);
v_r_5786_ = lean_ctor_get(v_l_5229_, 4);
lean_inc(v_r_5786_);
if (!lean_is_scalar(v_r_5786_))
{
lean_object* v_size_5787_; lean_object* v_k_5788_; lean_object* v_v_5789_; lean_object* v___x_5791_; uint8_t v_isShared_5792_; uint8_t v_isSharedCheck_5802_; 
v_size_5787_ = lean_ctor_get(v_l_5229_, 0);
v_k_5788_ = lean_ctor_get(v_l_5229_, 1);
v_v_5789_ = lean_ctor_get(v_l_5229_, 2);
v_isSharedCheck_5802_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5802_ == 0)
{
lean_object* v_unused_5803_; lean_object* v_unused_5804_; 
v_unused_5803_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5803_);
v_unused_5804_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5804_);
v___x_5791_ = v_l_5229_;
v_isShared_5792_ = v_isSharedCheck_5802_;
goto v_resetjp_5790_;
}
else
{
lean_inc(v_v_5789_);
lean_inc(v_k_5788_);
lean_inc(v_size_5787_);
lean_dec(v_l_5229_);
v___x_5791_ = lean_box(0);
v_isShared_5792_ = v_isSharedCheck_5802_;
goto v_resetjp_5790_;
}
v_resetjp_5790_:
{
lean_object* v_size_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5797_; 
v_size_5793_ = lean_ctor_get(v_r_5786_, 0);
v___x_5794_ = lean_nat_add(v___x_5703_, v_size_5787_);
lean_dec(v_size_5787_);
v___x_5795_ = lean_nat_add(v___x_5703_, v_size_5793_);
if (v_isShared_5792_ == 0)
{
lean_ctor_set(v___x_5791_, 4, v_impl_5702_);
lean_ctor_set(v___x_5791_, 3, v_r_5786_);
lean_ctor_set(v___x_5791_, 2, v_v_5228_);
lean_ctor_set(v___x_5791_, 1, v_k_5227_);
lean_ctor_set(v___x_5791_, 0, v___x_5795_);
v___x_5797_ = v___x_5791_;
goto v_reusejp_5796_;
}
else
{
lean_object* v_reuseFailAlloc_5801_; 
v_reuseFailAlloc_5801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5801_, 0, v___x_5795_);
lean_ctor_set(v_reuseFailAlloc_5801_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5801_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5801_, 3, v_r_5786_);
lean_ctor_set(v_reuseFailAlloc_5801_, 4, v_impl_5702_);
v___x_5797_ = v_reuseFailAlloc_5801_;
goto v_reusejp_5796_;
}
v_reusejp_5796_:
{
lean_object* v___x_5799_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5797_);
lean_ctor_set(v___x_5232_, 3, v_l_5785_);
lean_ctor_set(v___x_5232_, 2, v_v_5789_);
lean_ctor_set(v___x_5232_, 1, v_k_5788_);
lean_ctor_set(v___x_5232_, 0, v___x_5794_);
v___x_5799_ = v___x_5232_;
goto v_reusejp_5798_;
}
else
{
lean_object* v_reuseFailAlloc_5800_; 
v_reuseFailAlloc_5800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5800_, 0, v___x_5794_);
lean_ctor_set(v_reuseFailAlloc_5800_, 1, v_k_5788_);
lean_ctor_set(v_reuseFailAlloc_5800_, 2, v_v_5789_);
lean_ctor_set(v_reuseFailAlloc_5800_, 3, v_l_5785_);
lean_ctor_set(v_reuseFailAlloc_5800_, 4, v___x_5797_);
v___x_5799_ = v_reuseFailAlloc_5800_;
goto v_reusejp_5798_;
}
v_reusejp_5798_:
{
return v___x_5799_;
}
}
}
}
else
{
lean_object* v_k_5805_; lean_object* v_v_5806_; lean_object* v___x_5808_; uint8_t v_isShared_5809_; uint8_t v_isSharedCheck_5817_; 
v_k_5805_ = lean_ctor_get(v_l_5229_, 1);
v_v_5806_ = lean_ctor_get(v_l_5229_, 2);
v_isSharedCheck_5817_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5817_ == 0)
{
lean_object* v_unused_5818_; lean_object* v_unused_5819_; lean_object* v_unused_5820_; 
v_unused_5818_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5818_);
v_unused_5819_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5819_);
v_unused_5820_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5820_);
v___x_5808_ = v_l_5229_;
v_isShared_5809_ = v_isSharedCheck_5817_;
goto v_resetjp_5807_;
}
else
{
lean_inc(v_v_5806_);
lean_inc(v_k_5805_);
lean_dec(v_l_5229_);
v___x_5808_ = lean_box(0);
v_isShared_5809_ = v_isSharedCheck_5817_;
goto v_resetjp_5807_;
}
v_resetjp_5807_:
{
lean_object* v___x_5810_; lean_object* v___x_5812_; 
v___x_5810_ = lean_unsigned_to_nat(3u);
if (v_isShared_5809_ == 0)
{
lean_ctor_set(v___x_5808_, 3, v_r_5786_);
lean_ctor_set(v___x_5808_, 2, v_v_5228_);
lean_ctor_set(v___x_5808_, 1, v_k_5227_);
lean_ctor_set(v___x_5808_, 0, v___x_5703_);
v___x_5812_ = v___x_5808_;
goto v_reusejp_5811_;
}
else
{
lean_object* v_reuseFailAlloc_5816_; 
v_reuseFailAlloc_5816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5816_, 0, v___x_5703_);
lean_ctor_set(v_reuseFailAlloc_5816_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5816_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5816_, 3, v_r_5786_);
lean_ctor_set(v_reuseFailAlloc_5816_, 4, v_r_5786_);
v___x_5812_ = v_reuseFailAlloc_5816_;
goto v_reusejp_5811_;
}
v_reusejp_5811_:
{
lean_object* v___x_5814_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5812_);
lean_ctor_set(v___x_5232_, 3, v_l_5785_);
lean_ctor_set(v___x_5232_, 2, v_v_5806_);
lean_ctor_set(v___x_5232_, 1, v_k_5805_);
lean_ctor_set(v___x_5232_, 0, v___x_5810_);
v___x_5814_ = v___x_5232_;
goto v_reusejp_5813_;
}
else
{
lean_object* v_reuseFailAlloc_5815_; 
v_reuseFailAlloc_5815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5815_, 0, v___x_5810_);
lean_ctor_set(v_reuseFailAlloc_5815_, 1, v_k_5805_);
lean_ctor_set(v_reuseFailAlloc_5815_, 2, v_v_5806_);
lean_ctor_set(v_reuseFailAlloc_5815_, 3, v_l_5785_);
lean_ctor_set(v_reuseFailAlloc_5815_, 4, v___x_5812_);
v___x_5814_ = v_reuseFailAlloc_5815_;
goto v_reusejp_5813_;
}
v_reusejp_5813_:
{
return v___x_5814_;
}
}
}
}
}
else
{
lean_object* v_r_5821_; 
v_r_5821_ = lean_ctor_get(v_l_5229_, 4);
lean_inc(v_r_5821_);
if (!lean_is_scalar(v_r_5821_))
{
lean_object* v_k_5822_; lean_object* v_v_5823_; lean_object* v___x_5825_; uint8_t v_isShared_5826_; uint8_t v_isSharedCheck_5846_; 
lean_inc(v_l_5785_);
v_k_5822_ = lean_ctor_get(v_l_5229_, 1);
v_v_5823_ = lean_ctor_get(v_l_5229_, 2);
v_isSharedCheck_5846_ = !lean_is_exclusive(v_l_5229_);
if (v_isSharedCheck_5846_ == 0)
{
lean_object* v_unused_5847_; lean_object* v_unused_5848_; lean_object* v_unused_5849_; 
v_unused_5847_ = lean_ctor_get(v_l_5229_, 4);
lean_dec(v_unused_5847_);
v_unused_5848_ = lean_ctor_get(v_l_5229_, 3);
lean_dec(v_unused_5848_);
v_unused_5849_ = lean_ctor_get(v_l_5229_, 0);
lean_dec(v_unused_5849_);
v___x_5825_ = v_l_5229_;
v_isShared_5826_ = v_isSharedCheck_5846_;
goto v_resetjp_5824_;
}
else
{
lean_inc(v_v_5823_);
lean_inc(v_k_5822_);
lean_dec(v_l_5229_);
v___x_5825_ = lean_box(0);
v_isShared_5826_ = v_isSharedCheck_5846_;
goto v_resetjp_5824_;
}
v_resetjp_5824_:
{
lean_object* v_k_5827_; lean_object* v_v_5828_; lean_object* v___x_5830_; uint8_t v_isShared_5831_; uint8_t v_isSharedCheck_5842_; 
v_k_5827_ = lean_ctor_get(v_r_5821_, 1);
v_v_5828_ = lean_ctor_get(v_r_5821_, 2);
v_isSharedCheck_5842_ = !lean_is_exclusive(v_r_5821_);
if (v_isSharedCheck_5842_ == 0)
{
lean_object* v_unused_5843_; lean_object* v_unused_5844_; lean_object* v_unused_5845_; 
v_unused_5843_ = lean_ctor_get(v_r_5821_, 4);
lean_dec(v_unused_5843_);
v_unused_5844_ = lean_ctor_get(v_r_5821_, 3);
lean_dec(v_unused_5844_);
v_unused_5845_ = lean_ctor_get(v_r_5821_, 0);
lean_dec(v_unused_5845_);
v___x_5830_ = v_r_5821_;
v_isShared_5831_ = v_isSharedCheck_5842_;
goto v_resetjp_5829_;
}
else
{
lean_inc(v_v_5828_);
lean_inc(v_k_5827_);
lean_dec(v_r_5821_);
v___x_5830_ = lean_box(0);
v_isShared_5831_ = v_isSharedCheck_5842_;
goto v_resetjp_5829_;
}
v_resetjp_5829_:
{
lean_object* v___x_5832_; lean_object* v___x_5834_; 
v___x_5832_ = lean_unsigned_to_nat(3u);
if (v_isShared_5831_ == 0)
{
lean_ctor_set(v___x_5830_, 4, v_l_5785_);
lean_ctor_set(v___x_5830_, 3, v_l_5785_);
lean_ctor_set(v___x_5830_, 2, v_v_5823_);
lean_ctor_set(v___x_5830_, 1, v_k_5822_);
lean_ctor_set(v___x_5830_, 0, v___x_5703_);
v___x_5834_ = v___x_5830_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5841_; 
v_reuseFailAlloc_5841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5841_, 0, v___x_5703_);
lean_ctor_set(v_reuseFailAlloc_5841_, 1, v_k_5822_);
lean_ctor_set(v_reuseFailAlloc_5841_, 2, v_v_5823_);
lean_ctor_set(v_reuseFailAlloc_5841_, 3, v_l_5785_);
lean_ctor_set(v_reuseFailAlloc_5841_, 4, v_l_5785_);
v___x_5834_ = v_reuseFailAlloc_5841_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
lean_object* v___x_5836_; 
if (v_isShared_5826_ == 0)
{
lean_ctor_set(v___x_5825_, 4, v_l_5785_);
lean_ctor_set(v___x_5825_, 2, v_v_5228_);
lean_ctor_set(v___x_5825_, 1, v_k_5227_);
lean_ctor_set(v___x_5825_, 0, v___x_5703_);
v___x_5836_ = v___x_5825_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5840_; 
v_reuseFailAlloc_5840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5840_, 0, v___x_5703_);
lean_ctor_set(v_reuseFailAlloc_5840_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5840_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5840_, 3, v_l_5785_);
lean_ctor_set(v_reuseFailAlloc_5840_, 4, v_l_5785_);
v___x_5836_ = v_reuseFailAlloc_5840_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
lean_object* v___x_5838_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v___x_5836_);
lean_ctor_set(v___x_5232_, 3, v___x_5834_);
lean_ctor_set(v___x_5232_, 2, v_v_5828_);
lean_ctor_set(v___x_5232_, 1, v_k_5827_);
lean_ctor_set(v___x_5232_, 0, v___x_5832_);
v___x_5838_ = v___x_5232_;
goto v_reusejp_5837_;
}
else
{
lean_object* v_reuseFailAlloc_5839_; 
v_reuseFailAlloc_5839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5839_, 0, v___x_5832_);
lean_ctor_set(v_reuseFailAlloc_5839_, 1, v_k_5827_);
lean_ctor_set(v_reuseFailAlloc_5839_, 2, v_v_5828_);
lean_ctor_set(v_reuseFailAlloc_5839_, 3, v___x_5834_);
lean_ctor_set(v_reuseFailAlloc_5839_, 4, v___x_5836_);
v___x_5838_ = v_reuseFailAlloc_5839_;
goto v_reusejp_5837_;
}
v_reusejp_5837_:
{
return v___x_5838_;
}
}
}
}
}
}
else
{
lean_object* v___x_5850_; lean_object* v___x_5852_; 
v___x_5850_ = lean_unsigned_to_nat(2u);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_r_5821_);
lean_ctor_set(v___x_5232_, 0, v___x_5850_);
v___x_5852_ = v___x_5232_;
goto v_reusejp_5851_;
}
else
{
lean_object* v_reuseFailAlloc_5853_; 
v_reuseFailAlloc_5853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5853_, 0, v___x_5850_);
lean_ctor_set(v_reuseFailAlloc_5853_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5853_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5853_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5853_, 4, v_r_5821_);
v___x_5852_ = v_reuseFailAlloc_5853_;
goto v_reusejp_5851_;
}
v_reusejp_5851_:
{
return v___x_5852_;
}
}
}
}
else
{
lean_object* v___x_5855_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 4, v_l_5229_);
lean_ctor_set(v___x_5232_, 0, v___x_5703_);
v___x_5855_ = v___x_5232_;
goto v_reusejp_5854_;
}
else
{
lean_object* v_reuseFailAlloc_5856_; 
v_reuseFailAlloc_5856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5856_, 0, v___x_5703_);
lean_ctor_set(v_reuseFailAlloc_5856_, 1, v_k_5227_);
lean_ctor_set(v_reuseFailAlloc_5856_, 2, v_v_5228_);
lean_ctor_set(v_reuseFailAlloc_5856_, 3, v_l_5229_);
lean_ctor_set(v_reuseFailAlloc_5856_, 4, v_l_5229_);
v___x_5855_ = v_reuseFailAlloc_5856_;
goto v_reusejp_5854_;
}
v_reusejp_5854_:
{
return v___x_5855_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_5226_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_5859_, lean_object* v_t_5860_){
_start:
{
lean_object* v_res_5861_; 
v_res_5861_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5859_, v_t_5860_);
lean_dec(v_k_5859_);
return v_res_5861_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_5862_, lean_object* v_x_5863_){
_start:
{
if (!lean_is_scalar(v_x_5863_))
{
lean_object* v_k_5864_; lean_object* v_l_5865_; lean_object* v_r_5866_; lean_object* v___x_5867_; lean_object* v_ileans_5868_; lean_object* v_workers_5869_; lean_object* v___x_5871_; uint8_t v_isShared_5872_; uint8_t v_isSharedCheck_5878_; 
v_k_5864_ = lean_ctor_get(v_x_5863_, 1);
v_l_5865_ = lean_ctor_get(v_x_5863_, 3);
v_r_5866_ = lean_ctor_get(v_x_5863_, 4);
v___x_5867_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_5862_, v_l_5865_);
v_ileans_5868_ = lean_ctor_get(v___x_5867_, 0);
v_workers_5869_ = lean_ctor_get(v___x_5867_, 1);
v_isSharedCheck_5878_ = !lean_is_exclusive(v___x_5867_);
if (v_isSharedCheck_5878_ == 0)
{
v___x_5871_ = v___x_5867_;
v_isShared_5872_ = v_isSharedCheck_5878_;
goto v_resetjp_5870_;
}
else
{
lean_inc(v_workers_5869_);
lean_inc(v_ileans_5868_);
lean_dec(v___x_5867_);
v___x_5871_ = lean_box(0);
v_isShared_5872_ = v_isSharedCheck_5878_;
goto v_resetjp_5870_;
}
v_resetjp_5870_:
{
lean_object* v___x_5873_; lean_object* v___x_5875_; 
v___x_5873_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5864_, v_ileans_5868_);
if (v_isShared_5872_ == 0)
{
lean_ctor_set(v___x_5871_, 0, v___x_5873_);
v___x_5875_ = v___x_5871_;
goto v_reusejp_5874_;
}
else
{
lean_object* v_reuseFailAlloc_5877_; 
v_reuseFailAlloc_5877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5877_, 0, v___x_5873_);
lean_ctor_set(v_reuseFailAlloc_5877_, 1, v_workers_5869_);
v___x_5875_ = v_reuseFailAlloc_5877_;
goto v_reusejp_5874_;
}
v_reusejp_5874_:
{
v_init_5862_ = v___x_5875_;
v_x_5863_ = v_r_5866_;
goto _start;
}
}
}
else
{
return v_init_5862_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_5879_, lean_object* v_x_5880_){
_start:
{
lean_object* v_res_5881_; 
v_res_5881_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_5879_, v_x_5880_);
lean_dec(v_x_5880_);
return v_res_5881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_5882_, lean_object* v_path_5883_){
_start:
{
lean_object* v_ileans_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; 
v_ileans_5884_ = lean_ctor_get(v_self_5882_, 0);
lean_inc(v_ileans_5884_);
v___x_5885_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5883_, v_ileans_5884_);
v___x_5886_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_5882_, v___x_5885_);
lean_dec(v___x_5885_);
return v___x_5886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_5887_, lean_object* v_path_5888_){
_start:
{
lean_object* v_res_5889_; 
v_res_5889_ = l_Lean_Server_References_removeIlean(v_self_5887_, v_path_5888_);
lean_dec_ref(v_path_5888_);
return v_res_5889_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_5890_, lean_object* v_k_5891_, lean_object* v_t_5892_, lean_object* v_h_5893_){
_start:
{
lean_object* v___x_5894_; 
v___x_5894_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5891_, v_t_5892_);
return v___x_5894_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_5895_, lean_object* v_k_5896_, lean_object* v_t_5897_, lean_object* v_h_5898_){
_start:
{
lean_object* v_res_5899_; 
v_res_5899_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_5895_, v_k_5896_, v_t_5897_, v_h_5898_);
lean_dec(v_k_5896_);
return v_res_5899_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_5900_, lean_object* v_t_5901_, lean_object* v_hl_5902_){
_start:
{
lean_object* v___x_5903_; 
v___x_5903_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5900_, v_t_5901_);
return v___x_5903_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_5904_, lean_object* v_t_5905_, lean_object* v_hl_5906_){
_start:
{
lean_object* v_res_5907_; 
v_res_5907_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_5904_, v_t_5905_, v_hl_5906_);
lean_dec_ref(v_path_5904_);
return v_res_5907_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_5908_, lean_object* v_t_5909_){
_start:
{
lean_object* v___x_5910_; 
v___x_5910_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_5908_, v_t_5909_);
return v___x_5910_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_5911_, lean_object* v_t_5912_){
_start:
{
lean_object* v_res_5913_; 
v_res_5913_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_5911_, v_t_5912_);
lean_dec(v_t_5912_);
return v_res_5913_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_5914_, lean_object* v_k_5915_){
_start:
{
if (!lean_is_scalar(v_t_5914_))
{
lean_object* v_k_5916_; lean_object* v_v_5917_; lean_object* v_l_5918_; lean_object* v_r_5919_; uint8_t v___x_5920_; 
v_k_5916_ = lean_ctor_get(v_t_5914_, 1);
v_v_5917_ = lean_ctor_get(v_t_5914_, 2);
v_l_5918_ = lean_ctor_get(v_t_5914_, 3);
v_r_5919_ = lean_ctor_get(v_t_5914_, 4);
v___x_5920_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5915_, v_k_5916_);
switch(v___x_5920_)
{
case 0:
{
v_t_5914_ = v_l_5918_;
goto _start;
}
case 1:
{
lean_object* v___x_5922_; 
lean_inc(v_v_5917_);
v___x_5922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5922_, 0, v_v_5917_);
return v___x_5922_;
}
case 2:
{
v_t_5914_ = v_r_5919_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_5924_; 
v___x_5924_ = lean_box(0);
return v___x_5924_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_5925_, lean_object* v_k_5926_){
_start:
{
lean_object* v_res_5927_; 
v_res_5927_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_5925_, v_k_5926_);
lean_dec(v_k_5926_);
lean_dec(v_t_5925_);
return v_res_5927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_5928_, lean_object* v_name_5929_, lean_object* v_moduleUri_5930_, lean_object* v_version_5931_, lean_object* v_directImports_5932_, uint8_t v_isSetupFailure_5933_){
_start:
{
lean_object* v___x_5935_; lean_object* v___y_5936_; uint8_t v___y_5937_; 
v___x_5935_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_5932_);
v___y_5936_ = _res.v0;
v___y_5937_ = _res.v1;
}
if (v___y_5937_ == 0)
{
lean_object* v_ileans_5938_; lean_object* v_workers_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; 
v_ileans_5938_ = lean_ctor_get(v_self_5928_, 0);
v_workers_5939_ = lean_ctor_get(v_self_5928_, 1);
v___x_5940_ = lean_box(v_isSetupFailure_5933_);
v___x_5941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5941_, 0, v___x_5940_);
v___x_5942_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5939_, v_name_5929_);
if (lean_obj_tag(v___x_5942_) == 1)
{
lean_object* v_val_5943_; lean_object* v_version_5944_; lean_object* v_refs_5945_; lean_object* v_decls_5946_; lean_object* v___x_5948_; uint8_t v_isShared_5949_; uint8_t v_isSharedCheck_5975_; 
v_val_5943_ = lean_ctor_get(v___x_5942_, 0);
lean_inc(v_val_5943_);
lean_dec_ref_known(v___x_5942_, 1);
v_version_5944_ = lean_ctor_get(v_val_5943_, 1);
v_refs_5945_ = lean_ctor_get(v_val_5943_, 4);
v_decls_5946_ = lean_ctor_get(v_val_5943_, 5);
v_isSharedCheck_5975_ = !lean_is_exclusive(v_val_5943_);
if (v_isSharedCheck_5975_ == 0)
{
lean_object* v_unused_5976_; lean_object* v_unused_5977_; lean_object* v_unused_5978_; 
v_unused_5976_ = lean_ctor_get(v_val_5943_, 3);
lean_dec(v_unused_5976_);
v_unused_5977_ = lean_ctor_get(v_val_5943_, 2);
lean_dec(v_unused_5977_);
v_unused_5978_ = lean_ctor_get(v_val_5943_, 0);
lean_dec(v_unused_5978_);
v___x_5948_ = v_val_5943_;
v_isShared_5949_ = v_isSharedCheck_5975_;
goto v_resetjp_5947_;
}
else
{
lean_inc(v_decls_5946_);
lean_inc(v_refs_5945_);
lean_inc(v_version_5944_);
lean_dec(v_val_5943_);
v___x_5948_ = lean_box(0);
v_isShared_5949_ = v_isSharedCheck_5975_;
goto v_resetjp_5947_;
}
v_resetjp_5947_:
{
uint8_t v___x_5950_; 
v___x_5950_ = lean_nat_dec_lt(v_version_5931_, v_version_5944_);
if (v___x_5950_ == 0)
{
lean_object* v___x_5952_; uint8_t v_isShared_5953_; uint8_t v_isSharedCheck_5971_; 
lean_inc(v_workers_5939_);
lean_inc(v_ileans_5938_);
v_isSharedCheck_5971_ = !lean_is_exclusive(v_self_5928_);
if (v_isSharedCheck_5971_ == 0)
{
lean_object* v_unused_5972_; lean_object* v_unused_5973_; 
v_unused_5972_ = lean_ctor_get(v_self_5928_, 1);
lean_dec(v_unused_5972_);
v_unused_5973_ = lean_ctor_get(v_self_5928_, 0);
lean_dec(v_unused_5973_);
v___x_5952_ = v_self_5928_;
v_isShared_5953_ = v_isSharedCheck_5971_;
goto v_resetjp_5951_;
}
else
{
lean_dec(v_self_5928_);
v___x_5952_ = lean_box(0);
v_isShared_5953_ = v_isSharedCheck_5971_;
goto v_resetjp_5951_;
}
v_resetjp_5951_:
{
uint8_t v___x_5954_; 
v___x_5954_ = lean_nat_dec_eq(v_version_5931_, v_version_5944_);
lean_dec(v_version_5944_);
if (v___x_5954_ == 0)
{
lean_object* v___x_5956_; 
lean_dec(v_decls_5946_);
lean_dec(v_refs_5945_);
if (v_isShared_5949_ == 0)
{
lean_ctor_set(v___x_5948_, 5, v___x_5935_);
lean_ctor_set(v___x_5948_, 4, v___x_5935_);
lean_ctor_set(v___x_5948_, 3, v___x_5941_);
lean_ctor_set(v___x_5948_, 2, v___y_5936_);
lean_ctor_set(v___x_5948_, 1, v_version_5931_);
lean_ctor_set(v___x_5948_, 0, v_moduleUri_5930_);
v___x_5956_ = v___x_5948_;
goto v_reusejp_5955_;
}
else
{
lean_object* v_reuseFailAlloc_5962_; 
v_reuseFailAlloc_5962_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5962_, 0, v_moduleUri_5930_);
lean_ctor_set(v_reuseFailAlloc_5962_, 1, v_version_5931_);
lean_ctor_set(v_reuseFailAlloc_5962_, 2, v___y_5936_);
lean_ctor_set(v_reuseFailAlloc_5962_, 3, v___x_5941_);
lean_ctor_set(v_reuseFailAlloc_5962_, 4, v___x_5935_);
lean_ctor_set(v_reuseFailAlloc_5962_, 5, v___x_5935_);
v___x_5956_ = v_reuseFailAlloc_5962_;
goto v_reusejp_5955_;
}
v_reusejp_5955_:
{
lean_object* v___x_5957_; lean_object* v___x_5959_; 
v___x_5957_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5929_, v___x_5956_, v_workers_5939_);
if (v_isShared_5953_ == 0)
{
lean_ctor_set(v___x_5952_, 1, v___x_5957_);
v___x_5959_ = v___x_5952_;
goto v_reusejp_5958_;
}
else
{
lean_object* v_reuseFailAlloc_5961_; 
v_reuseFailAlloc_5961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5961_, 0, v_ileans_5938_);
lean_ctor_set(v_reuseFailAlloc_5961_, 1, v___x_5957_);
v___x_5959_ = v_reuseFailAlloc_5961_;
goto v_reusejp_5958_;
}
v_reusejp_5958_:
{
uint8_t v_tag_5960_; 
v_tag_5960_ = 0;
struct lean_results_1 _res = {v___x_5959_, v_tag_5960_};
return _res;
}
}
}
else
{
lean_object* v___x_5964_; 
if (v_isShared_5949_ == 0)
{
lean_ctor_set(v___x_5948_, 3, v___x_5941_);
lean_ctor_set(v___x_5948_, 2, v___y_5936_);
lean_ctor_set(v___x_5948_, 1, v_version_5931_);
lean_ctor_set(v___x_5948_, 0, v_moduleUri_5930_);
v___x_5964_ = v___x_5948_;
goto v_reusejp_5963_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v_moduleUri_5930_);
lean_ctor_set(v_reuseFailAlloc_5970_, 1, v_version_5931_);
lean_ctor_set(v_reuseFailAlloc_5970_, 2, v___y_5936_);
lean_ctor_set(v_reuseFailAlloc_5970_, 3, v___x_5941_);
lean_ctor_set(v_reuseFailAlloc_5970_, 4, v_refs_5945_);
lean_ctor_set(v_reuseFailAlloc_5970_, 5, v_decls_5946_);
v___x_5964_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5963_;
}
v_reusejp_5963_:
{
lean_object* v___x_5965_; lean_object* v___x_5967_; 
v___x_5965_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5929_, v___x_5964_, v_workers_5939_);
if (v_isShared_5953_ == 0)
{
lean_ctor_set(v___x_5952_, 1, v___x_5965_);
v___x_5967_ = v___x_5952_;
goto v_reusejp_5966_;
}
else
{
lean_object* v_reuseFailAlloc_5969_; 
v_reuseFailAlloc_5969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5969_, 0, v_ileans_5938_);
lean_ctor_set(v_reuseFailAlloc_5969_, 1, v___x_5965_);
v___x_5967_ = v_reuseFailAlloc_5969_;
goto v_reusejp_5966_;
}
v_reusejp_5966_:
{
uint8_t v_tag_5968_; 
v_tag_5968_ = 0;
struct lean_results_1 _res = {v___x_5967_, v_tag_5968_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_5974_; 
lean_del_object(v___x_5948_);
lean_dec(v_decls_5946_);
lean_dec(v_refs_5945_);
lean_dec(v_version_5944_);
lean_dec_ref_known(v___x_5941_, 1);
lean_dec(v___y_5936_);
lean_dec(v_version_5931_);
lean_dec_ref(v_moduleUri_5930_);
lean_dec(v_name_5929_);
v_tag_5974_ = 0;
struct lean_results_1 _res = {v_self_5928_, v_tag_5974_};
return _res;
}
}
}
else
{
lean_object* v___x_5980_; uint8_t v_isShared_5981_; uint8_t v_isSharedCheck_5988_; 
lean_inc(v_workers_5939_);
lean_inc(v_ileans_5938_);
lean_dec(v___x_5942_);
v_isSharedCheck_5988_ = !lean_is_exclusive(v_self_5928_);
if (v_isSharedCheck_5988_ == 0)
{
lean_object* v_unused_5989_; lean_object* v_unused_5990_; 
v_unused_5989_ = lean_ctor_get(v_self_5928_, 1);
lean_dec(v_unused_5989_);
v_unused_5990_ = lean_ctor_get(v_self_5928_, 0);
lean_dec(v_unused_5990_);
v___x_5980_ = v_self_5928_;
v_isShared_5981_ = v_isSharedCheck_5988_;
goto v_resetjp_5979_;
}
else
{
lean_dec(v_self_5928_);
v___x_5980_ = lean_box(0);
v_isShared_5981_ = v_isSharedCheck_5988_;
goto v_resetjp_5979_;
}
v_resetjp_5979_:
{
lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5985_; 
v___x_5982_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5982_, 0, v_moduleUri_5930_);
lean_ctor_set(v___x_5982_, 1, v_version_5931_);
lean_ctor_set(v___x_5982_, 2, v___y_5936_);
lean_ctor_set(v___x_5982_, 3, v___x_5941_);
lean_ctor_set(v___x_5982_, 4, v___x_5935_);
lean_ctor_set(v___x_5982_, 5, v___x_5935_);
v___x_5983_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5929_, v___x_5982_, v_workers_5939_);
if (v_isShared_5981_ == 0)
{
lean_ctor_set(v___x_5980_, 1, v___x_5983_);
v___x_5985_ = v___x_5980_;
goto v_reusejp_5984_;
}
else
{
lean_object* v_reuseFailAlloc_5987_; 
v_reuseFailAlloc_5987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5987_, 0, v_ileans_5938_);
lean_ctor_set(v_reuseFailAlloc_5987_, 1, v___x_5983_);
v___x_5985_ = v_reuseFailAlloc_5987_;
goto v_reusejp_5984_;
}
v_reusejp_5984_:
{
uint8_t v_tag_5986_; 
v_tag_5986_ = 0;
struct lean_results_1 _res = {v___x_5985_, v_tag_5986_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5991_; 
lean_dec(v_version_5931_);
lean_dec_ref(v_moduleUri_5930_);
lean_dec(v_name_5929_);
lean_dec_ref(v_self_5928_);
v_tag_5991_ = 1;
struct lean_results_1 _res = {v___y_5936_, v_tag_5991_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_5992_, lean_object* v_name_5993_, lean_object* v_moduleUri_5994_, lean_object* v_version_5995_, lean_object* v_directImports_5996_, lean_object* v_isSetupFailure_5997_, lean_object* v_a_5998_){
_start:
{
uint8_t v_isSetupFailure_boxed_5999_; lean_object* v_res_6000_; 
v_isSetupFailure_boxed_5999_ = lean_unbox(v_isSetupFailure_5997_);
{
struct lean_results_1 _res = l_Lean_Server_References_updateWorkerSetupInfo(v_self_5992_, v_name_5993_, v_moduleUri_5994_, v_version_5995_, v_directImports_5996_, v_isSetupFailure_boxed_5999_);
v_res_6000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6000_, 0, _res.v0);
}
lean_dec_ref(v_directImports_5996_);
return v_res_6000_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_6001_, lean_object* v_t_6002_, lean_object* v_k_6003_){
_start:
{
lean_object* v___x_6004_; 
v___x_6004_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6002_, v_k_6003_);
return v___x_6004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_6005_, lean_object* v_t_6006_, lean_object* v_k_6007_){
_start:
{
lean_object* v_res_6008_; 
v_res_6008_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_6005_, v_t_6006_, v_k_6007_);
lean_dec(v_k_6007_);
lean_dec(v_t_6006_);
return v_res_6008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_6009_, lean_object* v_____s_6010_){
_start:
{
lean_object* v_fst_6011_; lean_object* v_snd_6012_; lean_object* v_r_6013_; lean_object* v___x_6014_; 
v_fst_6011_ = lean_ctor_get(v_x_6009_, 0);
lean_inc(v_fst_6011_);
v_snd_6012_ = lean_ctor_get(v_x_6009_, 1);
lean_inc(v_snd_6012_);
lean_dec_ref(v_x_6009_);
v_r_6013_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_6011_, v_snd_6012_, v_____s_6010_);
v___x_6014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6014_, 0, v_r_6013_);
return v___x_6014_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_6015_, lean_object* v_k_6016_, lean_object* v_fallback_6017_){
_start:
{
if (!lean_is_scalar(v_t_6015_))
{
lean_object* v_k_6018_; lean_object* v_v_6019_; lean_object* v_l_6020_; lean_object* v_r_6021_; uint8_t v___x_6022_; 
v_k_6018_ = lean_ctor_get(v_t_6015_, 1);
v_v_6019_ = lean_ctor_get(v_t_6015_, 2);
v_l_6020_ = lean_ctor_get(v_t_6015_, 3);
v_r_6021_ = lean_ctor_get(v_t_6015_, 4);
v___x_6022_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6016_, v_k_6018_);
switch(v___x_6022_)
{
case 0:
{
v_t_6015_ = v_l_6020_;
goto _start;
}
case 1:
{
lean_inc(v_v_6019_);
return v_v_6019_;
}
case 2:
{
v_t_6015_ = v_r_6021_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_6017_);
return v_fallback_6017_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_6025_, lean_object* v_k_6026_, lean_object* v_fallback_6027_){
_start:
{
lean_object* v_res_6028_; 
v_res_6028_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6025_, v_k_6026_, v_fallback_6027_);
lean_dec(v_fallback_6027_);
lean_dec_ref(v_k_6026_);
lean_dec(v_t_6025_);
return v_res_6028_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_6029_, lean_object* v_x_6030_){
_start:
{
if (!lean_is_scalar(v_x_6030_))
{
lean_object* v_k_6031_; lean_object* v_v_6032_; lean_object* v_l_6033_; lean_object* v_r_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; 
v_k_6031_ = lean_ctor_get(v_x_6030_, 1);
lean_inc(v_k_6031_);
v_v_6032_ = lean_ctor_get(v_x_6030_, 2);
lean_inc(v_v_6032_);
v_l_6033_ = lean_ctor_get(v_x_6030_, 3);
lean_inc(v_l_6033_);
v_r_6034_ = lean_ctor_get(v_x_6030_, 4);
lean_inc(v_r_6034_);
lean_dec_ref_known(v_x_6030_, 5);
v___x_6035_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6029_, v_l_6033_);
v___x_6036_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_6037_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_6035_, v_k_6031_, v___x_6036_);
v___x_6038_ = l_Lean_Lsp_RefInfo_merge(v___x_6037_, v_v_6032_);
v___x_6039_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_6031_, v___x_6038_, v___x_6035_);
v_init_6029_ = v___x_6039_;
v_x_6030_ = v_r_6034_;
goto _start;
}
else
{
return v_init_6029_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_6042_, lean_object* v_name_6043_, lean_object* v_moduleUri_6044_, lean_object* v_version_6045_, lean_object* v_refs_6046_, lean_object* v_decls_6047_){
_start:
{
lean_object* v_ileans_6049_; lean_object* v_workers_6050_; lean_object* v___x_6051_; 
v_ileans_6049_ = lean_ctor_get(v_self_6042_, 0);
v_workers_6050_ = lean_ctor_get(v_self_6042_, 1);
v___x_6051_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6050_, v_name_6043_);
if (lean_obj_tag(v___x_6051_) == 1)
{
lean_object* v_val_6052_; lean_object* v_version_6053_; lean_object* v_directImports_6054_; lean_object* v_isSetupFailure_x3f_6055_; lean_object* v_refs_6056_; lean_object* v_decls_6057_; lean_object* v___x_6059_; uint8_t v_isShared_6060_; uint8_t v_isSharedCheck_6089_; 
v_val_6052_ = lean_ctor_get(v___x_6051_, 0);
lean_inc(v_val_6052_);
lean_dec_ref_known(v___x_6051_, 1);
v_version_6053_ = lean_ctor_get(v_val_6052_, 1);
v_directImports_6054_ = lean_ctor_get(v_val_6052_, 2);
v_isSetupFailure_x3f_6055_ = lean_ctor_get(v_val_6052_, 3);
v_refs_6056_ = lean_ctor_get(v_val_6052_, 4);
v_decls_6057_ = lean_ctor_get(v_val_6052_, 5);
v_isSharedCheck_6089_ = !lean_is_exclusive(v_val_6052_);
if (v_isSharedCheck_6089_ == 0)
{
lean_object* v_unused_6090_; 
v_unused_6090_ = lean_ctor_get(v_val_6052_, 0);
lean_dec(v_unused_6090_);
v___x_6059_ = v_val_6052_;
v_isShared_6060_ = v_isSharedCheck_6089_;
goto v_resetjp_6058_;
}
else
{
lean_inc(v_decls_6057_);
lean_inc(v_refs_6056_);
lean_inc(v_isSetupFailure_x3f_6055_);
lean_inc(v_directImports_6054_);
lean_inc(v_version_6053_);
lean_dec(v_val_6052_);
v___x_6059_ = lean_box(0);
v_isShared_6060_ = v_isSharedCheck_6089_;
goto v_resetjp_6058_;
}
v_resetjp_6058_:
{
uint8_t v___x_6061_; 
v___x_6061_ = lean_nat_dec_lt(v_version_6045_, v_version_6053_);
if (v___x_6061_ == 0)
{
lean_object* v___x_6063_; uint8_t v_isShared_6064_; uint8_t v_isSharedCheck_6085_; 
lean_inc(v_workers_6050_);
lean_inc(v_ileans_6049_);
v_isSharedCheck_6085_ = !lean_is_exclusive(v_self_6042_);
if (v_isSharedCheck_6085_ == 0)
{
lean_object* v_unused_6086_; lean_object* v_unused_6087_; 
v_unused_6086_ = lean_ctor_get(v_self_6042_, 1);
lean_dec(v_unused_6086_);
v_unused_6087_ = lean_ctor_get(v_self_6042_, 0);
lean_dec(v_unused_6087_);
v___x_6063_ = v_self_6042_;
v_isShared_6064_ = v_isSharedCheck_6085_;
goto v_resetjp_6062_;
}
else
{
lean_dec(v_self_6042_);
v___x_6063_ = lean_box(0);
v_isShared_6064_ = v_isSharedCheck_6085_;
goto v_resetjp_6062_;
}
v_resetjp_6062_:
{
uint8_t v___x_6065_; 
v___x_6065_ = lean_nat_dec_eq(v_version_6045_, v_version_6053_);
lean_dec(v_version_6053_);
if (v___x_6065_ == 0)
{
lean_object* v___x_6067_; 
lean_dec(v_decls_6057_);
lean_dec(v_refs_6056_);
if (v_isShared_6060_ == 0)
{
lean_ctor_set(v___x_6059_, 5, v_decls_6047_);
lean_ctor_set(v___x_6059_, 4, v_refs_6046_);
lean_ctor_set(v___x_6059_, 1, v_version_6045_);
lean_ctor_set(v___x_6059_, 0, v_moduleUri_6044_);
v___x_6067_ = v___x_6059_;
goto v_reusejp_6066_;
}
else
{
lean_object* v_reuseFailAlloc_6073_; 
v_reuseFailAlloc_6073_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6073_, 0, v_moduleUri_6044_);
lean_ctor_set(v_reuseFailAlloc_6073_, 1, v_version_6045_);
lean_ctor_set(v_reuseFailAlloc_6073_, 2, v_directImports_6054_);
lean_ctor_set(v_reuseFailAlloc_6073_, 3, v_isSetupFailure_x3f_6055_);
lean_ctor_set(v_reuseFailAlloc_6073_, 4, v_refs_6046_);
lean_ctor_set(v_reuseFailAlloc_6073_, 5, v_decls_6047_);
v___x_6067_ = v_reuseFailAlloc_6073_;
goto v_reusejp_6066_;
}
v_reusejp_6066_:
{
lean_object* v___x_6068_; lean_object* v___x_6070_; 
v___x_6068_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6043_, v___x_6067_, v_workers_6050_);
if (v_isShared_6064_ == 0)
{
lean_ctor_set(v___x_6063_, 1, v___x_6068_);
v___x_6070_ = v___x_6063_;
goto v_reusejp_6069_;
}
else
{
lean_object* v_reuseFailAlloc_6072_; 
v_reuseFailAlloc_6072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6072_, 0, v_ileans_6049_);
lean_ctor_set(v_reuseFailAlloc_6072_, 1, v___x_6068_);
v___x_6070_ = v_reuseFailAlloc_6072_;
goto v_reusejp_6069_;
}
v_reusejp_6069_:
{
uint8_t v_tag_6071_; 
v_tag_6071_ = 0;
struct lean_results_1 _res = {v___x_6070_, v_tag_6071_};
return _res;
}
}
}
else
{
lean_object* v___f_6074_; lean_object* v_mergedRefs_6075_; lean_object* v_mergedDecls_6076_; lean_object* v___x_6078_; 
v___f_6074_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_6075_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_6056_, v_refs_6046_);
v_mergedDecls_6076_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_6047_, v_decls_6057_, v___f_6074_);
lean_dec(v_decls_6047_);
if (v_isShared_6060_ == 0)
{
lean_ctor_set(v___x_6059_, 5, v_mergedDecls_6076_);
lean_ctor_set(v___x_6059_, 4, v_mergedRefs_6075_);
lean_ctor_set(v___x_6059_, 1, v_version_6045_);
lean_ctor_set(v___x_6059_, 0, v_moduleUri_6044_);
v___x_6078_ = v___x_6059_;
goto v_reusejp_6077_;
}
else
{
lean_object* v_reuseFailAlloc_6084_; 
v_reuseFailAlloc_6084_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6084_, 0, v_moduleUri_6044_);
lean_ctor_set(v_reuseFailAlloc_6084_, 1, v_version_6045_);
lean_ctor_set(v_reuseFailAlloc_6084_, 2, v_directImports_6054_);
lean_ctor_set(v_reuseFailAlloc_6084_, 3, v_isSetupFailure_x3f_6055_);
lean_ctor_set(v_reuseFailAlloc_6084_, 4, v_mergedRefs_6075_);
lean_ctor_set(v_reuseFailAlloc_6084_, 5, v_mergedDecls_6076_);
v___x_6078_ = v_reuseFailAlloc_6084_;
goto v_reusejp_6077_;
}
v_reusejp_6077_:
{
lean_object* v___x_6079_; lean_object* v___x_6081_; 
v___x_6079_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6043_, v___x_6078_, v_workers_6050_);
if (v_isShared_6064_ == 0)
{
lean_ctor_set(v___x_6063_, 1, v___x_6079_);
v___x_6081_ = v___x_6063_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6083_; 
v_reuseFailAlloc_6083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6083_, 0, v_ileans_6049_);
lean_ctor_set(v_reuseFailAlloc_6083_, 1, v___x_6079_);
v___x_6081_ = v_reuseFailAlloc_6083_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
uint8_t v_tag_6082_; 
v_tag_6082_ = 0;
struct lean_results_1 _res = {v___x_6081_, v_tag_6082_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_6088_; 
lean_del_object(v___x_6059_);
lean_dec(v_decls_6057_);
lean_dec(v_refs_6056_);
lean_dec(v_isSetupFailure_x3f_6055_);
lean_dec_ref(v_directImports_6054_);
lean_dec(v_version_6053_);
lean_dec(v_decls_6047_);
lean_dec(v_refs_6046_);
lean_dec(v_version_6045_);
lean_dec_ref(v_moduleUri_6044_);
lean_dec(v_name_6043_);
v_tag_6088_ = 0;
struct lean_results_1 _res = {v_self_6042_, v_tag_6088_};
return _res;
}
}
}
else
{
lean_object* v___x_6092_; uint8_t v_isShared_6093_; uint8_t v_isSharedCheck_6102_; 
lean_inc(v_workers_6050_);
lean_inc(v_ileans_6049_);
lean_dec(v___x_6051_);
v_isSharedCheck_6102_ = !lean_is_exclusive(v_self_6042_);
if (v_isSharedCheck_6102_ == 0)
{
lean_object* v_unused_6103_; lean_object* v_unused_6104_; 
v_unused_6103_ = lean_ctor_get(v_self_6042_, 1);
lean_dec(v_unused_6103_);
v_unused_6104_ = lean_ctor_get(v_self_6042_, 0);
lean_dec(v_unused_6104_);
v___x_6092_ = v_self_6042_;
v_isShared_6093_ = v_isSharedCheck_6102_;
goto v_resetjp_6091_;
}
else
{
lean_dec(v_self_6042_);
v___x_6092_ = lean_box(0);
v_isShared_6093_ = v_isSharedCheck_6102_;
goto v_resetjp_6091_;
}
v_resetjp_6091_:
{
lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6099_; 
v___x_6094_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6095_ = lean_box(0);
v___x_6096_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6096_, 0, v_moduleUri_6044_);
lean_ctor_set(v___x_6096_, 1, v_version_6045_);
lean_ctor_set(v___x_6096_, 2, v___x_6094_);
lean_ctor_set(v___x_6096_, 3, v___x_6095_);
lean_ctor_set(v___x_6096_, 4, v_refs_6046_);
lean_ctor_set(v___x_6096_, 5, v_decls_6047_);
v___x_6097_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6043_, v___x_6096_, v_workers_6050_);
if (v_isShared_6093_ == 0)
{
lean_ctor_set(v___x_6092_, 1, v___x_6097_);
v___x_6099_ = v___x_6092_;
goto v_reusejp_6098_;
}
else
{
lean_object* v_reuseFailAlloc_6101_; 
v_reuseFailAlloc_6101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6101_, 0, v_ileans_6049_);
lean_ctor_set(v_reuseFailAlloc_6101_, 1, v___x_6097_);
v___x_6099_ = v_reuseFailAlloc_6101_;
goto v_reusejp_6098_;
}
v_reusejp_6098_:
{
uint8_t v_tag_6100_; 
v_tag_6100_ = 0;
struct lean_results_1 _res = {v___x_6099_, v_tag_6100_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_6105_, lean_object* v_name_6106_, lean_object* v_moduleUri_6107_, lean_object* v_version_6108_, lean_object* v_refs_6109_, lean_object* v_decls_6110_, lean_object* v_a_6111_){
_start:
{
lean_object* v_res_6112_; 
{
struct lean_results_1 _res = l_Lean_Server_References_updateWorkerRefs(v_self_6105_, v_name_6106_, v_moduleUri_6107_, v_version_6108_, v_refs_6109_, v_decls_6110_);
v_res_6112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6112_, 0, _res.v0);
}
return v_res_6112_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_6113_, lean_object* v_t_6114_, lean_object* v_k_6115_, lean_object* v_fallback_6116_){
_start:
{
lean_object* v___x_6117_; 
v___x_6117_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6114_, v_k_6115_, v_fallback_6116_);
return v___x_6117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_6118_, lean_object* v_t_6119_, lean_object* v_k_6120_, lean_object* v_fallback_6121_){
_start:
{
lean_object* v_res_6122_; 
v_res_6122_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_6118_, v_t_6119_, v_k_6120_, v_fallback_6121_);
lean_dec(v_fallback_6121_);
lean_dec_ref(v_k_6120_);
lean_dec(v_t_6119_);
return v_res_6122_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_6123_, lean_object* v_t_6124_){
_start:
{
lean_object* v___x_6125_; 
v___x_6125_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6123_, v_t_6124_);
return v___x_6125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_6126_, lean_object* v_name_6127_, lean_object* v_moduleUri_6128_, lean_object* v_version_6129_, lean_object* v_refs_6130_, lean_object* v_decls_6131_){
_start:
{
lean_object* v_ileans_6133_; lean_object* v_workers_6134_; lean_object* v___x_6135_; 
v_ileans_6133_ = lean_ctor_get(v_self_6126_, 0);
v_workers_6134_ = lean_ctor_get(v_self_6126_, 1);
v___x_6135_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6134_, v_name_6127_);
if (lean_obj_tag(v___x_6135_) == 1)
{
lean_object* v_val_6136_; lean_object* v_version_6137_; lean_object* v_directImports_6138_; lean_object* v_isSetupFailure_x3f_6139_; lean_object* v___x_6141_; uint8_t v_isShared_6142_; uint8_t v_isSharedCheck_6159_; 
v_val_6136_ = lean_ctor_get(v___x_6135_, 0);
lean_inc(v_val_6136_);
lean_dec_ref_known(v___x_6135_, 1);
v_version_6137_ = lean_ctor_get(v_val_6136_, 1);
v_directImports_6138_ = lean_ctor_get(v_val_6136_, 2);
v_isSetupFailure_x3f_6139_ = lean_ctor_get(v_val_6136_, 3);
v_isSharedCheck_6159_ = !lean_is_exclusive(v_val_6136_);
if (v_isSharedCheck_6159_ == 0)
{
lean_object* v_unused_6160_; lean_object* v_unused_6161_; lean_object* v_unused_6162_; 
v_unused_6160_ = lean_ctor_get(v_val_6136_, 5);
lean_dec(v_unused_6160_);
v_unused_6161_ = lean_ctor_get(v_val_6136_, 4);
lean_dec(v_unused_6161_);
v_unused_6162_ = lean_ctor_get(v_val_6136_, 0);
lean_dec(v_unused_6162_);
v___x_6141_ = v_val_6136_;
v_isShared_6142_ = v_isSharedCheck_6159_;
goto v_resetjp_6140_;
}
else
{
lean_inc(v_isSetupFailure_x3f_6139_);
lean_inc(v_directImports_6138_);
lean_inc(v_version_6137_);
lean_dec(v_val_6136_);
v___x_6141_ = lean_box(0);
v_isShared_6142_ = v_isSharedCheck_6159_;
goto v_resetjp_6140_;
}
v_resetjp_6140_:
{
uint8_t v___x_6143_; 
v___x_6143_ = lean_nat_dec_lt(v_version_6129_, v_version_6137_);
lean_dec(v_version_6137_);
if (v___x_6143_ == 0)
{
lean_object* v___x_6145_; uint8_t v_isShared_6146_; uint8_t v_isSharedCheck_6155_; 
lean_inc(v_workers_6134_);
lean_inc(v_ileans_6133_);
v_isSharedCheck_6155_ = !lean_is_exclusive(v_self_6126_);
if (v_isSharedCheck_6155_ == 0)
{
lean_object* v_unused_6156_; lean_object* v_unused_6157_; 
v_unused_6156_ = lean_ctor_get(v_self_6126_, 1);
lean_dec(v_unused_6156_);
v_unused_6157_ = lean_ctor_get(v_self_6126_, 0);
lean_dec(v_unused_6157_);
v___x_6145_ = v_self_6126_;
v_isShared_6146_ = v_isSharedCheck_6155_;
goto v_resetjp_6144_;
}
else
{
lean_dec(v_self_6126_);
v___x_6145_ = lean_box(0);
v_isShared_6146_ = v_isSharedCheck_6155_;
goto v_resetjp_6144_;
}
v_resetjp_6144_:
{
lean_object* v___x_6148_; 
if (v_isShared_6142_ == 0)
{
lean_ctor_set(v___x_6141_, 5, v_decls_6131_);
lean_ctor_set(v___x_6141_, 4, v_refs_6130_);
lean_ctor_set(v___x_6141_, 1, v_version_6129_);
lean_ctor_set(v___x_6141_, 0, v_moduleUri_6128_);
v___x_6148_ = v___x_6141_;
goto v_reusejp_6147_;
}
else
{
lean_object* v_reuseFailAlloc_6154_; 
v_reuseFailAlloc_6154_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6154_, 0, v_moduleUri_6128_);
lean_ctor_set(v_reuseFailAlloc_6154_, 1, v_version_6129_);
lean_ctor_set(v_reuseFailAlloc_6154_, 2, v_directImports_6138_);
lean_ctor_set(v_reuseFailAlloc_6154_, 3, v_isSetupFailure_x3f_6139_);
lean_ctor_set(v_reuseFailAlloc_6154_, 4, v_refs_6130_);
lean_ctor_set(v_reuseFailAlloc_6154_, 5, v_decls_6131_);
v___x_6148_ = v_reuseFailAlloc_6154_;
goto v_reusejp_6147_;
}
v_reusejp_6147_:
{
lean_object* v___x_6149_; lean_object* v___x_6151_; 
v___x_6149_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6127_, v___x_6148_, v_workers_6134_);
if (v_isShared_6146_ == 0)
{
lean_ctor_set(v___x_6145_, 1, v___x_6149_);
v___x_6151_ = v___x_6145_;
goto v_reusejp_6150_;
}
else
{
lean_object* v_reuseFailAlloc_6153_; 
v_reuseFailAlloc_6153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6153_, 0, v_ileans_6133_);
lean_ctor_set(v_reuseFailAlloc_6153_, 1, v___x_6149_);
v___x_6151_ = v_reuseFailAlloc_6153_;
goto v_reusejp_6150_;
}
v_reusejp_6150_:
{
uint8_t v_tag_6152_; 
v_tag_6152_ = 0;
struct lean_results_1 _res = {v___x_6151_, v_tag_6152_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_6158_; 
lean_del_object(v___x_6141_);
lean_dec(v_isSetupFailure_x3f_6139_);
lean_dec_ref(v_directImports_6138_);
lean_dec(v_decls_6131_);
lean_dec(v_refs_6130_);
lean_dec(v_version_6129_);
lean_dec_ref(v_moduleUri_6128_);
lean_dec(v_name_6127_);
v_tag_6158_ = 0;
struct lean_results_1 _res = {v_self_6126_, v_tag_6158_};
return _res;
}
}
}
else
{
lean_object* v___x_6164_; uint8_t v_isShared_6165_; uint8_t v_isSharedCheck_6174_; 
lean_inc(v_workers_6134_);
lean_inc(v_ileans_6133_);
lean_dec(v___x_6135_);
v_isSharedCheck_6174_ = !lean_is_exclusive(v_self_6126_);
if (v_isSharedCheck_6174_ == 0)
{
lean_object* v_unused_6175_; lean_object* v_unused_6176_; 
v_unused_6175_ = lean_ctor_get(v_self_6126_, 1);
lean_dec(v_unused_6175_);
v_unused_6176_ = lean_ctor_get(v_self_6126_, 0);
lean_dec(v_unused_6176_);
v___x_6164_ = v_self_6126_;
v_isShared_6165_ = v_isSharedCheck_6174_;
goto v_resetjp_6163_;
}
else
{
lean_dec(v_self_6126_);
v___x_6164_ = lean_box(0);
v_isShared_6165_ = v_isSharedCheck_6174_;
goto v_resetjp_6163_;
}
v_resetjp_6163_:
{
lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6171_; 
v___x_6166_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6167_ = lean_box(0);
v___x_6168_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6168_, 0, v_moduleUri_6128_);
lean_ctor_set(v___x_6168_, 1, v_version_6129_);
lean_ctor_set(v___x_6168_, 2, v___x_6166_);
lean_ctor_set(v___x_6168_, 3, v___x_6167_);
lean_ctor_set(v___x_6168_, 4, v_refs_6130_);
lean_ctor_set(v___x_6168_, 5, v_decls_6131_);
v___x_6169_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6127_, v___x_6168_, v_workers_6134_);
if (v_isShared_6165_ == 0)
{
lean_ctor_set(v___x_6164_, 1, v___x_6169_);
v___x_6171_ = v___x_6164_;
goto v_reusejp_6170_;
}
else
{
lean_object* v_reuseFailAlloc_6173_; 
v_reuseFailAlloc_6173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6173_, 0, v_ileans_6133_);
lean_ctor_set(v_reuseFailAlloc_6173_, 1, v___x_6169_);
v___x_6171_ = v_reuseFailAlloc_6173_;
goto v_reusejp_6170_;
}
v_reusejp_6170_:
{
uint8_t v_tag_6172_; 
v_tag_6172_ = 0;
struct lean_results_1 _res = {v___x_6171_, v_tag_6172_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_6177_, lean_object* v_name_6178_, lean_object* v_moduleUri_6179_, lean_object* v_version_6180_, lean_object* v_refs_6181_, lean_object* v_decls_6182_, lean_object* v_a_6183_){
_start:
{
lean_object* v_res_6184_; 
{
struct lean_results_1 _res = l_Lean_Server_References_finalizeWorkerRefs(v_self_6177_, v_name_6178_, v_moduleUri_6179_, v_version_6180_, v_refs_6181_, v_decls_6182_);
v_res_6184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6184_, 0, _res.v0);
}
return v_res_6184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_6185_, lean_object* v_name_6186_){
_start:
{
lean_object* v_ileans_6187_; lean_object* v_workers_6188_; lean_object* v___x_6190_; uint8_t v_isShared_6191_; uint8_t v_isSharedCheck_6196_; 
v_ileans_6187_ = lean_ctor_get(v_self_6185_, 0);
v_workers_6188_ = lean_ctor_get(v_self_6185_, 1);
v_isSharedCheck_6196_ = !lean_is_exclusive(v_self_6185_);
if (v_isSharedCheck_6196_ == 0)
{
v___x_6190_ = v_self_6185_;
v_isShared_6191_ = v_isSharedCheck_6196_;
goto v_resetjp_6189_;
}
else
{
lean_inc(v_workers_6188_);
lean_inc(v_ileans_6187_);
lean_dec(v_self_6185_);
v___x_6190_ = lean_box(0);
v_isShared_6191_ = v_isSharedCheck_6196_;
goto v_resetjp_6189_;
}
v_resetjp_6189_:
{
lean_object* v___x_6192_; lean_object* v___x_6194_; 
v___x_6192_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_6186_, v_workers_6188_);
if (v_isShared_6191_ == 0)
{
lean_ctor_set(v___x_6190_, 1, v___x_6192_);
v___x_6194_ = v___x_6190_;
goto v_reusejp_6193_;
}
else
{
lean_object* v_reuseFailAlloc_6195_; 
v_reuseFailAlloc_6195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6195_, 0, v_ileans_6187_);
lean_ctor_set(v_reuseFailAlloc_6195_, 1, v___x_6192_);
v___x_6194_ = v_reuseFailAlloc_6195_;
goto v_reusejp_6193_;
}
v_reusejp_6193_:
{
return v___x_6194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_6197_, lean_object* v_name_6198_){
_start:
{
lean_object* v_res_6199_; 
v_res_6199_ = l_Lean_Server_References_removeWorkerRefs(v_self_6197_, v_name_6198_);
lean_dec(v_name_6198_);
return v_res_6199_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_6200_, lean_object* v_x_6201_){
_start:
{
if (!lean_is_scalar(v_x_6201_))
{
lean_object* v_v_6202_; lean_object* v_k_6203_; lean_object* v_l_6204_; lean_object* v_r_6205_; lean_object* v_moduleUri_6206_; lean_object* v_refs_6207_; lean_object* v_decls_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; 
v_v_6202_ = lean_ctor_get(v_x_6201_, 2);
lean_inc(v_v_6202_);
v_k_6203_ = lean_ctor_get(v_x_6201_, 1);
lean_inc(v_k_6203_);
v_l_6204_ = lean_ctor_get(v_x_6201_, 3);
lean_inc(v_l_6204_);
v_r_6205_ = lean_ctor_get(v_x_6201_, 4);
lean_inc(v_r_6205_);
lean_dec_ref_known(v_x_6201_, 5);
v_moduleUri_6206_ = lean_ctor_get(v_v_6202_, 0);
lean_inc_ref(v_moduleUri_6206_);
v_refs_6207_ = lean_ctor_get(v_v_6202_, 3);
lean_inc(v_refs_6207_);
v_decls_6208_ = lean_ctor_get(v_v_6202_, 4);
lean_inc(v_decls_6208_);
lean_dec(v_v_6202_);
v___x_6209_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6200_, v_l_6204_);
v___x_6210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6210_, 0, v_refs_6207_);
lean_ctor_set(v___x_6210_, 1, v_decls_6208_);
v___x_6211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6211_, 0, v_moduleUri_6206_);
lean_ctor_set(v___x_6211_, 1, v___x_6210_);
v___x_6212_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6203_, v___x_6211_, v___x_6209_);
v_init_6200_ = v___x_6212_;
v_x_6201_ = v_r_6205_;
goto _start;
}
else
{
return v_init_6200_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_6214_, lean_object* v_x_6215_){
_start:
{
if (!lean_is_scalar(v_x_6215_))
{
lean_object* v_v_6216_; lean_object* v_k_6217_; lean_object* v_l_6218_; lean_object* v_r_6219_; lean_object* v_moduleUri_6220_; lean_object* v_refs_6221_; lean_object* v_decls_6222_; lean_object* v___x_6223_; uint8_t v___x_6224_; 
v_v_6216_ = lean_ctor_get(v_x_6215_, 2);
lean_inc(v_v_6216_);
v_k_6217_ = lean_ctor_get(v_x_6215_, 1);
lean_inc(v_k_6217_);
v_l_6218_ = lean_ctor_get(v_x_6215_, 3);
lean_inc(v_l_6218_);
v_r_6219_ = lean_ctor_get(v_x_6215_, 4);
lean_inc(v_r_6219_);
lean_dec_ref_known(v_x_6215_, 5);
v_moduleUri_6220_ = lean_ctor_get(v_v_6216_, 0);
lean_inc_ref(v_moduleUri_6220_);
v_refs_6221_ = lean_ctor_get(v_v_6216_, 4);
lean_inc(v_refs_6221_);
v_decls_6222_ = lean_ctor_get(v_v_6216_, 5);
lean_inc(v_decls_6222_);
v___x_6223_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6214_, v_l_6218_);
v___x_6224_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6216_);
lean_dec(v_v_6216_);
if (v___x_6224_ == 0)
{
lean_dec(v_decls_6222_);
lean_dec(v_refs_6221_);
lean_dec_ref(v_moduleUri_6220_);
lean_dec(v_k_6217_);
v_init_6214_ = v___x_6223_;
v_x_6215_ = v_r_6219_;
goto _start;
}
else
{
lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; 
v___x_6226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6226_, 0, v_refs_6221_);
lean_ctor_set(v___x_6226_, 1, v_decls_6222_);
v___x_6227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6227_, 0, v_moduleUri_6220_);
lean_ctor_set(v___x_6227_, 1, v___x_6226_);
v___x_6228_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6217_, v___x_6227_, v___x_6223_);
v_init_6214_ = v___x_6228_;
v_x_6215_ = v_r_6219_;
goto _start;
}
}
else
{
return v_init_6214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_6230_){
_start:
{
lean_object* v_ileans_6231_; lean_object* v_workers_6232_; lean_object* v___x_6233_; lean_object* v_ileanRefs_6234_; lean_object* v___x_6235_; 
v_ileans_6231_ = lean_ctor_get(v_self_6230_, 0);
lean_inc(v_ileans_6231_);
v_workers_6232_ = lean_ctor_get(v_self_6230_, 1);
lean_inc(v_workers_6232_);
lean_dec_ref(v_self_6230_);
v___x_6233_ = lean_box(1);
v_ileanRefs_6234_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_6233_, v_ileans_6231_);
v___x_6235_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_6234_, v_workers_6232_);
return v___x_6235_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_6236_, lean_object* v_t_6237_){
_start:
{
lean_object* v___x_6238_; 
v___x_6238_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6236_, v_t_6237_);
return v___x_6238_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_6239_, lean_object* v_t_6240_){
_start:
{
lean_object* v___x_6241_; 
v___x_6241_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6239_, v_t_6240_);
return v___x_6241_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_6242_, lean_object* v_x_6243_){
_start:
{
if (!lean_is_scalar(v_x_6243_))
{
lean_object* v_k_6244_; lean_object* v_v_6245_; lean_object* v_l_6246_; lean_object* v_r_6247_; lean_object* v___x_6248_; lean_object* v_a_6249_; uint8_t v___x_6250_; 
v_k_6244_ = lean_ctor_get(v_x_6243_, 1);
lean_inc(v_k_6244_);
v_v_6245_ = lean_ctor_get(v_x_6243_, 2);
lean_inc(v_v_6245_);
v_l_6246_ = lean_ctor_get(v_x_6243_, 3);
lean_inc(v_l_6246_);
v_r_6247_ = lean_ctor_get(v_x_6243_, 4);
lean_inc(v_r_6247_);
lean_dec_ref_known(v_x_6243_, 5);
v___x_6248_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_6242_, v_l_6246_);
v_a_6249_ = lean_ctor_get(v___x_6248_, 0);
lean_inc(v_a_6249_);
lean_dec_ref(v___x_6248_);
v___x_6250_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6245_);
if (v___x_6250_ == 0)
{
lean_dec(v_v_6245_);
lean_dec(v_k_6244_);
v_init_6242_ = v_a_6249_;
v_x_6243_ = v_r_6247_;
goto _start;
}
else
{
lean_object* v_moduleUri_6252_; lean_object* v_directImports_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; 
v_moduleUri_6252_ = lean_ctor_get(v_v_6245_, 0);
lean_inc_ref(v_moduleUri_6252_);
v_directImports_6253_ = lean_ctor_get(v_v_6245_, 2);
lean_inc_ref(v_directImports_6253_);
lean_dec(v_v_6245_);
v___x_6254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6254_, 0, v_moduleUri_6252_);
lean_ctor_set(v___x_6254_, 1, v_directImports_6253_);
v___x_6255_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6244_, v___x_6254_, v_a_6249_);
v_init_6242_ = v___x_6255_;
v_x_6243_ = v_r_6247_;
goto _start;
}
}
else
{
lean_object* v___x_6257_; 
v___x_6257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6257_, 0, v_init_6242_);
return v___x_6257_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_6258_, lean_object* v_x_6259_){
_start:
{
if (!lean_is_scalar(v_x_6259_))
{
lean_object* v_k_6260_; lean_object* v_v_6261_; lean_object* v_l_6262_; lean_object* v_r_6263_; lean_object* v___x_6264_; lean_object* v_a_6265_; lean_object* v_moduleUri_6266_; lean_object* v_directImports_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; 
v_k_6260_ = lean_ctor_get(v_x_6259_, 1);
lean_inc(v_k_6260_);
v_v_6261_ = lean_ctor_get(v_x_6259_, 2);
lean_inc(v_v_6261_);
v_l_6262_ = lean_ctor_get(v_x_6259_, 3);
lean_inc(v_l_6262_);
v_r_6263_ = lean_ctor_get(v_x_6259_, 4);
lean_inc(v_r_6263_);
lean_dec_ref_known(v_x_6259_, 5);
v___x_6264_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_6258_, v_l_6262_);
v_a_6265_ = lean_ctor_get(v___x_6264_, 0);
lean_inc(v_a_6265_);
lean_dec_ref(v___x_6264_);
v_moduleUri_6266_ = lean_ctor_get(v_v_6261_, 0);
lean_inc_ref(v_moduleUri_6266_);
v_directImports_6267_ = lean_ctor_get(v_v_6261_, 2);
lean_inc_ref(v_directImports_6267_);
lean_dec(v_v_6261_);
v___x_6268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6268_, 0, v_moduleUri_6266_);
lean_ctor_set(v___x_6268_, 1, v_directImports_6267_);
v___x_6269_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6260_, v___x_6268_, v_a_6265_);
v_init_6258_ = v___x_6269_;
v_x_6259_ = v_r_6263_;
goto _start;
}
else
{
lean_object* v___x_6271_; 
v___x_6271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6271_, 0, v_init_6258_);
return v___x_6271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_6272_){
_start:
{
lean_object* v_ileans_6273_; lean_object* v_workers_6274_; lean_object* v___y_6276_; lean_object* v_allDirectImports_6279_; lean_object* v___x_6280_; lean_object* v_a_6281_; 
v_ileans_6273_ = lean_ctor_get(v_self_6272_, 0);
lean_inc(v_ileans_6273_);
v_workers_6274_ = lean_ctor_get(v_self_6272_, 1);
lean_inc(v_workers_6274_);
lean_dec_ref(v_self_6272_);
v_allDirectImports_6279_ = lean_box(1);
v___x_6280_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_6279_, v_ileans_6273_);
v_a_6281_ = lean_ctor_get(v___x_6280_, 0);
lean_inc(v_a_6281_);
lean_dec_ref(v___x_6280_);
v___y_6276_ = v_a_6281_;
goto v___jp_6275_;
v___jp_6275_:
{
lean_object* v___x_6277_; lean_object* v_a_6278_; 
v___x_6277_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_6276_, v_workers_6274_);
v_a_6278_ = lean_ctor_get(v___x_6277_, 0);
lean_inc(v_a_6278_);
lean_dec_ref(v___x_6277_);
return v_a_6278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_6282_, lean_object* v_mod_6283_){
_start:
{
lean_object* v_ileans_6284_; lean_object* v_workers_6285_; lean_object* v___x_6287_; uint8_t v_isShared_6288_; uint8_t v_isSharedCheck_6322_; 
v_ileans_6284_ = lean_ctor_get(v_self_6282_, 0);
v_workers_6285_ = lean_ctor_get(v_self_6282_, 1);
v_isSharedCheck_6322_ = !lean_is_exclusive(v_self_6282_);
if (v_isSharedCheck_6322_ == 0)
{
v___x_6287_ = v_self_6282_;
v_isShared_6288_ = v_isSharedCheck_6322_;
goto v_resetjp_6286_;
}
else
{
lean_inc(v_workers_6285_);
lean_inc(v_ileans_6284_);
lean_dec(v_self_6282_);
v___x_6287_ = lean_box(0);
v_isShared_6288_ = v_isSharedCheck_6322_;
goto v_resetjp_6286_;
}
v_resetjp_6286_:
{
lean_object* v___x_6307_; 
v___x_6307_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6285_, v_mod_6283_);
lean_dec(v_workers_6285_);
if (lean_obj_tag(v___x_6307_) == 1)
{
lean_object* v_val_6308_; lean_object* v___x_6310_; uint8_t v_isShared_6311_; uint8_t v_isSharedCheck_6321_; 
v_val_6308_ = lean_ctor_get(v___x_6307_, 0);
v_isSharedCheck_6321_ = !lean_is_exclusive(v___x_6307_);
if (v_isSharedCheck_6321_ == 0)
{
v___x_6310_ = v___x_6307_;
v_isShared_6311_ = v_isSharedCheck_6321_;
goto v_resetjp_6309_;
}
else
{
lean_inc(v_val_6308_);
lean_dec(v___x_6307_);
v___x_6310_ = lean_box(0);
v_isShared_6311_ = v_isSharedCheck_6321_;
goto v_resetjp_6309_;
}
v_resetjp_6309_:
{
uint8_t v___x_6312_; 
v___x_6312_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6308_);
if (v___x_6312_ == 0)
{
lean_del_object(v___x_6310_);
lean_dec(v_val_6308_);
goto v___jp_6289_;
}
else
{
lean_object* v_moduleUri_6313_; lean_object* v_refs_6314_; lean_object* v_decls_6315_; lean_object* v___x_6316_; lean_object* v___x_6317_; lean_object* v___x_6319_; 
lean_del_object(v___x_6287_);
lean_dec(v_ileans_6284_);
v_moduleUri_6313_ = lean_ctor_get(v_val_6308_, 0);
lean_inc_ref(v_moduleUri_6313_);
v_refs_6314_ = lean_ctor_get(v_val_6308_, 4);
lean_inc(v_refs_6314_);
v_decls_6315_ = lean_ctor_get(v_val_6308_, 5);
lean_inc(v_decls_6315_);
lean_dec(v_val_6308_);
v___x_6316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6316_, 0, v_refs_6314_);
lean_ctor_set(v___x_6316_, 1, v_decls_6315_);
v___x_6317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6317_, 0, v_moduleUri_6313_);
lean_ctor_set(v___x_6317_, 1, v___x_6316_);
if (v_isShared_6311_ == 0)
{
lean_ctor_set(v___x_6310_, 0, v___x_6317_);
v___x_6319_ = v___x_6310_;
goto v_reusejp_6318_;
}
else
{
lean_object* v_reuseFailAlloc_6320_; 
v_reuseFailAlloc_6320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6320_, 0, v___x_6317_);
v___x_6319_ = v_reuseFailAlloc_6320_;
goto v_reusejp_6318_;
}
v_reusejp_6318_:
{
return v___x_6319_;
}
}
}
}
else
{
lean_dec(v___x_6307_);
goto v___jp_6289_;
}
v___jp_6289_:
{
lean_object* v___x_6290_; 
v___x_6290_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6284_, v_mod_6283_);
lean_dec(v_ileans_6284_);
if (lean_obj_tag(v___x_6290_) == 1)
{
lean_object* v_val_6291_; lean_object* v___x_6293_; uint8_t v_isShared_6294_; uint8_t v_isSharedCheck_6305_; 
v_val_6291_ = lean_ctor_get(v___x_6290_, 0);
v_isSharedCheck_6305_ = !lean_is_exclusive(v___x_6290_);
if (v_isSharedCheck_6305_ == 0)
{
v___x_6293_ = v___x_6290_;
v_isShared_6294_ = v_isSharedCheck_6305_;
goto v_resetjp_6292_;
}
else
{
lean_inc(v_val_6291_);
lean_dec(v___x_6290_);
v___x_6293_ = lean_box(0);
v_isShared_6294_ = v_isSharedCheck_6305_;
goto v_resetjp_6292_;
}
v_resetjp_6292_:
{
lean_object* v_moduleUri_6295_; lean_object* v_refs_6296_; lean_object* v_decls_6297_; lean_object* v___x_6299_; 
v_moduleUri_6295_ = lean_ctor_get(v_val_6291_, 0);
lean_inc_ref(v_moduleUri_6295_);
v_refs_6296_ = lean_ctor_get(v_val_6291_, 3);
lean_inc(v_refs_6296_);
v_decls_6297_ = lean_ctor_get(v_val_6291_, 4);
lean_inc(v_decls_6297_);
lean_dec(v_val_6291_);
if (v_isShared_6288_ == 0)
{
lean_ctor_set(v___x_6287_, 1, v_decls_6297_);
lean_ctor_set(v___x_6287_, 0, v_refs_6296_);
v___x_6299_ = v___x_6287_;
goto v_reusejp_6298_;
}
else
{
lean_object* v_reuseFailAlloc_6304_; 
v_reuseFailAlloc_6304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6304_, 0, v_refs_6296_);
lean_ctor_set(v_reuseFailAlloc_6304_, 1, v_decls_6297_);
v___x_6299_ = v_reuseFailAlloc_6304_;
goto v_reusejp_6298_;
}
v_reusejp_6298_:
{
lean_object* v___x_6300_; lean_object* v___x_6302_; 
v___x_6300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6300_, 0, v_moduleUri_6295_);
lean_ctor_set(v___x_6300_, 1, v___x_6299_);
if (v_isShared_6294_ == 0)
{
lean_ctor_set(v___x_6293_, 0, v___x_6300_);
v___x_6302_ = v___x_6293_;
goto v_reusejp_6301_;
}
else
{
lean_object* v_reuseFailAlloc_6303_; 
v_reuseFailAlloc_6303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6303_, 0, v___x_6300_);
v___x_6302_ = v_reuseFailAlloc_6303_;
goto v_reusejp_6301_;
}
v_reusejp_6301_:
{
return v___x_6302_;
}
}
}
}
else
{
lean_object* v___x_6306_; 
lean_dec(v___x_6290_);
lean_del_object(v___x_6287_);
v___x_6306_ = lean_box(0);
return v___x_6306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_6323_, lean_object* v_mod_6324_){
_start:
{
lean_object* v_res_6325_; 
v_res_6325_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6323_, v_mod_6324_);
lean_dec(v_mod_6324_);
return v_res_6325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_6326_, lean_object* v_mod_6327_){
_start:
{
lean_object* v_ileans_6328_; lean_object* v_workers_6329_; lean_object* v___x_6342_; 
v_ileans_6328_ = lean_ctor_get(v_self_6326_, 0);
v_workers_6329_ = lean_ctor_get(v_self_6326_, 1);
v___x_6342_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6329_, v_mod_6327_);
if (lean_obj_tag(v___x_6342_) == 1)
{
lean_object* v_val_6343_; lean_object* v___x_6345_; uint8_t v_isShared_6346_; uint8_t v_isSharedCheck_6352_; 
v_val_6343_ = lean_ctor_get(v___x_6342_, 0);
v_isSharedCheck_6352_ = !lean_is_exclusive(v___x_6342_);
if (v_isSharedCheck_6352_ == 0)
{
v___x_6345_ = v___x_6342_;
v_isShared_6346_ = v_isSharedCheck_6352_;
goto v_resetjp_6344_;
}
else
{
lean_inc(v_val_6343_);
lean_dec(v___x_6342_);
v___x_6345_ = lean_box(0);
v_isShared_6346_ = v_isSharedCheck_6352_;
goto v_resetjp_6344_;
}
v_resetjp_6344_:
{
uint8_t v___x_6347_; 
v___x_6347_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6343_);
if (v___x_6347_ == 0)
{
lean_del_object(v___x_6345_);
lean_dec(v_val_6343_);
goto v___jp_6330_;
}
else
{
lean_object* v_directImports_6348_; lean_object* v___x_6350_; 
v_directImports_6348_ = lean_ctor_get(v_val_6343_, 2);
lean_inc_ref(v_directImports_6348_);
lean_dec(v_val_6343_);
if (v_isShared_6346_ == 0)
{
lean_ctor_set(v___x_6345_, 0, v_directImports_6348_);
v___x_6350_ = v___x_6345_;
goto v_reusejp_6349_;
}
else
{
lean_object* v_reuseFailAlloc_6351_; 
v_reuseFailAlloc_6351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6351_, 0, v_directImports_6348_);
v___x_6350_ = v_reuseFailAlloc_6351_;
goto v_reusejp_6349_;
}
v_reusejp_6349_:
{
return v___x_6350_;
}
}
}
}
else
{
lean_dec(v___x_6342_);
goto v___jp_6330_;
}
v___jp_6330_:
{
lean_object* v___x_6331_; 
v___x_6331_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6328_, v_mod_6327_);
if (lean_obj_tag(v___x_6331_) == 1)
{
lean_object* v_val_6332_; lean_object* v___x_6334_; uint8_t v_isShared_6335_; uint8_t v_isSharedCheck_6340_; 
v_val_6332_ = lean_ctor_get(v___x_6331_, 0);
v_isSharedCheck_6340_ = !lean_is_exclusive(v___x_6331_);
if (v_isSharedCheck_6340_ == 0)
{
v___x_6334_ = v___x_6331_;
v_isShared_6335_ = v_isSharedCheck_6340_;
goto v_resetjp_6333_;
}
else
{
lean_inc(v_val_6332_);
lean_dec(v___x_6331_);
v___x_6334_ = lean_box(0);
v_isShared_6335_ = v_isSharedCheck_6340_;
goto v_resetjp_6333_;
}
v_resetjp_6333_:
{
lean_object* v_directImports_6336_; lean_object* v___x_6338_; 
v_directImports_6336_ = lean_ctor_get(v_val_6332_, 2);
lean_inc_ref(v_directImports_6336_);
lean_dec(v_val_6332_);
if (v_isShared_6335_ == 0)
{
lean_ctor_set(v___x_6334_, 0, v_directImports_6336_);
v___x_6338_ = v___x_6334_;
goto v_reusejp_6337_;
}
else
{
lean_object* v_reuseFailAlloc_6339_; 
v_reuseFailAlloc_6339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6339_, 0, v_directImports_6336_);
v___x_6338_ = v_reuseFailAlloc_6339_;
goto v_reusejp_6337_;
}
v_reusejp_6337_:
{
return v___x_6338_;
}
}
}
else
{
lean_object* v___x_6341_; 
lean_dec(v___x_6331_);
v___x_6341_ = lean_box(0);
return v___x_6341_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_6353_, lean_object* v_mod_6354_){
_start:
{
lean_object* v_res_6355_; 
v_res_6355_ = l_Lean_Server_References_getDirectImports_x3f(v_self_6353_, v_mod_6354_);
lean_dec(v_mod_6354_);
lean_dec_ref(v_self_6353_);
return v_res_6355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_6356_, lean_object* v_mod_6357_){
_start:
{
lean_object* v_ileans_6358_; lean_object* v_workers_6359_; lean_object* v___x_6372_; 
v_ileans_6358_ = lean_ctor_get(v_self_6356_, 0);
v_workers_6359_ = lean_ctor_get(v_self_6356_, 1);
v___x_6372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6359_, v_mod_6357_);
if (lean_obj_tag(v___x_6372_) == 1)
{
lean_object* v_val_6373_; lean_object* v___x_6375_; uint8_t v_isShared_6376_; uint8_t v_isSharedCheck_6382_; 
v_val_6373_ = lean_ctor_get(v___x_6372_, 0);
v_isSharedCheck_6382_ = !lean_is_exclusive(v___x_6372_);
if (v_isSharedCheck_6382_ == 0)
{
v___x_6375_ = v___x_6372_;
v_isShared_6376_ = v_isSharedCheck_6382_;
goto v_resetjp_6374_;
}
else
{
lean_inc(v_val_6373_);
lean_dec(v___x_6372_);
v___x_6375_ = lean_box(0);
v_isShared_6376_ = v_isSharedCheck_6382_;
goto v_resetjp_6374_;
}
v_resetjp_6374_:
{
uint8_t v___x_6377_; 
v___x_6377_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6373_);
if (v___x_6377_ == 0)
{
lean_del_object(v___x_6375_);
lean_dec(v_val_6373_);
goto v___jp_6360_;
}
else
{
lean_object* v_decls_6378_; lean_object* v___x_6380_; 
v_decls_6378_ = lean_ctor_get(v_val_6373_, 5);
lean_inc(v_decls_6378_);
lean_dec(v_val_6373_);
if (v_isShared_6376_ == 0)
{
lean_ctor_set(v___x_6375_, 0, v_decls_6378_);
v___x_6380_ = v___x_6375_;
goto v_reusejp_6379_;
}
else
{
lean_object* v_reuseFailAlloc_6381_; 
v_reuseFailAlloc_6381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6381_, 0, v_decls_6378_);
v___x_6380_ = v_reuseFailAlloc_6381_;
goto v_reusejp_6379_;
}
v_reusejp_6379_:
{
return v___x_6380_;
}
}
}
}
else
{
lean_dec(v___x_6372_);
goto v___jp_6360_;
}
v___jp_6360_:
{
lean_object* v___x_6361_; 
v___x_6361_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6358_, v_mod_6357_);
if (lean_obj_tag(v___x_6361_) == 1)
{
lean_object* v_val_6362_; lean_object* v___x_6364_; uint8_t v_isShared_6365_; uint8_t v_isSharedCheck_6370_; 
v_val_6362_ = lean_ctor_get(v___x_6361_, 0);
v_isSharedCheck_6370_ = !lean_is_exclusive(v___x_6361_);
if (v_isSharedCheck_6370_ == 0)
{
v___x_6364_ = v___x_6361_;
v_isShared_6365_ = v_isSharedCheck_6370_;
goto v_resetjp_6363_;
}
else
{
lean_inc(v_val_6362_);
lean_dec(v___x_6361_);
v___x_6364_ = lean_box(0);
v_isShared_6365_ = v_isSharedCheck_6370_;
goto v_resetjp_6363_;
}
v_resetjp_6363_:
{
lean_object* v_decls_6366_; lean_object* v___x_6368_; 
v_decls_6366_ = lean_ctor_get(v_val_6362_, 4);
lean_inc(v_decls_6366_);
lean_dec(v_val_6362_);
if (v_isShared_6365_ == 0)
{
lean_ctor_set(v___x_6364_, 0, v_decls_6366_);
v___x_6368_ = v___x_6364_;
goto v_reusejp_6367_;
}
else
{
lean_object* v_reuseFailAlloc_6369_; 
v_reuseFailAlloc_6369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6369_, 0, v_decls_6366_);
v___x_6368_ = v_reuseFailAlloc_6369_;
goto v_reusejp_6367_;
}
v_reusejp_6367_:
{
return v___x_6368_;
}
}
}
else
{
lean_object* v___x_6371_; 
lean_dec(v___x_6361_);
v___x_6371_ = lean_box(0);
return v___x_6371_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_6383_, lean_object* v_mod_6384_){
_start:
{
lean_object* v_res_6385_; 
v_res_6385_ = l_Lean_Server_References_getDecls_x3f(v_self_6383_, v_mod_6384_);
lean_dec(v_mod_6384_);
lean_dec_ref(v_self_6383_);
return v_res_6385_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_6386_, lean_object* v_x_6387_){
_start:
{
if (!lean_is_scalar(v_x_6387_))
{
lean_object* v_k_6388_; lean_object* v_v_6389_; lean_object* v_l_6390_; lean_object* v_r_6391_; lean_object* v___x_6392_; lean_object* v___x_6393_; lean_object* v___x_6394_; 
v_k_6388_ = lean_ctor_get(v_x_6387_, 1);
v_v_6389_ = lean_ctor_get(v_x_6387_, 2);
v_l_6390_ = lean_ctor_get(v_x_6387_, 3);
v_r_6391_ = lean_ctor_get(v_x_6387_, 4);
v___x_6392_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6386_, v_l_6390_);
lean_inc(v_v_6389_);
lean_inc(v_k_6388_);
v___x_6393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6393_, 0, v_k_6388_);
lean_ctor_set(v___x_6393_, 1, v_v_6389_);
v___x_6394_ = lean_array_push(v___x_6392_, v___x_6393_);
v_init_6386_ = v___x_6394_;
v_x_6387_ = v_r_6391_;
goto _start;
}
else
{
return v_init_6386_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_6396_, lean_object* v_x_6397_){
_start:
{
lean_object* v_res_6398_; 
v_res_6398_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6396_, v_x_6397_);
lean_dec(v_x_6397_);
return v_res_6398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_6399_, lean_object* v_k_6400_){
_start:
{
if (!lean_is_scalar(v_t_6399_))
{
lean_object* v_k_6401_; lean_object* v_v_6402_; lean_object* v_l_6403_; lean_object* v_r_6404_; uint8_t v___x_6405_; 
v_k_6401_ = lean_ctor_get(v_t_6399_, 1);
v_v_6402_ = lean_ctor_get(v_t_6399_, 2);
v_l_6403_ = lean_ctor_get(v_t_6399_, 3);
v_r_6404_ = lean_ctor_get(v_t_6399_, 4);
v___x_6405_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6400_, v_k_6401_);
switch(v___x_6405_)
{
case 0:
{
v_t_6399_ = v_l_6403_;
goto _start;
}
case 1:
{
lean_object* v___x_6407_; 
lean_inc(v_v_6402_);
v___x_6407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6407_, 0, v_v_6402_);
return v___x_6407_;
}
case 2:
{
v_t_6399_ = v_r_6404_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_6409_; 
v___x_6409_ = lean_box(0);
return v___x_6409_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_6410_, lean_object* v_k_6411_){
_start:
{
lean_object* v_res_6412_; 
v_res_6412_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6410_, v_k_6411_);
lean_dec_ref(v_k_6411_);
lean_dec(v_t_6410_);
return v_res_6412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_6413_, lean_object* v_as_6414_, size_t v_sz_6415_, size_t v_i_6416_, lean_object* v_b_6417_){
_start:
{
lean_object* v_a_6419_; uint8_t v___x_6423_; 
v___x_6423_ = lean_usize_dec_lt(v_i_6416_, v_sz_6415_);
if (v___x_6423_ == 0)
{
return v_b_6417_;
}
else
{
lean_object* v_a_6424_; lean_object* v_snd_6425_; lean_object* v_snd_6426_; lean_object* v_fst_6427_; lean_object* v___x_6429_; uint8_t v_isShared_6430_; uint8_t v_isSharedCheck_6455_; 
v_a_6424_ = lean_array_uget(v_as_6414_, v_i_6416_);
v_snd_6425_ = lean_ctor_get(v_a_6424_, 1);
lean_inc(v_snd_6425_);
v_snd_6426_ = lean_ctor_get(v_snd_6425_, 1);
lean_inc(v_snd_6426_);
v_fst_6427_ = lean_ctor_get(v_a_6424_, 0);
v_isSharedCheck_6455_ = !lean_is_exclusive(v_a_6424_);
if (v_isSharedCheck_6455_ == 0)
{
lean_object* v_unused_6456_; 
v_unused_6456_ = lean_ctor_get(v_a_6424_, 1);
lean_dec(v_unused_6456_);
v___x_6429_ = v_a_6424_;
v_isShared_6430_ = v_isSharedCheck_6455_;
goto v_resetjp_6428_;
}
else
{
lean_inc(v_fst_6427_);
lean_dec(v_a_6424_);
v___x_6429_ = lean_box(0);
v_isShared_6430_ = v_isSharedCheck_6455_;
goto v_resetjp_6428_;
}
v_resetjp_6428_:
{
lean_object* v_fst_6431_; lean_object* v___x_6433_; uint8_t v_isShared_6434_; uint8_t v_isSharedCheck_6453_; 
v_fst_6431_ = lean_ctor_get(v_snd_6425_, 0);
v_isSharedCheck_6453_ = !lean_is_exclusive(v_snd_6425_);
if (v_isSharedCheck_6453_ == 0)
{
lean_object* v_unused_6454_; 
v_unused_6454_ = lean_ctor_get(v_snd_6425_, 1);
lean_dec(v_unused_6454_);
v___x_6433_ = v_snd_6425_;
v_isShared_6434_ = v_isSharedCheck_6453_;
goto v_resetjp_6432_;
}
else
{
lean_inc(v_fst_6431_);
lean_dec(v_snd_6425_);
v___x_6433_ = lean_box(0);
v_isShared_6434_ = v_isSharedCheck_6453_;
goto v_resetjp_6432_;
}
v_resetjp_6432_:
{
lean_object* v_fst_6435_; lean_object* v_snd_6436_; lean_object* v___x_6438_; uint8_t v_isShared_6439_; uint8_t v_isSharedCheck_6452_; 
v_fst_6435_ = lean_ctor_get(v_snd_6426_, 0);
v_snd_6436_ = lean_ctor_get(v_snd_6426_, 1);
v_isSharedCheck_6452_ = !lean_is_exclusive(v_snd_6426_);
if (v_isSharedCheck_6452_ == 0)
{
v___x_6438_ = v_snd_6426_;
v_isShared_6439_ = v_isSharedCheck_6452_;
goto v_resetjp_6437_;
}
else
{
lean_inc(v_snd_6436_);
lean_inc(v_fst_6435_);
lean_dec(v_snd_6426_);
v___x_6438_ = lean_box(0);
v_isShared_6439_ = v_isSharedCheck_6452_;
goto v_resetjp_6437_;
}
v_resetjp_6437_:
{
lean_object* v___x_6440_; 
v___x_6440_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_6435_, v_ident_6413_);
lean_dec(v_fst_6435_);
if (lean_obj_tag(v___x_6440_) == 1)
{
lean_object* v_val_6441_; lean_object* v___x_6443_; 
v_val_6441_ = lean_ctor_get(v___x_6440_, 0);
lean_inc(v_val_6441_);
lean_dec_ref_known(v___x_6440_, 1);
if (v_isShared_6439_ == 0)
{
lean_ctor_set(v___x_6438_, 0, v_val_6441_);
v___x_6443_ = v___x_6438_;
goto v_reusejp_6442_;
}
else
{
lean_object* v_reuseFailAlloc_6451_; 
v_reuseFailAlloc_6451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6451_, 0, v_val_6441_);
lean_ctor_set(v_reuseFailAlloc_6451_, 1, v_snd_6436_);
v___x_6443_ = v_reuseFailAlloc_6451_;
goto v_reusejp_6442_;
}
v_reusejp_6442_:
{
lean_object* v___x_6445_; 
if (v_isShared_6434_ == 0)
{
lean_ctor_set(v___x_6433_, 1, v___x_6443_);
lean_ctor_set(v___x_6433_, 0, v_fst_6427_);
v___x_6445_ = v___x_6433_;
goto v_reusejp_6444_;
}
else
{
lean_object* v_reuseFailAlloc_6450_; 
v_reuseFailAlloc_6450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6450_, 0, v_fst_6427_);
lean_ctor_set(v_reuseFailAlloc_6450_, 1, v___x_6443_);
v___x_6445_ = v_reuseFailAlloc_6450_;
goto v_reusejp_6444_;
}
v_reusejp_6444_:
{
lean_object* v___x_6447_; 
if (v_isShared_6430_ == 0)
{
lean_ctor_set(v___x_6429_, 1, v___x_6445_);
lean_ctor_set(v___x_6429_, 0, v_fst_6431_);
v___x_6447_ = v___x_6429_;
goto v_reusejp_6446_;
}
else
{
lean_object* v_reuseFailAlloc_6449_; 
v_reuseFailAlloc_6449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6449_, 0, v_fst_6431_);
lean_ctor_set(v_reuseFailAlloc_6449_, 1, v___x_6445_);
v___x_6447_ = v_reuseFailAlloc_6449_;
goto v_reusejp_6446_;
}
v_reusejp_6446_:
{
lean_object* v___x_6448_; 
v___x_6448_ = lean_array_push(v_b_6417_, v___x_6447_);
v_a_6419_ = v___x_6448_;
goto v___jp_6418_;
}
}
}
}
else
{
lean_dec(v___x_6440_);
lean_del_object(v___x_6438_);
lean_dec(v_snd_6436_);
lean_del_object(v___x_6433_);
lean_dec(v_fst_6431_);
lean_del_object(v___x_6429_);
lean_dec(v_fst_6427_);
v_a_6419_ = v_b_6417_;
goto v___jp_6418_;
}
}
}
}
}
v___jp_6418_:
{
size_t v___x_6420_; size_t v___x_6421_; 
v___x_6420_ = ((size_t)1ULL);
v___x_6421_ = lean_usize_add(v_i_6416_, v___x_6420_);
v_i_6416_ = v___x_6421_;
v_b_6417_ = v_a_6419_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_6457_, lean_object* v_as_6458_, lean_object* v_sz_6459_, lean_object* v_i_6460_, lean_object* v_b_6461_){
_start:
{
size_t v_sz_boxed_6462_; size_t v_i_boxed_6463_; lean_object* v_res_6464_; 
v_sz_boxed_6462_ = lean_unbox_usize(v_sz_6459_);
lean_dec(v_sz_6459_);
v_i_boxed_6463_ = lean_unbox_usize(v_i_6460_);
lean_dec(v_i_6460_);
v_res_6464_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6457_, v_as_6458_, v_sz_boxed_6462_, v_i_boxed_6463_, v_b_6461_);
lean_dec_ref(v_as_6458_);
lean_dec_ref(v_ident_6457_);
return v_res_6464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_6471_, lean_object* v_ident_6472_){
_start:
{
lean_object* v___y_6474_; 
if (lean_ptr_tag(v_ident_6472_) == 0)
{
lean_object* v___x_6479_; lean_object* v___x_6480_; lean_object* v___x_6481_; 
v___x_6479_ = l_Lean_Server_References_allRefs(v_self_6471_);
v___x_6480_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_6481_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_6480_, v___x_6479_);
lean_dec(v___x_6479_);
v___y_6474_ = v___x_6481_;
goto v___jp_6473_;
}
else
{
lean_object* v_moduleName_6482_; lean_object* v_identModuleName_6483_; lean_object* v___x_6484_; 
v_moduleName_6482_ = lean_ctor_get(v_ident_6472_, 0);
lean_inc_ref(v_moduleName_6482_);
v_identModuleName_6483_ = l_String_toName(v_moduleName_6482_);
v___x_6484_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6471_, v_identModuleName_6483_);
if (!lean_is_scalar(v___x_6484_))
{
lean_object* v_val_6486_; lean_object* v___x_6487_; lean_object* v___x_6488_; lean_object* v___x_6489_; lean_object* v___x_6490_; 
v_val_6486_ = lean_ctor_get(v___x_6484_, 0);
lean_inc(v_val_6486_);
lean_dec_ref_known(v___x_6484_, 1);
v___x_6487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6487_, 0, v_identModuleName_6483_);
lean_ctor_set(v___x_6487_, 1, v_val_6486_);
v___x_6488_ = lean_unsigned_to_nat(1u);
v___x_6489_ = lean_mk_empty_array_with_capacity(v___x_6488_);
v___x_6490_ = lean_array_push(v___x_6489_, v___x_6487_);
v___y_6474_ = v___x_6490_;
goto v___jp_6473_;
}
else
{
lean_object* v___x_6485_; 
lean_dec(v_identModuleName_6483_);
v___x_6485_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_6474_ = v___x_6485_;
goto v___jp_6473_;
}
}
v___jp_6473_:
{
lean_object* v_result_6475_; size_t v_sz_6476_; size_t v___x_6477_; lean_object* v___x_6478_; 
v_result_6475_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_6476_ = lean_array_size(v___y_6474_);
v___x_6477_ = ((size_t)0ULL);
v___x_6478_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6472_, v___y_6474_, v_sz_6476_, v___x_6477_, v_result_6475_);
lean_dec_ref(v___y_6474_);
lean_dec_ref(v_ident_6472_);
return v___x_6478_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_6491_, lean_object* v_t_6492_, lean_object* v_k_6493_){
_start:
{
lean_object* v___x_6494_; 
v___x_6494_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6492_, v_k_6493_);
return v___x_6494_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_6495_, lean_object* v_t_6496_, lean_object* v_k_6497_){
_start:
{
lean_object* v_res_6498_; 
v_res_6498_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_6495_, v_t_6496_, v_k_6497_);
lean_dec_ref(v_k_6497_);
lean_dec(v_t_6496_);
return v_res_6498_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_6499_, lean_object* v_t_6500_){
_start:
{
lean_object* v___x_6501_; 
v___x_6501_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6499_, v_t_6500_);
return v___x_6501_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_6502_, lean_object* v_t_6503_){
_start:
{
lean_object* v_res_6504_; 
v_res_6504_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_6502_, v_t_6503_);
lean_dec(v_t_6503_);
return v_res_6504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_6505_, lean_object* v_module_6506_, lean_object* v_pos_6507_, uint8_t v_includeStop_6508_){
_start:
{
lean_object* v___x_6509_; 
v___x_6509_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6505_, v_module_6506_);
if (lean_obj_tag(v___x_6509_) == 1)
{
lean_object* v_val_6510_; lean_object* v_snd_6511_; lean_object* v_fst_6512_; lean_object* v___x_6513_; 
v_val_6510_ = lean_ctor_get(v___x_6509_, 0);
lean_inc(v_val_6510_);
lean_dec_ref_known(v___x_6509_, 1);
v_snd_6511_ = lean_ctor_get(v_val_6510_, 1);
lean_inc(v_snd_6511_);
lean_dec(v_val_6510_);
v_fst_6512_ = lean_ctor_get(v_snd_6511_, 0);
lean_inc(v_fst_6512_);
lean_dec(v_snd_6511_);
v___x_6513_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_6512_, v_pos_6507_, v_includeStop_6508_);
return v___x_6513_;
}
else
{
lean_object* v___x_6514_; 
lean_dec(v___x_6509_);
v___x_6514_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_6514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_6515_, lean_object* v_module_6516_, lean_object* v_pos_6517_, lean_object* v_includeStop_6518_){
_start:
{
uint8_t v_includeStop_boxed_6519_; lean_object* v_res_6520_; 
v_includeStop_boxed_6519_ = lean_unbox(v_includeStop_6518_);
v_res_6520_ = l_Lean_Server_References_findAt(v_self_6515_, v_module_6516_, v_pos_6517_, v_includeStop_boxed_6519_);
lean_dec_ref(v_pos_6517_);
lean_dec(v_module_6516_);
return v_res_6520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_6521_, lean_object* v_module_6522_, lean_object* v_pos_6523_, uint8_t v_includeStop_6524_){
_start:
{
lean_object* v___x_6525_; 
v___x_6525_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6521_, v_module_6522_);
if (!lean_is_scalar(v___x_6525_))
{
lean_object* v_val_6527_; lean_object* v_snd_6528_; lean_object* v_fst_6529_; lean_object* v___x_6530_; 
v_val_6527_ = lean_ctor_get(v___x_6525_, 0);
lean_inc(v_val_6527_);
lean_dec_ref_known(v___x_6525_, 1);
v_snd_6528_ = lean_ctor_get(v_val_6527_, 1);
lean_inc(v_snd_6528_);
lean_dec(v_val_6527_);
v_fst_6529_ = lean_ctor_get(v_snd_6528_, 0);
lean_inc(v_fst_6529_);
lean_dec(v_snd_6528_);
v___x_6530_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_6529_, v_pos_6523_, v_includeStop_6524_);
lean_dec(v_fst_6529_);
return v___x_6530_;
}
else
{
lean_object* v___x_6526_; 
v___x_6526_ = lean_box(0);
return v___x_6526_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_6531_, lean_object* v_module_6532_, lean_object* v_pos_6533_, lean_object* v_includeStop_6534_){
_start:
{
uint8_t v_includeStop_boxed_6535_; lean_object* v_res_6536_; 
v_includeStop_boxed_6535_ = lean_unbox(v_includeStop_6534_);
v_res_6536_ = l_Lean_Server_References_findRange_x3f(v_self_6531_, v_module_6532_, v_pos_6533_, v_includeStop_boxed_6535_);
lean_dec_ref(v_pos_6533_);
lean_dec(v_module_6532_);
return v_res_6536_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_6537_, lean_object* v_k_6538_){
_start:
{
if (!lean_is_scalar(v_t_6537_))
{
lean_object* v_k_6539_; lean_object* v_v_6540_; lean_object* v_l_6541_; lean_object* v_r_6542_; uint8_t v___x_6543_; 
v_k_6539_ = lean_ctor_get(v_t_6537_, 1);
v_v_6540_ = lean_ctor_get(v_t_6537_, 2);
v_l_6541_ = lean_ctor_get(v_t_6537_, 3);
v_r_6542_ = lean_ctor_get(v_t_6537_, 4);
v___x_6543_ = lean_string_compare(v_k_6538_, v_k_6539_);
switch(v___x_6543_)
{
case 0:
{
v_t_6537_ = v_l_6541_;
goto _start;
}
case 1:
{
lean_object* v___x_6545_; 
lean_inc(v_v_6540_);
v___x_6545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6545_, 0, v_v_6540_);
return v___x_6545_;
}
case 2:
{
v_t_6537_ = v_r_6542_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_6547_; 
v___x_6547_ = lean_box(0);
return v___x_6547_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_6548_, lean_object* v_k_6549_){
_start:
{
lean_object* v_res_6550_; 
v_res_6550_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6548_, v_k_6549_);
lean_dec_ref(v_k_6549_);
lean_dec(v_t_6548_);
return v_res_6550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_6551_, lean_object* v_name_6552_){
_start:
{
lean_object* v___x_6553_; 
v___x_6553_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_6551_, v_name_6552_);
if (!lean_is_scalar(v___x_6553_))
{
lean_object* v_val_6555_; lean_object* v___x_6557_; uint8_t v_isShared_6558_; uint8_t v_isSharedCheck_6565_; 
v_val_6555_ = lean_ctor_get(v___x_6553_, 0);
v_isSharedCheck_6565_ = !lean_is_exclusive(v___x_6553_);
if (v_isSharedCheck_6565_ == 0)
{
v___x_6557_ = v___x_6553_;
v_isShared_6558_ = v_isSharedCheck_6565_;
goto v_resetjp_6556_;
}
else
{
lean_inc(v_val_6555_);
lean_dec(v___x_6553_);
v___x_6557_ = lean_box(0);
v_isShared_6558_ = v_isSharedCheck_6565_;
goto v_resetjp_6556_;
}
v_resetjp_6556_:
{
lean_object* v___x_6559_; lean_object* v___x_6560_; lean_object* v___x_6561_; lean_object* v___x_6563_; 
v___x_6559_ = l_Lean_Lsp_DeclInfo_range(v_val_6555_);
v___x_6560_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_6555_);
lean_dec(v_val_6555_);
v___x_6561_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6561_, 0, v_name_6552_);
lean_ctor_set(v___x_6561_, 1, v___x_6559_);
lean_ctor_set(v___x_6561_, 2, v___x_6560_);
if (v_isShared_6558_ == 0)
{
lean_ctor_set(v___x_6557_, 0, v___x_6561_);
v___x_6563_ = v___x_6557_;
goto v_reusejp_6562_;
}
else
{
lean_object* v_reuseFailAlloc_6564_; 
v_reuseFailAlloc_6564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6564_, 0, v___x_6561_);
v___x_6563_ = v_reuseFailAlloc_6564_;
goto v_reusejp_6562_;
}
v_reusejp_6562_:
{
return v___x_6563_;
}
}
}
else
{
lean_object* v___x_6554_; 
lean_dec_ref(v_name_6552_);
v___x_6554_ = lean_box(0);
return v___x_6554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_6566_, lean_object* v_name_6567_){
_start:
{
lean_object* v_res_6568_; 
v_res_6568_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_6566_, v_name_6567_);
lean_dec(v_ds_6566_);
return v_res_6568_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_6569_, lean_object* v_t_6570_, lean_object* v_k_6571_){
_start:
{
lean_object* v___x_6572_; 
v___x_6572_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6570_, v_k_6571_);
return v___x_6572_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_6573_, lean_object* v_t_6574_, lean_object* v_k_6575_){
_start:
{
lean_object* v_res_6576_; 
v_res_6576_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_6573_, v_t_6574_, v_k_6575_);
lean_dec_ref(v_k_6575_);
lean_dec(v_t_6574_);
return v_res_6576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_6577_, lean_object* v_fst_6578_, lean_object* v_snd_6579_, lean_object* v_as_6580_, size_t v_sz_6581_, size_t v_i_6582_, lean_object* v_b_6583_){
_start:
{
uint8_t v___x_6584_; 
v___x_6584_ = lean_usize_dec_lt(v_i_6582_, v_sz_6581_);
if (v___x_6584_ == 0)
{
lean_dec(v_fst_6578_);
lean_dec_ref(v_fst_6577_);
return v_b_6583_;
}
else
{
lean_object* v_a_6585_; lean_object* v___y_6587_; lean_object* v___x_6595_; 
v_a_6585_ = lean_array_uget_borrowed(v_as_6580_, v_i_6582_);
v___x_6595_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_6585_);
if (!lean_is_scalar(v___x_6595_))
{
lean_object* v_val_6597_; lean_object* v___x_6598_; 
v_val_6597_ = lean_ctor_get(v___x_6595_, 0);
lean_inc(v_val_6597_);
lean_dec_ref_known(v___x_6595_, 1);
v___x_6598_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6579_, v_val_6597_);
v___y_6587_ = v___x_6598_;
goto v___jp_6586_;
}
else
{
lean_object* v___x_6596_; 
v___x_6596_ = lean_box(0);
v___y_6587_ = v___x_6596_;
goto v___jp_6586_;
}
v___jp_6586_:
{
lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6590_; lean_object* v___x_6591_; size_t v___x_6592_; size_t v___x_6593_; 
v___x_6588_ = l_Lean_Lsp_RefInfo_Location_range(v_a_6585_);
lean_inc_ref(v_fst_6577_);
v___x_6589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6589_, 0, v_fst_6577_);
lean_ctor_set(v___x_6589_, 1, v___x_6588_);
lean_inc(v_fst_6578_);
v___x_6590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6590_, 0, v___x_6589_);
lean_ctor_set(v___x_6590_, 1, v_fst_6578_);
lean_ctor_set(v___x_6590_, 2, v___y_6587_);
v___x_6591_ = lean_array_push(v_b_6583_, v___x_6590_);
v___x_6592_ = ((size_t)1ULL);
v___x_6593_ = lean_usize_add(v_i_6582_, v___x_6592_);
v_i_6582_ = v___x_6593_;
v_b_6583_ = v___x_6591_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_6599_, lean_object* v_fst_6600_, lean_object* v_snd_6601_, lean_object* v_as_6602_, lean_object* v_sz_6603_, lean_object* v_i_6604_, lean_object* v_b_6605_){
_start:
{
size_t v_sz_boxed_6606_; size_t v_i_boxed_6607_; lean_object* v_res_6608_; 
v_sz_boxed_6606_ = lean_unbox_usize(v_sz_6603_);
lean_dec(v_sz_6603_);
v_i_boxed_6607_ = lean_unbox_usize(v_i_6604_);
lean_dec(v_i_6604_);
v_res_6608_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6599_, v_fst_6600_, v_snd_6601_, v_as_6602_, v_sz_boxed_6606_, v_i_boxed_6607_, v_b_6605_);
lean_dec_ref(v_as_6602_);
lean_dec(v_snd_6601_);
return v_res_6608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_6609_, lean_object* v_as_6610_, size_t v_sz_6611_, size_t v_i_6612_, lean_object* v_b_6613_){
_start:
{
uint8_t v___x_6614_; 
v___x_6614_ = lean_usize_dec_lt(v_i_6612_, v_sz_6611_);
if (v___x_6614_ == 0)
{
return v_b_6613_;
}
else
{
lean_object* v_a_6615_; lean_object* v_snd_6616_; lean_object* v_snd_6617_; lean_object* v_fst_6618_; lean_object* v_fst_6619_; lean_object* v_fst_6620_; lean_object* v_snd_6621_; lean_object* v___x_6623_; uint8_t v_isShared_6624_; uint8_t v_isSharedCheck_6648_; 
v_a_6615_ = lean_array_uget_borrowed(v_as_6610_, v_i_6612_);
v_snd_6616_ = lean_ctor_get(v_a_6615_, 1);
v_snd_6617_ = lean_ctor_get(v_snd_6616_, 1);
lean_inc(v_snd_6617_);
v_fst_6618_ = lean_ctor_get(v_a_6615_, 0);
v_fst_6619_ = lean_ctor_get(v_snd_6616_, 0);
v_fst_6620_ = lean_ctor_get(v_snd_6617_, 0);
v_snd_6621_ = lean_ctor_get(v_snd_6617_, 1);
v_isSharedCheck_6648_ = !lean_is_exclusive(v_snd_6617_);
if (v_isSharedCheck_6648_ == 0)
{
v___x_6623_ = v_snd_6617_;
v_isShared_6624_ = v_isSharedCheck_6648_;
goto v_resetjp_6622_;
}
else
{
lean_inc(v_snd_6621_);
lean_inc(v_fst_6620_);
lean_dec(v_snd_6617_);
v___x_6623_ = lean_box(0);
v_isShared_6624_ = v_isSharedCheck_6648_;
goto v_resetjp_6622_;
}
v_resetjp_6622_:
{
lean_object* v_result_6626_; 
if (v_includeDefinition_6609_ == 0)
{
lean_del_object(v___x_6623_);
v_result_6626_ = v_b_6613_;
goto v___jp_6625_;
}
else
{
lean_object* v_definition_x3f_6634_; 
v_definition_x3f_6634_ = lean_ctor_get(v_fst_6620_, 0);
if (lean_obj_tag(v_definition_x3f_6634_) == 1)
{
lean_object* v_val_6635_; lean_object* v___y_6637_; lean_object* v___x_6644_; 
v_val_6635_ = lean_ctor_get(v_definition_x3f_6634_, 0);
v___x_6644_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6635_);
if (!lean_is_scalar(v___x_6644_))
{
lean_object* v_val_6646_; lean_object* v___x_6647_; 
v_val_6646_ = lean_ctor_get(v___x_6644_, 0);
lean_inc(v_val_6646_);
lean_dec_ref_known(v___x_6644_, 1);
v___x_6647_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6621_, v_val_6646_);
v___y_6637_ = v___x_6647_;
goto v___jp_6636_;
}
else
{
lean_object* v___x_6645_; 
v___x_6645_ = lean_box(0);
v___y_6637_ = v___x_6645_;
goto v___jp_6636_;
}
v___jp_6636_:
{
lean_object* v___x_6638_; lean_object* v___x_6640_; 
v___x_6638_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6635_);
lean_inc(v_fst_6618_);
if (v_isShared_6624_ == 0)
{
lean_ctor_set(v___x_6623_, 1, v___x_6638_);
lean_ctor_set(v___x_6623_, 0, v_fst_6618_);
v___x_6640_ = v___x_6623_;
goto v_reusejp_6639_;
}
else
{
lean_object* v_reuseFailAlloc_6643_; 
v_reuseFailAlloc_6643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6643_, 0, v_fst_6618_);
lean_ctor_set(v_reuseFailAlloc_6643_, 1, v___x_6638_);
v___x_6640_ = v_reuseFailAlloc_6643_;
goto v_reusejp_6639_;
}
v_reusejp_6639_:
{
lean_object* v___x_6641_; lean_object* v___x_6642_; 
lean_inc(v_fst_6619_);
v___x_6641_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6641_, 0, v___x_6640_);
lean_ctor_set(v___x_6641_, 1, v_fst_6619_);
lean_ctor_set(v___x_6641_, 2, v___y_6637_);
v___x_6642_ = lean_array_push(v_b_6613_, v___x_6641_);
v_result_6626_ = v___x_6642_;
goto v___jp_6625_;
}
}
}
else
{
lean_del_object(v___x_6623_);
v_result_6626_ = v_b_6613_;
goto v___jp_6625_;
}
}
v___jp_6625_:
{
lean_object* v_usages_6627_; size_t v_sz_6628_; size_t v___x_6629_; lean_object* v___x_6630_; size_t v___x_6631_; size_t v___x_6632_; 
v_usages_6627_ = lean_ctor_get(v_fst_6620_, 1);
lean_inc_ref(v_usages_6627_);
lean_dec(v_fst_6620_);
v_sz_6628_ = lean_array_size(v_usages_6627_);
v___x_6629_ = ((size_t)0ULL);
lean_inc(v_fst_6619_);
lean_inc(v_fst_6618_);
v___x_6630_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6618_, v_fst_6619_, v_snd_6621_, v_usages_6627_, v_sz_6628_, v___x_6629_, v_result_6626_);
lean_dec_ref(v_usages_6627_);
lean_dec(v_snd_6621_);
v___x_6631_ = ((size_t)1ULL);
v___x_6632_ = lean_usize_add(v_i_6612_, v___x_6631_);
v_i_6612_ = v___x_6632_;
v_b_6613_ = v___x_6630_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_6649_, lean_object* v_as_6650_, lean_object* v_sz_6651_, lean_object* v_i_6652_, lean_object* v_b_6653_){
_start:
{
uint8_t v_includeDefinition_boxed_6654_; size_t v_sz_boxed_6655_; size_t v_i_boxed_6656_; lean_object* v_res_6657_; 
v_includeDefinition_boxed_6654_ = lean_unbox(v_includeDefinition_6649_);
v_sz_boxed_6655_ = lean_unbox_usize(v_sz_6651_);
lean_dec(v_sz_6651_);
v_i_boxed_6656_ = lean_unbox_usize(v_i_6652_);
lean_dec(v_i_6652_);
v_res_6657_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_6654_, v_as_6650_, v_sz_boxed_6655_, v_i_boxed_6656_, v_b_6653_);
lean_dec_ref(v_as_6650_);
return v_res_6657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_6660_, lean_object* v_ident_6661_, uint8_t v_includeDefinition_6662_){
_start:
{
lean_object* v_result_6663_; lean_object* v___x_6664_; size_t v_sz_6665_; size_t v___x_6666_; lean_object* v___x_6667_; 
v_result_6663_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_6664_ = l_Lean_Server_References_allRefsFor(v_self_6660_, v_ident_6661_);
v_sz_6665_ = lean_array_size(v___x_6664_);
v___x_6666_ = ((size_t)0ULL);
v___x_6667_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_6662_, v___x_6664_, v_sz_6665_, v___x_6666_, v_result_6663_);
lean_dec_ref(v___x_6664_);
return v___x_6667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_6668_, lean_object* v_ident_6669_, lean_object* v_includeDefinition_6670_){
_start:
{
uint8_t v_includeDefinition_boxed_6671_; lean_object* v_res_6672_; 
v_includeDefinition_boxed_6671_ = lean_unbox(v_includeDefinition_6670_);
v_res_6672_ = l_Lean_Server_References_referringTo(v_self_6668_, v_ident_6669_, v_includeDefinition_boxed_6671_);
return v_res_6672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_6676_, size_t v_sz_6677_, size_t v_i_6678_, lean_object* v_b_6679_){
_start:
{
uint8_t v___x_6680_; 
v___x_6680_ = lean_usize_dec_lt(v_i_6678_, v_sz_6677_);
if (v___x_6680_ == 0)
{
lean_inc_ref(v_b_6679_);
return v_b_6679_;
}
else
{
lean_object* v_a_6681_; lean_object* v_snd_6682_; lean_object* v_snd_6683_; lean_object* v_fst_6684_; lean_object* v_fst_6685_; lean_object* v_fst_6686_; lean_object* v_snd_6687_; lean_object* v___x_6689_; uint8_t v_isShared_6690_; uint8_t v_isSharedCheck_6725_; 
v_a_6681_ = lean_array_uget_borrowed(v_as_6676_, v_i_6678_);
v_snd_6682_ = lean_ctor_get(v_a_6681_, 1);
v_snd_6683_ = lean_ctor_get(v_snd_6682_, 1);
lean_inc(v_snd_6683_);
v_fst_6684_ = lean_ctor_get(v_snd_6683_, 0);
lean_inc(v_fst_6684_);
v_fst_6685_ = lean_ctor_get(v_a_6681_, 0);
v_fst_6686_ = lean_ctor_get(v_snd_6682_, 0);
v_snd_6687_ = lean_ctor_get(v_snd_6683_, 1);
v_isSharedCheck_6725_ = !lean_is_exclusive(v_snd_6683_);
if (v_isSharedCheck_6725_ == 0)
{
lean_object* v_unused_6726_; 
v_unused_6726_ = lean_ctor_get(v_snd_6683_, 0);
lean_dec(v_unused_6726_);
v___x_6689_ = v_snd_6683_;
v_isShared_6690_ = v_isSharedCheck_6725_;
goto v_resetjp_6688_;
}
else
{
lean_inc(v_snd_6687_);
lean_dec(v_snd_6683_);
v___x_6689_ = lean_box(0);
v_isShared_6690_ = v_isSharedCheck_6725_;
goto v_resetjp_6688_;
}
v_resetjp_6688_:
{
lean_object* v_definition_x3f_6691_; lean_object* v___x_6693_; uint8_t v_isShared_6694_; uint8_t v_isSharedCheck_6723_; 
v_definition_x3f_6691_ = lean_ctor_get(v_fst_6684_, 0);
v_isSharedCheck_6723_ = !lean_is_exclusive(v_fst_6684_);
if (v_isSharedCheck_6723_ == 0)
{
lean_object* v_unused_6724_; 
v_unused_6724_ = lean_ctor_get(v_fst_6684_, 1);
lean_dec(v_unused_6724_);
v___x_6693_ = v_fst_6684_;
v_isShared_6694_ = v_isSharedCheck_6723_;
goto v_resetjp_6692_;
}
else
{
lean_inc(v_definition_x3f_6691_);
lean_dec(v_fst_6684_);
v___x_6693_ = lean_box(0);
v_isShared_6694_ = v_isSharedCheck_6723_;
goto v_resetjp_6692_;
}
v_resetjp_6692_:
{
lean_object* v___x_6695_; 
v___x_6695_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_6691_) == 1)
{
lean_object* v_val_6696_; lean_object* v___x_6698_; uint8_t v_isShared_6699_; uint8_t v_isSharedCheck_6718_; 
v_val_6696_ = lean_ctor_get(v_definition_x3f_6691_, 0);
v_isSharedCheck_6718_ = !lean_is_exclusive(v_definition_x3f_6691_);
if (v_isSharedCheck_6718_ == 0)
{
v___x_6698_ = v_definition_x3f_6691_;
v_isShared_6699_ = v_isSharedCheck_6718_;
goto v_resetjp_6697_;
}
else
{
lean_inc(v_val_6696_);
lean_dec(v_definition_x3f_6691_);
v___x_6698_ = lean_box(0);
v_isShared_6699_ = v_isSharedCheck_6718_;
goto v_resetjp_6697_;
}
v_resetjp_6697_:
{
lean_object* v___y_6701_; lean_object* v___x_6714_; 
v___x_6714_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6696_);
if (!lean_is_scalar(v___x_6714_))
{
lean_object* v_val_6716_; lean_object* v___x_6717_; 
v_val_6716_ = lean_ctor_get(v___x_6714_, 0);
lean_inc(v_val_6716_);
lean_dec_ref_known(v___x_6714_, 1);
v___x_6717_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6687_, v_val_6716_);
lean_dec(v_snd_6687_);
v___y_6701_ = v___x_6717_;
goto v___jp_6700_;
}
else
{
lean_object* v___x_6715_; 
lean_dec(v_snd_6687_);
v___x_6715_ = lean_box(0);
v___y_6701_ = v___x_6715_;
goto v___jp_6700_;
}
v___jp_6700_:
{
lean_object* v___x_6702_; lean_object* v___x_6704_; 
v___x_6702_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6696_);
lean_dec(v_val_6696_);
lean_inc(v_fst_6685_);
if (v_isShared_6694_ == 0)
{
lean_ctor_set(v___x_6693_, 1, v___x_6702_);
lean_ctor_set(v___x_6693_, 0, v_fst_6685_);
v___x_6704_ = v___x_6693_;
goto v_reusejp_6703_;
}
else
{
lean_object* v_reuseFailAlloc_6713_; 
v_reuseFailAlloc_6713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6713_, 0, v_fst_6685_);
lean_ctor_set(v_reuseFailAlloc_6713_, 1, v___x_6702_);
v___x_6704_ = v_reuseFailAlloc_6713_;
goto v_reusejp_6703_;
}
v_reusejp_6703_:
{
lean_object* v___x_6705_; lean_object* v___x_6707_; 
lean_inc(v_fst_6686_);
v___x_6705_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6705_, 0, v___x_6704_);
lean_ctor_set(v___x_6705_, 1, v_fst_6686_);
lean_ctor_set(v___x_6705_, 2, v___y_6701_);
if (v_isShared_6699_ == 0)
{
lean_ctor_set(v___x_6698_, 0, v___x_6705_);
v___x_6707_ = v___x_6698_;
goto v_reusejp_6706_;
}
else
{
lean_object* v_reuseFailAlloc_6712_; 
v_reuseFailAlloc_6712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6712_, 0, v___x_6705_);
v___x_6707_ = v_reuseFailAlloc_6712_;
goto v_reusejp_6706_;
}
v_reusejp_6706_:
{
lean_object* v___x_6708_; lean_object* v___x_6710_; 
v___x_6708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6708_, 0, v___x_6707_);
if (v_isShared_6690_ == 0)
{
lean_ctor_set(v___x_6689_, 1, v___x_6695_);
lean_ctor_set(v___x_6689_, 0, v___x_6708_);
v___x_6710_ = v___x_6689_;
goto v_reusejp_6709_;
}
else
{
lean_object* v_reuseFailAlloc_6711_; 
v_reuseFailAlloc_6711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6711_, 0, v___x_6708_);
lean_ctor_set(v_reuseFailAlloc_6711_, 1, v___x_6695_);
v___x_6710_ = v_reuseFailAlloc_6711_;
goto v_reusejp_6709_;
}
v_reusejp_6709_:
{
return v___x_6710_;
}
}
}
}
}
}
else
{
lean_object* v___x_6719_; size_t v___x_6720_; size_t v___x_6721_; 
lean_del_object(v___x_6693_);
lean_dec(v_definition_x3f_6691_);
lean_del_object(v___x_6689_);
lean_dec(v_snd_6687_);
v___x_6719_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_6720_ = ((size_t)1ULL);
v___x_6721_ = lean_usize_add(v_i_6678_, v___x_6720_);
v_i_6678_ = v___x_6721_;
v_b_6679_ = v___x_6719_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_6727_, lean_object* v_sz_6728_, lean_object* v_i_6729_, lean_object* v_b_6730_){
_start:
{
size_t v_sz_boxed_6731_; size_t v_i_boxed_6732_; lean_object* v_res_6733_; 
v_sz_boxed_6731_ = lean_unbox_usize(v_sz_6728_);
lean_dec(v_sz_6728_);
v_i_boxed_6732_ = lean_unbox_usize(v_i_6729_);
lean_dec(v_i_6729_);
v_res_6733_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_6727_, v_sz_boxed_6731_, v_i_boxed_6732_, v_b_6730_);
lean_dec_ref(v_b_6730_);
lean_dec_ref(v_as_6727_);
return v_res_6733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_6734_, lean_object* v_ident_6735_){
_start:
{
lean_object* v___x_6736_; lean_object* v___x_6737_; lean_object* v___x_6738_; size_t v_sz_6739_; size_t v___x_6740_; lean_object* v___x_6741_; lean_object* v_fst_6742_; 
v___x_6736_ = l_Lean_Server_References_allRefsFor(v_self_6734_, v_ident_6735_);
v___x_6737_ = lean_box(0);
v___x_6738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_6739_ = lean_array_size(v___x_6736_);
v___x_6740_ = ((size_t)0ULL);
v___x_6741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_6736_, v_sz_6739_, v___x_6740_, v___x_6738_);
lean_dec_ref(v___x_6736_);
v_fst_6742_ = lean_ctor_get(v___x_6741_, 0);
lean_inc(v_fst_6742_);
lean_dec_ref(v___x_6741_);
if (!lean_is_scalar(v_fst_6742_))
{
lean_object* v_val_6743_; 
v_val_6743_ = lean_ctor_get(v_fst_6742_, 0);
lean_inc(v_val_6743_);
lean_dec_ref_known(v_fst_6742_, 1);
return v_val_6743_;
}
else
{
return v___x_6737_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_6744_, lean_object* v_a_6745_, lean_object* v_fst_6746_, lean_object* v_init_6747_, lean_object* v_x_6748_){
_start:
{
if (!lean_is_scalar(v_x_6748_))
{
lean_object* v_k_6750_; lean_object* v_v_6751_; lean_object* v_l_6752_; lean_object* v_r_6753_; lean_object* v___x_6754_; 
v_k_6750_ = lean_ctor_get(v_x_6748_, 1);
lean_inc(v_k_6750_);
v_v_6751_ = lean_ctor_get(v_x_6748_, 2);
lean_inc(v_v_6751_);
v_l_6752_ = lean_ctor_get(v_x_6748_, 3);
lean_inc(v_l_6752_);
v_r_6753_ = lean_ctor_get(v_x_6748_, 4);
lean_inc(v_r_6753_);
lean_dec_ref_known(v_x_6748_, 5);
lean_inc_ref(v_fst_6746_);
lean_inc(v_a_6745_);
lean_inc_ref(v_filterMapIdent_6744_);
v___x_6754_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6744_, v_a_6745_, v_fst_6746_, v_init_6747_, v_l_6752_);
if (lean_obj_tag(v_k_6750_) == 0)
{
lean_object* v_definition_x3f_6755_; 
v_definition_x3f_6755_ = lean_ctor_get(v_v_6751_, 0);
lean_inc(v_definition_x3f_6755_);
lean_dec(v_v_6751_);
if (lean_obj_tag(v_definition_x3f_6755_) == 1)
{
lean_object* v_a_6756_; lean_object* v_identName_6757_; lean_object* v_val_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; 
v_a_6756_ = lean_ctor_get(v___x_6754_, 0);
lean_inc(v_a_6756_);
lean_dec_ref(v___x_6754_);
v_identName_6757_ = lean_ctor_get(v_k_6750_, 1);
lean_inc_ref(v_identName_6757_);
lean_dec_ref_known(v_k_6750_, 2);
v_val_6758_ = lean_ctor_get(v_definition_x3f_6755_, 0);
lean_inc(v_val_6758_);
lean_dec_ref_known(v_definition_x3f_6755_, 1);
v___x_6759_ = l_String_toName(v_identName_6757_);
lean_inc_ref(v_filterMapIdent_6744_);
v___x_6760_ = lean_apply_1(v_filterMapIdent_6744_, v___x_6759_);
if (lean_obj_tag(v___x_6760_) == 1)
{
lean_object* v_val_6761_; lean_object* v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; 
v_val_6761_ = lean_ctor_get(v___x_6760_, 0);
lean_inc(v_val_6761_);
lean_dec_ref_known(v___x_6760_, 1);
v___x_6762_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6758_);
lean_dec(v_val_6758_);
lean_inc_ref(v_fst_6746_);
lean_inc(v_a_6745_);
v___x_6763_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6763_, 0, v_a_6745_);
lean_ctor_set(v___x_6763_, 1, v_fst_6746_);
lean_ctor_set(v___x_6763_, 2, v_val_6761_);
lean_ctor_set(v___x_6763_, 3, v___x_6762_);
v___x_6764_ = lean_array_push(v_a_6756_, v___x_6763_);
v_init_6747_ = v___x_6764_;
v_x_6748_ = v_r_6753_;
goto _start;
}
else
{
lean_dec(v___x_6760_);
lean_dec(v_val_6758_);
v_init_6747_ = v_a_6756_;
v_x_6748_ = v_r_6753_;
goto _start;
}
}
else
{
lean_object* v_a_6767_; 
lean_dec(v_definition_x3f_6755_);
lean_dec_ref_known(v_k_6750_, 2);
v_a_6767_ = lean_ctor_get(v___x_6754_, 0);
lean_inc(v_a_6767_);
lean_dec_ref(v___x_6754_);
v_init_6747_ = v_a_6767_;
v_x_6748_ = v_r_6753_;
goto _start;
}
}
else
{
lean_object* v_a_6769_; 
lean_dec(v_v_6751_);
lean_dec(v_k_6750_);
v_a_6769_ = lean_ctor_get(v___x_6754_, 0);
lean_inc(v_a_6769_);
lean_dec_ref(v___x_6754_);
v_init_6747_ = v_a_6769_;
v_x_6748_ = v_r_6753_;
goto _start;
}
}
else
{
lean_object* v___x_6771_; 
lean_dec_ref(v_fst_6746_);
lean_dec(v_a_6745_);
lean_dec_ref(v_filterMapIdent_6744_);
v___x_6771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6771_, 0, v_init_6747_);
return v___x_6771_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_6772_, lean_object* v_a_6773_, lean_object* v_fst_6774_, lean_object* v_init_6775_, lean_object* v_x_6776_, lean_object* v___y_6777_){
_start:
{
lean_object* v_res_6778_; 
v_res_6778_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6772_, v_a_6773_, v_fst_6774_, v_init_6775_, v_x_6776_);
return v_res_6778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_6779_, lean_object* v_cancelTk_x3f_6780_, lean_object* v_init_6781_, lean_object* v_x_6782_){
_start:
{
lean_object* v_d_6785_; 
if (!lean_is_scalar(v_x_6782_))
{
lean_object* v_k_6787_; lean_object* v_v_6788_; lean_object* v_l_6789_; lean_object* v_r_6790_; lean_object* v___x_6791_; lean_object* v_val_6793_; lean_object* v___x_6796_; 
v_k_6787_ = lean_ctor_get(v_x_6782_, 1);
lean_inc(v_k_6787_);
v_v_6788_ = lean_ctor_get(v_x_6782_, 2);
lean_inc(v_v_6788_);
v_l_6789_ = lean_ctor_get(v_x_6782_, 3);
lean_inc(v_l_6789_);
v_r_6790_ = lean_ctor_get(v_x_6782_, 4);
lean_inc(v_r_6790_);
lean_dec_ref_known(v_x_6782_, 5);
v___x_6791_ = lean_box(0);
lean_inc(v_cancelTk_x3f_6780_);
lean_inc_ref(v_filterMapIdent_6779_);
v___x_6796_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6779_, v_cancelTk_x3f_6780_, v_init_6781_, v_l_6789_);
if (lean_ptr_tag(v___x_6796_) == 0)
{
lean_object* v_a_6797_; 
lean_dec(v_r_6790_);
lean_dec(v_v_6788_);
lean_dec(v_k_6787_);
lean_dec(v_cancelTk_x3f_6780_);
lean_dec_ref(v_filterMapIdent_6779_);
v_a_6797_ = lean_ctor_get(v___x_6796_, 0);
lean_inc(v_a_6797_);
lean_dec_ref_known(v___x_6796_, 1);
v_d_6785_ = v_a_6797_;
goto v___jp_6784_;
}
else
{
lean_object* v_snd_6798_; lean_object* v_a_6799_; lean_object* v_fst_6800_; lean_object* v_fst_6801_; lean_object* v_snd_6802_; lean_object* v___x_6804_; uint8_t v_isShared_6805_; uint8_t v_isSharedCheck_6822_; 
v_snd_6798_ = lean_ctor_get(v_v_6788_, 1);
lean_inc(v_snd_6798_);
v_a_6799_ = lean_ctor_get(v___x_6796_, 0);
lean_inc(v_a_6799_);
lean_dec_ref_known(v___x_6796_, 1);
v_fst_6800_ = lean_ctor_get(v_v_6788_, 0);
lean_inc(v_fst_6800_);
lean_dec(v_v_6788_);
v_fst_6801_ = lean_ctor_get(v_snd_6798_, 0);
lean_inc(v_fst_6801_);
lean_dec(v_snd_6798_);
v_snd_6802_ = lean_ctor_get(v_a_6799_, 1);
v_isSharedCheck_6822_ = !lean_is_exclusive(v_a_6799_);
if (v_isSharedCheck_6822_ == 0)
{
lean_object* v_unused_6823_; 
v_unused_6823_ = lean_ctor_get(v_a_6799_, 0);
lean_dec(v_unused_6823_);
v___x_6804_ = v_a_6799_;
v_isShared_6805_ = v_isSharedCheck_6822_;
goto v_resetjp_6803_;
}
else
{
lean_inc(v_snd_6802_);
lean_dec(v_a_6799_);
v___x_6804_ = lean_box(0);
v_isShared_6805_ = v_isSharedCheck_6822_;
goto v_resetjp_6803_;
}
v_resetjp_6803_:
{
if (lean_obj_tag(v_cancelTk_x3f_6780_) == 1)
{
lean_object* v_val_6809_; uint8_t v___x_6810_; 
v_val_6809_ = lean_ctor_get(v_cancelTk_x3f_6780_, 0);
v___x_6810_ = l_IO_CancelToken_isSet(v_val_6809_);
if (v___x_6810_ == 0)
{
lean_del_object(v___x_6804_);
goto v___jp_6806_;
}
else
{
lean_object* v___x_6812_; uint8_t v_isShared_6813_; uint8_t v_isSharedCheck_6820_; 
lean_dec(v_fst_6801_);
lean_dec(v_fst_6800_);
lean_dec(v_r_6790_);
lean_dec(v_k_6787_);
lean_dec_ref(v_filterMapIdent_6779_);
v_isSharedCheck_6820_ = !lean_is_exclusive(v_cancelTk_x3f_6780_);
if (v_isSharedCheck_6820_ == 0)
{
lean_object* v_unused_6821_; 
v_unused_6821_ = lean_ctor_get(v_cancelTk_x3f_6780_, 0);
lean_dec(v_unused_6821_);
v___x_6812_ = v_cancelTk_x3f_6780_;
v_isShared_6813_ = v_isSharedCheck_6820_;
goto v_resetjp_6811_;
}
else
{
lean_dec(v_cancelTk_x3f_6780_);
v___x_6812_ = lean_box(0);
v_isShared_6813_ = v_isSharedCheck_6820_;
goto v_resetjp_6811_;
}
v_resetjp_6811_:
{
lean_object* v___x_6815_; 
lean_inc(v_snd_6802_);
if (v_isShared_6813_ == 0)
{
lean_ctor_set(v___x_6812_, 0, v_snd_6802_);
v___x_6815_ = v___x_6812_;
goto v_reusejp_6814_;
}
else
{
lean_object* v_reuseFailAlloc_6819_; 
v_reuseFailAlloc_6819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6819_, 0, v_snd_6802_);
v___x_6815_ = v_reuseFailAlloc_6819_;
goto v_reusejp_6814_;
}
v_reusejp_6814_:
{
lean_object* v___x_6817_; 
if (v_isShared_6805_ == 0)
{
lean_ctor_set(v___x_6804_, 0, v___x_6815_);
v___x_6817_ = v___x_6804_;
goto v_reusejp_6816_;
}
else
{
lean_object* v_reuseFailAlloc_6818_; 
v_reuseFailAlloc_6818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6818_, 0, v___x_6815_);
lean_ctor_set(v_reuseFailAlloc_6818_, 1, v_snd_6802_);
v___x_6817_ = v_reuseFailAlloc_6818_;
goto v_reusejp_6816_;
}
v_reusejp_6816_:
{
v_d_6785_ = v___x_6817_;
goto v___jp_6784_;
}
}
}
}
}
else
{
lean_del_object(v___x_6804_);
goto v___jp_6806_;
}
v___jp_6806_:
{
lean_object* v___x_6807_; lean_object* v_a_6808_; 
lean_inc_ref(v_filterMapIdent_6779_);
v___x_6807_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6779_, v_k_6787_, v_fst_6800_, v_snd_6802_, v_fst_6801_);
v_a_6808_ = lean_ctor_get(v___x_6807_, 0);
lean_inc(v_a_6808_);
lean_dec_ref(v___x_6807_);
v_val_6793_ = v_a_6808_;
goto v___jp_6792_;
}
}
}
v___jp_6792_:
{
lean_object* v___x_6794_; 
v___x_6794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6794_, 0, v___x_6791_);
lean_ctor_set(v___x_6794_, 1, v_val_6793_);
v_init_6781_ = v___x_6794_;
v_x_6782_ = v_r_6790_;
goto _start;
}
}
else
{
lean_object* v___x_6824_; 
lean_dec(v_cancelTk_x3f_6780_);
lean_dec_ref(v_filterMapIdent_6779_);
v___x_6824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6824_, 0, v_init_6781_);
return v___x_6824_;
}
v___jp_6784_:
{
lean_object* v___x_6786_; 
v___x_6786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6786_, 0, v_d_6785_);
return v___x_6786_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_6825_, lean_object* v_cancelTk_x3f_6826_, lean_object* v_init_6827_, lean_object* v_x_6828_, lean_object* v___y_6829_){
_start:
{
lean_object* v_res_6830_; 
v_res_6830_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6825_, v_cancelTk_x3f_6826_, v_init_6827_, v_x_6828_);
return v_res_6830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_6836_, lean_object* v_filterMapIdent_6837_, lean_object* v_cancelTk_x3f_6838_){
_start:
{
lean_object* v_val_6841_; lean_object* v___x_6845_; lean_object* v___x_6846_; lean_object* v___x_6847_; lean_object* v_a_6848_; 
v___x_6845_ = l_Lean_Server_References_allRefs(v_self_6836_);
v___x_6846_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_6847_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6837_, v_cancelTk_x3f_6838_, v___x_6846_, v___x_6845_);
v_a_6848_ = lean_ctor_get(v___x_6847_, 0);
lean_inc(v_a_6848_);
lean_dec_ref(v___x_6847_);
v_val_6841_ = v_a_6848_;
goto v___jp_6840_;
v___jp_6840_:
{
lean_object* v_fst_6842_; 
v_fst_6842_ = lean_ctor_get(v_val_6841_, 0);
if (!lean_is_scalar(v_fst_6842_))
{
lean_object* v_val_6844_; 
lean_inc_ref(v_fst_6842_);
lean_dec_ref(v_val_6841_);
v_val_6844_ = lean_ctor_get(v_fst_6842_, 0);
lean_inc(v_val_6844_);
lean_dec_ref_known(v_fst_6842_, 1);
return v_val_6844_;
}
else
{
lean_object* v_snd_6843_; 
v_snd_6843_ = lean_ctor_get(v_val_6841_, 1);
lean_inc(v_snd_6843_);
lean_dec_ref(v_val_6841_);
return v_snd_6843_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_6849_, lean_object* v_filterMapIdent_6850_, lean_object* v_cancelTk_x3f_6851_, lean_object* v_a_6852_){
_start:
{
lean_object* v_res_6853_; 
v_res_6853_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_6849_, v_filterMapIdent_6850_, v_cancelTk_x3f_6851_);
return v_res_6853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_6854_, lean_object* v_self_6855_, lean_object* v_filterMapIdent_6856_, lean_object* v_cancelTk_x3f_6857_){
_start:
{
lean_object* v___x_6859_; 
v___x_6859_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_6855_, v_filterMapIdent_6856_, v_cancelTk_x3f_6857_);
return v___x_6859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_6860_, lean_object* v_self_6861_, lean_object* v_filterMapIdent_6862_, lean_object* v_cancelTk_x3f_6863_, lean_object* v_a_6864_){
_start:
{
lean_object* v_res_6865_; 
v_res_6865_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_6860_, v_self_6861_, v_filterMapIdent_6862_, v_cancelTk_x3f_6863_);
return v_res_6865_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_6866_, lean_object* v_filterMapIdent_6867_, lean_object* v_a_6868_, lean_object* v_fst_6869_, lean_object* v_init_6870_, lean_object* v_x_6871_){
_start:
{
lean_object* v___x_6873_; 
v___x_6873_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6867_, v_a_6868_, v_fst_6869_, v_init_6870_, v_x_6871_);
return v___x_6873_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_6874_, lean_object* v_filterMapIdent_6875_, lean_object* v_a_6876_, lean_object* v_fst_6877_, lean_object* v_init_6878_, lean_object* v_x_6879_, lean_object* v___y_6880_){
_start:
{
lean_object* v_res_6881_; 
v_res_6881_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_6874_, v_filterMapIdent_6875_, v_a_6876_, v_fst_6877_, v_init_6878_, v_x_6879_);
return v_res_6881_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_6882_, lean_object* v_filterMapIdent_6883_, lean_object* v_cancelTk_x3f_6884_, lean_object* v_init_6885_, lean_object* v_x_6886_){
_start:
{
lean_object* v___x_6888_; 
v___x_6888_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6883_, v_cancelTk_x3f_6884_, v_init_6885_, v_x_6886_);
return v___x_6888_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_6889_, lean_object* v_filterMapIdent_6890_, lean_object* v_cancelTk_x3f_6891_, lean_object* v_init_6892_, lean_object* v_x_6893_, lean_object* v___y_6894_){
_start:
{
lean_object* v_res_6895_; 
v_res_6895_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_6889_, v_filterMapIdent_6890_, v_cancelTk_x3f_6891_, v_init_6892_, v_x_6893_);
return v_res_6895_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_6896_){
_start:
{
lean_object* v___x_6897_; lean_object* v___x_6898_; 
v___x_6897_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_6898_ = lean_panic_fn_borrowed(v___x_6897_, v_msg_6896_);
return v___x_6898_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_6902_; lean_object* v___x_6903_; lean_object* v___x_6904_; lean_object* v___x_6905_; lean_object* v___x_6906_; lean_object* v___x_6907_; 
v___x_6902_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_6903_ = lean_unsigned_to_nat(14u);
v___x_6904_ = lean_unsigned_to_nat(22u);
v___x_6905_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_6906_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_6907_ = l_mkPanicMessageWithDecl(v___x_6906_, v___x_6905_, v___x_6904_, v___x_6903_, v___x_6902_);
return v___x_6907_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_6908_, lean_object* v_init_6909_, lean_object* v_x_6910_){
_start:
{
if (!lean_is_scalar(v_x_6910_))
{
lean_object* v_k_6911_; lean_object* v_v_6912_; lean_object* v_l_6913_; lean_object* v_r_6914_; lean_object* v___x_6915_; lean_object* v_a_6916_; lean_object* v_fst_6917_; lean_object* v_snd_6918_; lean_object* v___y_6920_; lean_object* v_index_6935_; lean_object* v___x_6936_; 
v_k_6911_ = lean_ctor_get(v_x_6910_, 1);
v_v_6912_ = lean_ctor_get(v_x_6910_, 2);
v_l_6913_ = lean_ctor_get(v_x_6910_, 3);
v_r_6914_ = lean_ctor_get(v_x_6910_, 4);
v___x_6915_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6908_, v_init_6909_, v_l_6913_);
v_a_6916_ = lean_ctor_get(v___x_6915_, 0);
lean_inc(v_a_6916_);
lean_dec_ref(v___x_6915_);
v_fst_6917_ = lean_ctor_get(v_v_6912_, 0);
v_snd_6918_ = lean_ctor_get(v_v_6912_, 1);
v_index_6935_ = lean_ctor_get(v_snd_6918_, 1);
v___x_6936_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_6935_, v_requestedMod_6908_);
if (lean_obj_tag(v___x_6936_) == 1)
{
lean_object* v_val_6937_; lean_object* v___x_6938_; 
v_val_6937_ = lean_ctor_get(v___x_6936_, 0);
lean_inc(v_val_6937_);
lean_dec_ref_known(v___x_6936_, 1);
v___x_6938_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_6937_);
lean_dec(v_val_6937_);
if (!lean_is_scalar(v___x_6938_))
{
lean_object* v_val_6941_; 
v_val_6941_ = lean_ctor_get(v___x_6938_, 0);
lean_inc(v_val_6941_);
lean_dec_ref_known(v___x_6938_, 1);
v___y_6920_ = v_val_6941_;
goto v___jp_6919_;
}
else
{
lean_object* v___x_6939_; lean_object* v___x_6940_; 
v___x_6939_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_6940_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_6939_);
v___y_6920_ = v___x_6940_;
goto v___jp_6919_;
}
}
else
{
lean_dec(v___x_6936_);
v_init_6909_ = v_a_6916_;
v_x_6910_ = v_r_6914_;
goto _start;
}
v___jp_6919_:
{
uint8_t v_isAll_6921_; uint8_t v_isPrivate_6922_; uint8_t v_metaKind_6923_; lean_object* v___x_6925_; uint8_t v_isShared_6926_; uint8_t v_isSharedCheck_6932_; 
v_isAll_6921_ = lean_ctor_get_uint8(v___y_6920_, sizeof(void*)*2);
v_isPrivate_6922_ = lean_ctor_get_uint8(v___y_6920_, sizeof(void*)*2 + 1);
v_metaKind_6923_ = lean_ctor_get_uint8(v___y_6920_, sizeof(void*)*2 + 2);
v_isSharedCheck_6932_ = !lean_is_exclusive(v___y_6920_);
if (v_isSharedCheck_6932_ == 0)
{
lean_object* v_unused_6933_; lean_object* v_unused_6934_; 
v_unused_6933_ = lean_ctor_get(v___y_6920_, 1);
lean_dec(v_unused_6933_);
v_unused_6934_ = lean_ctor_get(v___y_6920_, 0);
lean_dec(v_unused_6934_);
v___x_6925_ = v___y_6920_;
v_isShared_6926_ = v_isSharedCheck_6932_;
goto v_resetjp_6924_;
}
else
{
lean_dec(v___y_6920_);
v___x_6925_ = lean_box(0);
v_isShared_6926_ = v_isSharedCheck_6932_;
goto v_resetjp_6924_;
}
v_resetjp_6924_:
{
lean_object* v___x_6928_; 
lean_inc(v_fst_6917_);
lean_inc(v_k_6911_);
if (v_isShared_6926_ == 0)
{
lean_ctor_set(v___x_6925_, 1, v_fst_6917_);
lean_ctor_set(v___x_6925_, 0, v_k_6911_);
v___x_6928_ = v___x_6925_;
goto v_reusejp_6927_;
}
else
{
lean_object* v_reuseFailAlloc_6931_; 
v_reuseFailAlloc_6931_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_6931_, 0, v_k_6911_);
lean_ctor_set(v_reuseFailAlloc_6931_, 1, v_fst_6917_);
lean_ctor_set_uint8(v_reuseFailAlloc_6931_, sizeof(void*)*2, v_isAll_6921_);
lean_ctor_set_uint8(v_reuseFailAlloc_6931_, sizeof(void*)*2 + 1, v_isPrivate_6922_);
lean_ctor_set_uint8(v_reuseFailAlloc_6931_, sizeof(void*)*2 + 2, v_metaKind_6923_);
v___x_6928_ = v_reuseFailAlloc_6931_;
goto v_reusejp_6927_;
}
v_reusejp_6927_:
{
lean_object* v___x_6929_; 
v___x_6929_ = lean_array_push(v_a_6916_, v___x_6928_);
v_init_6909_ = v___x_6929_;
v_x_6910_ = v_r_6914_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6943_; 
v___x_6943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6943_, 0, v_init_6909_);
return v___x_6943_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_6944_, lean_object* v_init_6945_, lean_object* v_x_6946_){
_start:
{
lean_object* v_res_6947_; 
v_res_6947_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6944_, v_init_6945_, v_x_6946_);
lean_dec(v_x_6946_);
lean_dec(v_requestedMod_6944_);
return v_res_6947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_6948_, lean_object* v_requestedMod_6949_){
_start:
{
lean_object* v_result_6950_; lean_object* v___x_6951_; lean_object* v___x_6952_; lean_object* v_a_6953_; 
v_result_6950_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_6951_ = l_Lean_Server_References_allDirectImports(v_self_6948_);
v___x_6952_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6949_, v_result_6950_, v___x_6951_);
lean_dec(v___x_6951_);
v_a_6953_ = lean_ctor_get(v___x_6952_, 0);
lean_inc(v_a_6953_);
lean_dec_ref(v___x_6952_);
return v_a_6953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_6954_, lean_object* v_requestedMod_6955_){
_start:
{
lean_object* v_res_6956_; 
v_res_6956_ = l_Lean_Server_References_importedBy(v_self_6954_, v_requestedMod_6955_);
lean_dec(v_requestedMod_6955_);
return v_res_6956_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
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
