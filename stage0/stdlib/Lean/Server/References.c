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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
uint8_t l_Lean_Lsp_instOrdPosition_ord(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Lsp_instHashableRange_hash(lean_object*);
uint8_t l_Lean_Lsp_instBEqRange_beq(lean_object*, lean_object*);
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
uint8_t l_Lean_Lsp_instOrdRange_ord(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Json_getObj_x3f(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_IO_FS_readFile(lean_object*);
lean_object* l_Lean_IO_throwServerError___redArg(lean_object*);
lean_object* l_Lean_Json_parse(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected list of length 8, not length "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected list"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Expected list of length 4 or 5, not "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usages"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected even-length array"};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected array, got other JSON type"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instFromJsonIlean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instFromJsonIlean_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
if (!lean_is_scalar(v_l_167_))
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
if (!lean_is_scalar(v_r_184_))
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
if (!lean_is_scalar(v_l_74_))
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
if (!lean_is_scalar(v_l_242_))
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
v___x_257_ = lean_nat_add(v___y_254_, v___y_256_);
lean_dec(v___y_256_);
lean_dec(v___y_254_);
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
lean_ctor_set(v___x_237_, 3, v___y_255_);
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
lean_ctor_set(v_reuseFailAlloc_262_, 3, v___y_255_);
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
if (!lean_is_scalar(v_r_243_))
{
lean_object* v_size_270_; 
v_size_270_ = lean_ctor_get(v_r_243_, 0);
lean_inc(v_size_270_);
v___y_254_ = v___x_269_;
v___y_255_ = v___x_268_;
v___y_256_ = v_size_270_;
goto v___jp_253_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___y_254_ = v___x_269_;
v___y_255_ = v___x_268_;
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
if (!lean_is_scalar(v_l_305_))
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
if (!lean_is_scalar(v_r_334_))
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
if (!lean_is_scalar(v_parentDecl_x3f_369_))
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
else
{
lean_object* v___x_407_; 
v___x_407_ = lean_box(0);
v___y_387_ = v___x_407_;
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
if (!lean_is_scalar(v_cmdEnv_x3f_388_))
{
if (!lean_is_scalar(v_parentDecl_x3f_369_))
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
lean_dec(v_val_391_);
if (!lean_is_scalar(v___x_396_))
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
else
{
lean_object* v___x_397_; 
v___x_397_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_397_;
goto v___jp_380_;
}
}
else
{
lean_object* v___x_390_; 
lean_dec_ref_known(v_cmdEnv_x3f_388_, 1);
v___x_390_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_390_;
goto v___jp_380_;
}
}
else
{
lean_object* v___x_389_; 
lean_dec(v_parentDecl_x3f_369_);
v___x_389_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_389_;
goto v___jp_380_;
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
if (!lean_is_scalar(v_definition_422_))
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
if (!lean_is_scalar(v_parentDecl_x3f_466_))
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
else
{
lean_object* v___x_488_; 
v___x_488_ = lean_box(0);
v___y_468_ = v___x_488_;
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
if (!lean_is_scalar(v_cmdEnv_x3f_469_))
{
if (!lean_is_scalar(v_parentDecl_x3f_466_))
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
lean_dec(v_val_472_);
if (!lean_is_scalar(v___x_477_))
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
else
{
lean_object* v___x_478_; 
v___x_478_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_478_;
goto v___jp_459_;
}
}
else
{
lean_object* v___x_471_; 
lean_dec_ref_known(v_cmdEnv_x3f_469_, 1);
v___x_471_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_471_;
goto v___jp_459_;
}
}
else
{
lean_object* v___x_470_; 
lean_dec(v_parentDecl_x3f_466_);
v___x_470_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_470_;
goto v___jp_459_;
}
}
}
}
else
{
lean_object* v___x_445_; 
v___x_445_ = lean_box(0);
v_fst_428_ = v___x_445_;
v_snd_429_ = v_a_420_;
goto v___jp_427_;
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
if (!lean_is_scalar(v_x_506_))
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
else
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_Lean_Server_RefInfo_empty));
v___x_508_ = l_Lean_Server_RefInfo_addRef(v___x_507_, v_ref_505_);
v___x_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
return v___x_509_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object* v_ref_519_, lean_object* v_k_520_, lean_object* v_t_521_){
_start:
{
if (!lean_is_scalar(v_t_521_))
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
if (!lean_is_scalar(v_t_558_))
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
if (!lean_is_scalar(v_r_563_))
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
if (!lean_is_scalar(v_l_591_))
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
if (!lean_is_scalar(v_r_592_))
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
if (!lean_is_scalar(v_l_655_))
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
if (!lean_is_scalar(v_r_672_))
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
if (!lean_is_scalar(v_l_562_))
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
if (!lean_is_scalar(v_l_730_))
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
v___x_745_ = lean_nat_add(v___y_743_, v___y_744_);
lean_dec(v___y_744_);
lean_dec(v___y_743_);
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
lean_ctor_set(v___x_725_, 3, v___y_742_);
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
lean_ctor_set(v_reuseFailAlloc_750_, 3, v___y_742_);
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
if (!lean_is_scalar(v_r_731_))
{
lean_object* v_size_758_; 
v_size_758_ = lean_ctor_get(v_r_731_, 0);
lean_inc(v_size_758_);
v___y_742_ = v___x_756_;
v___y_743_ = v___x_757_;
v___y_744_ = v_size_758_;
goto v___jp_741_;
}
else
{
lean_object* v___x_759_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v___y_742_ = v___x_756_;
v___y_743_ = v___x_757_;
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
if (!lean_is_scalar(v_l_793_))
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
if (!lean_is_scalar(v_r_822_))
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
if (!lean_is_scalar(v_x_847_))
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
if (!lean_is_scalar(v_definition_x3f_903_))
{
v___y_906_ = v_definition_x3f_903_;
goto v___jp_905_;
}
else
{
lean_object* v_definition_x3f_917_; 
v_definition_x3f_917_ = lean_ctor_get(v_a_901_, 0);
lean_inc(v_definition_x3f_917_);
v___y_906_ = v_definition_x3f_917_;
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
if (!lean_is_scalar(v___x_977_))
{
lean_object* v_val_978_; lean_object* v_fst_979_; 
v_val_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_977_, 1);
v_fst_979_ = lean_ctor_get(v_val_978_, 0);
lean_inc(v_fst_979_);
lean_dec(v_val_978_);
if (!lean_is_scalar(v_fst_979_))
{
return v_fst_979_;
}
else
{
return v___x_973_;
}
}
else
{
return v___x_973_;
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
if (!lean_is_scalar(v___x_991_))
{
uint8_t v___x_993_; 
lean_dec_ref_known(v___x_991_, 1);
v___x_993_ = 1;
return v___x_993_;
}
else
{
uint8_t v___x_992_; 
v___x_992_ = 0;
return v___x_992_;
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
if (!lean_is_scalar(v_x_1003_))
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
if (!lean_is_scalar(v_x_1040_))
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
if (!lean_is_scalar(v_fst_1079_))
{
return v_fst_1079_;
}
else
{
return v___x_1076_;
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
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object* v_j_1089_, lean_object* v_k_1090_){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = l_Lean_Json_getObjValD(v_j_1089_, v_k_1090_);
v___x_1092_ = l_Lean_Json_getNat_x3f(v___x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object* v_j_1093_, lean_object* v_k_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_j_1093_, v_k_1094_);
lean_dec_ref(v_k_1094_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object* v_j_1096_, lean_object* v_k_1097_){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = l_Lean_Json_getObjValD(v_j_1096_, v_k_1097_);
v___x_1099_ = l_Lean_Name_fromJson_x3f(v___x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object* v_j_1100_, lean_object* v_k_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_j_1100_, v_k_1101_);
lean_dec_ref(v_k_1101_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(lean_object* v_init_1107_, lean_object* v_x_1108_){
_start:
{
if (!lean_is_scalar(v_x_1108_))
{
lean_object* v_k_1109_; lean_object* v_v_1110_; lean_object* v_l_1111_; lean_object* v_r_1112_; lean_object* v___x_1113_; 
v_k_1109_ = lean_ctor_get(v_x_1108_, 1);
lean_inc(v_k_1109_);
v_v_1110_ = lean_ctor_get(v_x_1108_, 2);
lean_inc(v_v_1110_);
v_l_1111_ = lean_ctor_get(v_x_1108_, 3);
lean_inc(v_l_1111_);
v_r_1112_ = lean_ctor_get(v_x_1108_, 4);
lean_inc(v_r_1112_);
lean_dec_ref_known(v_x_1108_, 5);
v___x_1113_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(v_init_1107_, v_l_1111_);
if (lean_ptr_tag(v___x_1113_) == 0)
{
lean_dec(v_r_1112_);
lean_dec(v_v_1110_);
lean_dec(v_k_1109_);
return v___x_1113_;
}
else
{
if (lean_obj_tag(v_v_1110_) == 4)
{
lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1228_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1116_ = v___x_1113_;
v_isShared_1117_ = v_isSharedCheck_1228_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_dec(v___x_1113_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1228_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v_elems_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v_elems_1118_ = lean_ctor_get(v_v_1110_, 0);
lean_inc_ref(v_elems_1118_);
lean_dec_ref_known(v_v_1110_, 1);
v___x_1119_ = lean_array_get_size(v_elems_1118_);
v___x_1120_ = lean_unsigned_to_nat(8u);
v___x_1121_ = lean_nat_dec_eq(v___x_1119_, v___x_1120_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v___x_1122_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__0));
v___x_1123_ = l_Nat_reprFast(v___x_1119_);
v___x_1124_ = lean_string_append(v___x_1122_, v___x_1123_);
lean_dec_ref(v___x_1123_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set_tag(v___x_1116_, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1124_);
v___x_1126_ = v___x_1116_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
lean_del_object(v___x_1116_);
v___x_1128_ = lean_box(0);
v___x_1129_ = lean_unsigned_to_nat(0u);
v___x_1130_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1129_);
lean_inc(v___x_1130_);
v___x_1131_ = l_Lean_Json_getNat_x3f(v___x_1130_);
if (lean_ptr_tag(v___x_1131_) == 0)
{
lean_object* v_a_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1139_; 
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1132_ = lean_ctor_get(v___x_1131_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1131_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1134_ = v___x_1131_;
v_isShared_1135_ = v_isSharedCheck_1139_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_a_1132_);
lean_dec(v___x_1131_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1139_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1137_; 
if (v_isShared_1135_ == 0)
{
v___x_1137_ = v___x_1134_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v_a_1132_);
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
lean_object* v_a_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v_a_1140_ = lean_ctor_get(v___x_1131_, 0);
lean_inc(v_a_1140_);
lean_dec_ref_known(v___x_1131_, 1);
v___x_1141_ = lean_unsigned_to_nat(1u);
v___x_1142_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1141_);
lean_inc(v___x_1142_);
v___x_1143_ = l_Lean_Json_getNat_x3f(v___x_1142_);
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v_a_1152_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___x_1143_, 1);
v___x_1153_ = lean_unsigned_to_nat(2u);
v___x_1154_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1153_);
lean_inc(v___x_1154_);
v___x_1155_ = l_Lean_Json_getNat_x3f(v___x_1154_);
if (lean_ptr_tag(v___x_1155_) == 0)
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1163_; 
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1156_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1158_ = v___x_1155_;
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1155_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
if (v_isShared_1159_ == 0)
{
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_a_1156_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
else
{
lean_object* v_a_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v_a_1164_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_a_1164_);
lean_dec_ref_known(v___x_1155_, 1);
v___x_1165_ = lean_unsigned_to_nat(3u);
v___x_1166_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1165_);
lean_inc(v___x_1166_);
v___x_1167_ = l_Lean_Json_getNat_x3f(v___x_1166_);
if (lean_ptr_tag(v___x_1167_) == 0)
{
lean_object* v_a_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1175_; 
lean_dec(v_a_1164_);
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1168_ = lean_ctor_get(v___x_1167_, 0);
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1167_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1170_ = v___x_1167_;
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_a_1168_);
lean_dec(v___x_1167_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1173_; 
if (v_isShared_1171_ == 0)
{
v___x_1173_ = v___x_1170_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_a_1168_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
else
{
lean_object* v_a_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v_a_1176_ = lean_ctor_get(v___x_1167_, 0);
lean_inc(v_a_1176_);
lean_dec_ref_known(v___x_1167_, 1);
v___x_1177_ = lean_unsigned_to_nat(4u);
v___x_1178_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1177_);
lean_inc(v___x_1178_);
v___x_1179_ = l_Lean_Json_getNat_x3f(v___x_1178_);
if (lean_ptr_tag(v___x_1179_) == 0)
{
lean_object* v_a_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1187_; 
lean_dec(v_a_1176_);
lean_dec(v_a_1164_);
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1180_ = lean_ctor_get(v___x_1179_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1179_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1182_ = v___x_1179_;
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_a_1180_);
lean_dec(v___x_1179_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
if (v_isShared_1183_ == 0)
{
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_a_1180_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
else
{
lean_object* v_a_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v_a_1188_ = lean_ctor_get(v___x_1179_, 0);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1179_, 1);
v___x_1189_ = lean_unsigned_to_nat(5u);
v___x_1190_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1189_);
lean_inc(v___x_1190_);
v___x_1191_ = l_Lean_Json_getNat_x3f(v___x_1190_);
if (lean_ptr_tag(v___x_1191_) == 0)
{
lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1199_; 
lean_dec(v_a_1188_);
lean_dec(v_a_1176_);
lean_dec(v_a_1164_);
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1192_ = lean_ctor_get(v___x_1191_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v___x_1191_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1194_ = v___x_1191_;
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_dec(v___x_1191_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_a_1192_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
else
{
lean_object* v_a_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v_a_1200_ = lean_ctor_get(v___x_1191_, 0);
lean_inc(v_a_1200_);
lean_dec_ref_known(v___x_1191_, 1);
v___x_1201_ = lean_unsigned_to_nat(6u);
v___x_1202_ = lean_array_get_borrowed(v___x_1128_, v_elems_1118_, v___x_1201_);
lean_inc(v___x_1202_);
v___x_1203_ = l_Lean_Json_getNat_x3f(v___x_1202_);
if (lean_ptr_tag(v___x_1203_) == 0)
{
lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
lean_dec(v_a_1200_);
lean_dec(v_a_1188_);
lean_dec(v_a_1176_);
lean_dec(v_a_1164_);
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec_ref(v_elems_1118_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1204_ = lean_ctor_get(v___x_1203_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1203_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1203_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
else
{
lean_object* v_a_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v_a_1212_ = lean_ctor_get(v___x_1203_, 0);
lean_inc(v_a_1212_);
lean_dec_ref_known(v___x_1203_, 1);
v___x_1213_ = lean_unsigned_to_nat(7u);
v___x_1214_ = lean_array_get(v___x_1128_, v_elems_1118_, v___x_1213_);
lean_dec_ref(v_elems_1118_);
v___x_1215_ = l_Lean_Json_getNat_x3f(v___x_1214_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1223_; 
lean_dec(v_a_1212_);
lean_dec(v_a_1200_);
lean_dec(v_a_1188_);
lean_dec(v_a_1176_);
lean_dec(v_a_1164_);
lean_dec(v_a_1152_);
lean_dec(v_a_1140_);
lean_dec(v_a_1114_);
lean_dec(v_r_1112_);
lean_dec(v_k_1109_);
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1215_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1218_ = v___x_1215_;
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_a_1216_);
lean_dec(v___x_1215_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_a_1216_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
else
{
lean_object* v_a_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v_a_1224_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1224_);
lean_dec_ref_known(v___x_1215_, 1);
v___x_1225_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1225_, 0, v_a_1140_);
lean_ctor_set(v___x_1225_, 1, v_a_1152_);
lean_ctor_set(v___x_1225_, 2, v_a_1164_);
lean_ctor_set(v___x_1225_, 3, v_a_1176_);
lean_ctor_set(v___x_1225_, 4, v_a_1188_);
lean_ctor_set(v___x_1225_, 5, v_a_1200_);
lean_ctor_set(v___x_1225_, 6, v_a_1212_);
lean_ctor_set(v___x_1225_, 7, v_a_1224_);
v___x_1226_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_1109_, v___x_1225_, v_a_1114_);
v_init_1107_ = v___x_1226_;
v_x_1108_ = v_r_1112_;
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
}
else
{
lean_object* v___x_1229_; 
lean_dec_ref_known(v___x_1113_, 1);
lean_dec(v_r_1112_);
lean_dec(v_v_1110_);
lean_dec(v_k_1109_);
v___x_1229_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9___closed__2));
return v___x_1229_;
}
}
}
else
{
lean_object* v___x_1230_; 
v___x_1230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1230_, 0, v_init_1107_);
return v___x_1230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(lean_object* v_j_1231_, lean_object* v_k_1232_){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1233_ = l_Lean_Json_getObjValD(v_j_1231_, v_k_1232_);
v___x_1234_ = l_Lean_Json_getObj_x3f(v___x_1233_);
if (lean_ptr_tag(v___x_1234_) == 0)
{
lean_object* v_a_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1242_; 
v_a_1235_ = lean_ctor_get(v___x_1234_, 0);
v_isSharedCheck_1242_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1237_ = v___x_1234_;
v_isShared_1238_ = v_isSharedCheck_1242_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_a_1235_);
lean_dec(v___x_1234_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1242_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1240_; 
if (v_isShared_1238_ == 0)
{
v___x_1240_ = v___x_1237_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_a_1235_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
return v___x_1240_;
}
}
}
else
{
lean_object* v_a_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v_a_1243_ = lean_ctor_get(v___x_1234_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1234_, 1);
v___x_1244_ = lean_box(1);
v___x_1245_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4_spec__9(v___x_1244_, v_a_1243_);
return v___x_1245_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4___boxed(lean_object* v_j_1246_, lean_object* v_k_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(v_j_1246_, v_k_1247_);
lean_dec_ref(v_k_1247_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(size_t v_sz_1249_, size_t v_i_1250_, lean_object* v_bs_1251_){
_start:
{
uint8_t v___x_1252_; 
v___x_1252_ = lean_usize_dec_lt(v_i_1250_, v_sz_1249_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
v___x_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1253_, 0, v_bs_1251_);
return v___x_1253_;
}
else
{
lean_object* v_v_1254_; lean_object* v___x_1255_; lean_object* v_bs_x27_1256_; size_t v___x_1257_; size_t v___x_1258_; lean_object* v___x_1259_; 
v_v_1254_ = lean_array_uget(v_bs_1251_, v_i_1250_);
v___x_1255_ = lean_unsigned_to_nat(0u);
v_bs_x27_1256_ = lean_array_uset(v_bs_1251_, v_i_1250_, v___x_1255_);
v___x_1257_ = ((size_t)1ULL);
v___x_1258_ = lean_usize_add(v_i_1250_, v___x_1257_);
v___x_1259_ = lean_array_uset(v_bs_x27_1256_, v_i_1250_, v_v_1254_);
v_i_1250_ = v___x_1258_;
v_bs_1251_ = v___x_1259_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13___boxed(lean_object* v_sz_1261_, lean_object* v_i_1262_, lean_object* v_bs_1263_){
_start:
{
size_t v_sz_boxed_1264_; size_t v_i_boxed_1265_; lean_object* v_res_1266_; 
v_sz_boxed_1264_ = lean_unbox_usize(v_sz_1261_);
lean_dec(v_sz_1261_);
v_i_boxed_1265_ = lean_unbox_usize(v_i_1262_);
lean_dec(v_i_1262_);
v_res_1266_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(v_sz_boxed_1264_, v_i_boxed_1265_, v_bs_1263_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(lean_object* v_x_1269_){
_start:
{
if (lean_obj_tag(v_x_1269_) == 4)
{
lean_object* v_elems_1270_; size_t v_sz_1271_; size_t v___x_1272_; lean_object* v___x_1273_; 
v_elems_1270_ = lean_ctor_get(v_x_1269_, 0);
lean_inc_ref(v_elems_1270_);
lean_dec_ref_known(v_x_1269_, 1);
v_sz_1271_ = lean_array_size(v_elems_1270_);
v___x_1272_ = ((size_t)0ULL);
v___x_1273_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8_spec__13(v_sz_1271_, v___x_1272_, v_elems_1270_);
return v___x_1273_;
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1274_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1275_ = lean_unsigned_to_nat(80u);
v___x_1276_ = l_Lean_Json_pretty(v_x_1269_, v___x_1275_);
v___x_1277_ = lean_string_append(v___x_1274_, v___x_1276_);
lean_dec_ref(v___x_1276_);
v___x_1278_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1279_ = lean_string_append(v___x_1277_, v___x_1278_);
v___x_1280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(size_t v_sz_1281_, size_t v_i_1282_, lean_object* v_bs_1283_){
_start:
{
uint8_t v___x_1284_; 
v___x_1284_ = lean_usize_dec_lt(v_i_1282_, v_sz_1281_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v_bs_1283_);
return v___x_1285_;
}
else
{
lean_object* v_v_1286_; lean_object* v___x_1287_; 
v_v_1286_ = lean_array_uget_borrowed(v_bs_1283_, v_i_1282_);
lean_inc(v_v_1286_);
v___x_1287_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_v_1286_);
if (lean_ptr_tag(v___x_1287_) == 0)
{
lean_object* v_a_1288_; lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1295_; 
lean_dec_ref(v_bs_1283_);
v_a_1288_ = lean_ctor_get(v___x_1287_, 0);
v_isSharedCheck_1295_ = !lean_is_exclusive(v___x_1287_);
if (v_isSharedCheck_1295_ == 0)
{
v___x_1290_ = v___x_1287_;
v_isShared_1291_ = v_isSharedCheck_1295_;
goto v_resetjp_1289_;
}
else
{
lean_inc(v_a_1288_);
lean_dec(v___x_1287_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1295_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
lean_object* v___x_1293_; 
if (v_isShared_1291_ == 0)
{
v___x_1293_ = v___x_1290_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v_a_1288_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
return v___x_1293_;
}
}
}
else
{
lean_object* v_a_1296_; lean_object* v___x_1297_; lean_object* v_bs_x27_1298_; size_t v___x_1299_; size_t v___x_1300_; lean_object* v___x_1301_; 
v_a_1296_ = lean_ctor_get(v___x_1287_, 0);
lean_inc(v_a_1296_);
lean_dec_ref_known(v___x_1287_, 1);
v___x_1297_ = lean_unsigned_to_nat(0u);
v_bs_x27_1298_ = lean_array_uset(v_bs_1283_, v_i_1282_, v___x_1297_);
v___x_1299_ = ((size_t)1ULL);
v___x_1300_ = lean_usize_add(v_i_1282_, v___x_1299_);
v___x_1301_ = lean_array_uset(v_bs_x27_1298_, v_i_1282_, v_a_1296_);
v_i_1282_ = v___x_1300_;
v_bs_1283_ = v___x_1301_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9___boxed(lean_object* v_sz_1303_, lean_object* v_i_1304_, lean_object* v_bs_1305_){
_start:
{
size_t v_sz_boxed_1306_; size_t v_i_boxed_1307_; lean_object* v_res_1308_; 
v_sz_boxed_1306_ = lean_unbox_usize(v_sz_1303_);
lean_dec(v_sz_1303_);
v_i_boxed_1307_ = lean_unbox_usize(v_i_1304_);
lean_dec(v_i_1304_);
v_res_1308_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(v_sz_boxed_1306_, v_i_boxed_1307_, v_bs_1305_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(lean_object* v_x_1309_){
_start:
{
if (lean_obj_tag(v_x_1309_) == 4)
{
lean_object* v_elems_1310_; size_t v_sz_1311_; size_t v___x_1312_; lean_object* v___x_1313_; 
v_elems_1310_ = lean_ctor_get(v_x_1309_, 0);
lean_inc_ref(v_elems_1310_);
lean_dec_ref_known(v_x_1309_, 1);
v_sz_1311_ = lean_array_size(v_elems_1310_);
v___x_1312_ = ((size_t)0ULL);
v___x_1313_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__9(v_sz_1311_, v___x_1312_, v_elems_1310_);
return v___x_1313_;
}
else
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1314_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1315_ = lean_unsigned_to_nat(80u);
v___x_1316_ = l_Lean_Json_pretty(v_x_1309_, v___x_1315_);
v___x_1317_ = lean_string_append(v___x_1314_, v___x_1316_);
lean_dec_ref(v___x_1316_);
v___x_1318_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1319_ = lean_string_append(v___x_1317_, v___x_1318_);
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(lean_object* v_j_1321_, lean_object* v_k_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = l_Lean_Json_getObjValD(v_j_1321_, v_k_1322_);
v___x_1324_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6(v___x_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4___boxed(lean_object* v_j_1325_, lean_object* v_k_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v_j_1325_, v_k_1326_);
lean_dec_ref(v_k_1326_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(size_t v_sz_1330_, size_t v_i_1331_, lean_object* v_bs_1332_){
_start:
{
uint8_t v___x_1333_; 
v___x_1333_ = lean_usize_dec_lt(v_i_1331_, v_sz_1330_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1334_, 0, v_bs_1332_);
return v___x_1334_;
}
else
{
lean_object* v_v_1335_; lean_object* v___x_1336_; lean_object* v_bs_x27_1337_; lean_object* v_a_1339_; lean_object* v___x_1344_; lean_object* v___x_1345_; uint8_t v___x_1410_; 
v_v_1335_ = lean_array_uget(v_bs_1332_, v_i_1331_);
v___x_1336_ = lean_unsigned_to_nat(0u);
v_bs_x27_1337_ = lean_array_uset(v_bs_1332_, v_i_1331_, v___x_1336_);
v___x_1344_ = lean_array_get_size(v_v_1335_);
v___x_1345_ = lean_unsigned_to_nat(4u);
v___x_1410_ = lean_nat_dec_eq(v___x_1344_, v___x_1345_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1411_ = lean_unsigned_to_nat(5u);
v___x_1412_ = lean_nat_dec_eq(v___x_1344_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec_ref(v_bs_x27_1337_);
lean_dec(v_v_1335_);
v___x_1413_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1));
v___x_1414_ = l_Nat_reprFast(v___x_1344_);
v___x_1415_ = lean_string_append(v___x_1413_, v___x_1414_);
lean_dec_ref(v___x_1414_);
v___x_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
return v___x_1416_;
}
else
{
goto v___jp_1346_;
}
}
else
{
goto v___jp_1346_;
}
v___jp_1338_:
{
size_t v___x_1340_; size_t v___x_1341_; lean_object* v___x_1342_; 
v___x_1340_ = ((size_t)1ULL);
v___x_1341_ = lean_usize_add(v_i_1331_, v___x_1340_);
v___x_1342_ = lean_array_uset(v_bs_x27_1337_, v_i_1331_, v_a_1339_);
v_i_1331_ = v___x_1341_;
v_bs_1332_ = v___x_1342_;
goto _start;
}
v___jp_1346_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1347_ = lean_array_fget_borrowed(v_v_1335_, v___x_1336_);
lean_inc(v___x_1347_);
v___x_1348_ = l_Lean_Json_getNat_x3f(v___x_1347_);
if (lean_ptr_tag(v___x_1348_) == 0)
{
lean_object* v_a_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1356_; 
lean_dec_ref(v_bs_x27_1337_);
lean_dec(v_v_1335_);
v_a_1349_ = lean_ctor_get(v___x_1348_, 0);
v_isSharedCheck_1356_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1351_ = v___x_1348_;
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_a_1349_);
lean_dec(v___x_1348_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___x_1354_; 
if (v_isShared_1352_ == 0)
{
v___x_1354_ = v___x_1351_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_a_1349_);
v___x_1354_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
return v___x_1354_;
}
}
}
else
{
lean_object* v_a_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_a_1357_ = lean_ctor_get(v___x_1348_, 0);
lean_inc(v_a_1357_);
lean_dec_ref_known(v___x_1348_, 1);
v___x_1358_ = lean_unsigned_to_nat(1u);
v___x_1359_ = lean_array_fget_borrowed(v_v_1335_, v___x_1358_);
lean_inc(v___x_1359_);
v___x_1360_ = l_Lean_Json_getNat_x3f(v___x_1359_);
if (lean_ptr_tag(v___x_1360_) == 0)
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1368_; 
lean_dec(v_a_1357_);
lean_dec_ref(v_bs_x27_1337_);
lean_dec(v_v_1335_);
v_a_1361_ = lean_ctor_get(v___x_1360_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1363_ = v___x_1360_;
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v___x_1360_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_a_1361_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v_a_1369_ = lean_ctor_get(v___x_1360_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1360_, 1);
v___x_1370_ = lean_unsigned_to_nat(2u);
v___x_1371_ = lean_array_fget_borrowed(v_v_1335_, v___x_1370_);
lean_inc(v___x_1371_);
v___x_1372_ = l_Lean_Json_getNat_x3f(v___x_1371_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1380_; 
lean_dec(v_a_1369_);
lean_dec(v_a_1357_);
lean_dec_ref(v_bs_x27_1337_);
lean_dec(v_v_1335_);
v_a_1373_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1375_ = v___x_1372_;
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1372_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_a_1373_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
else
{
lean_object* v_a_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v_a_1381_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1372_, 1);
v___x_1382_ = lean_unsigned_to_nat(3u);
v___x_1383_ = lean_array_fget_borrowed(v_v_1335_, v___x_1382_);
lean_inc(v___x_1383_);
v___x_1384_ = l_Lean_Json_getNat_x3f(v___x_1383_);
if (lean_ptr_tag(v___x_1384_) == 0)
{
lean_object* v_a_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1392_; 
lean_dec(v_a_1381_);
lean_dec(v_a_1369_);
lean_dec(v_a_1357_);
lean_dec_ref(v_bs_x27_1337_);
lean_dec(v_v_1335_);
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
v_isSharedCheck_1392_ = !lean_is_exclusive(v___x_1384_);
if (v_isSharedCheck_1392_ == 0)
{
v___x_1387_ = v___x_1384_;
v_isShared_1388_ = v_isSharedCheck_1392_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_a_1385_);
lean_dec(v___x_1384_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1392_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1390_; 
if (v_isShared_1388_ == 0)
{
v___x_1390_ = v___x_1387_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v_a_1385_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
}
else
{
lean_object* v_a_1393_; lean_object* v___x_1394_; uint8_t v___x_1395_; 
v_a_1393_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_a_1393_);
lean_dec_ref_known(v___x_1384_, 1);
v___x_1394_ = lean_unsigned_to_nat(5u);
v___x_1395_ = lean_nat_dec_eq(v___x_1344_, v___x_1394_);
if (v___x_1395_ == 0)
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
lean_dec(v_v_1335_);
v___x_1396_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0));
v___x_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1397_, 0, v_a_1357_);
lean_ctor_set(v___x_1397_, 1, v_a_1369_);
lean_ctor_set(v___x_1397_, 2, v_a_1381_);
lean_ctor_set(v___x_1397_, 3, v_a_1393_);
lean_ctor_set(v___x_1397_, 4, v___x_1396_);
v_a_1339_ = v___x_1397_;
goto v___jp_1338_;
}
else
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_array_fget(v_v_1335_, v___x_1345_);
lean_dec(v_v_1335_);
v___x_1399_ = l_Lean_Json_getStr_x3f(v___x_1398_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v_a_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1407_; 
lean_dec(v_a_1393_);
lean_dec(v_a_1381_);
lean_dec(v_a_1369_);
lean_dec(v_a_1357_);
lean_dec_ref(v_bs_x27_1337_);
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1407_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1402_ = v___x_1399_;
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_a_1400_);
lean_dec(v___x_1399_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v___x_1405_; 
if (v_isShared_1403_ == 0)
{
v___x_1405_ = v___x_1402_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_a_1400_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
else
{
lean_object* v_a_1408_; lean_object* v___x_1409_; 
v_a_1408_ = lean_ctor_get(v___x_1399_, 0);
lean_inc(v_a_1408_);
lean_dec_ref_known(v___x_1399_, 1);
v___x_1409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1409_, 0, v_a_1357_);
lean_ctor_set(v___x_1409_, 1, v_a_1369_);
lean_ctor_set(v___x_1409_, 2, v_a_1381_);
lean_ctor_set(v___x_1409_, 3, v_a_1393_);
lean_ctor_set(v___x_1409_, 4, v_a_1408_);
v_a_1339_ = v___x_1409_;
goto v___jp_1338_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___boxed(lean_object* v_sz_1417_, lean_object* v_i_1418_, lean_object* v_bs_1419_){
_start:
{
size_t v_sz_boxed_1420_; size_t v_i_boxed_1421_; lean_object* v_res_1422_; 
v_sz_boxed_1420_ = lean_unbox_usize(v_sz_1417_);
lean_dec(v_sz_1417_);
v_i_boxed_1421_ = lean_unbox_usize(v_i_1418_);
lean_dec(v_i_1418_);
v_res_1422_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(v_sz_boxed_1420_, v_i_boxed_1421_, v_bs_1419_);
return v_res_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(lean_object* v_x_1425_){
_start:
{
if (lean_obj_tag(v_x_1425_) == 0)
{
lean_object* v___x_1426_; 
v___x_1426_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0));
return v___x_1426_;
}
else
{
lean_object* v___x_1427_; 
v___x_1427_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_x_1425_);
if (lean_ptr_tag(v___x_1427_) == 0)
{
lean_object* v_a_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1435_; 
v_a_1428_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1430_ = v___x_1427_;
v_isShared_1431_ = v_isSharedCheck_1435_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_a_1428_);
lean_dec(v___x_1427_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1435_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v___x_1433_; 
if (v_isShared_1431_ == 0)
{
v___x_1433_ = v___x_1430_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_a_1428_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
}
else
{
lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1444_; 
v_a_1436_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1438_ = v___x_1427_;
v_isShared_1439_ = v_isSharedCheck_1444_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1427_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1444_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1440_; lean_object* v___x_1442_; 
v___x_1440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1440_, 0, v_a_1436_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 0, v___x_1440_);
v___x_1442_ = v___x_1438_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1440_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(lean_object* v_j_1445_, lean_object* v_k_1446_){
_start:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1447_ = l_Lean_Json_getObjValD(v_j_1445_, v_k_1446_);
v___x_1448_ = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(v___x_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6___boxed(lean_object* v_j_1449_, lean_object* v_k_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v_j_1449_, v_k_1450_);
lean_dec_ref(v_k_1450_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(lean_object* v_upperBound_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_b_1457_){
_start:
{
uint8_t v___x_1458_; 
v___x_1458_ = lean_nat_dec_lt(v_a_1456_, v_upperBound_1454_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_dec(v_a_1456_);
v___x_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1459_, 0, v_b_1457_);
return v___x_1459_;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1460_ = lean_unsigned_to_nat(2u);
v___x_1461_ = lean_nat_mul(v___x_1460_, v_a_1456_);
v___x_1462_ = lean_array_fget_borrowed(v_a_1455_, v___x_1461_);
lean_inc(v___x_1462_);
v___x_1463_ = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1462_);
if (lean_ptr_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
lean_dec(v___x_1461_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
else
{
lean_object* v_a_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v_definition_x3f_1477_; lean_object* v_a_1506_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v_a_1472_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_a_1472_);
lean_dec_ref_known(v___x_1463_, 1);
v___x_1473_ = lean_unsigned_to_nat(1u);
v___x_1474_ = lean_nat_add(v___x_1461_, v___x_1473_);
lean_dec(v___x_1461_);
v___x_1475_ = lean_array_fget_borrowed(v_a_1455_, v___x_1474_);
lean_dec(v___x_1474_);
v___x_1508_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
lean_inc(v___x_1475_);
v___x_1509_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v___x_1475_, v___x_1508_);
if (lean_ptr_tag(v___x_1509_) == 0)
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1517_; 
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1510_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1517_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1512_ = v___x_1509_;
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1509_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___x_1515_; 
if (v_isShared_1513_ == 0)
{
v___x_1515_ = v___x_1512_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_a_1510_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
else
{
lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1598_; 
v_a_1518_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1598_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1598_ == 0)
{
v___x_1520_ = v___x_1509_;
v_isShared_1521_ = v_isSharedCheck_1598_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_dec(v___x_1509_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1598_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
if (!lean_is_scalar(v_a_1518_))
{
lean_object* v_val_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v___x_1589_; 
v_val_1523_ = lean_ctor_get(v_a_1518_, 0);
lean_inc(v_val_1523_);
lean_dec_ref_known(v_a_1518_, 1);
v___x_1524_ = lean_unsigned_to_nat(0u);
v___x_1525_ = lean_array_get_size(v_val_1523_);
v___x_1526_ = lean_unsigned_to_nat(4u);
v___x_1589_ = lean_nat_dec_eq(v___x_1525_, v___x_1526_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = lean_unsigned_to_nat(5u);
v___x_1591_ = lean_nat_dec_eq(v___x_1525_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1596_; 
lean_dec(v_val_1523_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v___x_1592_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1));
v___x_1593_ = l_Nat_reprFast(v___x_1525_);
v___x_1594_ = lean_string_append(v___x_1592_, v___x_1593_);
lean_dec_ref(v___x_1593_);
if (v_isShared_1521_ == 0)
{
lean_ctor_set_tag(v___x_1520_, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1594_);
v___x_1596_ = v___x_1520_;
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
else
{
lean_del_object(v___x_1520_);
goto v___jp_1527_;
}
}
else
{
lean_del_object(v___x_1520_);
goto v___jp_1527_;
}
v___jp_1527_:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_array_fget_borrowed(v_val_1523_, v___x_1524_);
lean_inc(v___x_1528_);
v___x_1529_ = l_Lean_Json_getNat_x3f(v___x_1528_);
if (lean_ptr_tag(v___x_1529_) == 0)
{
lean_object* v_a_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
lean_dec(v_val_1523_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1530_ = lean_ctor_get(v___x_1529_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1532_ = v___x_1529_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_a_1530_);
lean_dec(v___x_1529_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1535_; 
if (v_isShared_1533_ == 0)
{
v___x_1535_ = v___x_1532_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_a_1530_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
}
else
{
lean_object* v_a_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v_a_1538_ = lean_ctor_get(v___x_1529_, 0);
lean_inc(v_a_1538_);
lean_dec_ref_known(v___x_1529_, 1);
v___x_1539_ = lean_array_fget_borrowed(v_val_1523_, v___x_1473_);
lean_inc(v___x_1539_);
v___x_1540_ = l_Lean_Json_getNat_x3f(v___x_1539_);
if (lean_ptr_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1548_; 
lean_dec(v_a_1538_);
lean_dec(v_val_1523_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1543_ = v___x_1540_;
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_a_1541_);
lean_dec(v___x_1540_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1544_ == 0)
{
v___x_1546_ = v___x_1543_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_a_1541_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
return v___x_1546_;
}
}
}
else
{
lean_object* v_a_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
v_a_1549_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1549_);
lean_dec_ref_known(v___x_1540_, 1);
v___x_1550_ = lean_array_fget_borrowed(v_val_1523_, v___x_1460_);
lean_inc(v___x_1550_);
v___x_1551_ = l_Lean_Json_getNat_x3f(v___x_1550_);
if (lean_ptr_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec(v_a_1549_);
lean_dec(v_a_1538_);
lean_dec(v_val_1523_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1551_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1551_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v_a_1560_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1560_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1561_ = lean_unsigned_to_nat(3u);
v___x_1562_ = lean_array_fget_borrowed(v_val_1523_, v___x_1561_);
lean_inc(v___x_1562_);
v___x_1563_ = l_Lean_Json_getNat_x3f(v___x_1562_);
if (lean_ptr_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1571_; 
lean_dec(v_a_1560_);
lean_dec(v_a_1549_);
lean_dec(v_a_1538_);
lean_dec(v_val_1523_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1571_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1571_ == 0)
{
v___x_1566_ = v___x_1563_;
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_a_1564_);
lean_dec(v___x_1563_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1569_; 
if (v_isShared_1567_ == 0)
{
v___x_1569_ = v___x_1566_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v_a_1564_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
else
{
lean_object* v_a_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v_a_1572_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_a_1572_);
lean_dec_ref_known(v___x_1563_, 1);
v___x_1573_ = lean_unsigned_to_nat(5u);
v___x_1574_ = lean_nat_dec_eq(v___x_1525_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_dec(v_val_1523_);
v___x_1575_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0));
v___x_1576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1576_, 0, v_a_1538_);
lean_ctor_set(v___x_1576_, 1, v_a_1549_);
lean_ctor_set(v___x_1576_, 2, v_a_1560_);
lean_ctor_set(v___x_1576_, 3, v_a_1572_);
lean_ctor_set(v___x_1576_, 4, v___x_1575_);
v_a_1506_ = v___x_1576_;
goto v___jp_1505_;
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = lean_array_fget(v_val_1523_, v___x_1526_);
lean_dec(v_val_1523_);
v___x_1578_ = l_Lean_Json_getStr_x3f(v___x_1577_);
if (lean_ptr_tag(v___x_1578_) == 0)
{
lean_object* v_a_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1586_; 
lean_dec(v_a_1572_);
lean_dec(v_a_1560_);
lean_dec(v_a_1549_);
lean_dec(v_a_1538_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1578_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1581_ = v___x_1578_;
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_a_1579_);
lean_dec(v___x_1578_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1584_; 
if (v_isShared_1582_ == 0)
{
v___x_1584_ = v___x_1581_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1579_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
else
{
lean_object* v_a_1587_; lean_object* v___x_1588_; 
v_a_1587_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1587_);
lean_dec_ref_known(v___x_1578_, 1);
v___x_1588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1588_, 0, v_a_1538_);
lean_ctor_set(v___x_1588_, 1, v_a_1549_);
lean_ctor_set(v___x_1588_, 2, v_a_1560_);
lean_ctor_set(v___x_1588_, 3, v_a_1572_);
lean_ctor_set(v___x_1588_, 4, v_a_1587_);
v_a_1506_ = v___x_1588_;
goto v___jp_1505_;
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
lean_object* v___x_1522_; 
lean_del_object(v___x_1520_);
v___x_1522_ = lean_box(0);
v_definition_x3f_1477_ = v___x_1522_;
goto v___jp_1476_;
}
}
}
v___jp_1476_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
lean_inc(v___x_1475_);
v___x_1479_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v___x_1475_, v___x_1478_);
if (lean_ptr_tag(v___x_1479_) == 0)
{
lean_object* v_a_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1487_; 
lean_dec(v_definition_x3f_1477_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
v_isSharedCheck_1487_ = !lean_is_exclusive(v___x_1479_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1482_ = v___x_1479_;
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_a_1480_);
lean_dec(v___x_1479_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1485_; 
if (v_isShared_1483_ == 0)
{
v___x_1485_ = v___x_1482_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_a_1480_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
else
{
lean_object* v_a_1488_; size_t v_sz_1489_; size_t v___x_1490_; lean_object* v___x_1491_; 
v_a_1488_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1488_);
lean_dec_ref_known(v___x_1479_, 1);
v_sz_1489_ = lean_array_size(v_a_1488_);
v___x_1490_ = ((size_t)0ULL);
v___x_1491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(v_sz_1489_, v___x_1490_, v_a_1488_);
if (lean_ptr_tag(v___x_1491_) == 0)
{
lean_object* v_a_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1499_; 
lean_dec(v_definition_x3f_1477_);
lean_dec(v_a_1472_);
lean_dec(v_b_1457_);
lean_dec(v_a_1456_);
v_a_1492_ = lean_ctor_get(v___x_1491_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1491_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1494_ = v___x_1491_;
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_a_1492_);
lean_dec(v___x_1491_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
if (v_isShared_1495_ == 0)
{
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_a_1492_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
else
{
lean_object* v_a_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
v_a_1500_ = lean_ctor_get(v___x_1491_, 0);
lean_inc(v_a_1500_);
lean_dec_ref_known(v___x_1491_, 1);
v___x_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1501_, 0, v_definition_x3f_1477_);
lean_ctor_set(v___x_1501_, 1, v_a_1500_);
v___x_1502_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_a_1472_, v___x_1501_, v_b_1457_);
v___x_1503_ = lean_nat_add(v_a_1456_, v___x_1473_);
lean_dec(v_a_1456_);
v_a_1456_ = v___x_1503_;
v_b_1457_ = v___x_1502_;
goto _start;
}
}
}
v___jp_1505_:
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1507_, 0, v_a_1506_);
v_definition_x3f_1477_ = v___x_1507_;
goto v___jp_1476_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___boxed(lean_object* v_upperBound_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_b_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1599_, v_a_1600_, v_a_1601_, v_b_1602_);
lean_dec_ref(v_a_1600_);
lean_dec(v_upperBound_1599_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object* v_j_1607_, lean_object* v_k_1608_){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1609_ = l_Lean_Json_getObjValD(v_j_1607_, v_k_1608_);
v___x_1610_ = l_Lean_Json_getArr_x3f(v___x_1609_);
if (lean_ptr_tag(v___x_1610_) == 0)
{
lean_object* v_a_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1618_; 
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1613_ = v___x_1610_;
v_isShared_1614_ = v_isSharedCheck_1618_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_a_1611_);
lean_dec(v___x_1610_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1618_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v___x_1616_; 
if (v_isShared_1614_ == 0)
{
v___x_1616_ = v___x_1613_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_a_1611_);
v___x_1616_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
return v___x_1616_;
}
}
}
else
{
lean_object* v_a_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; 
v_a_1619_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_a_1619_);
lean_dec_ref_known(v___x_1610_, 1);
v___x_1620_ = lean_array_get_size(v_a_1619_);
v___x_1621_ = lean_unsigned_to_nat(2u);
v___x_1622_ = lean_nat_mod(v___x_1620_, v___x_1621_);
v___x_1623_ = lean_unsigned_to_nat(0u);
v___x_1624_ = lean_nat_dec_eq(v___x_1622_, v___x_1623_);
lean_dec(v___x_1622_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1625_; 
lean_dec(v_a_1619_);
v___x_1625_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1));
return v___x_1625_;
}
else
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1626_ = lean_box(1);
v___x_1627_ = lean_unsigned_to_nat(1u);
v___x_1628_ = lean_nat_shiftr(v___x_1620_, v___x_1627_);
v___x_1629_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v___x_1628_, v_a_1619_, v___x_1623_, v___x_1626_);
lean_dec(v_a_1619_);
lean_dec(v___x_1628_);
return v___x_1629_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object* v_j_1630_, lean_object* v_k_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_j_1630_, v_k_1631_);
lean_dec_ref(v_k_1631_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(size_t v_sz_1636_, size_t v_i_1637_, lean_object* v_bs_1638_){
_start:
{
uint8_t v___x_1641_; 
v___x_1641_ = lean_usize_dec_lt(v_i_1637_, v_sz_1636_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1642_, 0, v_bs_1638_);
return v___x_1642_;
}
else
{
lean_object* v_v_1643_; 
v_v_1643_ = lean_array_uget_borrowed(v_bs_1638_, v_i_1637_);
if (lean_obj_tag(v_v_1643_) == 4)
{
lean_object* v_elems_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; uint8_t v___x_1647_; 
v_elems_1644_ = lean_ctor_get(v_v_1643_, 0);
v___x_1645_ = lean_array_get_size(v_elems_1644_);
v___x_1646_ = lean_unsigned_to_nat(4u);
v___x_1647_ = lean_nat_dec_eq(v___x_1645_, v___x_1646_);
if (v___x_1647_ == 0)
{
lean_dec_ref(v_bs_1638_);
goto v___jp_1639_;
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = lean_unsigned_to_nat(0u);
v___x_1649_ = lean_array_fget_borrowed(v_elems_1644_, v___x_1648_);
lean_inc(v___x_1649_);
v___x_1650_ = l_Lean_Json_getStr_x3f(v___x_1649_);
if (lean_ptr_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1658_; 
lean_dec_ref(v_bs_1638_);
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1653_ = v___x_1650_;
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v___x_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_a_1651_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
else
{
lean_object* v_a_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v_a_1659_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1659_);
lean_dec_ref_known(v___x_1650_, 1);
v___x_1660_ = lean_unsigned_to_nat(1u);
v___x_1661_ = lean_array_fget_borrowed(v_elems_1644_, v___x_1660_);
v___x_1662_ = l_Lean_Json_getBool_x3f(v___x_1661_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1670_; 
lean_dec(v_a_1659_);
lean_dec_ref(v_bs_1638_);
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1665_ = v___x_1662_;
v_isShared_1666_ = v_isSharedCheck_1670_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_a_1663_);
lean_dec(v___x_1662_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1670_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
lean_object* v___x_1668_; 
if (v_isShared_1666_ == 0)
{
v___x_1668_ = v___x_1665_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_a_1663_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
}
else
{
lean_object* v_a_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_a_1671_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1671_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1672_ = lean_unsigned_to_nat(2u);
v___x_1673_ = lean_array_fget_borrowed(v_elems_1644_, v___x_1672_);
v___x_1674_ = l_Lean_Json_getBool_x3f(v___x_1673_);
if (lean_ptr_tag(v___x_1674_) == 0)
{
lean_object* v_a_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1682_; 
lean_dec(v_a_1671_);
lean_dec(v_a_1659_);
lean_dec_ref(v_bs_1638_);
v_a_1675_ = lean_ctor_get(v___x_1674_, 0);
v_isSharedCheck_1682_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1677_ = v___x_1674_;
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_a_1675_);
lean_dec(v___x_1674_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1680_; 
if (v_isShared_1678_ == 0)
{
v___x_1680_ = v___x_1677_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_a_1675_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
else
{
lean_object* v_a_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v_a_1683_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1683_);
lean_dec_ref_known(v___x_1674_, 1);
v___x_1684_ = lean_unsigned_to_nat(3u);
v___x_1685_ = lean_array_fget_borrowed(v_elems_1644_, v___x_1684_);
v___x_1686_ = l_Lean_Json_getBool_x3f(v___x_1685_);
if (lean_ptr_tag(v___x_1686_) == 0)
{
lean_object* v_a_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1694_; 
lean_dec(v_a_1683_);
lean_dec(v_a_1671_);
lean_dec(v_a_1659_);
lean_dec_ref(v_bs_1638_);
v_a_1687_ = lean_ctor_get(v___x_1686_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1686_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1689_ = v___x_1686_;
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_a_1687_);
lean_dec(v___x_1686_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_a_1687_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
else
{
lean_object* v_a_1695_; lean_object* v_bs_x27_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; uint8_t v___x_1699_; uint8_t v___x_1700_; size_t v___x_1701_; size_t v___x_1702_; lean_object* v___x_1703_; 
v_a_1695_ = lean_ctor_get(v___x_1686_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1686_, 1);
v_bs_x27_1696_ = lean_array_uset(v_bs_1638_, v_i_1637_, v___x_1648_);
v___x_1697_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1697_, 0, v_a_1659_);
v___x_1698_ = lean_unbox(v_a_1671_);
lean_dec(v_a_1671_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*1, v___x_1698_);
v___x_1699_ = lean_unbox(v_a_1683_);
lean_dec(v_a_1683_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*1 + 1, v___x_1699_);
v___x_1700_ = lean_unbox(v_a_1695_);
lean_dec(v_a_1695_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*1 + 2, v___x_1700_);
v___x_1701_ = ((size_t)1ULL);
v___x_1702_ = lean_usize_add(v_i_1637_, v___x_1701_);
v___x_1703_ = lean_array_uset(v_bs_x27_1696_, v_i_1637_, v___x_1697_);
v_i_1637_ = v___x_1702_;
v_bs_1638_ = v___x_1703_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_1638_);
goto v___jp_1639_;
}
}
v___jp_1639_:
{
lean_object* v___x_1640_; 
v___x_1640_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1));
return v___x_1640_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1705_, lean_object* v_i_1706_, lean_object* v_bs_1707_){
_start:
{
size_t v_sz_boxed_1708_; size_t v_i_boxed_1709_; lean_object* v_res_1710_; 
v_sz_boxed_1708_ = lean_unbox_usize(v_sz_1705_);
lean_dec(v_sz_1705_);
v_i_boxed_1709_ = lean_unbox_usize(v_i_1706_);
lean_dec(v_i_1706_);
v_res_1710_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_1708_, v_i_boxed_1709_, v_bs_1707_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(lean_object* v_x_1711_){
_start:
{
if (lean_obj_tag(v_x_1711_) == 4)
{
lean_object* v_elems_1712_; size_t v_sz_1713_; size_t v___x_1714_; lean_object* v___x_1715_; 
v_elems_1712_ = lean_ctor_get(v_x_1711_, 0);
lean_inc_ref(v_elems_1712_);
lean_dec_ref_known(v_x_1711_, 1);
v_sz_1713_ = lean_array_size(v_elems_1712_);
v___x_1714_ = ((size_t)0ULL);
v___x_1715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_1713_, v___x_1714_, v_elems_1712_);
return v___x_1715_;
}
else
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1716_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1717_ = lean_unsigned_to_nat(80u);
v___x_1718_ = l_Lean_Json_pretty(v_x_1711_, v___x_1717_);
v___x_1719_ = lean_string_append(v___x_1716_, v___x_1718_);
lean_dec_ref(v___x_1718_);
v___x_1720_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1721_ = lean_string_append(v___x_1719_, v___x_1720_);
v___x_1722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
return v___x_1722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object* v_j_1723_, lean_object* v_k_1724_){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1725_ = l_Lean_Json_getObjValD(v_j_1723_, v_k_1724_);
v___x_1726_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(v___x_1725_);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object* v_j_1727_, lean_object* v_k_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_j_1727_, v_k_1728_);
lean_dec_ref(v_k_1728_);
return v_res_1729_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1738_ = 1;
v___x_1739_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__4));
v___x_1740_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1739_, v___x_1738_);
return v___x_1740_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1742_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__6));
v___x_1743_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__5, &l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5);
v___x_1744_ = lean_string_append(v___x_1743_, v___x_1742_);
return v___x_1744_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1747_ = 1;
v___x_1748_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__8));
v___x_1749_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1748_, v___x_1747_);
return v___x_1749_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1750_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__9, &l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9);
v___x_1751_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1752_ = lean_string_append(v___x_1751_, v___x_1750_);
return v___x_1752_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1754_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1755_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__10, &l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10);
v___x_1756_ = lean_string_append(v___x_1755_, v___x_1754_);
return v___x_1756_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1760_ = 1;
v___x_1761_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__14));
v___x_1762_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1761_, v___x_1760_);
return v___x_1762_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1763_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__15, &l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15);
v___x_1764_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1765_ = lean_string_append(v___x_1764_, v___x_1763_);
return v___x_1765_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1766_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1767_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__16, &l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16);
v___x_1768_ = lean_string_append(v___x_1767_, v___x_1766_);
return v___x_1768_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1772_ = 1;
v___x_1773_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__19));
v___x_1774_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1773_, v___x_1772_);
return v___x_1774_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1775_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__20, &l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20);
v___x_1776_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1777_ = lean_string_append(v___x_1776_, v___x_1775_);
return v___x_1777_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1778_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1779_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__21, &l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21);
v___x_1780_ = lean_string_append(v___x_1779_, v___x_1778_);
return v___x_1780_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v___x_1784_ = 1;
v___x_1785_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__24));
v___x_1786_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1785_, v___x_1784_);
return v___x_1786_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1787_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__25, &l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25);
v___x_1788_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1789_ = lean_string_append(v___x_1788_, v___x_1787_);
return v___x_1789_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
v___x_1790_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1791_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__26, &l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26);
v___x_1792_ = lean_string_append(v___x_1791_, v___x_1790_);
return v___x_1792_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30(void){
_start:
{
uint8_t v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1796_ = 1;
v___x_1797_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__29));
v___x_1798_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1797_, v___x_1796_);
return v___x_1798_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1799_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__30, &l_Lean_Server_instFromJsonIlean_fromJson___closed__30_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30);
v___x_1800_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1801_ = lean_string_append(v___x_1800_, v___x_1799_);
return v___x_1801_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32(void){
_start:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1802_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1803_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__31, &l_Lean_Server_instFromJsonIlean_fromJson___closed__31_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31);
v___x_1804_ = lean_string_append(v___x_1803_, v___x_1802_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object* v_json_1805_){
_start:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
lean_inc(v_json_1805_);
v___x_1807_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_json_1805_, v___x_1806_);
if (lean_ptr_tag(v___x_1807_) == 0)
{
lean_object* v_a_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1817_; 
lean_dec(v_json_1805_);
v_a_1808_ = lean_ctor_get(v___x_1807_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v___x_1807_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1810_ = v___x_1807_;
v_isShared_1811_ = v_isSharedCheck_1817_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_a_1808_);
lean_dec(v___x_1807_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1817_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1815_; 
v___x_1812_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__12, &l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12);
v___x_1813_ = lean_string_append(v___x_1812_, v_a_1808_);
lean_dec(v_a_1808_);
if (v_isShared_1811_ == 0)
{
lean_ctor_set(v___x_1810_, 0, v___x_1813_);
v___x_1815_ = v___x_1810_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v___x_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
else
{
lean_object* v_a_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v_a_1818_ = lean_ctor_get(v___x_1807_, 0);
lean_inc(v_a_1818_);
lean_dec_ref_known(v___x_1807_, 1);
v___x_1819_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
lean_inc(v_json_1805_);
v___x_1820_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_json_1805_, v___x_1819_);
if (lean_ptr_tag(v___x_1820_) == 0)
{
lean_object* v_a_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1830_; 
lean_dec(v_a_1818_);
lean_dec(v_json_1805_);
v_a_1821_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1823_ = v___x_1820_;
v_isShared_1824_ = v_isSharedCheck_1830_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_a_1821_);
lean_dec(v___x_1820_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1830_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1828_; 
v___x_1825_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__17, &l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17);
v___x_1826_ = lean_string_append(v___x_1825_, v_a_1821_);
lean_dec(v_a_1821_);
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 0, v___x_1826_);
v___x_1828_ = v___x_1823_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1826_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
return v___x_1828_;
}
}
}
else
{
lean_object* v_a_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v_a_1831_ = lean_ctor_get(v___x_1820_, 0);
lean_inc(v_a_1831_);
lean_dec_ref_known(v___x_1820_, 1);
v___x_1832_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
lean_inc(v_json_1805_);
v___x_1833_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_json_1805_, v___x_1832_);
if (lean_ptr_tag(v___x_1833_) == 0)
{
lean_object* v_a_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1843_; 
lean_dec(v_a_1831_);
lean_dec(v_a_1818_);
lean_dec(v_json_1805_);
v_a_1834_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1836_ = v___x_1833_;
v_isShared_1837_ = v_isSharedCheck_1843_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_a_1834_);
lean_dec(v___x_1833_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1843_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1841_; 
v___x_1838_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__22, &l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22);
v___x_1839_ = lean_string_append(v___x_1838_, v_a_1834_);
lean_dec(v_a_1834_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 0, v___x_1839_);
v___x_1841_ = v___x_1836_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v___x_1839_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
else
{
lean_object* v_a_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v_a_1844_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1833_, 1);
v___x_1845_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
lean_inc(v_json_1805_);
v___x_1846_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_json_1805_, v___x_1845_);
if (lean_ptr_tag(v___x_1846_) == 0)
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1856_; 
lean_dec(v_a_1844_);
lean_dec(v_a_1831_);
lean_dec(v_a_1818_);
lean_dec(v_json_1805_);
v_a_1847_ = lean_ctor_get(v___x_1846_, 0);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1846_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1849_ = v___x_1846_;
v_isShared_1850_ = v_isSharedCheck_1856_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1846_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1856_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1854_; 
v___x_1851_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__27, &l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27);
v___x_1852_ = lean_string_append(v___x_1851_, v_a_1847_);
lean_dec(v_a_1847_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 0, v___x_1852_);
v___x_1854_ = v___x_1849_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v___x_1852_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
return v___x_1854_;
}
}
}
else
{
lean_object* v_a_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
v_a_1857_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1857_);
lean_dec_ref_known(v___x_1846_, 1);
v___x_1858_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
v___x_1859_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(v_json_1805_, v___x_1858_);
if (lean_ptr_tag(v___x_1859_) == 0)
{
lean_object* v_a_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1869_; 
lean_dec(v_a_1857_);
lean_dec(v_a_1844_);
lean_dec(v_a_1831_);
lean_dec(v_a_1818_);
v_a_1860_ = lean_ctor_get(v___x_1859_, 0);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1869_ == 0)
{
v___x_1862_ = v___x_1859_;
v_isShared_1863_ = v_isSharedCheck_1869_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_a_1860_);
lean_dec(v___x_1859_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1869_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1867_; 
v___x_1864_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__32, &l_Lean_Server_instFromJsonIlean_fromJson___closed__32_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32);
v___x_1865_ = lean_string_append(v___x_1864_, v_a_1860_);
lean_dec(v_a_1860_);
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 0, v___x_1865_);
v___x_1867_ = v___x_1862_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v___x_1865_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
else
{
lean_object* v_a_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1878_; 
v_a_1870_ = lean_ctor_get(v___x_1859_, 0);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1872_ = v___x_1859_;
v_isShared_1873_ = v_isSharedCheck_1878_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_a_1870_);
lean_dec(v___x_1859_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1878_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1874_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1874_, 0, v_a_1818_);
lean_ctor_set(v___x_1874_, 1, v_a_1831_);
lean_ctor_set(v___x_1874_, 2, v_a_1844_);
lean_ctor_set(v___x_1874_, 3, v_a_1857_);
lean_ctor_set(v___x_1874_, 4, v_a_1870_);
if (v_isShared_1873_ == 0)
{
lean_ctor_set(v___x_1872_, 0, v___x_1874_);
v___x_1876_ = v___x_1872_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v___x_1874_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(lean_object* v_upperBound_1879_, lean_object* v_a_1880_, lean_object* v_inst_1881_, lean_object* v_R_1882_, lean_object* v_a_1883_, lean_object* v_b_1884_, lean_object* v_c_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1879_, v_a_1880_, v_a_1883_, v_b_1884_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___boxed(lean_object* v_upperBound_1887_, lean_object* v_a_1888_, lean_object* v_inst_1889_, lean_object* v_R_1890_, lean_object* v_a_1891_, lean_object* v_b_1892_, lean_object* v_c_1893_){
_start:
{
lean_object* v_res_1894_; 
v_res_1894_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(v_upperBound_1887_, v_a_1888_, v_inst_1889_, v_R_1890_, v_a_1891_, v_b_1892_, v_c_1893_);
lean_dec_ref(v_a_1888_);
lean_dec(v_upperBound_1887_);
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(size_t v_sz_1897_, size_t v_i_1898_, lean_object* v_bs_1899_){
_start:
{
uint8_t v___x_1900_; 
v___x_1900_ = lean_usize_dec_lt(v_i_1898_, v_sz_1897_);
if (v___x_1900_ == 0)
{
return v_bs_1899_;
}
else
{
lean_object* v_v_1901_; lean_object* v_module_1902_; uint8_t v_isPrivate_1903_; uint8_t v_isAll_1904_; uint8_t v_isMeta_1905_; lean_object* v___x_1906_; lean_object* v_bs_x27_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; size_t v___x_1919_; size_t v___x_1920_; lean_object* v___x_1921_; 
v_v_1901_ = lean_array_uget_borrowed(v_bs_1899_, v_i_1898_);
v_module_1902_ = lean_ctor_get(v_v_1901_, 0);
lean_inc_ref(v_module_1902_);
v_isPrivate_1903_ = lean_ctor_get_uint8(v_v_1901_, sizeof(void*)*1);
v_isAll_1904_ = lean_ctor_get_uint8(v_v_1901_, sizeof(void*)*1 + 1);
v_isMeta_1905_ = lean_ctor_get_uint8(v_v_1901_, sizeof(void*)*1 + 2);
v___x_1906_ = lean_unsigned_to_nat(0u);
v_bs_x27_1907_ = lean_array_uset(v_bs_1899_, v_i_1898_, v___x_1906_);
v___x_1908_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1908_, 0, v_module_1902_);
v___x_1909_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1909_, 0, v_isPrivate_1903_);
v___x_1910_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1910_, 0, v_isAll_1904_);
v___x_1911_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1911_, 0, v_isMeta_1905_);
v___x_1912_ = lean_unsigned_to_nat(4u);
v___x_1913_ = lean_mk_empty_array_with_capacity(v___x_1912_);
v___x_1914_ = lean_array_push(v___x_1913_, v___x_1908_);
v___x_1915_ = lean_array_push(v___x_1914_, v___x_1909_);
v___x_1916_ = lean_array_push(v___x_1915_, v___x_1910_);
v___x_1917_ = lean_array_push(v___x_1916_, v___x_1911_);
v___x_1918_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
v___x_1919_ = ((size_t)1ULL);
v___x_1920_ = lean_usize_add(v_i_1898_, v___x_1919_);
v___x_1921_ = lean_array_uset(v_bs_x27_1907_, v_i_1898_, v___x_1918_);
v_i_1898_ = v___x_1920_;
v_bs_1899_ = v___x_1921_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6___boxed(lean_object* v_sz_1923_, lean_object* v_i_1924_, lean_object* v_bs_1925_){
_start:
{
size_t v_sz_boxed_1926_; size_t v_i_boxed_1927_; lean_object* v_res_1928_; 
v_sz_boxed_1926_ = lean_unbox_usize(v_sz_1923_);
lean_dec(v_sz_1923_);
v_i_boxed_1927_ = lean_unbox_usize(v_i_1924_);
lean_dec(v_i_1924_);
v_res_1928_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_boxed_1926_, v_i_boxed_1927_, v_bs_1925_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(lean_object* v_a_1929_){
_start:
{
size_t v_sz_1930_; size_t v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v_sz_1930_ = lean_array_size(v_a_1929_);
v___x_1931_ = ((size_t)0ULL);
v___x_1932_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_1930_, v___x_1931_, v_a_1929_);
v___x_1933_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1932_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(lean_object* v_a_1934_, lean_object* v_a_1935_){
_start:
{
if (!lean_is_scalar(v_a_1934_))
{
lean_object* v_head_1937_; lean_object* v_snd_1938_; lean_object* v_tail_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1991_; 
v_head_1937_ = lean_ctor_get(v_a_1934_, 0);
lean_inc(v_head_1937_);
v_snd_1938_ = lean_ctor_get(v_head_1937_, 1);
lean_inc(v_snd_1938_);
v_tail_1939_ = lean_ctor_get(v_a_1934_, 1);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_a_1934_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; 
v_unused_1992_ = lean_ctor_get(v_a_1934_, 0);
lean_dec(v_unused_1992_);
v___x_1941_ = v_a_1934_;
v_isShared_1942_ = v_isSharedCheck_1991_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_tail_1939_);
lean_dec(v_a_1934_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1991_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v_fst_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1989_; 
v_fst_1943_ = lean_ctor_get(v_head_1937_, 0);
v_isSharedCheck_1989_ = !lean_is_exclusive(v_head_1937_);
if (v_isSharedCheck_1989_ == 0)
{
lean_object* v_unused_1990_; 
v_unused_1990_ = lean_ctor_get(v_head_1937_, 1);
lean_dec(v_unused_1990_);
v___x_1945_ = v_head_1937_;
v_isShared_1946_ = v_isSharedCheck_1989_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_fst_1943_);
lean_dec(v_head_1937_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1989_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v_rangeStartPosLine_1947_; lean_object* v_rangeStartPosCharacter_1948_; lean_object* v_rangeEndPosLine_1949_; lean_object* v_rangeEndPosCharacter_1950_; lean_object* v_selectionRangeStartPosLine_1951_; lean_object* v_selectionRangeStartPosCharacter_1952_; lean_object* v_selectionRangeEndPosLine_1953_; lean_object* v_selectionRangeEndPosCharacter_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1983_; 
v_rangeStartPosLine_1947_ = lean_ctor_get(v_snd_1938_, 0);
lean_inc(v_rangeStartPosLine_1947_);
v_rangeStartPosCharacter_1948_ = lean_ctor_get(v_snd_1938_, 1);
lean_inc(v_rangeStartPosCharacter_1948_);
v_rangeEndPosLine_1949_ = lean_ctor_get(v_snd_1938_, 2);
lean_inc(v_rangeEndPosLine_1949_);
v_rangeEndPosCharacter_1950_ = lean_ctor_get(v_snd_1938_, 3);
lean_inc(v_rangeEndPosCharacter_1950_);
v_selectionRangeStartPosLine_1951_ = lean_ctor_get(v_snd_1938_, 4);
lean_inc(v_selectionRangeStartPosLine_1951_);
v_selectionRangeStartPosCharacter_1952_ = lean_ctor_get(v_snd_1938_, 5);
lean_inc(v_selectionRangeStartPosCharacter_1952_);
v_selectionRangeEndPosLine_1953_ = lean_ctor_get(v_snd_1938_, 6);
lean_inc(v_selectionRangeEndPosLine_1953_);
v_selectionRangeEndPosCharacter_1954_ = lean_ctor_get(v_snd_1938_, 7);
lean_inc(v_selectionRangeEndPosCharacter_1954_);
lean_dec(v_snd_1938_);
v___x_1955_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_1947_);
v___x_1956_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1955_);
v___x_1957_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_1948_);
v___x_1958_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
v___x_1959_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_1949_);
v___x_1960_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_1950_);
v___x_1962_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
v___x_1963_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_1951_);
v___x_1964_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
v___x_1965_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_1952_);
v___x_1966_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
v___x_1967_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_1953_);
v___x_1968_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
v___x_1969_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_1954_);
v___x_1970_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = lean_unsigned_to_nat(8u);
v___x_1972_ = lean_mk_empty_array_with_capacity(v___x_1971_);
v___x_1973_ = lean_array_push(v___x_1972_, v___x_1956_);
v___x_1974_ = lean_array_push(v___x_1973_, v___x_1958_);
v___x_1975_ = lean_array_push(v___x_1974_, v___x_1960_);
v___x_1976_ = lean_array_push(v___x_1975_, v___x_1962_);
v___x_1977_ = lean_array_push(v___x_1976_, v___x_1964_);
v___x_1978_ = lean_array_push(v___x_1977_, v___x_1966_);
v___x_1979_ = lean_array_push(v___x_1978_, v___x_1968_);
v___x_1980_ = lean_array_push(v___x_1979_, v___x_1970_);
v___x_1981_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 1, v___x_1981_);
v___x_1983_ = v___x_1945_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v_fst_1943_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v___x_1981_);
v___x_1983_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
lean_object* v___x_1985_; 
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 1, v_a_1935_);
lean_ctor_set(v___x_1941_, 0, v___x_1983_);
v___x_1985_ = v___x_1941_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v_a_1935_);
v___x_1985_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
v_a_1934_ = v_tail_1939_;
v_a_1935_ = v___x_1985_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_1936_; 
v___x_1936_ = l_List_reverse___redArg(v_a_1935_);
return v___x_1936_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(lean_object* v_init_1993_, lean_object* v_x_1994_){
_start:
{
if (!lean_is_scalar(v_x_1994_))
{
lean_object* v_k_1995_; lean_object* v_v_1996_; lean_object* v_l_1997_; lean_object* v_r_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v_k_1995_ = lean_ctor_get(v_x_1994_, 1);
v_v_1996_ = lean_ctor_get(v_x_1994_, 2);
v_l_1997_ = lean_ctor_get(v_x_1994_, 3);
v_r_1998_ = lean_ctor_get(v_x_1994_, 4);
v___x_1999_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_1993_, v_r_1998_);
lean_inc(v_v_1996_);
lean_inc(v_k_1995_);
v___x_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2000_, 0, v_k_1995_);
lean_ctor_set(v___x_2000_, 1, v_v_1996_);
v___x_2001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
lean_ctor_set(v___x_2001_, 1, v___x_1999_);
v_init_1993_ = v___x_2001_;
v_x_1994_ = v_l_1997_;
goto _start;
}
else
{
return v_init_1993_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5___boxed(lean_object* v_init_2003_, lean_object* v_x_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_2003_, v_x_2004_);
lean_dec(v_x_2004_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(lean_object* v_a_2006_, lean_object* v_a_2007_){
_start:
{
if (!lean_is_scalar(v_a_2006_))
{
lean_object* v_head_2009_; lean_object* v_tail_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2020_; 
v_head_2009_ = lean_ctor_get(v_a_2006_, 0);
v_tail_2010_ = lean_ctor_get(v_a_2006_, 1);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_a_2006_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_2012_ = v_a_2006_;
v_isShared_2013_ = v_isSharedCheck_2020_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_tail_2010_);
lean_inc(v_head_2009_);
lean_dec(v_a_2006_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2020_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2017_; 
v___x_2014_ = l_Lean_JsonNumber_fromNat(v_head_2009_);
v___x_2015_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 1, v_a_2007_);
lean_ctor_set(v___x_2012_, 0, v___x_2015_);
v___x_2017_ = v___x_2012_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v_a_2007_);
v___x_2017_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
v_a_2006_ = v_tail_2010_;
v_a_2007_ = v___x_2017_;
goto _start;
}
}
}
else
{
lean_object* v___x_2008_; 
v___x_2008_ = l_List_reverse___redArg(v_a_2007_);
return v___x_2008_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(size_t v_sz_2021_, size_t v_i_2022_, lean_object* v_bs_2023_){
_start:
{
uint8_t v___x_2024_; 
v___x_2024_ = lean_usize_dec_lt(v_i_2022_, v_sz_2021_);
if (v___x_2024_ == 0)
{
return v_bs_2023_;
}
else
{
lean_object* v_v_2025_; lean_object* v___x_2026_; lean_object* v_bs_x27_2027_; size_t v___x_2028_; size_t v___x_2029_; lean_object* v___x_2030_; 
v_v_2025_ = lean_array_uget(v_bs_2023_, v_i_2022_);
v___x_2026_ = lean_unsigned_to_nat(0u);
v_bs_x27_2027_ = lean_array_uset(v_bs_2023_, v_i_2022_, v___x_2026_);
v___x_2028_ = ((size_t)1ULL);
v___x_2029_ = lean_usize_add(v_i_2022_, v___x_2028_);
v___x_2030_ = lean_array_uset(v_bs_x27_2027_, v_i_2022_, v_v_2025_);
v_i_2022_ = v___x_2029_;
v_bs_2023_ = v___x_2030_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10___boxed(lean_object* v_sz_2032_, lean_object* v_i_2033_, lean_object* v_bs_2034_){
_start:
{
size_t v_sz_boxed_2035_; size_t v_i_boxed_2036_; lean_object* v_res_2037_; 
v_sz_boxed_2035_ = lean_unbox_usize(v_sz_2032_);
lean_dec(v_sz_2032_);
v_i_boxed_2036_ = lean_unbox_usize(v_i_2033_);
lean_dec(v_i_2033_);
v_res_2037_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_boxed_2035_, v_i_boxed_2036_, v_bs_2034_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(lean_object* v_a_2038_){
_start:
{
size_t v_sz_2039_; size_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v_sz_2039_ = lean_array_size(v_a_2038_);
v___x_2040_ = ((size_t)0ULL);
v___x_2041_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_2039_, v___x_2040_, v_a_2038_);
v___x_2042_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(lean_object* v_a_2043_){
_start:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = lean_array_mk(v_a_2043_);
v___x_2045_ = l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(v___x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(lean_object* v_x_2046_){
_start:
{
if (!lean_is_scalar(v_x_2046_))
{
lean_object* v_val_2048_; lean_object* v___x_2049_; 
v_val_2048_ = lean_ctor_get(v_x_2046_, 0);
lean_inc(v_val_2048_);
lean_dec_ref_known(v_x_2046_, 1);
v___x_2049_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_val_2048_);
return v___x_2049_;
}
else
{
lean_object* v___x_2047_; 
v___x_2047_ = lean_box(0);
return v___x_2047_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(size_t v_sz_2050_, size_t v_i_2051_, lean_object* v_bs_2052_){
_start:
{
uint8_t v___x_2053_; 
v___x_2053_ = lean_usize_dec_lt(v_i_2051_, v_sz_2050_);
if (v___x_2053_ == 0)
{
return v_bs_2052_;
}
else
{
lean_object* v_v_2054_; lean_object* v_startPosLine_2055_; lean_object* v_startPosCharacter_2056_; lean_object* v_endPosLine_2057_; lean_object* v_endPosCharacter_2058_; lean_object* v___x_2059_; lean_object* v_bs_x27_2060_; lean_object* v___y_2062_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v_range_2072_; lean_object* v___x_2073_; 
v_v_2054_ = lean_array_uget(v_bs_2052_, v_i_2051_);
v_startPosLine_2055_ = lean_ctor_get(v_v_2054_, 0);
v_startPosCharacter_2056_ = lean_ctor_get(v_v_2054_, 1);
v_endPosLine_2057_ = lean_ctor_get(v_v_2054_, 2);
v_endPosCharacter_2058_ = lean_ctor_get(v_v_2054_, 3);
v___x_2059_ = lean_unsigned_to_nat(0u);
v_bs_x27_2060_ = lean_array_uset(v_bs_2052_, v_i_2051_, v___x_2059_);
v___x_2067_ = lean_box(0);
lean_inc(v_endPosCharacter_2058_);
v___x_2068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2068_, 0, v_endPosCharacter_2058_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
lean_inc(v_endPosLine_2057_);
v___x_2069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2069_, 0, v_endPosLine_2057_);
lean_ctor_set(v___x_2069_, 1, v___x_2068_);
lean_inc(v_startPosCharacter_2056_);
v___x_2070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_startPosCharacter_2056_);
lean_ctor_set(v___x_2070_, 1, v___x_2069_);
lean_inc(v_startPosLine_2055_);
v___x_2071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2071_, 0, v_startPosLine_2055_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
v_range_2072_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_2071_, v___x_2067_);
v___x_2073_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_v_2054_);
lean_dec(v_v_2054_);
if (!lean_is_scalar(v___x_2073_))
{
lean_object* v_val_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2084_; 
v_val_2075_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2084_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2077_ = v___x_2073_;
v_isShared_2078_ = v_isSharedCheck_2084_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_val_2075_);
lean_dec(v___x_2073_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2084_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v___x_2080_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set_tag(v___x_2077_, 3);
v___x_2080_ = v___x_2077_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_val_2075_);
v___x_2080_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2081_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2080_);
lean_ctor_set(v___x_2081_, 1, v___x_2067_);
v___x_2082_ = l_List_appendTR___redArg(v_range_2072_, v___x_2081_);
v___y_2062_ = v___x_2082_;
goto v___jp_2061_;
}
}
}
else
{
lean_object* v___x_2074_; 
v___x_2074_ = l_List_appendTR___redArg(v_range_2072_, v___x_2067_);
v___y_2062_ = v___x_2074_;
goto v___jp_2061_;
}
v___jp_2061_:
{
size_t v___x_2063_; size_t v___x_2064_; lean_object* v___x_2065_; 
v___x_2063_ = ((size_t)1ULL);
v___x_2064_ = lean_usize_add(v_i_2051_, v___x_2063_);
v___x_2065_ = lean_array_uset(v_bs_x27_2060_, v_i_2051_, v___y_2062_);
v_i_2051_ = v___x_2064_;
v_bs_2052_ = v___x_2065_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2___boxed(lean_object* v_sz_2085_, lean_object* v_i_2086_, lean_object* v_bs_2087_){
_start:
{
size_t v_sz_boxed_2088_; size_t v_i_boxed_2089_; lean_object* v_res_2090_; 
v_sz_boxed_2088_ = lean_unbox_usize(v_sz_2085_);
lean_dec(v_sz_2085_);
v_i_boxed_2089_ = lean_unbox_usize(v_i_2086_);
lean_dec(v_i_2086_);
v_res_2090_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_boxed_2088_, v_i_boxed_2089_, v_bs_2087_);
return v_res_2090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(size_t v_sz_2091_, size_t v_i_2092_, lean_object* v_bs_2093_){
_start:
{
uint8_t v___x_2094_; 
v___x_2094_ = lean_usize_dec_lt(v_i_2092_, v_sz_2091_);
if (v___x_2094_ == 0)
{
return v_bs_2093_;
}
else
{
lean_object* v_v_2095_; lean_object* v___x_2096_; lean_object* v_bs_x27_2097_; lean_object* v___x_2098_; size_t v___x_2099_; size_t v___x_2100_; lean_object* v___x_2101_; 
v_v_2095_ = lean_array_uget(v_bs_2093_, v_i_2092_);
v___x_2096_ = lean_unsigned_to_nat(0u);
v_bs_x27_2097_ = lean_array_uset(v_bs_2093_, v_i_2092_, v___x_2096_);
v___x_2098_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_v_2095_);
v___x_2099_ = ((size_t)1ULL);
v___x_2100_ = lean_usize_add(v_i_2092_, v___x_2099_);
v___x_2101_ = lean_array_uset(v_bs_x27_2097_, v_i_2092_, v___x_2098_);
v_i_2092_ = v___x_2100_;
v_bs_2093_ = v___x_2101_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4___boxed(lean_object* v_sz_2103_, lean_object* v_i_2104_, lean_object* v_bs_2105_){
_start:
{
size_t v_sz_boxed_2106_; size_t v_i_boxed_2107_; lean_object* v_res_2108_; 
v_sz_boxed_2106_ = lean_unbox_usize(v_sz_2103_);
lean_dec(v_sz_2103_);
v_i_boxed_2107_ = lean_unbox_usize(v_i_2104_);
lean_dec(v_i_2104_);
v_res_2108_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_boxed_2106_, v_i_boxed_2107_, v_bs_2105_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(lean_object* v_a_2109_){
_start:
{
size_t v_sz_2110_; size_t v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v_sz_2110_ = lean_array_size(v_a_2109_);
v___x_2111_ = ((size_t)0ULL);
v___x_2112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_2110_, v___x_2111_, v_a_2109_);
v___x_2113_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2112_);
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(lean_object* v_init_2114_, lean_object* v_x_2115_){
_start:
{
if (!lean_is_scalar(v_x_2115_))
{
lean_object* v_k_2116_; lean_object* v_v_2117_; lean_object* v_l_2118_; lean_object* v_r_2119_; lean_object* v___x_2120_; lean_object* v_a_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2181_; 
v_k_2116_ = lean_ctor_get(v_x_2115_, 1);
lean_inc(v_k_2116_);
v_v_2117_ = lean_ctor_get(v_x_2115_, 2);
lean_inc(v_v_2117_);
v_l_2118_ = lean_ctor_get(v_x_2115_, 3);
lean_inc(v_l_2118_);
v_r_2119_ = lean_ctor_get(v_x_2115_, 4);
lean_inc(v_r_2119_);
lean_dec_ref_known(v_x_2115_, 5);
v___x_2120_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_init_2114_, v_l_2118_);
v_a_2121_ = lean_ctor_get(v___x_2120_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2120_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2123_ = v___x_2120_;
v_isShared_2124_ = v_isSharedCheck_2181_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_a_2121_);
lean_dec(v___x_2120_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2181_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v_definition_x3f_2125_; lean_object* v_usages_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2180_; 
v_definition_x3f_2125_ = lean_ctor_get(v_v_2117_, 0);
v_usages_2126_ = lean_ctor_get(v_v_2117_, 1);
v_isSharedCheck_2180_ = !lean_is_exclusive(v_v_2117_);
if (v_isSharedCheck_2180_ == 0)
{
v___x_2128_ = v_v_2117_;
v_isShared_2129_ = v_isSharedCheck_2180_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_usages_2126_);
lean_inc(v_definition_x3f_2125_);
lean_dec(v_v_2117_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2180_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___y_2134_; lean_object* v___y_2152_; 
v___x_2130_ = l_Lean_Lsp_RefIdent_toJson(v_k_2116_);
lean_dec(v_k_2116_);
v___x_2131_ = lean_array_push(v_a_2121_, v___x_2130_);
v___x_2132_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
if (!lean_is_scalar(v_definition_x3f_2125_))
{
lean_object* v_val_2157_; lean_object* v_startPosLine_2158_; lean_object* v_startPosCharacter_2159_; lean_object* v_endPosLine_2160_; lean_object* v_endPosCharacter_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v_range_2167_; lean_object* v___x_2168_; 
v_val_2157_ = lean_ctor_get(v_definition_x3f_2125_, 0);
lean_inc(v_val_2157_);
lean_dec_ref_known(v_definition_x3f_2125_, 1);
v_startPosLine_2158_ = lean_ctor_get(v_val_2157_, 0);
v_startPosCharacter_2159_ = lean_ctor_get(v_val_2157_, 1);
v_endPosLine_2160_ = lean_ctor_get(v_val_2157_, 2);
v_endPosCharacter_2161_ = lean_ctor_get(v_val_2157_, 3);
v___x_2162_ = lean_box(0);
lean_inc(v_endPosCharacter_2161_);
v___x_2163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2163_, 0, v_endPosCharacter_2161_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
lean_inc(v_endPosLine_2160_);
v___x_2164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2164_, 0, v_endPosLine_2160_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
lean_inc(v_startPosCharacter_2159_);
v___x_2165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2165_, 0, v_startPosCharacter_2159_);
lean_ctor_set(v___x_2165_, 1, v___x_2164_);
lean_inc(v_startPosLine_2158_);
v___x_2166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2166_, 0, v_startPosLine_2158_);
lean_ctor_set(v___x_2166_, 1, v___x_2165_);
v_range_2167_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_2166_, v___x_2162_);
v___x_2168_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_2157_);
lean_dec(v_val_2157_);
if (!lean_is_scalar(v___x_2168_))
{
lean_object* v_val_2170_; lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2179_; 
v_val_2170_ = lean_ctor_get(v___x_2168_, 0);
v_isSharedCheck_2179_ = !lean_is_exclusive(v___x_2168_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2172_ = v___x_2168_;
v_isShared_2173_ = v_isSharedCheck_2179_;
goto v_resetjp_2171_;
}
else
{
lean_inc(v_val_2170_);
lean_dec(v___x_2168_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2179_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
lean_object* v___x_2175_; 
if (v_isShared_2173_ == 0)
{
lean_ctor_set_tag(v___x_2172_, 3);
v___x_2175_ = v___x_2172_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_val_2170_);
v___x_2175_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2175_);
lean_ctor_set(v___x_2176_, 1, v___x_2162_);
v___x_2177_ = l_List_appendTR___redArg(v_range_2167_, v___x_2176_);
v___y_2152_ = v___x_2177_;
goto v___jp_2151_;
}
}
}
else
{
lean_object* v___x_2169_; 
v___x_2169_ = l_List_appendTR___redArg(v_range_2167_, v___x_2162_);
v___y_2152_ = v___x_2169_;
goto v___jp_2151_;
}
}
else
{
lean_object* v___x_2156_; 
lean_del_object(v___x_2123_);
v___x_2156_ = lean_box(0);
v___y_2134_ = v___x_2156_;
goto v___jp_2133_;
}
v___jp_2133_:
{
lean_object* v___x_2135_; lean_object* v___x_2137_; 
v___x_2135_ = l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(v___y_2134_);
if (v_isShared_2129_ == 0)
{
lean_ctor_set(v___x_2128_, 1, v___x_2135_);
lean_ctor_set(v___x_2128_, 0, v___x_2132_);
v___x_2137_ = v___x_2128_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2132_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v___x_2135_);
v___x_2137_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
lean_object* v___x_2138_; size_t v_sz_2139_; size_t v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2138_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
v_sz_2139_ = lean_array_size(v_usages_2126_);
v___x_2140_ = ((size_t)0ULL);
v___x_2141_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_2139_, v___x_2140_, v_usages_2126_);
v___x_2142_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(v___x_2141_);
v___x_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2138_);
lean_ctor_set(v___x_2143_, 1, v___x_2142_);
v___x_2144_ = lean_box(0);
v___x_2145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2143_);
lean_ctor_set(v___x_2145_, 1, v___x_2144_);
v___x_2146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2137_);
lean_ctor_set(v___x_2146_, 1, v___x_2145_);
v___x_2147_ = l_Lean_Json_mkObj(v___x_2146_);
lean_dec_ref_known(v___x_2146_, 2);
v___x_2148_ = lean_array_push(v___x_2131_, v___x_2147_);
v_init_2114_ = v___x_2148_;
v_x_2115_ = v_r_2119_;
goto _start;
}
}
v___jp_2151_:
{
lean_object* v___x_2154_; 
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 0, v___y_2152_);
v___x_2154_ = v___x_2123_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___y_2152_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
v___y_2134_ = v___x_2154_;
goto v___jp_2133_;
}
}
}
}
}
else
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2182_, 0, v_init_2114_);
return v___x_2182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
if (!lean_is_scalar(v_a_2183_))
{
lean_object* v_head_2186_; lean_object* v_tail_2187_; lean_object* v___x_2188_; 
v_head_2186_ = lean_ctor_get(v_a_2183_, 0);
lean_inc(v_head_2186_);
v_tail_2187_ = lean_ctor_get(v_a_2183_, 1);
lean_inc(v_tail_2187_);
lean_dec_ref_known(v_a_2183_, 2);
v___x_2188_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2184_, v_head_2186_);
v_a_2183_ = v_tail_2187_;
v_a_2184_ = v___x_2188_;
goto _start;
}
else
{
lean_object* v___x_2185_; 
v___x_2185_ = lean_array_to_list(v_a_2184_);
return v___x_2185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object* v_x_2194_){
_start:
{
lean_object* v_version_2195_; lean_object* v_module_2196_; lean_object* v_directImports_2197_; lean_object* v_references_2198_; lean_object* v_decls_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; uint8_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___y_2218_; lean_object* v_a_2235_; lean_object* v___x_2236_; lean_object* v_a_2237_; lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2244_; 
v_version_2195_ = lean_ctor_get(v_x_2194_, 0);
lean_inc(v_version_2195_);
v_module_2196_ = lean_ctor_get(v_x_2194_, 1);
lean_inc(v_module_2196_);
v_directImports_2197_ = lean_ctor_get(v_x_2194_, 2);
lean_inc_ref(v_directImports_2197_);
v_references_2198_ = lean_ctor_get(v_x_2194_, 3);
lean_inc(v_references_2198_);
v_decls_2199_ = lean_ctor_get(v_x_2194_, 4);
lean_inc(v_decls_2199_);
lean_dec_ref(v_x_2194_);
v___x_2200_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
v___x_2201_ = l_Lean_JsonNumber_fromNat(v_version_2195_);
v___x_2202_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2201_);
v___x_2203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2200_);
lean_ctor_set(v___x_2203_, 1, v___x_2202_);
v___x_2204_ = lean_box(0);
v___x_2205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2203_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
v___x_2206_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
v___x_2207_ = 1;
v___x_2208_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_2196_, v___x_2207_);
v___x_2209_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2208_);
v___x_2210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2206_);
lean_ctor_set(v___x_2210_, 1, v___x_2209_);
v___x_2211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2210_);
lean_ctor_set(v___x_2211_, 1, v___x_2204_);
v___x_2212_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
v___x_2213_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(v_directImports_2197_);
v___x_2214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2214_, 0, v___x_2212_);
lean_ctor_set(v___x_2214_, 1, v___x_2213_);
v___x_2215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
lean_ctor_set(v___x_2215_, 1, v___x_2204_);
v___x_2216_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
v_a_2235_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__1));
v___x_2236_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_a_2235_, v_references_2198_);
v_a_2237_ = lean_ctor_get(v___x_2236_, 0);
v_isSharedCheck_2244_ = !lean_is_exclusive(v___x_2236_);
if (v_isSharedCheck_2244_ == 0)
{
v___x_2239_ = v___x_2236_;
v_isShared_2240_ = v_isSharedCheck_2244_;
goto v_resetjp_2238_;
}
else
{
lean_inc(v_a_2237_);
lean_dec(v___x_2236_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2244_;
goto v_resetjp_2238_;
}
v___jp_2217_:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2216_);
lean_ctor_set(v___x_2219_, 1, v___y_2218_);
v___x_2220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2220_, 0, v___x_2219_);
lean_ctor_set(v___x_2220_, 1, v___x_2204_);
v___x_2221_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
v___x_2222_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v___x_2204_, v_decls_2199_);
lean_dec(v_decls_2199_);
v___x_2223_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(v___x_2222_, v___x_2204_);
v___x_2224_ = l_Lean_Json_mkObj(v___x_2223_);
lean_dec(v___x_2223_);
v___x_2225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2225_, 0, v___x_2221_);
lean_ctor_set(v___x_2225_, 1, v___x_2224_);
v___x_2226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2225_);
lean_ctor_set(v___x_2226_, 1, v___x_2204_);
v___x_2227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2226_);
lean_ctor_set(v___x_2227_, 1, v___x_2204_);
v___x_2228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2220_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v___x_2229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2215_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v___x_2230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2211_);
lean_ctor_set(v___x_2230_, 1, v___x_2229_);
v___x_2231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2205_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
v___x_2232_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__0));
v___x_2233_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(v___x_2231_, v___x_2232_);
v___x_2234_ = l_Lean_Json_mkObj(v___x_2233_);
lean_dec(v___x_2233_);
return v___x_2234_;
}
v_resetjp_2238_:
{
lean_object* v___x_2242_; 
if (v_isShared_2240_ == 0)
{
lean_ctor_set_tag(v___x_2239_, 4);
v___x_2242_ = v___x_2239_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v_a_2237_);
v___x_2242_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
v___y_2218_ = v___x_2242_;
goto v___jp_2217_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object* v_compactedIleanPath_2251_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2253_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_2254_ = lean_compacted_region_read(v_compactedIleanPath_2251_, v___x_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object* v_compactedIleanPath_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(v_compactedIleanPath_2255_);
lean_dec_ref(v_compactedIleanPath_2255_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object* v_ileanPath_2263_){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2265_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v_ileanPath_2263_);
v___x_2266_ = l_System_FilePath_extension(v_ileanPath_2263_);
v___x_2267_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__1));
v___x_2268_ = l_Option_instDecidableEq___redArg(v___x_2265_, v___x_2266_, v___x_2267_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2269_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__2));
v___x_2270_ = lean_string_append(v___x_2269_, v_ileanPath_2263_);
lean_dec_ref(v_ileanPath_2263_);
v___x_2271_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__3));
v___x_2272_ = lean_string_append(v___x_2270_, v___x_2271_);
v___x_2273_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2272_);
v___x_2274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
return v___x_2274_;
}
else
{
lean_object* v___x_2275_; lean_object* v_compactedIleanPath_2276_; lean_object* v___x_2277_; 
v___x_2275_ = ((lean_object*)(l_Lean_Server_Ilean_compactedExt___closed__0));
lean_inc_ref(v_ileanPath_2263_);
v_compactedIleanPath_2276_ = l_System_FilePath_withExtension(v_ileanPath_2263_, v___x_2275_);
v___x_2277_ = lean_io_metadata(v_compactedIleanPath_2276_);
if (lean_ptr_tag(v___x_2277_) == 0)
{
lean_object* v_a_2278_; lean_object* v_modified_2279_; lean_object* v___x_2280_; 
v_a_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_a_2278_);
lean_dec_ref_known(v___x_2277_, 1);
v_modified_2279_ = lean_ctor_get(v_a_2278_, 1);
lean_inc_ref(v_modified_2279_);
lean_dec(v_a_2278_);
v___x_2280_ = lean_io_metadata(v_ileanPath_2263_);
lean_dec_ref(v_ileanPath_2263_);
if (lean_ptr_tag(v___x_2280_) == 0)
{
lean_object* v_a_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2312_; 
v_a_2281_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2283_ = v___x_2280_;
v_isShared_2284_ = v_isSharedCheck_2312_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_a_2281_);
lean_dec(v___x_2280_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2312_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v_modified_2306_; uint8_t v___x_2307_; 
v_modified_2306_ = lean_ctor_get(v_a_2281_, 1);
lean_inc_ref(v_modified_2306_);
lean_dec(v_a_2281_);
v___x_2307_ = l_IO_FS_instOrdSystemTime_ord(v_modified_2279_, v_modified_2306_);
lean_dec_ref(v_modified_2306_);
lean_dec_ref(v_modified_2279_);
if (v___x_2307_ == 0)
{
lean_object* v___x_2308_; lean_object* v___x_2310_; 
lean_dec_ref(v_compactedIleanPath_2276_);
v___x_2308_ = lean_box(0);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 0, v___x_2308_);
v___x_2310_ = v___x_2283_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2308_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
else
{
lean_del_object(v___x_2283_);
goto v___jp_2285_;
}
v___jp_2285_:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_2287_ = lean_compacted_region_read(v_compactedIleanPath_2276_, v___x_2286_);
lean_dec_ref(v_compactedIleanPath_2276_);
if (lean_ptr_tag(v___x_2287_) == 0)
{
lean_object* v_a_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2297_; 
v_a_2288_ = lean_ctor_get(v___x_2287_, 0);
v_isSharedCheck_2297_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2290_ = v___x_2287_;
v_isShared_2291_ = v_isSharedCheck_2297_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_a_2288_);
lean_dec(v___x_2287_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2297_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v_fst_2292_; lean_object* v___x_2293_; lean_object* v___x_2295_; 
v_fst_2292_ = lean_ctor_get(v_a_2288_, 0);
lean_inc(v_fst_2292_);
lean_dec(v_a_2288_);
v___x_2293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2293_, 0, v_fst_2292_);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 0, v___x_2293_);
v___x_2295_ = v___x_2290_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v___x_2293_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
}
else
{
lean_object* v_a_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2305_; 
v_a_2298_ = lean_ctor_get(v___x_2287_, 0);
v_isSharedCheck_2305_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2300_ = v___x_2287_;
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_a_2298_);
lean_dec(v___x_2287_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2303_; 
if (v_isShared_2301_ == 0)
{
v___x_2303_ = v___x_2300_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_a_2298_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
}
}
}
else
{
lean_object* v_a_2313_; lean_object* v___x_2315_; uint8_t v_isShared_2316_; uint8_t v_isSharedCheck_2320_; 
lean_dec_ref(v_modified_2279_);
lean_dec_ref(v_compactedIleanPath_2276_);
v_a_2313_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2315_ = v___x_2280_;
v_isShared_2316_ = v_isSharedCheck_2320_;
goto v_resetjp_2314_;
}
else
{
lean_inc(v_a_2313_);
lean_dec(v___x_2280_);
v___x_2315_ = lean_box(0);
v_isShared_2316_ = v_isSharedCheck_2320_;
goto v_resetjp_2314_;
}
v_resetjp_2314_:
{
lean_object* v___x_2318_; 
if (v_isShared_2316_ == 0)
{
v___x_2318_ = v___x_2315_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v_a_2313_);
v___x_2318_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
return v___x_2318_;
}
}
}
}
else
{
lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2328_; 
lean_dec_ref(v_compactedIleanPath_2276_);
lean_dec_ref(v_ileanPath_2263_);
v_isSharedCheck_2328_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; 
v_unused_2329_ = lean_ctor_get(v___x_2277_, 0);
lean_dec(v_unused_2329_);
v___x_2322_ = v___x_2277_;
v_isShared_2323_ = v_isSharedCheck_2328_;
goto v_resetjp_2321_;
}
else
{
lean_dec(v___x_2277_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2328_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2324_ = lean_box(0);
if (v_isShared_2323_ == 0)
{
lean_ctor_set_tag(v___x_2322_, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2324_);
v___x_2326_ = v___x_2322_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2324_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
return v___x_2326_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object* v_ileanPath_2330_, lean_object* v_a_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l_Lean_Server_Ilean_loadCompacted_x3f(v_ileanPath_2330_);
return v_res_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object* v_path_2334_){
_start:
{
lean_object* v___x_2336_; 
v___x_2336_ = l_IO_FS_readFile(v_path_2334_);
if (lean_ptr_tag(v___x_2336_) == 0)
{
lean_object* v_a_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2358_; 
v_a_2337_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2339_ = v___x_2336_;
v_isShared_2340_ = v_isSharedCheck_2358_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_a_2337_);
lean_dec(v___x_2336_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2358_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v_a_2342_; lean_object* v___x_2349_; 
v___x_2349_ = l_Lean_Json_parse(v_a_2337_);
if (lean_ptr_tag(v___x_2349_) == 0)
{
lean_object* v_a_2350_; 
lean_del_object(v___x_2339_);
v_a_2350_ = lean_ctor_get(v___x_2349_, 0);
lean_inc(v_a_2350_);
lean_dec_ref_known(v___x_2349_, 1);
v_a_2342_ = v_a_2350_;
goto v___jp_2341_;
}
else
{
lean_object* v_a_2351_; lean_object* v___x_2352_; 
v_a_2351_ = lean_ctor_get(v___x_2349_, 0);
lean_inc(v_a_2351_);
lean_dec_ref_known(v___x_2349_, 1);
v___x_2352_ = l_Lean_Server_instFromJsonIlean_fromJson(v_a_2351_);
if (lean_ptr_tag(v___x_2352_) == 0)
{
lean_object* v_a_2353_; 
lean_del_object(v___x_2339_);
v_a_2353_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_a_2353_);
lean_dec_ref_known(v___x_2352_, 1);
v_a_2342_ = v_a_2353_;
goto v___jp_2341_;
}
else
{
lean_object* v_a_2354_; lean_object* v___x_2356_; 
v_a_2354_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_a_2354_);
lean_dec_ref_known(v___x_2352_, 1);
if (v_isShared_2340_ == 0)
{
lean_ctor_set(v___x_2339_, 0, v_a_2354_);
v___x_2356_ = v___x_2339_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_a_2354_);
v___x_2356_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
return v___x_2356_;
}
}
}
v___jp_2341_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
v___x_2343_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_2344_ = lean_string_append(v___x_2343_, v_path_2334_);
v___x_2345_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_2346_ = lean_string_append(v___x_2344_, v___x_2345_);
v___x_2347_ = lean_string_append(v___x_2346_, v_a_2342_);
lean_dec_ref(v_a_2342_);
v___x_2348_ = l_Lean_IO_throwServerError___redArg(v___x_2347_);
return v___x_2348_;
}
}
}
else
{
lean_object* v_a_2359_; lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2366_; 
v_a_2359_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2361_ = v___x_2336_;
v_isShared_2362_ = v_isSharedCheck_2366_;
goto v_resetjp_2360_;
}
else
{
lean_inc(v_a_2359_);
lean_dec(v___x_2336_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2366_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
lean_object* v___x_2364_; 
if (v_isShared_2362_ == 0)
{
v___x_2364_ = v___x_2361_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_a_2359_);
v___x_2364_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
return v___x_2364_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object* v_path_2367_, lean_object* v_a_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l_Lean_Server_Ilean_load(v_path_2367_);
lean_dec_ref(v_path_2367_);
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object* v_env_2370_, lean_object* v_declName_2371_){
_start:
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2370_, v_declName_2371_);
if (lean_obj_tag(v___x_2372_) == 1)
{
lean_object* v_val_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2385_; 
v_val_2373_ = lean_ctor_get(v___x_2372_, 0);
v_isSharedCheck_2385_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2375_ = v___x_2372_;
v_isShared_2376_ = v_isSharedCheck_2385_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_val_2373_);
lean_dec(v___x_2372_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2385_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; 
v___x_2377_ = l_Lean_Environment_allImportedModuleNames(v_env_2370_);
v___x_2378_ = lean_array_get_size(v___x_2377_);
v___x_2379_ = lean_nat_dec_lt(v_val_2373_, v___x_2378_);
if (v___x_2379_ == 0)
{
lean_object* v___x_2380_; 
lean_dec_ref(v___x_2377_);
lean_del_object(v___x_2375_);
lean_dec(v_val_2373_);
v___x_2380_ = lean_box(0);
return v___x_2380_;
}
else
{
lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2381_ = lean_array_fget(v___x_2377_, v_val_2373_);
lean_dec(v_val_2373_);
lean_dec_ref(v___x_2377_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 0, v___x_2381_);
v___x_2383_ = v___x_2375_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v___x_2381_);
v___x_2383_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
return v___x_2383_;
}
}
}
}
else
{
lean_object* v___x_2386_; lean_object* v_mainModule_2387_; lean_object* v___x_2388_; 
lean_dec(v___x_2372_);
v___x_2386_ = l_Lean_Environment_header(v_env_2370_);
v_mainModule_2387_ = lean_ctor_get(v___x_2386_, 0);
lean_inc(v_mainModule_2387_);
lean_dec_ref(v___x_2386_);
v___x_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2388_, 0, v_mainModule_2387_);
return v___x_2388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object* v_env_2389_, lean_object* v_declName_2390_){
_start:
{
lean_object* v_res_2391_; 
v_res_2391_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2389_, v_declName_2390_);
lean_dec(v_declName_2390_);
lean_dec_ref(v_env_2389_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object* v_ci_2392_, lean_object* v_i_2393_){
_start:
{
switch(lean_ptr_tag(v_i_2393_))
{
case 1:
{
lean_object* v_i_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2435_; 
v_i_2394_ = lean_ctor_get(v_i_2393_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v_i_2393_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2396_ = v_i_2393_;
v_isShared_2397_ = v_isSharedCheck_2435_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_i_2394_);
lean_dec(v_i_2393_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2435_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v_expr_2398_; 
v_expr_2398_ = lean_ctor_get(v_i_2394_, 3);
lean_inc_ref(v_expr_2398_);
switch(lean_ptr_tag(v_expr_2398_))
{
case 4:
{
lean_object* v_toCommandContextInfo_2399_; uint8_t v_isBinder_2400_; lean_object* v_declName_2401_; lean_object* v_env_2402_; lean_object* v___x_2403_; 
lean_del_object(v___x_2396_);
v_toCommandContextInfo_2399_ = lean_ctor_get(v_ci_2392_, 0);
v_isBinder_2400_ = lean_ctor_get_uint8(v_i_2394_, sizeof(void*)*4);
lean_dec_ref(v_i_2394_);
v_declName_2401_ = lean_ctor_get(v_expr_2398_, 0);
lean_inc(v_declName_2401_);
lean_dec_ref_known(v_expr_2398_, 2);
v_env_2402_ = lean_ctor_get(v_toCommandContextInfo_2399_, 0);
v___x_2403_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2402_, v_declName_2401_);
if (!lean_is_scalar(v___x_2403_))
{
lean_object* v_val_2405_; lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2418_; 
v_val_2405_ = lean_ctor_get(v___x_2403_, 0);
v_isSharedCheck_2418_ = !lean_is_exclusive(v___x_2403_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2407_ = v___x_2403_;
v_isShared_2408_ = v_isSharedCheck_2418_;
goto v_resetjp_2406_;
}
else
{
lean_inc(v_val_2405_);
lean_dec(v___x_2403_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2418_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
uint8_t v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2416_; 
v___x_2409_ = 1;
v___x_2410_ = l_Lean_Name_toString(v_val_2405_, v___x_2409_);
v___x_2411_ = l_Lean_Name_toString(v_declName_2401_, v___x_2409_);
v___x_2412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
lean_ctor_set(v___x_2412_, 1, v___x_2411_);
v___x_2413_ = lean_box(v_isBinder_2400_);
v___x_2414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2412_);
lean_ctor_set(v___x_2414_, 1, v___x_2413_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set(v___x_2407_, 0, v___x_2414_);
v___x_2416_ = v___x_2407_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2414_);
v___x_2416_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
return v___x_2416_;
}
}
}
else
{
lean_object* v___x_2404_; 
lean_dec(v_declName_2401_);
v___x_2404_ = lean_box(0);
return v___x_2404_;
}
}
case 1:
{
lean_object* v_toCommandContextInfo_2419_; uint8_t v_isBinder_2420_; lean_object* v_fvarId_2421_; lean_object* v_env_2422_; lean_object* v___x_2423_; lean_object* v_mainModule_2424_; uint8_t v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2432_; 
v_toCommandContextInfo_2419_ = lean_ctor_get(v_ci_2392_, 0);
v_isBinder_2420_ = lean_ctor_get_uint8(v_i_2394_, sizeof(void*)*4);
lean_dec_ref(v_i_2394_);
v_fvarId_2421_ = lean_ctor_get(v_expr_2398_, 0);
lean_inc(v_fvarId_2421_);
lean_dec_ref_known(v_expr_2398_, 1);
v_env_2422_ = lean_ctor_get(v_toCommandContextInfo_2419_, 0);
v___x_2423_ = l_Lean_Environment_header(v_env_2422_);
v_mainModule_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_mainModule_2424_);
lean_dec_ref(v___x_2423_);
v___x_2425_ = 1;
v___x_2426_ = l_Lean_Name_toString(v_mainModule_2424_, v___x_2425_);
v___x_2427_ = l_Lean_Name_toString(v_fvarId_2421_, v___x_2425_);
v___x_2428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2426_);
lean_ctor_set(v___x_2428_, 1, v___x_2427_);
v___x_2429_ = lean_box(v_isBinder_2420_);
v___x_2430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2428_);
lean_ctor_set(v___x_2430_, 1, v___x_2429_);
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 0, v___x_2430_);
v___x_2432_ = v___x_2396_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v___x_2430_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
default: 
{
lean_object* v___x_2434_; 
lean_dec_ref(v_expr_2398_);
lean_del_object(v___x_2396_);
lean_dec_ref(v_i_2394_);
v___x_2434_ = lean_box(0);
return v___x_2434_;
}
}
}
}
case 7:
{
lean_object* v_toCommandContextInfo_2436_; lean_object* v_i_2437_; lean_object* v_env_2438_; lean_object* v_projName_2439_; lean_object* v___x_2440_; 
v_toCommandContextInfo_2436_ = lean_ctor_get(v_ci_2392_, 0);
v_i_2437_ = lean_ctor_get(v_i_2393_, 0);
lean_inc_ref(v_i_2437_);
lean_dec_ref_known(v_i_2393_, 1);
v_env_2438_ = lean_ctor_get(v_toCommandContextInfo_2436_, 0);
v_projName_2439_ = lean_ctor_get(v_i_2437_, 0);
lean_inc(v_projName_2439_);
lean_dec_ref(v_i_2437_);
v___x_2440_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2438_, v_projName_2439_);
if (!lean_is_scalar(v___x_2440_))
{
lean_object* v_val_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2456_; 
v_val_2442_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2456_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2444_ = v___x_2440_;
v_isShared_2445_ = v_isSharedCheck_2456_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_val_2442_);
lean_dec(v___x_2440_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2456_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
uint8_t v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; uint8_t v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2454_; 
v___x_2446_ = 1;
v___x_2447_ = l_Lean_Name_toString(v_val_2442_, v___x_2446_);
v___x_2448_ = l_Lean_Name_toString(v_projName_2439_, v___x_2446_);
v___x_2449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2447_);
lean_ctor_set(v___x_2449_, 1, v___x_2448_);
v___x_2450_ = 0;
v___x_2451_ = lean_box(v___x_2450_);
v___x_2452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2449_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
if (v_isShared_2445_ == 0)
{
lean_ctor_set(v___x_2444_, 0, v___x_2452_);
v___x_2454_ = v___x_2444_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v___x_2452_);
v___x_2454_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
return v___x_2454_;
}
}
}
else
{
lean_object* v___x_2441_; 
lean_dec(v_projName_2439_);
v___x_2441_ = lean_box(0);
return v___x_2441_;
}
}
case 5:
{
lean_object* v_toCommandContextInfo_2457_; lean_object* v_i_2458_; lean_object* v_env_2459_; lean_object* v_declName_2460_; lean_object* v___x_2461_; 
v_toCommandContextInfo_2457_ = lean_ctor_get(v_ci_2392_, 0);
v_i_2458_ = lean_ctor_get(v_i_2393_, 0);
lean_inc_ref(v_i_2458_);
lean_dec_ref_known(v_i_2393_, 1);
v_env_2459_ = lean_ctor_get(v_toCommandContextInfo_2457_, 0);
v_declName_2460_ = lean_ctor_get(v_i_2458_, 2);
lean_inc(v_declName_2460_);
lean_dec_ref(v_i_2458_);
v___x_2461_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2459_, v_declName_2460_);
if (!lean_is_scalar(v___x_2461_))
{
lean_object* v_val_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2477_; 
v_val_2463_ = lean_ctor_get(v___x_2461_, 0);
v_isSharedCheck_2477_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2477_ == 0)
{
v___x_2465_ = v___x_2461_;
v_isShared_2466_ = v_isSharedCheck_2477_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_val_2463_);
lean_dec(v___x_2461_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2477_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
uint8_t v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; uint8_t v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2475_; 
v___x_2467_ = 1;
v___x_2468_ = l_Lean_Name_toString(v_val_2463_, v___x_2467_);
v___x_2469_ = l_Lean_Name_toString(v_declName_2460_, v___x_2467_);
v___x_2470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2468_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
v___x_2471_ = 0;
v___x_2472_ = lean_box(v___x_2471_);
v___x_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2470_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 0, v___x_2473_);
v___x_2475_ = v___x_2465_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2476_; 
v_reuseFailAlloc_2476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2476_, 0, v___x_2473_);
v___x_2475_ = v_reuseFailAlloc_2476_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
return v___x_2475_;
}
}
}
else
{
lean_object* v___x_2462_; 
lean_dec(v_declName_2460_);
v___x_2462_ = lean_box(0);
return v___x_2462_;
}
}
case 17:
{
lean_object* v_toCommandContextInfo_2478_; lean_object* v_i_2479_; lean_object* v_env_2480_; lean_object* v_name_2481_; lean_object* v___x_2482_; 
v_toCommandContextInfo_2478_ = lean_ctor_get(v_ci_2392_, 0);
v_i_2479_ = lean_ctor_get(v_i_2393_, 0);
lean_inc_ref(v_i_2479_);
lean_dec_ref_known(v_i_2393_, 1);
v_env_2480_ = lean_ctor_get(v_toCommandContextInfo_2478_, 0);
v_name_2481_ = lean_ctor_get(v_i_2479_, 1);
lean_inc(v_name_2481_);
lean_dec_ref(v_i_2479_);
v___x_2482_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2480_, v_name_2481_);
if (!lean_is_scalar(v___x_2482_))
{
lean_object* v_val_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2498_; 
v_val_2484_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2498_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2486_ = v___x_2482_;
v_isShared_2487_ = v_isSharedCheck_2498_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_val_2484_);
lean_dec(v___x_2482_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2498_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
uint8_t v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2496_; 
v___x_2488_ = 1;
v___x_2489_ = l_Lean_Name_toString(v_val_2484_, v___x_2488_);
v___x_2490_ = l_Lean_Name_toString(v_name_2481_, v___x_2488_);
v___x_2491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2489_);
lean_ctor_set(v___x_2491_, 1, v___x_2490_);
v___x_2492_ = 0;
v___x_2493_ = lean_box(v___x_2492_);
v___x_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2491_);
lean_ctor_set(v___x_2494_, 1, v___x_2493_);
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 0, v___x_2494_);
v___x_2496_ = v___x_2486_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v___x_2494_);
v___x_2496_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
return v___x_2496_;
}
}
}
else
{
lean_object* v___x_2483_; 
lean_dec(v_name_2481_);
v___x_2483_ = lean_box(0);
return v___x_2483_;
}
}
default: 
{
lean_object* v___x_2499_; 
lean_dec_ref(v_i_2393_);
v___x_2499_ = lean_box(0);
return v___x_2499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object* v_ci_2500_, lean_object* v_i_2501_){
_start:
{
lean_object* v_res_2502_; 
v_res_2502_ = l_Lean_Server_identOf(v_ci_2500_, v_i_2501_);
lean_dec_ref(v_ci_2500_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t v___x_2503_, lean_object* v_x_2504_, lean_object* v_x_2505_, lean_object* v_x_2506_, lean_object* v___y_2507_){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2508_ = lean_box(v___x_2503_);
v___x_2509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
lean_ctor_set(v___x_2509_, 1, v___y_2507_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object* v___x_2510_, lean_object* v_x_2511_, lean_object* v_x_2512_, lean_object* v_x_2513_, lean_object* v___y_2514_){
_start:
{
uint8_t v___x_1282__boxed_2515_; lean_object* v_res_2516_; 
v___x_1282__boxed_2515_ = lean_unbox(v___x_2510_);
v_res_2516_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_1282__boxed_2515_, v_x_2511_, v_x_2512_, v_x_2513_, v___y_2514_);
lean_dec_ref(v_x_2513_);
lean_dec_ref(v_x_2512_);
lean_dec_ref(v_x_2511_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object* v_text_2517_, lean_object* v_ci_2518_, lean_object* v_info_2519_, lean_object* v_x_2520_, lean_object* v___y_2521_){
_start:
{
lean_object* v___x_2522_; 
lean_inc_ref(v_info_2519_);
v___x_2522_ = l_Lean_Server_identOf(v_ci_2518_, v_info_2519_);
if (lean_obj_tag(v___x_2522_) == 1)
{
lean_object* v_val_2523_; lean_object* v_fst_2524_; lean_object* v_snd_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2550_; 
v_val_2523_ = lean_ctor_get(v___x_2522_, 0);
lean_inc(v_val_2523_);
lean_dec_ref_known(v___x_2522_, 1);
v_fst_2524_ = lean_ctor_get(v_val_2523_, 0);
v_snd_2525_ = lean_ctor_get(v_val_2523_, 1);
v_isSharedCheck_2550_ = !lean_is_exclusive(v_val_2523_);
if (v_isSharedCheck_2550_ == 0)
{
v___x_2527_ = v_val_2523_;
v_isShared_2528_ = v_isSharedCheck_2550_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_snd_2525_);
lean_inc(v_fst_2524_);
lean_dec(v_val_2523_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2550_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v___x_2529_; 
v___x_2529_ = l_Lean_Elab_Info_range_x3f(v_info_2519_);
if (lean_obj_tag(v___x_2529_) == 1)
{
lean_object* v_val_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; 
v_val_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc(v_val_2530_);
lean_dec_ref_known(v___x_2529_, 1);
v___x_2531_ = l_Lean_Elab_Info_stx(v_info_2519_);
v___x_2532_ = l_Lean_Syntax_getHeadInfo(v___x_2531_);
if (lean_obj_tag(v___x_2532_) == 0)
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; uint8_t v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2540_; 
lean_dec_ref_known(v___x_2532_, 4);
v___x_2533_ = lean_box(0);
v___x_2534_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_2535_ = l_Lean_Syntax_Range_toLspRange(v_text_2517_, v_val_2530_);
v___x_2536_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_2536_, 0, v_fst_2524_);
lean_ctor_set(v___x_2536_, 1, v___x_2534_);
lean_ctor_set(v___x_2536_, 2, v___x_2535_);
lean_ctor_set(v___x_2536_, 3, v___x_2531_);
lean_ctor_set(v___x_2536_, 4, v_ci_2518_);
lean_ctor_set(v___x_2536_, 5, v_info_2519_);
v___x_2537_ = lean_unbox(v_snd_2525_);
lean_dec(v_snd_2525_);
lean_ctor_set_uint8(v___x_2536_, sizeof(void*)*6, v___x_2537_);
v___x_2538_ = lean_array_push(v___y_2521_, v___x_2536_);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 1, v___x_2538_);
lean_ctor_set(v___x_2527_, 0, v___x_2533_);
v___x_2540_ = v___x_2527_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v___x_2533_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v___x_2538_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
else
{
lean_object* v___x_2542_; lean_object* v___x_2544_; 
lean_dec(v___x_2532_);
lean_dec(v___x_2531_);
lean_dec(v_val_2530_);
lean_dec(v_snd_2525_);
lean_dec(v_fst_2524_);
lean_dec_ref(v_info_2519_);
lean_dec_ref(v_ci_2518_);
lean_dec_ref(v_text_2517_);
v___x_2542_ = lean_box(0);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 1, v___y_2521_);
lean_ctor_set(v___x_2527_, 0, v___x_2542_);
v___x_2544_ = v___x_2527_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2542_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v___y_2521_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
else
{
lean_object* v___x_2546_; lean_object* v___x_2548_; 
lean_dec(v___x_2529_);
lean_dec(v_snd_2525_);
lean_dec(v_fst_2524_);
lean_dec_ref(v_info_2519_);
lean_dec_ref(v_ci_2518_);
lean_dec_ref(v_text_2517_);
v___x_2546_ = lean_box(0);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 1, v___y_2521_);
lean_ctor_set(v___x_2527_, 0, v___x_2546_);
v___x_2548_ = v___x_2527_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2549_, 1, v___y_2521_);
v___x_2548_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
return v___x_2548_;
}
}
}
}
else
{
lean_object* v___x_2551_; lean_object* v___x_2552_; 
lean_dec(v___x_2522_);
lean_dec_ref(v_info_2519_);
lean_dec_ref(v_ci_2518_);
lean_dec_ref(v_text_2517_);
v___x_2551_ = lean_box(0);
v___x_2552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2551_);
lean_ctor_set(v___x_2552_, 1, v___y_2521_);
return v___x_2552_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object* v_text_2553_, lean_object* v_ci_2554_, lean_object* v_info_2555_, lean_object* v_x_2556_, lean_object* v___y_2557_){
_start:
{
lean_object* v_res_2558_; 
v_res_2558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(v_text_2553_, v_ci_2554_, v_info_2555_, v_x_2556_, v___y_2557_);
lean_dec_ref(v_x_2556_);
return v_res_2558_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v___f_2568_; lean_object* v___f_2569_; lean_object* v___f_2570_; lean_object* v___f_2571_; lean_object* v___f_2572_; lean_object* v___f_2573_; lean_object* v___f_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___f_2578_; lean_object* v___f_2579_; lean_object* v___f_2580_; lean_object* v___f_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_1123__overap_2590_; lean_object* v___x_2591_; 
v___f_2568_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_2569_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_2570_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_2571_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_2572_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_2573_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_2574_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___f_2568_);
lean_ctor_set(v___x_2575_, 1, v___f_2569_);
v___x_2576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2575_);
lean_ctor_set(v___x_2576_, 1, v___f_2570_);
lean_ctor_set(v___x_2576_, 2, v___f_2571_);
lean_ctor_set(v___x_2576_, 3, v___f_2572_);
lean_ctor_set(v___x_2576_, 4, v___f_2573_);
v___x_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
lean_ctor_set(v___x_2577_, 1, v___f_2574_);
lean_inc_ref_n(v___x_2577_, 6);
v___f_2578_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2578_, 0, v___x_2577_);
v___f_2579_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2579_, 0, v___x_2577_);
v___f_2580_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2580_, 0, v___x_2577_);
v___f_2581_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2581_, 0, v___x_2577_);
v___x_2582_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2582_, 0, lean_box(0));
lean_closure_set(v___x_2582_, 1, lean_box(0));
lean_closure_set(v___x_2582_, 2, v___x_2577_);
v___x_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
lean_ctor_set(v___x_2583_, 1, v___f_2578_);
v___x_2584_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2584_, 0, lean_box(0));
lean_closure_set(v___x_2584_, 1, lean_box(0));
lean_closure_set(v___x_2584_, 2, v___x_2577_);
v___x_2585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2583_);
lean_ctor_set(v___x_2585_, 1, v___x_2584_);
lean_ctor_set(v___x_2585_, 2, v___f_2579_);
lean_ctor_set(v___x_2585_, 3, v___f_2580_);
lean_ctor_set(v___x_2585_, 4, v___f_2581_);
v___x_2586_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2586_, 0, lean_box(0));
lean_closure_set(v___x_2586_, 1, lean_box(0));
lean_closure_set(v___x_2586_, 2, v___x_2577_);
v___x_2587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2585_);
lean_ctor_set(v___x_2587_, 1, v___x_2586_);
v___x_2588_ = lean_box(0);
v___x_2589_ = l_instInhabitedOfMonad___redArg(v___x_2587_, v___x_2588_);
v___x_1123__overap_2590_ = lean_panic_fn_borrowed(v___x_2589_, v_msg_2566_);
lean_dec(v___x_2589_);
v___x_2591_ = lean_apply_1(v___x_1123__overap_2590_, v___y_2567_);
return v___x_2591_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2595_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2));
v___x_2596_ = lean_unsigned_to_nat(21u);
v___x_2597_ = lean_unsigned_to_nat(65u);
v___x_2598_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1));
v___x_2599_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0));
v___x_2600_ = l_mkPanicMessageWithDecl(v___x_2599_, v___x_2598_, v___x_2597_, v___x_2596_, v___x_2595_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object* v_preNode_2601_, lean_object* v_postNode_2602_, lean_object* v_x_2603_, lean_object* v_x_2604_, lean_object* v___y_2605_){
_start:
{
switch(lean_ptr_tag(v_x_2604_))
{
case 0:
{
lean_object* v_i_2606_; lean_object* v_t_2607_; lean_object* v___x_2608_; 
v_i_2606_ = lean_ctor_get(v_x_2604_, 0);
lean_inc_ref(v_i_2606_);
v_t_2607_ = lean_ctor_get(v_x_2604_, 1);
lean_inc_ref(v_t_2607_);
lean_dec_ref_known(v_x_2604_, 2);
v___x_2608_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_2606_, v_x_2603_);
v_x_2603_ = v___x_2608_;
v_x_2604_ = v_t_2607_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_x_2603_))
{
lean_object* v_i_2612_; lean_object* v_children_2613_; lean_object* v_val_2614_; lean_object* v___x_2615_; lean_object* v_fst_2616_; uint8_t v___x_2617_; 
v_i_2612_ = lean_ctor_get(v_x_2604_, 0);
lean_inc_ref_n(v_i_2612_, 2);
v_children_2613_ = lean_ctor_get(v_x_2604_, 1);
lean_inc_ref_n(v_children_2613_, 2);
lean_dec_ref_known(v_x_2604_, 2);
v_val_2614_ = lean_ctor_get(v_x_2603_, 0);
lean_inc_n(v_val_2614_, 2);
lean_inc_ref(v_preNode_2601_);
v___x_2615_ = lean_apply_4(v_preNode_2601_, v_val_2614_, v_i_2612_, v_children_2613_, v___y_2605_);
v_fst_2616_ = lean_ctor_get(v___x_2615_, 0);
lean_inc(v_fst_2616_);
v___x_2617_ = lean_unbox(v_fst_2616_);
lean_dec(v_fst_2616_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2636_; 
lean_dec_ref(v_preNode_2601_);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_x_2603_);
if (v_isSharedCheck_2636_ == 0)
{
lean_object* v_unused_2637_; 
v_unused_2637_ = lean_ctor_get(v_x_2603_, 0);
lean_dec(v_unused_2637_);
v___x_2619_ = v_x_2603_;
v_isShared_2620_ = v_isSharedCheck_2636_;
goto v_resetjp_2618_;
}
else
{
lean_dec(v_x_2603_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2636_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v_snd_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v_fst_2624_; lean_object* v_snd_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2635_; 
v_snd_2621_ = lean_ctor_get(v___x_2615_, 1);
lean_inc(v_snd_2621_);
lean_dec_ref(v___x_2615_);
v___x_2622_ = lean_box(0);
v___x_2623_ = lean_apply_5(v_postNode_2602_, v_val_2614_, v_i_2612_, v_children_2613_, v___x_2622_, v_snd_2621_);
v_fst_2624_ = lean_ctor_get(v___x_2623_, 0);
v_snd_2625_ = lean_ctor_get(v___x_2623_, 1);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2623_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2627_ = v___x_2623_;
v_isShared_2628_ = v_isSharedCheck_2635_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_snd_2625_);
lean_inc(v_fst_2624_);
lean_dec(v___x_2623_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2635_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2630_; 
if (v_isShared_2620_ == 0)
{
lean_ctor_set(v___x_2619_, 0, v_fst_2624_);
v___x_2630_ = v___x_2619_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_fst_2624_);
v___x_2630_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
lean_object* v___x_2632_; 
if (v_isShared_2628_ == 0)
{
lean_ctor_set(v___x_2627_, 0, v___x_2630_);
v___x_2632_ = v___x_2627_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2633_; 
v_reuseFailAlloc_2633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2633_, 0, v___x_2630_);
lean_ctor_set(v_reuseFailAlloc_2633_, 1, v_snd_2625_);
v___x_2632_ = v_reuseFailAlloc_2633_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
return v___x_2632_;
}
}
}
}
}
else
{
lean_object* v_snd_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v_fst_2643_; lean_object* v_snd_2644_; lean_object* v___x_2645_; lean_object* v_fst_2646_; lean_object* v_snd_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2655_; 
v_snd_2638_ = lean_ctor_get(v___x_2615_, 1);
lean_inc(v_snd_2638_);
lean_dec_ref(v___x_2615_);
v___x_2639_ = l_Lean_Elab_Info_updateContext_x3f(v_x_2603_, v_i_2612_);
v___x_2640_ = l_Lean_PersistentArray_toList___redArg(v_children_2613_);
v___x_2641_ = lean_box(0);
lean_inc_ref(v_postNode_2602_);
v___x_2642_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_2601_, v_postNode_2602_, v___x_2639_, v___x_2640_, v___x_2641_, v_snd_2638_);
v_fst_2643_ = lean_ctor_get(v___x_2642_, 0);
lean_inc(v_fst_2643_);
v_snd_2644_ = lean_ctor_get(v___x_2642_, 1);
lean_inc(v_snd_2644_);
lean_dec_ref(v___x_2642_);
v___x_2645_ = lean_apply_5(v_postNode_2602_, v_val_2614_, v_i_2612_, v_children_2613_, v_fst_2643_, v_snd_2644_);
v_fst_2646_ = lean_ctor_get(v___x_2645_, 0);
v_snd_2647_ = lean_ctor_get(v___x_2645_, 1);
v_isSharedCheck_2655_ = !lean_is_exclusive(v___x_2645_);
if (v_isSharedCheck_2655_ == 0)
{
v___x_2649_ = v___x_2645_;
v_isShared_2650_ = v_isSharedCheck_2655_;
goto v_resetjp_2648_;
}
else
{
lean_inc(v_snd_2647_);
lean_inc(v_fst_2646_);
lean_dec(v___x_2645_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2655_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2651_; lean_object* v___x_2653_; 
v___x_2651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2651_, 0, v_fst_2646_);
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v___x_2651_);
v___x_2653_ = v___x_2649_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v_snd_2647_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
}
}
else
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_dec_ref_known(v_x_2604_, 2);
lean_dec_ref(v_postNode_2602_);
lean_dec_ref(v_preNode_2601_);
v___x_2610_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_2611_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v___x_2610_, v___y_2605_);
return v___x_2611_;
}
}
default: 
{
lean_object* v___x_2656_; lean_object* v___x_2657_; 
lean_dec_ref_known(v_x_2604_, 1);
lean_dec(v_x_2603_);
lean_dec_ref(v_postNode_2602_);
lean_dec_ref(v_preNode_2601_);
v___x_2656_ = lean_box(0);
v___x_2657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2657_, 0, v___x_2656_);
lean_ctor_set(v___x_2657_, 1, v___y_2605_);
return v___x_2657_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_2658_, lean_object* v_postNode_2659_, lean_object* v___x_2660_, lean_object* v_x_2661_, lean_object* v_x_2662_, lean_object* v___y_2663_){
_start:
{
if (!lean_is_scalar(v_x_2661_))
{
lean_object* v_head_2666_; lean_object* v_tail_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2678_; 
v_head_2666_ = lean_ctor_get(v_x_2661_, 0);
v_tail_2667_ = lean_ctor_get(v_x_2661_, 1);
v_isSharedCheck_2678_ = !lean_is_exclusive(v_x_2661_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2669_ = v_x_2661_;
v_isShared_2670_ = v_isSharedCheck_2678_;
goto v_resetjp_2668_;
}
else
{
lean_inc(v_tail_2667_);
lean_inc(v_head_2666_);
lean_dec(v_x_2661_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2678_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2671_; lean_object* v_fst_2672_; lean_object* v_snd_2673_; lean_object* v___x_2675_; 
lean_inc(v___x_2660_);
lean_inc_ref(v_postNode_2659_);
lean_inc_ref(v_preNode_2658_);
v___x_2671_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2658_, v_postNode_2659_, v___x_2660_, v_head_2666_, v___y_2663_);
v_fst_2672_ = lean_ctor_get(v___x_2671_, 0);
lean_inc(v_fst_2672_);
v_snd_2673_ = lean_ctor_get(v___x_2671_, 1);
lean_inc(v_snd_2673_);
lean_dec_ref(v___x_2671_);
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 1, v_x_2662_);
lean_ctor_set(v___x_2669_, 0, v_fst_2672_);
v___x_2675_ = v___x_2669_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_fst_2672_);
lean_ctor_set(v_reuseFailAlloc_2677_, 1, v_x_2662_);
v___x_2675_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
v_x_2661_ = v_tail_2667_;
v_x_2662_ = v___x_2675_;
v___y_2663_ = v_snd_2673_;
goto _start;
}
}
}
else
{
lean_object* v___x_2664_; lean_object* v___x_2665_; 
lean_dec(v___x_2660_);
lean_dec_ref(v_postNode_2659_);
lean_dec_ref(v_preNode_2658_);
v___x_2664_ = l_List_reverse___redArg(v_x_2662_);
v___x_2665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2664_);
lean_ctor_set(v___x_2665_, 1, v___y_2663_);
return v___x_2665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object* v_postNode_2679_, lean_object* v_ci_2680_, lean_object* v_i_2681_, lean_object* v_cs_2682_, lean_object* v_x_2683_, lean_object* v___y_2684_){
_start:
{
lean_object* v___x_2685_; 
v___x_2685_ = lean_apply_4(v_postNode_2679_, v_ci_2680_, v_i_2681_, v_cs_2682_, v___y_2684_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object* v_postNode_2686_, lean_object* v_ci_2687_, lean_object* v_i_2688_, lean_object* v_cs_2689_, lean_object* v_x_2690_, lean_object* v___y_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(v_postNode_2686_, v_ci_2687_, v_i_2688_, v_cs_2689_, v_x_2690_, v___y_2691_);
lean_dec(v_x_2690_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object* v_preNode_2693_, lean_object* v_postNode_2694_, lean_object* v_ctx_x3f_2695_, lean_object* v_t_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v___f_2698_; lean_object* v___x_2699_; lean_object* v_snd_2700_; lean_object* v___x_2702_; uint8_t v_isShared_2703_; uint8_t v_isSharedCheck_2708_; 
v___f_2698_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2698_, 0, v_postNode_2694_);
v___x_2699_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2693_, v___f_2698_, v_ctx_x3f_2695_, v_t_2696_, v___y_2697_);
v_snd_2700_ = lean_ctor_get(v___x_2699_, 1);
v_isSharedCheck_2708_ = !lean_is_exclusive(v___x_2699_);
if (v_isSharedCheck_2708_ == 0)
{
lean_object* v_unused_2709_; 
v_unused_2709_ = lean_ctor_get(v___x_2699_, 0);
lean_dec(v_unused_2709_);
v___x_2702_ = v___x_2699_;
v_isShared_2703_ = v_isSharedCheck_2708_;
goto v_resetjp_2701_;
}
else
{
lean_inc(v_snd_2700_);
lean_dec(v___x_2699_);
v___x_2702_ = lean_box(0);
v_isShared_2703_ = v_isSharedCheck_2708_;
goto v_resetjp_2701_;
}
v_resetjp_2701_:
{
lean_object* v___x_2704_; lean_object* v___x_2706_; 
v___x_2704_ = lean_box(0);
if (v_isShared_2703_ == 0)
{
lean_ctor_set(v___x_2702_, 0, v___x_2704_);
v___x_2706_ = v___x_2702_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2704_);
lean_ctor_set(v_reuseFailAlloc_2707_, 1, v_snd_2700_);
v___x_2706_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
return v___x_2706_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object* v_text_2710_, lean_object* v_as_2711_, size_t v_sz_2712_, size_t v_i_2713_, lean_object* v_b_2714_, lean_object* v___y_2715_){
_start:
{
uint8_t v___x_2716_; 
v___x_2716_ = lean_usize_dec_lt(v_i_2713_, v_sz_2712_);
if (v___x_2716_ == 0)
{
lean_object* v___x_2717_; 
lean_dec_ref(v_text_2710_);
v___x_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2717_, 0, v_b_2714_);
lean_ctor_set(v___x_2717_, 1, v___y_2715_);
return v___x_2717_;
}
else
{
lean_object* v___x_2718_; lean_object* v___f_2719_; lean_object* v___f_2720_; lean_object* v_a_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v_snd_2724_; lean_object* v___x_2725_; size_t v___x_2726_; size_t v___x_2727_; 
v___x_2718_ = lean_box(v___x_2716_);
v___f_2719_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2719_, 0, v___x_2718_);
lean_inc_ref(v_text_2710_);
v___f_2720_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed), 5, 1);
lean_closure_set(v___f_2720_, 0, v_text_2710_);
v_a_2721_ = lean_array_uget_borrowed(v_as_2711_, v_i_2713_);
v___x_2722_ = lean_box(0);
lean_inc(v_a_2721_);
v___x_2723_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(v___f_2719_, v___f_2720_, v___x_2722_, v_a_2721_, v___y_2715_);
v_snd_2724_ = lean_ctor_get(v___x_2723_, 1);
lean_inc(v_snd_2724_);
lean_dec_ref(v___x_2723_);
v___x_2725_ = lean_box(0);
v___x_2726_ = ((size_t)1ULL);
v___x_2727_ = lean_usize_add(v_i_2713_, v___x_2726_);
v_i_2713_ = v___x_2727_;
v_b_2714_ = v___x_2725_;
v___y_2715_ = v_snd_2724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object* v_text_2729_, lean_object* v_as_2730_, lean_object* v_sz_2731_, lean_object* v_i_2732_, lean_object* v_b_2733_, lean_object* v___y_2734_){
_start:
{
size_t v_sz_boxed_2735_; size_t v_i_boxed_2736_; lean_object* v_res_2737_; 
v_sz_boxed_2735_ = lean_unbox_usize(v_sz_2731_);
lean_dec(v_sz_2731_);
v_i_boxed_2736_ = lean_unbox_usize(v_i_2732_);
lean_dec(v_i_2732_);
v_res_2737_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2729_, v_as_2730_, v_sz_boxed_2735_, v_i_boxed_2736_, v_b_2733_, v___y_2734_);
lean_dec_ref(v_as_2730_);
return v_res_2737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object* v_text_2738_, lean_object* v_trees_2739_){
_start:
{
lean_object* v___x_2740_; size_t v_sz_2741_; size_t v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v_snd_2745_; 
v___x_2740_ = lean_box(0);
v_sz_2741_ = lean_array_size(v_trees_2739_);
v___x_2742_ = ((size_t)0ULL);
v___x_2743_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_2744_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2738_, v_trees_2739_, v_sz_2741_, v___x_2742_, v___x_2740_, v___x_2743_);
v_snd_2745_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_snd_2745_);
lean_dec_ref(v___x_2744_);
return v_snd_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object* v_text_2746_, lean_object* v_trees_2747_){
_start:
{
lean_object* v_res_2748_; 
v_res_2748_ = l_Lean_Server_findReferences(v_text_2746_, v_trees_2747_);
lean_dec_ref(v_trees_2747_);
return v_res_2748_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2749_, lean_object* v_msg_2750_, lean_object* v___y_2751_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v_msg_2750_, v___y_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object* v_00_u03b1_2753_, lean_object* v_preNode_2754_, lean_object* v_postNode_2755_, lean_object* v_x_2756_, lean_object* v_x_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v___x_2759_; 
v___x_2759_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2754_, v_postNode_2755_, v_x_2756_, v_x_2757_, v___y_2758_);
return v___x_2759_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2760_, lean_object* v_preNode_2761_, lean_object* v_postNode_2762_, lean_object* v___x_2763_, lean_object* v_x_2764_, lean_object* v_x_2765_, lean_object* v___y_2766_){
_start:
{
lean_object* v___x_2767_; 
v___x_2767_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_2761_, v_postNode_2762_, v___x_2763_, v_x_2764_, v_x_2765_, v___y_2766_);
return v___x_2767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object* v_a_2768_, lean_object* v_x_2769_){
_start:
{
lean_object* v_key_2770_; lean_object* v_value_2771_; lean_object* v_tail_2772_; uint8_t v___x_2773_; 
v_key_2770_ = lean_ctor_get(v_x_2769_, 0);
v_value_2771_ = lean_ctor_get(v_x_2769_, 1);
v_tail_2772_ = lean_ctor_get(v_x_2769_, 2);
v___x_2773_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2770_, v_a_2768_);
if (v___x_2773_ == 0)
{
v_x_2769_ = v_tail_2772_;
goto _start;
}
else
{
lean_inc(v_value_2771_);
return v_value_2771_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object* v_a_2775_, lean_object* v_x_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2775_, v_x_2776_);
lean_dec(v_x_2776_);
lean_dec_ref(v_a_2775_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object* v_m_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v_buckets_2780_; lean_object* v___x_2781_; uint64_t v___x_2782_; uint64_t v___x_2783_; uint64_t v___x_2784_; uint64_t v_fold_2785_; uint64_t v___x_2786_; uint64_t v___x_2787_; uint64_t v___x_2788_; size_t v___x_2789_; size_t v___x_2790_; size_t v___x_2791_; size_t v___x_2792_; size_t v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v_buckets_2780_ = lean_ctor_get(v_m_2778_, 1);
v___x_2781_ = lean_array_get_size(v_buckets_2780_);
v___x_2782_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2779_);
v___x_2783_ = 32ULL;
v___x_2784_ = lean_uint64_shift_right(v___x_2782_, v___x_2783_);
v_fold_2785_ = lean_uint64_xor(v___x_2782_, v___x_2784_);
v___x_2786_ = 16ULL;
v___x_2787_ = lean_uint64_shift_right(v_fold_2785_, v___x_2786_);
v___x_2788_ = lean_uint64_xor(v_fold_2785_, v___x_2787_);
v___x_2789_ = lean_uint64_to_usize(v___x_2788_);
v___x_2790_ = lean_usize_of_nat(v___x_2781_);
v___x_2791_ = ((size_t)1ULL);
v___x_2792_ = lean_usize_sub(v___x_2790_, v___x_2791_);
v___x_2793_ = lean_usize_land(v___x_2789_, v___x_2792_);
v___x_2794_ = lean_array_uget_borrowed(v_buckets_2780_, v___x_2793_);
v___x_2795_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2779_, v___x_2794_);
return v___x_2795_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object* v_m_2796_, lean_object* v_a_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2796_, v_a_2797_);
lean_dec_ref(v_a_2797_);
lean_dec_ref(v_m_2796_);
return v_res_2798_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object* v_a_2799_, lean_object* v_x_2800_){
_start:
{
if (!lean_is_scalar(v_x_2800_))
{
lean_object* v_key_2802_; lean_object* v_tail_2803_; uint8_t v___x_2804_; 
v_key_2802_ = lean_ctor_get(v_x_2800_, 0);
v_tail_2803_ = lean_ctor_get(v_x_2800_, 2);
v___x_2804_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2802_, v_a_2799_);
if (v___x_2804_ == 0)
{
v_x_2800_ = v_tail_2803_;
goto _start;
}
else
{
return v___x_2804_;
}
}
else
{
uint8_t v___x_2801_; 
v___x_2801_ = 0;
return v___x_2801_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object* v_a_2806_, lean_object* v_x_2807_){
_start:
{
uint8_t v_res_2808_; lean_object* v_r_2809_; 
v_res_2808_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2806_, v_x_2807_);
lean_dec(v_x_2807_);
lean_dec_ref(v_a_2806_);
v_r_2809_ = lean_box(v_res_2808_);
return v_r_2809_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object* v_m_2810_, lean_object* v_a_2811_){
_start:
{
lean_object* v_buckets_2812_; lean_object* v___x_2813_; uint64_t v___x_2814_; uint64_t v___x_2815_; uint64_t v___x_2816_; uint64_t v_fold_2817_; uint64_t v___x_2818_; uint64_t v___x_2819_; uint64_t v___x_2820_; size_t v___x_2821_; size_t v___x_2822_; size_t v___x_2823_; size_t v___x_2824_; size_t v___x_2825_; lean_object* v___x_2826_; uint8_t v___x_2827_; 
v_buckets_2812_ = lean_ctor_get(v_m_2810_, 1);
v___x_2813_ = lean_array_get_size(v_buckets_2812_);
v___x_2814_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2811_);
v___x_2815_ = 32ULL;
v___x_2816_ = lean_uint64_shift_right(v___x_2814_, v___x_2815_);
v_fold_2817_ = lean_uint64_xor(v___x_2814_, v___x_2816_);
v___x_2818_ = 16ULL;
v___x_2819_ = lean_uint64_shift_right(v_fold_2817_, v___x_2818_);
v___x_2820_ = lean_uint64_xor(v_fold_2817_, v___x_2819_);
v___x_2821_ = lean_uint64_to_usize(v___x_2820_);
v___x_2822_ = lean_usize_of_nat(v___x_2813_);
v___x_2823_ = ((size_t)1ULL);
v___x_2824_ = lean_usize_sub(v___x_2822_, v___x_2823_);
v___x_2825_ = lean_usize_land(v___x_2821_, v___x_2824_);
v___x_2826_ = lean_array_uget_borrowed(v_buckets_2812_, v___x_2825_);
v___x_2827_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2811_, v___x_2826_);
return v___x_2827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object* v_m_2828_, lean_object* v_a_2829_){
_start:
{
uint8_t v_res_2830_; lean_object* v_r_2831_; 
v_res_2830_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2828_, v_a_2829_);
lean_dec_ref(v_a_2829_);
lean_dec_ref(v_m_2828_);
v_r_2831_ = lean_box(v_res_2830_);
return v_r_2831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object* v_idMap_2832_, lean_object* v_a_2833_){
_start:
{
uint8_t v___x_2834_; 
v___x_2834_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_idMap_2832_, v_a_2833_);
if (v___x_2834_ == 0)
{
return v_a_2833_;
}
else
{
lean_object* v___x_2835_; 
v___x_2835_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_idMap_2832_, v_a_2833_);
lean_dec_ref(v_a_2833_);
v_a_2833_ = v___x_2835_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object* v_idMap_2837_, lean_object* v_a_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2837_, v_a_2838_);
lean_dec_ref(v_idMap_2837_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object* v_idMap_2840_, lean_object* v_id_2841_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2840_, v_id_2841_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object* v_idMap_2843_, lean_object* v_id_2844_){
_start:
{
lean_object* v_res_2845_; 
v_res_2845_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(v_idMap_2843_, v_id_2844_);
lean_dec_ref(v_idMap_2843_);
return v_res_2845_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object* v_00_u03b2_2846_, lean_object* v_m_2847_, lean_object* v_a_2848_){
_start:
{
uint8_t v___x_2849_; 
v___x_2849_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2847_, v_a_2848_);
return v___x_2849_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object* v_00_u03b2_2850_, lean_object* v_m_2851_, lean_object* v_a_2852_){
_start:
{
uint8_t v_res_2853_; lean_object* v_r_2854_; 
v_res_2853_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(v_00_u03b2_2850_, v_m_2851_, v_a_2852_);
lean_dec_ref(v_a_2852_);
lean_dec_ref(v_m_2851_);
v_r_2854_ = lean_box(v_res_2853_);
return v_r_2854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object* v_00_u03b2_2855_, lean_object* v_m_2856_, lean_object* v_a_2857_, lean_object* v_hma_2858_){
_start:
{
lean_object* v___x_2859_; 
v___x_2859_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2856_, v_a_2857_);
return v___x_2859_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object* v_00_u03b2_2860_, lean_object* v_m_2861_, lean_object* v_a_2862_, lean_object* v_hma_2863_){
_start:
{
lean_object* v_res_2864_; 
v_res_2864_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(v_00_u03b2_2860_, v_m_2861_, v_a_2862_, v_hma_2863_);
lean_dec_ref(v_a_2862_);
lean_dec_ref(v_m_2861_);
return v_res_2864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object* v_idMap_2865_, lean_object* v_inst_2866_, lean_object* v_a_2867_){
_start:
{
lean_object* v___x_2868_; 
v___x_2868_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2865_, v_a_2867_);
return v___x_2868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object* v_idMap_2869_, lean_object* v_inst_2870_, lean_object* v_a_2871_){
_start:
{
lean_object* v_res_2872_; 
v_res_2872_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(v_idMap_2869_, v_inst_2870_, v_a_2871_);
lean_dec_ref(v_idMap_2869_);
return v_res_2872_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object* v_00_u03b2_2873_, lean_object* v_a_2874_, lean_object* v_x_2875_){
_start:
{
uint8_t v___x_2876_; 
v___x_2876_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2874_, v_x_2875_);
return v___x_2876_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2877_, lean_object* v_a_2878_, lean_object* v_x_2879_){
_start:
{
uint8_t v_res_2880_; lean_object* v_r_2881_; 
v_res_2880_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(v_00_u03b2_2877_, v_a_2878_, v_x_2879_);
lean_dec(v_x_2879_);
lean_dec_ref(v_a_2878_);
v_r_2881_ = lean_box(v_res_2880_);
return v_r_2881_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object* v_00_u03b2_2882_, lean_object* v_a_2883_, lean_object* v_x_2884_, lean_object* v_x_2885_){
_start:
{
lean_object* v___x_2886_; 
v___x_2886_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2883_, v_x_2884_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2887_, lean_object* v_a_2888_, lean_object* v_x_2889_, lean_object* v_x_2890_){
_start:
{
lean_object* v_res_2891_; 
v_res_2891_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(v_00_u03b2_2887_, v_a_2888_, v_x_2889_, v_x_2890_);
lean_dec(v_x_2889_);
lean_dec_ref(v_a_2888_);
return v_res_2891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object* v_a_2892_, lean_object* v_a_2893_){
_start:
{
if (!lean_is_scalar(v_a_2892_))
{
if (lean_ptr_tag(v_a_2893_) == 0)
{
lean_object* v_tail_2895_; 
v_tail_2895_ = lean_ctor_get(v_a_2892_, 2);
lean_inc(v_tail_2895_);
lean_dec_ref_known(v_a_2892_, 3);
v_a_2892_ = v_tail_2895_;
goto _start;
}
else
{
lean_object* v_key_2897_; 
v_key_2897_ = lean_ctor_get(v_a_2892_, 0);
if (lean_obj_tag(v_key_2897_) == 0)
{
lean_object* v_tail_2898_; 
lean_inc_ref(v_key_2897_);
lean_dec_ref_known(v_a_2893_, 2);
v_tail_2898_ = lean_ctor_get(v_a_2892_, 2);
lean_inc(v_tail_2898_);
lean_dec_ref_known(v_a_2892_, 3);
v_a_2892_ = v_tail_2898_;
v_a_2893_ = v_key_2897_;
goto _start;
}
else
{
lean_object* v_tail_2900_; 
v_tail_2900_ = lean_ctor_get(v_a_2892_, 2);
lean_inc(v_tail_2900_);
lean_dec_ref_known(v_a_2892_, 3);
v_a_2892_ = v_tail_2900_;
goto _start;
}
}
}
else
{
lean_object* v___x_2894_; 
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_a_2893_);
return v___x_2894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object* v_as_2902_, size_t v_sz_2903_, size_t v_i_2904_, lean_object* v_b_2905_){
_start:
{
uint8_t v___x_2906_; 
v___x_2906_ = lean_usize_dec_lt(v_i_2904_, v_sz_2903_);
if (v___x_2906_ == 0)
{
return v_b_2905_;
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2908_; 
v_a_2907_ = lean_array_uget_borrowed(v_as_2902_, v_i_2904_);
lean_inc(v_a_2907_);
v___x_2908_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(v_a_2907_, v_b_2905_);
if (lean_ptr_tag(v___x_2908_) == 0)
{
lean_object* v_a_2909_; 
v_a_2909_ = lean_ctor_get(v___x_2908_, 0);
lean_inc(v_a_2909_);
lean_dec_ref_known(v___x_2908_, 1);
return v_a_2909_;
}
else
{
lean_object* v_a_2910_; size_t v___x_2911_; size_t v___x_2912_; 
v_a_2910_ = lean_ctor_get(v___x_2908_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2908_, 1);
v___x_2911_ = ((size_t)1ULL);
v___x_2912_ = lean_usize_add(v_i_2904_, v___x_2911_);
v_i_2904_ = v___x_2912_;
v_b_2905_ = v_a_2910_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object* v_as_2914_, lean_object* v_sz_2915_, lean_object* v_i_2916_, lean_object* v_b_2917_){
_start:
{
size_t v_sz_boxed_2918_; size_t v_i_boxed_2919_; lean_object* v_res_2920_; 
v_sz_boxed_2918_ = lean_unbox_usize(v_sz_2915_);
lean_dec(v_sz_2915_);
v_i_boxed_2919_ = lean_unbox_usize(v_i_2916_);
lean_dec(v_i_2916_);
v_res_2920_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_as_2914_, v_sz_boxed_2918_, v_i_boxed_2919_, v_b_2917_);
lean_dec_ref(v_as_2914_);
return v_res_2920_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object* v_a_2921_, lean_object* v_b_2922_, lean_object* v_x_2923_){
_start:
{
if (!lean_is_scalar(v_x_2923_))
{
lean_object* v_key_2924_; lean_object* v_value_2925_; lean_object* v_tail_2926_; lean_object* v___x_2928_; uint8_t v_isShared_2929_; uint8_t v_isSharedCheck_2938_; 
v_key_2924_ = lean_ctor_get(v_x_2923_, 0);
v_value_2925_ = lean_ctor_get(v_x_2923_, 1);
v_tail_2926_ = lean_ctor_get(v_x_2923_, 2);
v_isSharedCheck_2938_ = !lean_is_exclusive(v_x_2923_);
if (v_isSharedCheck_2938_ == 0)
{
v___x_2928_ = v_x_2923_;
v_isShared_2929_ = v_isSharedCheck_2938_;
goto v_resetjp_2927_;
}
else
{
lean_inc(v_tail_2926_);
lean_inc(v_value_2925_);
lean_inc(v_key_2924_);
lean_dec(v_x_2923_);
v___x_2928_ = lean_box(0);
v_isShared_2929_ = v_isSharedCheck_2938_;
goto v_resetjp_2927_;
}
v_resetjp_2927_:
{
uint8_t v___x_2930_; 
v___x_2930_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2924_, v_a_2921_);
if (v___x_2930_ == 0)
{
lean_object* v___x_2931_; lean_object* v___x_2933_; 
v___x_2931_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2921_, v_b_2922_, v_tail_2926_);
if (v_isShared_2929_ == 0)
{
lean_ctor_set(v___x_2928_, 2, v___x_2931_);
v___x_2933_ = v___x_2928_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v_key_2924_);
lean_ctor_set(v_reuseFailAlloc_2934_, 1, v_value_2925_);
lean_ctor_set(v_reuseFailAlloc_2934_, 2, v___x_2931_);
v___x_2933_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
return v___x_2933_;
}
}
else
{
lean_object* v___x_2936_; 
lean_dec(v_value_2925_);
lean_dec(v_key_2924_);
if (v_isShared_2929_ == 0)
{
lean_ctor_set(v___x_2928_, 1, v_b_2922_);
lean_ctor_set(v___x_2928_, 0, v_a_2921_);
v___x_2936_ = v___x_2928_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v_a_2921_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v_b_2922_);
lean_ctor_set(v_reuseFailAlloc_2937_, 2, v_tail_2926_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
else
{
lean_dec(v_b_2922_);
lean_dec_ref(v_a_2921_);
return v_x_2923_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_2939_, lean_object* v_x_2940_){
_start:
{
if (!lean_is_scalar(v_x_2940_))
{
lean_object* v_key_2941_; lean_object* v_value_2942_; lean_object* v_tail_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2966_; 
v_key_2941_ = lean_ctor_get(v_x_2940_, 0);
v_value_2942_ = lean_ctor_get(v_x_2940_, 1);
v_tail_2943_ = lean_ctor_get(v_x_2940_, 2);
v_isSharedCheck_2966_ = !lean_is_exclusive(v_x_2940_);
if (v_isSharedCheck_2966_ == 0)
{
v___x_2945_ = v_x_2940_;
v_isShared_2946_ = v_isSharedCheck_2966_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_tail_2943_);
lean_inc(v_value_2942_);
lean_inc(v_key_2941_);
lean_dec(v_x_2940_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2966_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2947_; uint64_t v___x_2948_; uint64_t v___x_2949_; uint64_t v___x_2950_; uint64_t v_fold_2951_; uint64_t v___x_2952_; uint64_t v___x_2953_; uint64_t v___x_2954_; size_t v___x_2955_; size_t v___x_2956_; size_t v___x_2957_; size_t v___x_2958_; size_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2962_; 
v___x_2947_ = lean_array_get_size(v_x_2939_);
v___x_2948_ = l_Lean_Lsp_instHashableRefIdent_hash(v_key_2941_);
v___x_2949_ = 32ULL;
v___x_2950_ = lean_uint64_shift_right(v___x_2948_, v___x_2949_);
v_fold_2951_ = lean_uint64_xor(v___x_2948_, v___x_2950_);
v___x_2952_ = 16ULL;
v___x_2953_ = lean_uint64_shift_right(v_fold_2951_, v___x_2952_);
v___x_2954_ = lean_uint64_xor(v_fold_2951_, v___x_2953_);
v___x_2955_ = lean_uint64_to_usize(v___x_2954_);
v___x_2956_ = lean_usize_of_nat(v___x_2947_);
v___x_2957_ = ((size_t)1ULL);
v___x_2958_ = lean_usize_sub(v___x_2956_, v___x_2957_);
v___x_2959_ = lean_usize_land(v___x_2955_, v___x_2958_);
v___x_2960_ = lean_array_uget_borrowed(v_x_2939_, v___x_2959_);
lean_inc(v___x_2960_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 2, v___x_2960_);
v___x_2962_ = v___x_2945_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v_key_2941_);
lean_ctor_set(v_reuseFailAlloc_2965_, 1, v_value_2942_);
lean_ctor_set(v_reuseFailAlloc_2965_, 2, v___x_2960_);
v___x_2962_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
lean_object* v___x_2963_; 
v___x_2963_ = lean_array_uset(v_x_2939_, v___x_2959_, v___x_2962_);
v_x_2939_ = v___x_2963_;
v_x_2940_ = v_tail_2943_;
goto _start;
}
}
}
else
{
return v_x_2939_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object* v_i_2967_, lean_object* v_source_2968_, lean_object* v_target_2969_){
_start:
{
lean_object* v___x_2970_; uint8_t v___x_2971_; 
v___x_2970_ = lean_array_get_size(v_source_2968_);
v___x_2971_ = lean_nat_dec_lt(v_i_2967_, v___x_2970_);
if (v___x_2971_ == 0)
{
lean_dec_ref(v_source_2968_);
lean_dec(v_i_2967_);
return v_target_2969_;
}
else
{
lean_object* v_xs_2972_; lean_object* v_es_2973_; lean_object* v___x_2974_; lean_object* v_source_2975_; lean_object* v_target_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v_xs_2972_ = lean_ensure_exclusive_array(v_source_2968_);
v_es_2973_ = lean_array_fget_borrowed(v_xs_2972_, v_i_2967_);
v___x_2974_ = lean_box(0);
v_source_2975_ = lean_array_fset_exclusive_no_dec(v_xs_2972_, v_i_2967_, v___x_2974_);
v_target_2976_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_2969_, v_es_2973_);
v___x_2977_ = lean_unsigned_to_nat(1u);
v___x_2978_ = lean_nat_add(v_i_2967_, v___x_2977_);
lean_dec(v_i_2967_);
v_i_2967_ = v___x_2978_;
v_source_2968_ = v_source_2975_;
v_target_2969_ = v_target_2976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object* v_data_2980_){
_start:
{
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v_nbuckets_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; 
v___x_2981_ = lean_array_get_size(v_data_2980_);
v___x_2982_ = lean_unsigned_to_nat(2u);
v_nbuckets_2983_ = lean_nat_mul(v___x_2981_, v___x_2982_);
v___x_2984_ = lean_unsigned_to_nat(0u);
v___x_2985_ = lean_box(0);
v___x_2986_ = lean_mk_array(v_nbuckets_2983_, v___x_2985_);
v___x_2987_ = lean_array_propagate_mark(v_data_2980_, v___x_2986_);
v___x_2988_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v___x_2984_, v_data_2980_, v___x_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object* v_m_2989_, lean_object* v_a_2990_, lean_object* v_b_2991_){
_start:
{
lean_object* v_size_2992_; lean_object* v_buckets_2993_; lean_object* v___x_2995_; uint8_t v_isShared_2996_; uint8_t v_isSharedCheck_3036_; 
v_size_2992_ = lean_ctor_get(v_m_2989_, 0);
v_buckets_2993_ = lean_ctor_get(v_m_2989_, 1);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_m_2989_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_2995_ = v_m_2989_;
v_isShared_2996_ = v_isSharedCheck_3036_;
goto v_resetjp_2994_;
}
else
{
lean_inc(v_buckets_2993_);
lean_inc(v_size_2992_);
lean_dec(v_m_2989_);
v___x_2995_ = lean_box(0);
v_isShared_2996_ = v_isSharedCheck_3036_;
goto v_resetjp_2994_;
}
v_resetjp_2994_:
{
lean_object* v___x_2997_; uint64_t v___x_2998_; uint64_t v___x_2999_; uint64_t v___x_3000_; uint64_t v_fold_3001_; uint64_t v___x_3002_; uint64_t v___x_3003_; uint64_t v___x_3004_; size_t v___x_3005_; size_t v___x_3006_; size_t v___x_3007_; size_t v___x_3008_; size_t v___x_3009_; lean_object* v_bkt_3010_; uint8_t v___x_3011_; 
v___x_2997_ = lean_array_get_size(v_buckets_2993_);
v___x_2998_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2990_);
v___x_2999_ = 32ULL;
v___x_3000_ = lean_uint64_shift_right(v___x_2998_, v___x_2999_);
v_fold_3001_ = lean_uint64_xor(v___x_2998_, v___x_3000_);
v___x_3002_ = 16ULL;
v___x_3003_ = lean_uint64_shift_right(v_fold_3001_, v___x_3002_);
v___x_3004_ = lean_uint64_xor(v_fold_3001_, v___x_3003_);
v___x_3005_ = lean_uint64_to_usize(v___x_3004_);
v___x_3006_ = lean_usize_of_nat(v___x_2997_);
v___x_3007_ = ((size_t)1ULL);
v___x_3008_ = lean_usize_sub(v___x_3006_, v___x_3007_);
v___x_3009_ = lean_usize_land(v___x_3005_, v___x_3008_);
v_bkt_3010_ = lean_array_uget_borrowed(v_buckets_2993_, v___x_3009_);
v___x_3011_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2990_, v_bkt_3010_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; lean_object* v_size_x27_3013_; lean_object* v___x_3014_; lean_object* v_buckets_x27_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; uint8_t v___x_3021_; 
v___x_3012_ = lean_unsigned_to_nat(1u);
v_size_x27_3013_ = lean_nat_add(v_size_2992_, v___x_3012_);
lean_dec(v_size_2992_);
lean_inc(v_bkt_3010_);
v___x_3014_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3014_, 0, v_a_2990_);
lean_ctor_set(v___x_3014_, 1, v_b_2991_);
lean_ctor_set(v___x_3014_, 2, v_bkt_3010_);
v_buckets_x27_3015_ = lean_array_uset(v_buckets_2993_, v___x_3009_, v___x_3014_);
v___x_3016_ = lean_unsigned_to_nat(4u);
v___x_3017_ = lean_nat_mul(v_size_x27_3013_, v___x_3016_);
v___x_3018_ = lean_unsigned_to_nat(3u);
v___x_3019_ = lean_nat_div(v___x_3017_, v___x_3018_);
lean_dec(v___x_3017_);
v___x_3020_ = lean_array_get_size(v_buckets_x27_3015_);
v___x_3021_ = lean_nat_dec_le(v___x_3019_, v___x_3020_);
lean_dec(v___x_3019_);
if (v___x_3021_ == 0)
{
lean_object* v_val_3022_; lean_object* v___x_3024_; 
v_val_3022_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_3015_);
if (v_isShared_2996_ == 0)
{
lean_ctor_set(v___x_2995_, 1, v_val_3022_);
lean_ctor_set(v___x_2995_, 0, v_size_x27_3013_);
v___x_3024_ = v___x_2995_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_size_x27_3013_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_val_3022_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
else
{
lean_object* v___x_3027_; 
if (v_isShared_2996_ == 0)
{
lean_ctor_set(v___x_2995_, 1, v_buckets_x27_3015_);
lean_ctor_set(v___x_2995_, 0, v_size_x27_3013_);
v___x_3027_ = v___x_2995_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_size_x27_3013_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v_buckets_x27_3015_);
v___x_3027_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
return v___x_3027_;
}
}
}
else
{
lean_object* v___x_3029_; lean_object* v_buckets_x27_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3034_; 
lean_inc(v_bkt_3010_);
v___x_3029_ = lean_box(0);
v_buckets_x27_3030_ = lean_array_uset(v_buckets_2993_, v___x_3009_, v___x_3029_);
v___x_3031_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2990_, v_b_2991_, v_bkt_3010_);
v___x_3032_ = lean_array_uset(v_buckets_x27_3030_, v___x_3009_, v___x_3031_);
if (v_isShared_2996_ == 0)
{
lean_ctor_set(v___x_2995_, 1, v___x_3032_);
v___x_3034_ = v___x_2995_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_size_2992_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v___x_3032_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object* v___x_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_){
_start:
{
if (!lean_is_scalar(v_a_3038_))
{
lean_object* v_key_3041_; lean_object* v_tail_3042_; uint8_t v___x_3043_; 
v_key_3041_ = lean_ctor_get(v_a_3038_, 0);
lean_inc(v_key_3041_);
v_tail_3042_ = lean_ctor_get(v_a_3038_, 2);
lean_inc(v_tail_3042_);
lean_dec_ref_known(v_a_3038_, 3);
v___x_3043_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3041_, v___x_3037_);
if (v___x_3043_ == 0)
{
lean_object* v___x_3044_; 
lean_inc_ref(v___x_3037_);
v___x_3044_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_3039_, v_key_3041_, v___x_3037_);
v_a_3038_ = v_tail_3042_;
v_a_3039_ = v___x_3044_;
goto _start;
}
else
{
lean_dec(v_key_3041_);
v_a_3038_ = v_tail_3042_;
goto _start;
}
}
else
{
lean_object* v___x_3040_; 
lean_dec_ref(v___x_3037_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v_a_3039_);
return v___x_3040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object* v___x_3047_, lean_object* v_as_3048_, size_t v_sz_3049_, size_t v_i_3050_, lean_object* v_b_3051_){
_start:
{
uint8_t v___x_3052_; 
v___x_3052_ = lean_usize_dec_lt(v_i_3050_, v_sz_3049_);
if (v___x_3052_ == 0)
{
lean_dec_ref(v___x_3047_);
return v_b_3051_;
}
else
{
lean_object* v_a_3053_; lean_object* v___x_3054_; 
v_a_3053_ = lean_array_uget_borrowed(v_as_3048_, v_i_3050_);
lean_inc(v_a_3053_);
lean_inc_ref(v___x_3047_);
v___x_3054_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(v___x_3047_, v_a_3053_, v_b_3051_);
if (lean_ptr_tag(v___x_3054_) == 0)
{
lean_object* v_a_3055_; 
lean_dec_ref(v___x_3047_);
v_a_3055_ = lean_ctor_get(v___x_3054_, 0);
lean_inc(v_a_3055_);
lean_dec_ref_known(v___x_3054_, 1);
return v_a_3055_;
}
else
{
lean_object* v_a_3056_; size_t v___x_3057_; size_t v___x_3058_; 
v_a_3056_ = lean_ctor_get(v___x_3054_, 0);
lean_inc(v_a_3056_);
lean_dec_ref_known(v___x_3054_, 1);
v___x_3057_ = ((size_t)1ULL);
v___x_3058_ = lean_usize_add(v_i_3050_, v___x_3057_);
v_i_3050_ = v___x_3058_;
v_b_3051_ = v_a_3056_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object* v___x_3060_, lean_object* v_as_3061_, lean_object* v_sz_3062_, lean_object* v_i_3063_, lean_object* v_b_3064_){
_start:
{
size_t v_sz_boxed_3065_; size_t v_i_boxed_3066_; lean_object* v_res_3067_; 
v_sz_boxed_3065_ = lean_unbox_usize(v_sz_3062_);
lean_dec(v_sz_3062_);
v_i_boxed_3066_ = lean_unbox_usize(v_i_3063_);
lean_dec(v_i_3063_);
v_res_3067_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_3060_, v_as_3061_, v_sz_boxed_3065_, v_i_boxed_3066_, v_b_3064_);
lean_dec_ref(v_as_3061_);
return v_res_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object* v_a_3068_, lean_object* v_a_3069_){
_start:
{
if (!lean_is_scalar(v_a_3068_))
{
lean_object* v_value_3071_; lean_object* v_key_3072_; lean_object* v_tail_3073_; lean_object* v_buckets_3074_; size_t v_sz_3075_; size_t v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v_value_3071_ = lean_ctor_get(v_a_3068_, 1);
lean_inc(v_value_3071_);
v_key_3072_ = lean_ctor_get(v_a_3068_, 0);
lean_inc(v_key_3072_);
v_tail_3073_ = lean_ctor_get(v_a_3068_, 2);
lean_inc(v_tail_3073_);
lean_dec_ref_known(v_a_3068_, 3);
v_buckets_3074_ = lean_ctor_get(v_value_3071_, 1);
lean_inc_ref(v_buckets_3074_);
lean_dec(v_value_3071_);
v_sz_3075_ = lean_array_size(v_buckets_3074_);
v___x_3076_ = ((size_t)0ULL);
v___x_3077_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_buckets_3074_, v_sz_3075_, v___x_3076_, v_key_3072_);
v___x_3078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_3077_, v_buckets_3074_, v_sz_3075_, v___x_3076_, v_a_3069_);
lean_dec_ref(v_buckets_3074_);
v_a_3068_ = v_tail_3073_;
v_a_3069_ = v___x_3078_;
goto _start;
}
else
{
lean_object* v___x_3070_; 
v___x_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3070_, 0, v_a_3069_);
return v___x_3070_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object* v_as_3080_, size_t v_sz_3081_, size_t v_i_3082_, lean_object* v_b_3083_){
_start:
{
uint8_t v___x_3084_; 
v___x_3084_ = lean_usize_dec_lt(v_i_3082_, v_sz_3081_);
if (v___x_3084_ == 0)
{
return v_b_3083_;
}
else
{
lean_object* v_a_3085_; lean_object* v___x_3086_; 
v_a_3085_ = lean_array_uget_borrowed(v_as_3080_, v_i_3082_);
lean_inc(v_a_3085_);
v___x_3086_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(v_a_3085_, v_b_3083_);
if (lean_ptr_tag(v___x_3086_) == 0)
{
lean_object* v_a_3087_; 
v_a_3087_ = lean_ctor_get(v___x_3086_, 0);
lean_inc(v_a_3087_);
lean_dec_ref_known(v___x_3086_, 1);
return v_a_3087_;
}
else
{
lean_object* v_a_3088_; size_t v___x_3089_; size_t v___x_3090_; 
v_a_3088_ = lean_ctor_get(v___x_3086_, 0);
lean_inc(v_a_3088_);
lean_dec_ref_known(v___x_3086_, 1);
v___x_3089_ = ((size_t)1ULL);
v___x_3090_ = lean_usize_add(v_i_3082_, v___x_3089_);
v_i_3082_ = v___x_3090_;
v_b_3083_ = v_a_3088_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object* v_as_3092_, lean_object* v_sz_3093_, lean_object* v_i_3094_, lean_object* v_b_3095_){
_start:
{
size_t v_sz_boxed_3096_; size_t v_i_boxed_3097_; lean_object* v_res_3098_; 
v_sz_boxed_3096_ = lean_unbox_usize(v_sz_3093_);
lean_dec(v_sz_3093_);
v_i_boxed_3097_ = lean_unbox_usize(v_i_3094_);
lean_dec(v_i_3094_);
v_res_3098_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_as_3092_, v_sz_boxed_3096_, v_i_boxed_3097_, v_b_3095_);
lean_dec_ref(v_as_3092_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object* v_a_3099_, lean_object* v_x_3100_){
_start:
{
if (!lean_is_scalar(v_x_3100_))
{
lean_object* v_key_3101_; lean_object* v_value_3102_; lean_object* v_tail_3103_; lean_object* v___x_3105_; uint8_t v_isShared_3106_; uint8_t v_isSharedCheck_3112_; 
v_key_3101_ = lean_ctor_get(v_x_3100_, 0);
v_value_3102_ = lean_ctor_get(v_x_3100_, 1);
v_tail_3103_ = lean_ctor_get(v_x_3100_, 2);
v_isSharedCheck_3112_ = !lean_is_exclusive(v_x_3100_);
if (v_isSharedCheck_3112_ == 0)
{
v___x_3105_ = v_x_3100_;
v_isShared_3106_ = v_isSharedCheck_3112_;
goto v_resetjp_3104_;
}
else
{
lean_inc(v_tail_3103_);
lean_inc(v_value_3102_);
lean_inc(v_key_3101_);
lean_dec(v_x_3100_);
v___x_3105_ = lean_box(0);
v_isShared_3106_ = v_isSharedCheck_3112_;
goto v_resetjp_3104_;
}
v_resetjp_3104_:
{
uint8_t v___x_3107_; 
v___x_3107_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3101_, v_a_3099_);
if (v___x_3107_ == 0)
{
lean_object* v___x_3108_; lean_object* v___x_3110_; 
v___x_3108_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3099_, v_tail_3103_);
if (v_isShared_3106_ == 0)
{
lean_ctor_set(v___x_3105_, 2, v___x_3108_);
v___x_3110_ = v___x_3105_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_key_3101_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_value_3102_);
lean_ctor_set(v_reuseFailAlloc_3111_, 2, v___x_3108_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
else
{
lean_del_object(v___x_3105_);
lean_dec(v_value_3102_);
lean_dec(v_key_3101_);
return v_tail_3103_;
}
}
}
else
{
return v_x_3100_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object* v_a_3113_, lean_object* v_x_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3113_, v_x_3114_);
lean_dec_ref(v_a_3113_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object* v_m_3116_, lean_object* v_a_3117_){
_start:
{
lean_object* v_size_3118_; lean_object* v_buckets_3119_; lean_object* v___x_3120_; uint64_t v___x_3121_; uint64_t v___x_3122_; uint64_t v___x_3123_; uint64_t v_fold_3124_; uint64_t v___x_3125_; uint64_t v___x_3126_; uint64_t v___x_3127_; size_t v___x_3128_; size_t v___x_3129_; size_t v___x_3130_; size_t v___x_3131_; size_t v___x_3132_; lean_object* v_bkt_3133_; uint8_t v___x_3134_; 
v_size_3118_ = lean_ctor_get(v_m_3116_, 0);
v_buckets_3119_ = lean_ctor_get(v_m_3116_, 1);
v___x_3120_ = lean_array_get_size(v_buckets_3119_);
v___x_3121_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3117_);
v___x_3122_ = 32ULL;
v___x_3123_ = lean_uint64_shift_right(v___x_3121_, v___x_3122_);
v_fold_3124_ = lean_uint64_xor(v___x_3121_, v___x_3123_);
v___x_3125_ = 16ULL;
v___x_3126_ = lean_uint64_shift_right(v_fold_3124_, v___x_3125_);
v___x_3127_ = lean_uint64_xor(v_fold_3124_, v___x_3126_);
v___x_3128_ = lean_uint64_to_usize(v___x_3127_);
v___x_3129_ = lean_usize_of_nat(v___x_3120_);
v___x_3130_ = ((size_t)1ULL);
v___x_3131_ = lean_usize_sub(v___x_3129_, v___x_3130_);
v___x_3132_ = lean_usize_land(v___x_3128_, v___x_3131_);
v_bkt_3133_ = lean_array_uget_borrowed(v_buckets_3119_, v___x_3132_);
v___x_3134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_3117_, v_bkt_3133_);
if (v___x_3134_ == 0)
{
return v_m_3116_;
}
else
{
lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3147_; 
lean_inc(v_bkt_3133_);
lean_inc_ref(v_buckets_3119_);
lean_inc(v_size_3118_);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_m_3116_);
if (v_isSharedCheck_3147_ == 0)
{
lean_object* v_unused_3148_; lean_object* v_unused_3149_; 
v_unused_3148_ = lean_ctor_get(v_m_3116_, 1);
lean_dec(v_unused_3148_);
v_unused_3149_ = lean_ctor_get(v_m_3116_, 0);
lean_dec(v_unused_3149_);
v___x_3136_ = v_m_3116_;
v_isShared_3137_ = v_isSharedCheck_3147_;
goto v_resetjp_3135_;
}
else
{
lean_dec(v_m_3116_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3147_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
lean_object* v___x_3138_; lean_object* v_buckets_x27_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3145_; 
v___x_3138_ = lean_box(0);
v_buckets_x27_3139_ = lean_array_uset(v_buckets_3119_, v___x_3132_, v___x_3138_);
v___x_3140_ = lean_unsigned_to_nat(1u);
v___x_3141_ = lean_nat_sub(v_size_3118_, v___x_3140_);
lean_dec(v_size_3118_);
v___x_3142_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3117_, v_bkt_3133_);
v___x_3143_ = lean_array_uset(v_buckets_x27_3139_, v___x_3132_, v___x_3142_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set(v___x_3136_, 1, v___x_3143_);
lean_ctor_set(v___x_3136_, 0, v___x_3141_);
v___x_3145_ = v___x_3136_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3141_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v___x_3143_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
return v___x_3145_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object* v_m_3150_, lean_object* v_a_3151_){
_start:
{
lean_object* v_res_3152_; 
v_res_3152_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_3150_, v_a_3151_);
lean_dec_ref(v_a_3151_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object* v_m_3153_, lean_object* v_a_3154_, lean_object* v_b_3155_){
_start:
{
lean_object* v_size_3156_; lean_object* v_buckets_3157_; lean_object* v___x_3158_; uint64_t v___x_3159_; uint64_t v___x_3160_; uint64_t v___x_3161_; uint64_t v_fold_3162_; uint64_t v___x_3163_; uint64_t v___x_3164_; uint64_t v___x_3165_; size_t v___x_3166_; size_t v___x_3167_; size_t v___x_3168_; size_t v___x_3169_; size_t v___x_3170_; lean_object* v_bkt_3171_; uint8_t v___x_3172_; 
v_size_3156_ = lean_ctor_get(v_m_3153_, 0);
v_buckets_3157_ = lean_ctor_get(v_m_3153_, 1);
v___x_3158_ = lean_array_get_size(v_buckets_3157_);
v___x_3159_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3154_);
v___x_3160_ = 32ULL;
v___x_3161_ = lean_uint64_shift_right(v___x_3159_, v___x_3160_);
v_fold_3162_ = lean_uint64_xor(v___x_3159_, v___x_3161_);
v___x_3163_ = 16ULL;
v___x_3164_ = lean_uint64_shift_right(v_fold_3162_, v___x_3163_);
v___x_3165_ = lean_uint64_xor(v_fold_3162_, v___x_3164_);
v___x_3166_ = lean_uint64_to_usize(v___x_3165_);
v___x_3167_ = lean_usize_of_nat(v___x_3158_);
v___x_3168_ = ((size_t)1ULL);
v___x_3169_ = lean_usize_sub(v___x_3167_, v___x_3168_);
v___x_3170_ = lean_usize_land(v___x_3166_, v___x_3169_);
v_bkt_3171_ = lean_array_uget_borrowed(v_buckets_3157_, v___x_3170_);
v___x_3172_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_3154_, v_bkt_3171_);
if (v___x_3172_ == 0)
{
lean_object* v___x_3174_; uint8_t v_isShared_3175_; uint8_t v_isSharedCheck_3193_; 
lean_inc_ref(v_buckets_3157_);
lean_inc(v_size_3156_);
v_isSharedCheck_3193_ = !lean_is_exclusive(v_m_3153_);
if (v_isSharedCheck_3193_ == 0)
{
lean_object* v_unused_3194_; lean_object* v_unused_3195_; 
v_unused_3194_ = lean_ctor_get(v_m_3153_, 1);
lean_dec(v_unused_3194_);
v_unused_3195_ = lean_ctor_get(v_m_3153_, 0);
lean_dec(v_unused_3195_);
v___x_3174_ = v_m_3153_;
v_isShared_3175_ = v_isSharedCheck_3193_;
goto v_resetjp_3173_;
}
else
{
lean_dec(v_m_3153_);
v___x_3174_ = lean_box(0);
v_isShared_3175_ = v_isSharedCheck_3193_;
goto v_resetjp_3173_;
}
v_resetjp_3173_:
{
lean_object* v___x_3176_; lean_object* v_size_x27_3177_; lean_object* v___x_3178_; lean_object* v_buckets_x27_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3176_ = lean_unsigned_to_nat(1u);
v_size_x27_3177_ = lean_nat_add(v_size_3156_, v___x_3176_);
lean_dec(v_size_3156_);
lean_inc(v_bkt_3171_);
v___x_3178_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3178_, 0, v_a_3154_);
lean_ctor_set(v___x_3178_, 1, v_b_3155_);
lean_ctor_set(v___x_3178_, 2, v_bkt_3171_);
v_buckets_x27_3179_ = lean_array_uset(v_buckets_3157_, v___x_3170_, v___x_3178_);
v___x_3180_ = lean_unsigned_to_nat(4u);
v___x_3181_ = lean_nat_mul(v_size_x27_3177_, v___x_3180_);
v___x_3182_ = lean_unsigned_to_nat(3u);
v___x_3183_ = lean_nat_div(v___x_3181_, v___x_3182_);
lean_dec(v___x_3181_);
v___x_3184_ = lean_array_get_size(v_buckets_x27_3179_);
v___x_3185_ = lean_nat_dec_le(v___x_3183_, v___x_3184_);
lean_dec(v___x_3183_);
if (v___x_3185_ == 0)
{
lean_object* v_val_3186_; lean_object* v___x_3188_; 
v_val_3186_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_3179_);
if (v_isShared_3175_ == 0)
{
lean_ctor_set(v___x_3174_, 1, v_val_3186_);
lean_ctor_set(v___x_3174_, 0, v_size_x27_3177_);
v___x_3188_ = v___x_3174_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_size_x27_3177_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v_val_3186_);
v___x_3188_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
return v___x_3188_;
}
}
else
{
lean_object* v___x_3191_; 
if (v_isShared_3175_ == 0)
{
lean_ctor_set(v___x_3174_, 1, v_buckets_x27_3179_);
lean_ctor_set(v___x_3174_, 0, v_size_x27_3177_);
v___x_3191_ = v___x_3174_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_size_x27_3177_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v_buckets_x27_3179_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
else
{
lean_dec(v_b_3155_);
lean_dec_ref(v_a_3154_);
return v_m_3153_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object* v_a_3196_, lean_object* v_fallback_3197_, lean_object* v_x_3198_){
_start:
{
if (!lean_is_scalar(v_x_3198_))
{
lean_object* v_key_3199_; lean_object* v_value_3200_; lean_object* v_tail_3201_; uint8_t v___x_3202_; 
v_key_3199_ = lean_ctor_get(v_x_3198_, 0);
v_value_3200_ = lean_ctor_get(v_x_3198_, 1);
v_tail_3201_ = lean_ctor_get(v_x_3198_, 2);
v___x_3202_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3199_, v_a_3196_);
if (v___x_3202_ == 0)
{
v_x_3198_ = v_tail_3201_;
goto _start;
}
else
{
lean_inc(v_value_3200_);
return v_value_3200_;
}
}
else
{
lean_inc(v_fallback_3197_);
return v_fallback_3197_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object* v_a_3204_, lean_object* v_fallback_3205_, lean_object* v_x_3206_){
_start:
{
lean_object* v_res_3207_; 
v_res_3207_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3204_, v_fallback_3205_, v_x_3206_);
lean_dec(v_x_3206_);
lean_dec(v_fallback_3205_);
lean_dec_ref(v_a_3204_);
return v_res_3207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object* v_m_3208_, lean_object* v_a_3209_, lean_object* v_fallback_3210_){
_start:
{
lean_object* v_buckets_3211_; lean_object* v___x_3212_; uint64_t v___x_3213_; uint64_t v___x_3214_; uint64_t v___x_3215_; uint64_t v_fold_3216_; uint64_t v___x_3217_; uint64_t v___x_3218_; uint64_t v___x_3219_; size_t v___x_3220_; size_t v___x_3221_; size_t v___x_3222_; size_t v___x_3223_; size_t v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
v_buckets_3211_ = lean_ctor_get(v_m_3208_, 1);
v___x_3212_ = lean_array_get_size(v_buckets_3211_);
v___x_3213_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3209_);
v___x_3214_ = 32ULL;
v___x_3215_ = lean_uint64_shift_right(v___x_3213_, v___x_3214_);
v_fold_3216_ = lean_uint64_xor(v___x_3213_, v___x_3215_);
v___x_3217_ = 16ULL;
v___x_3218_ = lean_uint64_shift_right(v_fold_3216_, v___x_3217_);
v___x_3219_ = lean_uint64_xor(v_fold_3216_, v___x_3218_);
v___x_3220_ = lean_uint64_to_usize(v___x_3219_);
v___x_3221_ = lean_usize_of_nat(v___x_3212_);
v___x_3222_ = ((size_t)1ULL);
v___x_3223_ = lean_usize_sub(v___x_3221_, v___x_3222_);
v___x_3224_ = lean_usize_land(v___x_3220_, v___x_3223_);
v___x_3225_ = lean_array_uget_borrowed(v_buckets_3211_, v___x_3224_);
v___x_3226_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3209_, v_fallback_3210_, v___x_3225_);
return v___x_3226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object* v_m_3227_, lean_object* v_a_3228_, lean_object* v_fallback_3229_){
_start:
{
lean_object* v_res_3230_; 
v_res_3230_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3227_, v_a_3228_, v_fallback_3229_);
lean_dec(v_fallback_3229_);
lean_dec_ref(v_a_3228_);
lean_dec_ref(v_m_3227_);
return v_res_3230_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3231_ = lean_box(0);
v___x_3232_ = lean_unsigned_to_nat(16u);
v___x_3233_ = lean_mk_array(v___x_3232_, v___x_3231_);
return v___x_3233_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3234_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0);
v___x_3235_ = lean_unsigned_to_nat(0u);
v___x_3236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3235_);
lean_ctor_set(v___x_3236_, 1, v___x_3234_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object* v_idMap_3237_, lean_object* v_classesById_3238_, lean_object* v_id_3239_){
_start:
{
lean_object* v_representative_3240_; lean_object* v___x_3241_; lean_object* v_class_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v_class_3245_; lean_object* v___x_3246_; 
lean_inc_ref(v_id_3239_);
v_representative_3240_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_3237_, v_id_3239_);
v___x_3241_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_class_3242_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_classesById_3238_, v_representative_3240_, v___x_3241_);
v___x_3243_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_classesById_3238_, v_representative_3240_);
v___x_3244_ = lean_box(0);
v_class_3245_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_class_3242_, v_id_3239_, v___x_3244_);
v___x_3246_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v___x_3243_, v_representative_3240_, v_class_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object* v_idMap_3247_, lean_object* v_classesById_3248_, lean_object* v_id_3249_){
_start:
{
lean_object* v_res_3250_; 
v_res_3250_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3247_, v_classesById_3248_, v_id_3249_);
lean_dec_ref(v_idMap_3247_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object* v_idMap_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_){
_start:
{
if (!lean_is_scalar(v_a_3252_))
{
lean_object* v_key_3255_; lean_object* v_value_3256_; lean_object* v_tail_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; 
v_key_3255_ = lean_ctor_get(v_a_3252_, 0);
lean_inc(v_key_3255_);
v_value_3256_ = lean_ctor_get(v_a_3252_, 1);
lean_inc(v_value_3256_);
v_tail_3257_ = lean_ctor_get(v_a_3252_, 2);
lean_inc(v_tail_3257_);
lean_dec_ref_known(v_a_3252_, 3);
v___x_3258_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3251_, v_a_3253_, v_key_3255_);
v___x_3259_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3251_, v___x_3258_, v_value_3256_);
v_a_3252_ = v_tail_3257_;
v_a_3253_ = v___x_3259_;
goto _start;
}
else
{
lean_object* v___x_3254_; 
v___x_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3254_, 0, v_a_3253_);
return v___x_3254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object* v_idMap_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v_res_3264_; 
v_res_3264_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3261_, v_a_3262_, v_a_3263_);
lean_dec_ref(v_idMap_3261_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object* v_idMap_3265_, lean_object* v_as_3266_, size_t v_sz_3267_, size_t v_i_3268_, lean_object* v_b_3269_){
_start:
{
uint8_t v___x_3270_; 
v___x_3270_ = lean_usize_dec_lt(v_i_3268_, v_sz_3267_);
if (v___x_3270_ == 0)
{
return v_b_3269_;
}
else
{
lean_object* v_a_3271_; lean_object* v___x_3272_; 
v_a_3271_ = lean_array_uget_borrowed(v_as_3266_, v_i_3268_);
lean_inc(v_a_3271_);
v___x_3272_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3265_, v_a_3271_, v_b_3269_);
if (lean_ptr_tag(v___x_3272_) == 0)
{
lean_object* v_a_3273_; 
v_a_3273_ = lean_ctor_get(v___x_3272_, 0);
lean_inc(v_a_3273_);
lean_dec_ref_known(v___x_3272_, 1);
return v_a_3273_;
}
else
{
lean_object* v_a_3274_; size_t v___x_3275_; size_t v___x_3276_; 
v_a_3274_ = lean_ctor_get(v___x_3272_, 0);
lean_inc(v_a_3274_);
lean_dec_ref_known(v___x_3272_, 1);
v___x_3275_ = ((size_t)1ULL);
v___x_3276_ = lean_usize_add(v_i_3268_, v___x_3275_);
v_i_3268_ = v___x_3276_;
v_b_3269_ = v_a_3274_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object* v_idMap_3278_, lean_object* v_as_3279_, lean_object* v_sz_3280_, lean_object* v_i_3281_, lean_object* v_b_3282_){
_start:
{
size_t v_sz_boxed_3283_; size_t v_i_boxed_3284_; lean_object* v_res_3285_; 
v_sz_boxed_3283_ = lean_unbox_usize(v_sz_3280_);
lean_dec(v_sz_3280_);
v_i_boxed_3284_ = lean_unbox_usize(v_i_3281_);
lean_dec(v_i_3281_);
v_res_3285_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3278_, v_as_3279_, v_sz_boxed_3283_, v_i_boxed_3284_, v_b_3282_);
lean_dec_ref(v_as_3279_);
lean_dec_ref(v_idMap_3278_);
return v_res_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object* v_idMap_3286_){
_start:
{
lean_object* v_buckets_3287_; lean_object* v_classesById_3288_; size_t v_sz_3289_; size_t v___x_3290_; lean_object* v___x_3291_; lean_object* v_buckets_3292_; size_t v_sz_3293_; lean_object* v___x_3294_; 
v_buckets_3287_ = lean_ctor_get(v_idMap_3286_, 1);
v_classesById_3288_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_sz_3289_ = lean_array_size(v_buckets_3287_);
v___x_3290_ = ((size_t)0ULL);
v___x_3291_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3286_, v_buckets_3287_, v_sz_3289_, v___x_3290_, v_classesById_3288_);
v_buckets_3292_ = lean_ctor_get(v___x_3291_, 1);
lean_inc_ref(v_buckets_3292_);
lean_dec_ref(v___x_3291_);
v_sz_3293_ = lean_array_size(v_buckets_3292_);
v___x_3294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_buckets_3292_, v_sz_3293_, v___x_3290_, v_classesById_3288_);
lean_dec_ref(v_buckets_3292_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object* v_idMap_3295_){
_start:
{
lean_object* v_res_3296_; 
v_res_3296_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v_idMap_3295_);
lean_dec_ref(v_idMap_3295_);
return v_res_3296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object* v_00_u03b2_3297_, lean_object* v_m_3298_, lean_object* v_a_3299_, lean_object* v_fallback_3300_){
_start:
{
lean_object* v___x_3301_; 
v___x_3301_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3298_, v_a_3299_, v_fallback_3300_);
return v___x_3301_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object* v_00_u03b2_3302_, lean_object* v_m_3303_, lean_object* v_a_3304_, lean_object* v_fallback_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(v_00_u03b2_3302_, v_m_3303_, v_a_3304_, v_fallback_3305_);
lean_dec(v_fallback_3305_);
lean_dec_ref(v_a_3304_);
lean_dec_ref(v_m_3303_);
return v_res_3306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object* v_00_u03b2_3307_, lean_object* v_m_3308_, lean_object* v_a_3309_){
_start:
{
lean_object* v___x_3310_; 
v___x_3310_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_3308_, v_a_3309_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object* v_00_u03b2_3311_, lean_object* v_m_3312_, lean_object* v_a_3313_){
_start:
{
lean_object* v_res_3314_; 
v_res_3314_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(v_00_u03b2_3311_, v_m_3312_, v_a_3313_);
lean_dec_ref(v_a_3313_);
return v_res_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object* v_00_u03b2_3315_, lean_object* v_m_3316_, lean_object* v_a_3317_, lean_object* v_b_3318_){
_start:
{
lean_object* v___x_3319_; 
v___x_3319_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_m_3316_, v_a_3317_, v_b_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object* v_00_u03b2_3320_, lean_object* v_m_3321_, lean_object* v_a_3322_, lean_object* v_b_3323_){
_start:
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_m_3321_, v_a_3322_, v_b_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object* v_00_u03b2_3325_, lean_object* v_a_3326_, lean_object* v_fallback_3327_, lean_object* v_x_3328_){
_start:
{
lean_object* v___x_3329_; 
v___x_3329_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3326_, v_fallback_3327_, v_x_3328_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3330_, lean_object* v_a_3331_, lean_object* v_fallback_3332_, lean_object* v_x_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(v_00_u03b2_3330_, v_a_3331_, v_fallback_3332_, v_x_3333_);
lean_dec(v_x_3333_);
lean_dec(v_fallback_3332_);
lean_dec_ref(v_a_3331_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object* v_00_u03b2_3335_, lean_object* v_a_3336_, lean_object* v_x_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3336_, v_x_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3339_, lean_object* v_a_3340_, lean_object* v_x_3341_){
_start:
{
lean_object* v_res_3342_; 
v_res_3342_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(v_00_u03b2_3339_, v_a_3340_, v_x_3341_);
lean_dec_ref(v_a_3340_);
return v_res_3342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object* v_00_u03b2_3343_, lean_object* v_data_3344_){
_start:
{
lean_object* v___x_3345_; 
v___x_3345_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_data_3344_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object* v_00_u03b2_3346_, lean_object* v_a_3347_, lean_object* v_b_3348_, lean_object* v_x_3349_){
_start:
{
lean_object* v___x_3350_; 
v___x_3350_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_3347_, v_b_3348_, v_x_3349_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_3351_, lean_object* v_i_3352_, lean_object* v_source_3353_, lean_object* v_target_3354_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v_i_3352_, v_source_3353_, v_target_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object* v_00_u03b2_3356_, lean_object* v_x_3357_, lean_object* v_x_3358_){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_x_3357_, v_x_3358_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object* v_id_3360_, lean_object* v_baseId_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; uint8_t v___x_3365_; 
v___x_3363_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3362_, v_id_3360_);
v___x_3364_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3362_, v_baseId_3361_);
v___x_3365_ = l_Lean_Lsp_instBEqRefIdent_beq(v___x_3364_, v___x_3363_);
if (v___x_3365_ == 0)
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
v___x_3366_ = lean_box(0);
v___x_3367_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_3362_, v___x_3363_, v___x_3364_);
v___x_3368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3366_);
lean_ctor_set(v___x_3368_, 1, v___x_3367_);
return v___x_3368_;
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
lean_dec_ref(v___x_3364_);
lean_dec_ref(v___x_3363_);
v___x_3369_ = lean_box(0);
v___x_3370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3369_);
lean_ctor_set(v___x_3370_, 1, v_a_3362_);
return v___x_3370_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object* v_ci_3371_, lean_object* v_info_3372_, lean_object* v_x_3373_, lean_object* v___y_3374_){
_start:
{
if (lean_ptr_tag(v_info_3372_) == 11)
{
lean_object* v_toCommandContextInfo_3375_; lean_object* v_i_3376_; lean_object* v_env_3377_; lean_object* v___x_3378_; lean_object* v_mainModule_3379_; lean_object* v_id_3380_; lean_object* v_baseId_3381_; uint8_t v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v_toCommandContextInfo_3375_ = lean_ctor_get(v_ci_3371_, 0);
v_i_3376_ = lean_ctor_get(v_info_3372_, 0);
lean_inc_ref(v_i_3376_);
lean_dec_ref_known(v_info_3372_, 1);
v_env_3377_ = lean_ctor_get(v_toCommandContextInfo_3375_, 0);
v___x_3378_ = l_Lean_Environment_header(v_env_3377_);
v_mainModule_3379_ = lean_ctor_get(v___x_3378_, 0);
lean_inc(v_mainModule_3379_);
lean_dec_ref(v___x_3378_);
v_id_3380_ = lean_ctor_get(v_i_3376_, 1);
lean_inc(v_id_3380_);
v_baseId_3381_ = lean_ctor_get(v_i_3376_, 2);
lean_inc(v_baseId_3381_);
lean_dec_ref(v_i_3376_);
v___x_3382_ = 1;
v___x_3383_ = l_Lean_Name_toString(v_mainModule_3379_, v___x_3382_);
v___x_3384_ = l_Lean_Name_toString(v_id_3380_, v___x_3382_);
lean_inc_ref(v___x_3383_);
v___x_3385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3383_);
lean_ctor_set(v___x_3385_, 1, v___x_3384_);
v___x_3386_ = l_Lean_Name_toString(v_baseId_3381_, v___x_3382_);
v___x_3387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3383_);
lean_ctor_set(v___x_3387_, 1, v___x_3386_);
v___x_3388_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v___x_3385_, v___x_3387_, v___y_3374_);
return v___x_3388_;
}
else
{
lean_object* v___x_3389_; lean_object* v___x_3390_; 
lean_dec_ref(v_info_3372_);
v___x_3389_ = lean_box(0);
v___x_3390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3389_);
lean_ctor_set(v___x_3390_, 1, v___y_3374_);
return v___x_3390_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object* v_ci_3391_, lean_object* v_info_3392_, lean_object* v_x_3393_, lean_object* v___y_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(v_ci_3391_, v_info_3392_, v_x_3393_, v___y_3394_);
lean_dec_ref(v_x_3393_);
lean_dec_ref(v_ci_3391_);
return v_res_3395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object* v_x_3396_, lean_object* v_x_3397_, lean_object* v_x_3398_, lean_object* v___y_3399_){
_start:
{
uint8_t v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v___x_3400_ = 1;
v___x_3401_ = lean_box(v___x_3400_);
v___x_3402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3402_, 0, v___x_3401_);
lean_ctor_set(v___x_3402_, 1, v___y_3399_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object* v_x_3403_, lean_object* v_x_3404_, lean_object* v_x_3405_, lean_object* v___y_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(v_x_3403_, v_x_3404_, v_x_3405_, v___y_3406_);
lean_dec_ref(v_x_3405_);
lean_dec_ref(v_x_3404_);
lean_dec_ref(v_x_3403_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_3408_, lean_object* v___y_3409_){
_start:
{
lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___f_3412_; lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___f_3415_; lean_object* v___f_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___f_3420_; lean_object* v___f_3421_; lean_object* v___f_3422_; lean_object* v___f_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_1375__overap_3432_; lean_object* v___x_3433_; 
v___f_3410_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_3411_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_3412_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_3413_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_3414_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_3415_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_3416_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_3417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3417_, 0, v___f_3410_);
lean_ctor_set(v___x_3417_, 1, v___f_3411_);
v___x_3418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
lean_ctor_set(v___x_3418_, 1, v___f_3412_);
lean_ctor_set(v___x_3418_, 2, v___f_3413_);
lean_ctor_set(v___x_3418_, 3, v___f_3414_);
lean_ctor_set(v___x_3418_, 4, v___f_3415_);
v___x_3419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
lean_ctor_set(v___x_3419_, 1, v___f_3416_);
lean_inc_ref_n(v___x_3419_, 6);
v___f_3420_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3420_, 0, v___x_3419_);
v___f_3421_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3421_, 0, v___x_3419_);
v___f_3422_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_3422_, 0, v___x_3419_);
v___f_3423_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_3423_, 0, v___x_3419_);
v___x_3424_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_3424_, 0, lean_box(0));
lean_closure_set(v___x_3424_, 1, lean_box(0));
lean_closure_set(v___x_3424_, 2, v___x_3419_);
v___x_3425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3424_);
lean_ctor_set(v___x_3425_, 1, v___f_3420_);
v___x_3426_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_3426_, 0, lean_box(0));
lean_closure_set(v___x_3426_, 1, lean_box(0));
lean_closure_set(v___x_3426_, 2, v___x_3419_);
v___x_3427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3425_);
lean_ctor_set(v___x_3427_, 1, v___x_3426_);
lean_ctor_set(v___x_3427_, 2, v___f_3421_);
lean_ctor_set(v___x_3427_, 3, v___f_3422_);
lean_ctor_set(v___x_3427_, 4, v___f_3423_);
v___x_3428_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_3428_, 0, lean_box(0));
lean_closure_set(v___x_3428_, 1, lean_box(0));
lean_closure_set(v___x_3428_, 2, v___x_3419_);
v___x_3429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3429_, 0, v___x_3427_);
lean_ctor_set(v___x_3429_, 1, v___x_3428_);
v___x_3430_ = lean_box(0);
v___x_3431_ = l_instInhabitedOfMonad___redArg(v___x_3429_, v___x_3430_);
v___x_1375__overap_3432_ = lean_panic_fn_borrowed(v___x_3431_, v_msg_3408_);
lean_dec(v___x_3431_);
v___x_3433_ = lean_apply_1(v___x_1375__overap_3432_, v___y_3409_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object* v_preNode_3434_, lean_object* v_postNode_3435_, lean_object* v_x_3436_, lean_object* v_x_3437_, lean_object* v___y_3438_){
_start:
{
switch(lean_ptr_tag(v_x_3437_))
{
case 0:
{
lean_object* v_i_3439_; lean_object* v_t_3440_; lean_object* v___x_3441_; 
v_i_3439_ = lean_ctor_get(v_x_3437_, 0);
lean_inc_ref(v_i_3439_);
v_t_3440_ = lean_ctor_get(v_x_3437_, 1);
lean_inc_ref(v_t_3440_);
lean_dec_ref_known(v_x_3437_, 2);
v___x_3441_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_3439_, v_x_3436_);
v_x_3436_ = v___x_3441_;
v_x_3437_ = v_t_3440_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_x_3436_))
{
lean_object* v_i_3445_; lean_object* v_children_3446_; lean_object* v_val_3447_; lean_object* v___x_3448_; lean_object* v_fst_3449_; uint8_t v___x_3450_; 
v_i_3445_ = lean_ctor_get(v_x_3437_, 0);
lean_inc_ref_n(v_i_3445_, 2);
v_children_3446_ = lean_ctor_get(v_x_3437_, 1);
lean_inc_ref_n(v_children_3446_, 2);
lean_dec_ref_known(v_x_3437_, 2);
v_val_3447_ = lean_ctor_get(v_x_3436_, 0);
lean_inc_n(v_val_3447_, 2);
lean_inc_ref(v_preNode_3434_);
v___x_3448_ = lean_apply_4(v_preNode_3434_, v_val_3447_, v_i_3445_, v_children_3446_, v___y_3438_);
v_fst_3449_ = lean_ctor_get(v___x_3448_, 0);
lean_inc(v_fst_3449_);
v___x_3450_ = lean_unbox(v_fst_3449_);
lean_dec(v_fst_3449_);
if (v___x_3450_ == 0)
{
lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3469_; 
lean_dec_ref(v_preNode_3434_);
v_isSharedCheck_3469_ = !lean_is_exclusive(v_x_3436_);
if (v_isSharedCheck_3469_ == 0)
{
lean_object* v_unused_3470_; 
v_unused_3470_ = lean_ctor_get(v_x_3436_, 0);
lean_dec(v_unused_3470_);
v___x_3452_ = v_x_3436_;
v_isShared_3453_ = v_isSharedCheck_3469_;
goto v_resetjp_3451_;
}
else
{
lean_dec(v_x_3436_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3469_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v_snd_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v_fst_3457_; lean_object* v_snd_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3468_; 
v_snd_3454_ = lean_ctor_get(v___x_3448_, 1);
lean_inc(v_snd_3454_);
lean_dec_ref(v___x_3448_);
v___x_3455_ = lean_box(0);
v___x_3456_ = lean_apply_5(v_postNode_3435_, v_val_3447_, v_i_3445_, v_children_3446_, v___x_3455_, v_snd_3454_);
v_fst_3457_ = lean_ctor_get(v___x_3456_, 0);
v_snd_3458_ = lean_ctor_get(v___x_3456_, 1);
v_isSharedCheck_3468_ = !lean_is_exclusive(v___x_3456_);
if (v_isSharedCheck_3468_ == 0)
{
v___x_3460_ = v___x_3456_;
v_isShared_3461_ = v_isSharedCheck_3468_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_snd_3458_);
lean_inc(v_fst_3457_);
lean_dec(v___x_3456_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3468_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v___x_3463_; 
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 0, v_fst_3457_);
v___x_3463_ = v___x_3452_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v_fst_3457_);
v___x_3463_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
lean_object* v___x_3465_; 
if (v_isShared_3461_ == 0)
{
lean_ctor_set(v___x_3460_, 0, v___x_3463_);
v___x_3465_ = v___x_3460_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___x_3463_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v_snd_3458_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
else
{
lean_object* v_snd_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v_fst_3476_; lean_object* v_snd_3477_; lean_object* v___x_3478_; lean_object* v_fst_3479_; lean_object* v_snd_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3488_; 
v_snd_3471_ = lean_ctor_get(v___x_3448_, 1);
lean_inc(v_snd_3471_);
lean_dec_ref(v___x_3448_);
v___x_3472_ = l_Lean_Elab_Info_updateContext_x3f(v_x_3436_, v_i_3445_);
v___x_3473_ = l_Lean_PersistentArray_toList___redArg(v_children_3446_);
v___x_3474_ = lean_box(0);
lean_inc_ref(v_postNode_3435_);
v___x_3475_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_3434_, v_postNode_3435_, v___x_3472_, v___x_3473_, v___x_3474_, v_snd_3471_);
v_fst_3476_ = lean_ctor_get(v___x_3475_, 0);
lean_inc(v_fst_3476_);
v_snd_3477_ = lean_ctor_get(v___x_3475_, 1);
lean_inc(v_snd_3477_);
lean_dec_ref(v___x_3475_);
v___x_3478_ = lean_apply_5(v_postNode_3435_, v_val_3447_, v_i_3445_, v_children_3446_, v_fst_3476_, v_snd_3477_);
v_fst_3479_ = lean_ctor_get(v___x_3478_, 0);
v_snd_3480_ = lean_ctor_get(v___x_3478_, 1);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_3478_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3482_ = v___x_3478_;
v_isShared_3483_ = v_isSharedCheck_3488_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_snd_3480_);
lean_inc(v_fst_3479_);
lean_dec(v___x_3478_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3488_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v___x_3484_; lean_object* v___x_3486_; 
v___x_3484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3484_, 0, v_fst_3479_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set(v___x_3482_, 0, v___x_3484_);
v___x_3486_ = v___x_3482_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v___x_3484_);
lean_ctor_set(v_reuseFailAlloc_3487_, 1, v_snd_3480_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
else
{
lean_object* v___x_3443_; lean_object* v___x_3444_; 
lean_dec_ref_known(v_x_3437_, 2);
lean_dec_ref(v_postNode_3435_);
lean_dec_ref(v_preNode_3434_);
v___x_3443_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_3444_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v___x_3443_, v___y_3438_);
return v___x_3444_;
}
}
default: 
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
lean_dec_ref_known(v_x_3437_, 1);
lean_dec(v_x_3436_);
lean_dec_ref(v_postNode_3435_);
lean_dec_ref(v_preNode_3434_);
v___x_3489_ = lean_box(0);
v___x_3490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3489_);
lean_ctor_set(v___x_3490_, 1, v___y_3438_);
return v___x_3490_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_3491_, lean_object* v_postNode_3492_, lean_object* v___x_3493_, lean_object* v_x_3494_, lean_object* v_x_3495_, lean_object* v___y_3496_){
_start:
{
if (!lean_is_scalar(v_x_3494_))
{
lean_object* v_head_3499_; lean_object* v_tail_3500_; lean_object* v___x_3502_; uint8_t v_isShared_3503_; uint8_t v_isSharedCheck_3511_; 
v_head_3499_ = lean_ctor_get(v_x_3494_, 0);
v_tail_3500_ = lean_ctor_get(v_x_3494_, 1);
v_isSharedCheck_3511_ = !lean_is_exclusive(v_x_3494_);
if (v_isSharedCheck_3511_ == 0)
{
v___x_3502_ = v_x_3494_;
v_isShared_3503_ = v_isSharedCheck_3511_;
goto v_resetjp_3501_;
}
else
{
lean_inc(v_tail_3500_);
lean_inc(v_head_3499_);
lean_dec(v_x_3494_);
v___x_3502_ = lean_box(0);
v_isShared_3503_ = v_isSharedCheck_3511_;
goto v_resetjp_3501_;
}
v_resetjp_3501_:
{
lean_object* v___x_3504_; lean_object* v_fst_3505_; lean_object* v_snd_3506_; lean_object* v___x_3508_; 
lean_inc(v___x_3493_);
lean_inc_ref(v_postNode_3492_);
lean_inc_ref(v_preNode_3491_);
v___x_3504_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3491_, v_postNode_3492_, v___x_3493_, v_head_3499_, v___y_3496_);
v_fst_3505_ = lean_ctor_get(v___x_3504_, 0);
lean_inc(v_fst_3505_);
v_snd_3506_ = lean_ctor_get(v___x_3504_, 1);
lean_inc(v_snd_3506_);
lean_dec_ref(v___x_3504_);
if (v_isShared_3503_ == 0)
{
lean_ctor_set(v___x_3502_, 1, v_x_3495_);
lean_ctor_set(v___x_3502_, 0, v_fst_3505_);
v___x_3508_ = v___x_3502_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3510_; 
v_reuseFailAlloc_3510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3510_, 0, v_fst_3505_);
lean_ctor_set(v_reuseFailAlloc_3510_, 1, v_x_3495_);
v___x_3508_ = v_reuseFailAlloc_3510_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
v_x_3494_ = v_tail_3500_;
v_x_3495_ = v___x_3508_;
v___y_3496_ = v_snd_3506_;
goto _start;
}
}
}
else
{
lean_object* v___x_3497_; lean_object* v___x_3498_; 
lean_dec(v___x_3493_);
lean_dec_ref(v_postNode_3492_);
lean_dec_ref(v_preNode_3491_);
v___x_3497_ = l_List_reverse___redArg(v_x_3495_);
v___x_3498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3497_);
lean_ctor_set(v___x_3498_, 1, v___y_3496_);
return v___x_3498_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object* v_postNode_3512_, lean_object* v_ci_3513_, lean_object* v_i_3514_, lean_object* v_cs_3515_, lean_object* v_x_3516_, lean_object* v___y_3517_){
_start:
{
lean_object* v___x_3518_; 
v___x_3518_ = lean_apply_4(v_postNode_3512_, v_ci_3513_, v_i_3514_, v_cs_3515_, v___y_3517_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object* v_postNode_3519_, lean_object* v_ci_3520_, lean_object* v_i_3521_, lean_object* v_cs_3522_, lean_object* v_x_3523_, lean_object* v___y_3524_){
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(v_postNode_3519_, v_ci_3520_, v_i_3521_, v_cs_3522_, v_x_3523_, v___y_3524_);
lean_dec(v_x_3523_);
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object* v_preNode_3526_, lean_object* v_postNode_3527_, lean_object* v_ctx_x3f_3528_, lean_object* v_t_3529_, lean_object* v___y_3530_){
_start:
{
lean_object* v___f_3531_; lean_object* v___x_3532_; lean_object* v_snd_3533_; lean_object* v___x_3535_; uint8_t v_isShared_3536_; uint8_t v_isSharedCheck_3541_; 
v___f_3531_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3531_, 0, v_postNode_3527_);
v___x_3532_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3526_, v___f_3531_, v_ctx_x3f_3528_, v_t_3529_, v___y_3530_);
v_snd_3533_ = lean_ctor_get(v___x_3532_, 1);
v_isSharedCheck_3541_ = !lean_is_exclusive(v___x_3532_);
if (v_isSharedCheck_3541_ == 0)
{
lean_object* v_unused_3542_; 
v_unused_3542_ = lean_ctor_get(v___x_3532_, 0);
lean_dec(v_unused_3542_);
v___x_3535_ = v___x_3532_;
v_isShared_3536_ = v_isSharedCheck_3541_;
goto v_resetjp_3534_;
}
else
{
lean_inc(v_snd_3533_);
lean_dec(v___x_3532_);
v___x_3535_ = lean_box(0);
v_isShared_3536_ = v_isSharedCheck_3541_;
goto v_resetjp_3534_;
}
v_resetjp_3534_:
{
lean_object* v___x_3537_; lean_object* v___x_3539_; 
v___x_3537_ = lean_box(0);
if (v_isShared_3536_ == 0)
{
lean_ctor_set(v___x_3535_, 0, v___x_3537_);
v___x_3539_ = v___x_3535_;
goto v_reusejp_3538_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v___x_3537_);
lean_ctor_set(v_reuseFailAlloc_3540_, 1, v_snd_3533_);
v___x_3539_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3538_;
}
v_reusejp_3538_:
{
return v___x_3539_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object* v_as_3545_, size_t v_i_3546_, size_t v_stop_3547_, lean_object* v_b_3548_, lean_object* v___y_3549_){
_start:
{
uint8_t v___x_3550_; 
v___x_3550_ = lean_usize_dec_eq(v_i_3546_, v_stop_3547_);
if (v___x_3550_ == 0)
{
lean_object* v___f_3551_; lean_object* v___f_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v_fst_3556_; lean_object* v_snd_3557_; size_t v___x_3558_; size_t v___x_3559_; 
v___f_3551_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0));
v___f_3552_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1));
v___x_3553_ = lean_array_uget_borrowed(v_as_3545_, v_i_3546_);
v___x_3554_ = lean_box(0);
lean_inc(v___x_3553_);
v___x_3555_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v___f_3551_, v___f_3552_, v___x_3554_, v___x_3553_, v___y_3549_);
v_fst_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc(v_fst_3556_);
v_snd_3557_ = lean_ctor_get(v___x_3555_, 1);
lean_inc(v_snd_3557_);
lean_dec_ref(v___x_3555_);
v___x_3558_ = ((size_t)1ULL);
v___x_3559_ = lean_usize_add(v_i_3546_, v___x_3558_);
v_i_3546_ = v___x_3559_;
v_b_3548_ = v_fst_3556_;
v___y_3549_ = v_snd_3557_;
goto _start;
}
else
{
lean_object* v___x_3561_; 
v___x_3561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3561_, 0, v_b_3548_);
lean_ctor_set(v___x_3561_, 1, v___y_3549_);
return v___x_3561_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object* v_as_3562_, lean_object* v_i_3563_, lean_object* v_stop_3564_, lean_object* v_b_3565_, lean_object* v___y_3566_){
_start:
{
size_t v_i_boxed_3567_; size_t v_stop_boxed_3568_; lean_object* v_res_3569_; 
v_i_boxed_3567_ = lean_unbox_usize(v_i_3563_);
lean_dec(v_i_3563_);
v_stop_boxed_3568_ = lean_unbox_usize(v_stop_3564_);
lean_dec(v_stop_3564_);
v_res_3569_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_as_3562_, v_i_boxed_3567_, v_stop_boxed_3568_, v_b_3565_, v___y_3566_);
lean_dec_ref(v_as_3562_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object* v_a_3570_, lean_object* v_x_3571_){
_start:
{
if (!lean_is_scalar(v_x_3571_))
{
lean_object* v_key_3573_; lean_object* v_value_3574_; lean_object* v_tail_3575_; uint8_t v___x_3576_; 
v_key_3573_ = lean_ctor_get(v_x_3571_, 0);
v_value_3574_ = lean_ctor_get(v_x_3571_, 1);
v_tail_3575_ = lean_ctor_get(v_x_3571_, 2);
v___x_3576_ = l_Lean_Lsp_instBEqRange_beq(v_key_3573_, v_a_3570_);
if (v___x_3576_ == 0)
{
v_x_3571_ = v_tail_3575_;
goto _start;
}
else
{
lean_object* v___x_3578_; 
lean_inc(v_value_3574_);
v___x_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3578_, 0, v_value_3574_);
return v___x_3578_;
}
}
else
{
lean_object* v___x_3572_; 
v___x_3572_ = lean_box(0);
return v___x_3572_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object* v_a_3579_, lean_object* v_x_3580_){
_start:
{
lean_object* v_res_3581_; 
v_res_3581_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3579_, v_x_3580_);
lean_dec(v_x_3580_);
lean_dec_ref(v_a_3579_);
return v_res_3581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object* v_m_3582_, lean_object* v_a_3583_){
_start:
{
lean_object* v_buckets_3584_; lean_object* v___x_3585_; uint64_t v___x_3586_; uint64_t v___x_3587_; uint64_t v___x_3588_; uint64_t v_fold_3589_; uint64_t v___x_3590_; uint64_t v___x_3591_; uint64_t v___x_3592_; size_t v___x_3593_; size_t v___x_3594_; size_t v___x_3595_; size_t v___x_3596_; size_t v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v_buckets_3584_ = lean_ctor_get(v_m_3582_, 1);
v___x_3585_ = lean_array_get_size(v_buckets_3584_);
v___x_3586_ = l_Lean_Lsp_instHashableRange_hash(v_a_3583_);
v___x_3587_ = 32ULL;
v___x_3588_ = lean_uint64_shift_right(v___x_3586_, v___x_3587_);
v_fold_3589_ = lean_uint64_xor(v___x_3586_, v___x_3588_);
v___x_3590_ = 16ULL;
v___x_3591_ = lean_uint64_shift_right(v_fold_3589_, v___x_3590_);
v___x_3592_ = lean_uint64_xor(v_fold_3589_, v___x_3591_);
v___x_3593_ = lean_uint64_to_usize(v___x_3592_);
v___x_3594_ = lean_usize_of_nat(v___x_3585_);
v___x_3595_ = ((size_t)1ULL);
v___x_3596_ = lean_usize_sub(v___x_3594_, v___x_3595_);
v___x_3597_ = lean_usize_land(v___x_3593_, v___x_3596_);
v___x_3598_ = lean_array_uget_borrowed(v_buckets_3584_, v___x_3597_);
v___x_3599_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3583_, v___x_3598_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object* v_m_3600_, lean_object* v_a_3601_){
_start:
{
lean_object* v_res_3602_; 
v_res_3602_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3600_, v_a_3601_);
lean_dec_ref(v_a_3601_);
lean_dec_ref(v_m_3600_);
return v_res_3602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object* v_posMap_3603_, lean_object* v_as_3604_, size_t v_sz_3605_, size_t v_i_3606_, lean_object* v_b_3607_, lean_object* v___y_3608_){
_start:
{
lean_object* v_a_3610_; lean_object* v_snd_3611_; uint8_t v___x_3615_; 
v___x_3615_ = lean_usize_dec_lt(v_i_3606_, v_sz_3605_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3616_; 
v___x_3616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3616_, 0, v_b_3607_);
lean_ctor_set(v___x_3616_, 1, v___y_3608_);
return v___x_3616_;
}
else
{
lean_object* v_a_3617_; lean_object* v_ident_3618_; lean_object* v_range_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v_a_3617_ = lean_array_uget_borrowed(v_as_3604_, v_i_3606_);
v_ident_3618_ = lean_ctor_get(v_a_3617_, 0);
v_range_3619_ = lean_ctor_get(v_a_3617_, 2);
v___x_3620_ = lean_box(0);
v___x_3621_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_posMap_3603_, v_range_3619_);
if (lean_obj_tag(v___x_3621_) == 1)
{
lean_object* v_val_3622_; lean_object* v___x_3623_; lean_object* v_snd_3624_; 
v_val_3622_ = lean_ctor_get(v___x_3621_, 0);
lean_inc(v_val_3622_);
lean_dec_ref_known(v___x_3621_, 1);
lean_inc_ref(v_ident_3618_);
v___x_3623_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v_val_3622_, v_ident_3618_, v___y_3608_);
v_snd_3624_ = lean_ctor_get(v___x_3623_, 1);
lean_inc(v_snd_3624_);
lean_dec_ref(v___x_3623_);
v_a_3610_ = v___x_3620_;
v_snd_3611_ = v_snd_3624_;
goto v___jp_3609_;
}
else
{
lean_dec(v___x_3621_);
v_a_3610_ = v___x_3620_;
v_snd_3611_ = v___y_3608_;
goto v___jp_3609_;
}
}
v___jp_3609_:
{
size_t v___x_3612_; size_t v___x_3613_; 
v___x_3612_ = ((size_t)1ULL);
v___x_3613_ = lean_usize_add(v_i_3606_, v___x_3612_);
v_i_3606_ = v___x_3613_;
v_b_3607_ = v_a_3610_;
v___y_3608_ = v_snd_3611_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object* v_posMap_3625_, lean_object* v_as_3626_, lean_object* v_sz_3627_, lean_object* v_i_3628_, lean_object* v_b_3629_, lean_object* v___y_3630_){
_start:
{
size_t v_sz_boxed_3631_; size_t v_i_boxed_3632_; lean_object* v_res_3633_; 
v_sz_boxed_3631_ = lean_unbox_usize(v_sz_3627_);
lean_dec(v_sz_3627_);
v_i_boxed_3632_ = lean_unbox_usize(v_i_3628_);
lean_dec(v_i_3628_);
v_res_3633_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3625_, v_as_3626_, v_sz_boxed_3631_, v_i_boxed_3632_, v_b_3629_, v___y_3630_);
lean_dec_ref(v_as_3626_);
lean_dec_ref(v_posMap_3625_);
return v_res_3633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object* v_trees_3634_, lean_object* v_refs_3635_, lean_object* v_posMap_3636_){
_start:
{
lean_object* v___x_3637_; size_t v_sz_3638_; size_t v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v_snd_3643_; lean_object* v___x_3644_; uint8_t v___x_3645_; 
v___x_3637_ = lean_box(0);
v_sz_3638_ = lean_array_size(v_refs_3635_);
v___x_3639_ = ((size_t)0ULL);
v___x_3640_ = lean_unsigned_to_nat(0u);
v___x_3641_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v___x_3642_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3636_, v_refs_3635_, v_sz_3638_, v___x_3639_, v___x_3637_, v___x_3641_);
v_snd_3643_ = lean_ctor_get(v___x_3642_, 1);
lean_inc(v_snd_3643_);
lean_dec_ref(v___x_3642_);
v___x_3644_ = lean_array_get_size(v_trees_3634_);
v___x_3645_ = lean_nat_dec_lt(v___x_3640_, v___x_3644_);
if (v___x_3645_ == 0)
{
return v_snd_3643_;
}
else
{
size_t v___x_3646_; lean_object* v___x_3647_; lean_object* v_snd_3648_; 
v___x_3646_ = lean_usize_of_nat(v___x_3644_);
v___x_3647_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_trees_3634_, v___x_3639_, v___x_3646_, v___x_3637_, v_snd_3643_);
v_snd_3648_ = lean_ctor_get(v___x_3647_, 1);
lean_inc(v_snd_3648_);
lean_dec_ref(v___x_3647_);
return v_snd_3648_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object* v_trees_3649_, lean_object* v_refs_3650_, lean_object* v_posMap_3651_){
_start:
{
lean_object* v_res_3652_; 
v_res_3652_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3649_, v_refs_3650_, v_posMap_3651_);
lean_dec_ref(v_posMap_3651_);
lean_dec_ref(v_refs_3650_);
lean_dec_ref(v_trees_3649_);
return v_res_3652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object* v_00_u03b2_3653_, lean_object* v_m_3654_, lean_object* v_a_3655_){
_start:
{
lean_object* v___x_3656_; 
v___x_3656_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3654_, v_a_3655_);
return v___x_3656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object* v_00_u03b2_3657_, lean_object* v_m_3658_, lean_object* v_a_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(v_00_u03b2_3657_, v_m_3658_, v_a_3659_);
lean_dec_ref(v_a_3659_);
lean_dec_ref(v_m_3658_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3661_, lean_object* v_msg_3662_, lean_object* v___y_3663_){
_start:
{
lean_object* v___x_3664_; 
v___x_3664_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v_msg_3662_, v___y_3663_);
return v___x_3664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object* v_00_u03b1_3665_, lean_object* v_preNode_3666_, lean_object* v_postNode_3667_, lean_object* v_x_3668_, lean_object* v_x_3669_, lean_object* v___y_3670_){
_start:
{
lean_object* v___x_3671_; 
v___x_3671_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3666_, v_postNode_3667_, v_x_3668_, v_x_3669_, v___y_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object* v_00_u03b2_3672_, lean_object* v_a_3673_, lean_object* v_x_3674_){
_start:
{
lean_object* v___x_3675_; 
v___x_3675_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3673_, v_x_3674_);
return v___x_3675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3676_, lean_object* v_a_3677_, lean_object* v_x_3678_){
_start:
{
lean_object* v_res_3679_; 
v_res_3679_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(v_00_u03b2_3676_, v_a_3677_, v_x_3678_);
lean_dec(v_x_3678_);
lean_dec_ref(v_a_3677_);
return v_res_3679_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3680_, lean_object* v_preNode_3681_, lean_object* v_postNode_3682_, lean_object* v___x_3683_, lean_object* v_x_3684_, lean_object* v_x_3685_, lean_object* v___y_3686_){
_start:
{
lean_object* v___x_3687_; 
v___x_3687_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_3681_, v_postNode_3682_, v___x_3683_, v_x_3684_, v_x_3685_, v___y_3686_);
return v___x_3687_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object* v_a_3688_, lean_object* v_b_3689_, lean_object* v_x_3690_){
_start:
{
if (!lean_is_scalar(v_x_3690_))
{
lean_object* v_key_3691_; lean_object* v_value_3692_; lean_object* v_tail_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3705_; 
v_key_3691_ = lean_ctor_get(v_x_3690_, 0);
v_value_3692_ = lean_ctor_get(v_x_3690_, 1);
v_tail_3693_ = lean_ctor_get(v_x_3690_, 2);
v_isSharedCheck_3705_ = !lean_is_exclusive(v_x_3690_);
if (v_isSharedCheck_3705_ == 0)
{
v___x_3695_ = v_x_3690_;
v_isShared_3696_ = v_isSharedCheck_3705_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_tail_3693_);
lean_inc(v_value_3692_);
lean_inc(v_key_3691_);
lean_dec(v_x_3690_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3705_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
uint8_t v___x_3697_; 
v___x_3697_ = l_Lean_Lsp_instBEqRange_beq(v_key_3691_, v_a_3688_);
if (v___x_3697_ == 0)
{
lean_object* v___x_3698_; lean_object* v___x_3700_; 
v___x_3698_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3688_, v_b_3689_, v_tail_3693_);
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 2, v___x_3698_);
v___x_3700_ = v___x_3695_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v_key_3691_);
lean_ctor_set(v_reuseFailAlloc_3701_, 1, v_value_3692_);
lean_ctor_set(v_reuseFailAlloc_3701_, 2, v___x_3698_);
v___x_3700_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
return v___x_3700_;
}
}
else
{
lean_object* v___x_3703_; 
lean_dec(v_value_3692_);
lean_dec(v_key_3691_);
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 1, v_b_3689_);
lean_ctor_set(v___x_3695_, 0, v_a_3688_);
v___x_3703_ = v___x_3695_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_a_3688_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v_b_3689_);
lean_ctor_set(v_reuseFailAlloc_3704_, 2, v_tail_3693_);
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
else
{
lean_dec(v_b_3689_);
lean_dec_ref(v_a_3688_);
return v_x_3690_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_3706_, lean_object* v_x_3707_){
_start:
{
if (!lean_is_scalar(v_x_3707_))
{
lean_object* v_key_3708_; lean_object* v_value_3709_; lean_object* v_tail_3710_; lean_object* v___x_3712_; uint8_t v_isShared_3713_; uint8_t v_isSharedCheck_3733_; 
v_key_3708_ = lean_ctor_get(v_x_3707_, 0);
v_value_3709_ = lean_ctor_get(v_x_3707_, 1);
v_tail_3710_ = lean_ctor_get(v_x_3707_, 2);
v_isSharedCheck_3733_ = !lean_is_exclusive(v_x_3707_);
if (v_isSharedCheck_3733_ == 0)
{
v___x_3712_ = v_x_3707_;
v_isShared_3713_ = v_isSharedCheck_3733_;
goto v_resetjp_3711_;
}
else
{
lean_inc(v_tail_3710_);
lean_inc(v_value_3709_);
lean_inc(v_key_3708_);
lean_dec(v_x_3707_);
v___x_3712_ = lean_box(0);
v_isShared_3713_ = v_isSharedCheck_3733_;
goto v_resetjp_3711_;
}
v_resetjp_3711_:
{
lean_object* v___x_3714_; uint64_t v___x_3715_; uint64_t v___x_3716_; uint64_t v___x_3717_; uint64_t v_fold_3718_; uint64_t v___x_3719_; uint64_t v___x_3720_; uint64_t v___x_3721_; size_t v___x_3722_; size_t v___x_3723_; size_t v___x_3724_; size_t v___x_3725_; size_t v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3729_; 
v___x_3714_ = lean_array_get_size(v_x_3706_);
v___x_3715_ = l_Lean_Lsp_instHashableRange_hash(v_key_3708_);
v___x_3716_ = 32ULL;
v___x_3717_ = lean_uint64_shift_right(v___x_3715_, v___x_3716_);
v_fold_3718_ = lean_uint64_xor(v___x_3715_, v___x_3717_);
v___x_3719_ = 16ULL;
v___x_3720_ = lean_uint64_shift_right(v_fold_3718_, v___x_3719_);
v___x_3721_ = lean_uint64_xor(v_fold_3718_, v___x_3720_);
v___x_3722_ = lean_uint64_to_usize(v___x_3721_);
v___x_3723_ = lean_usize_of_nat(v___x_3714_);
v___x_3724_ = ((size_t)1ULL);
v___x_3725_ = lean_usize_sub(v___x_3723_, v___x_3724_);
v___x_3726_ = lean_usize_land(v___x_3722_, v___x_3725_);
v___x_3727_ = lean_array_uget_borrowed(v_x_3706_, v___x_3726_);
lean_inc(v___x_3727_);
if (v_isShared_3713_ == 0)
{
lean_ctor_set(v___x_3712_, 2, v___x_3727_);
v___x_3729_ = v___x_3712_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v_key_3708_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_value_3709_);
lean_ctor_set(v_reuseFailAlloc_3732_, 2, v___x_3727_);
v___x_3729_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_array_uset(v_x_3706_, v___x_3726_, v___x_3729_);
v_x_3706_ = v___x_3730_;
v_x_3707_ = v_tail_3710_;
goto _start;
}
}
}
else
{
return v_x_3706_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object* v_i_3734_, lean_object* v_source_3735_, lean_object* v_target_3736_){
_start:
{
lean_object* v___x_3737_; uint8_t v___x_3738_; 
v___x_3737_ = lean_array_get_size(v_source_3735_);
v___x_3738_ = lean_nat_dec_lt(v_i_3734_, v___x_3737_);
if (v___x_3738_ == 0)
{
lean_dec_ref(v_source_3735_);
lean_dec(v_i_3734_);
return v_target_3736_;
}
else
{
lean_object* v_xs_3739_; lean_object* v_es_3740_; lean_object* v___x_3741_; lean_object* v_source_3742_; lean_object* v_target_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
v_xs_3739_ = lean_ensure_exclusive_array(v_source_3735_);
v_es_3740_ = lean_array_fget_borrowed(v_xs_3739_, v_i_3734_);
v___x_3741_ = lean_box(0);
v_source_3742_ = lean_array_fset_exclusive_no_dec(v_xs_3739_, v_i_3734_, v___x_3741_);
v_target_3743_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_3736_, v_es_3740_);
v___x_3744_ = lean_unsigned_to_nat(1u);
v___x_3745_ = lean_nat_add(v_i_3734_, v___x_3744_);
lean_dec(v_i_3734_);
v_i_3734_ = v___x_3745_;
v_source_3735_ = v_source_3742_;
v_target_3736_ = v_target_3743_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_3747_){
_start:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v_nbuckets_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
v___x_3748_ = lean_array_get_size(v_data_3747_);
v___x_3749_ = lean_unsigned_to_nat(2u);
v_nbuckets_3750_ = lean_nat_mul(v___x_3748_, v___x_3749_);
v___x_3751_ = lean_unsigned_to_nat(0u);
v___x_3752_ = lean_box(0);
v___x_3753_ = lean_mk_array(v_nbuckets_3750_, v___x_3752_);
v___x_3754_ = lean_array_propagate_mark(v_data_3747_, v___x_3753_);
v___x_3755_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_3751_, v_data_3747_, v___x_3754_);
return v___x_3755_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_3756_, lean_object* v_x_3757_){
_start:
{
if (!lean_is_scalar(v_x_3757_))
{
lean_object* v_key_3759_; lean_object* v_tail_3760_; uint8_t v___x_3761_; 
v_key_3759_ = lean_ctor_get(v_x_3757_, 0);
v_tail_3760_ = lean_ctor_get(v_x_3757_, 2);
v___x_3761_ = l_Lean_Lsp_instBEqRange_beq(v_key_3759_, v_a_3756_);
if (v___x_3761_ == 0)
{
v_x_3757_ = v_tail_3760_;
goto _start;
}
else
{
return v___x_3761_;
}
}
else
{
uint8_t v___x_3758_; 
v___x_3758_ = 0;
return v___x_3758_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_3763_, lean_object* v_x_3764_){
_start:
{
uint8_t v_res_3765_; lean_object* v_r_3766_; 
v_res_3765_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3763_, v_x_3764_);
lean_dec(v_x_3764_);
lean_dec_ref(v_a_3763_);
v_r_3766_ = lean_box(v_res_3765_);
return v_r_3766_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_3767_, lean_object* v_a_3768_, lean_object* v_b_3769_){
_start:
{
lean_object* v_size_3770_; lean_object* v_buckets_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3814_; 
v_size_3770_ = lean_ctor_get(v_m_3767_, 0);
v_buckets_3771_ = lean_ctor_get(v_m_3767_, 1);
v_isSharedCheck_3814_ = !lean_is_exclusive(v_m_3767_);
if (v_isSharedCheck_3814_ == 0)
{
v___x_3773_ = v_m_3767_;
v_isShared_3774_ = v_isSharedCheck_3814_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_buckets_3771_);
lean_inc(v_size_3770_);
lean_dec(v_m_3767_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3814_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3775_; uint64_t v___x_3776_; uint64_t v___x_3777_; uint64_t v___x_3778_; uint64_t v_fold_3779_; uint64_t v___x_3780_; uint64_t v___x_3781_; uint64_t v___x_3782_; size_t v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; size_t v___x_3786_; size_t v___x_3787_; lean_object* v_bkt_3788_; uint8_t v___x_3789_; 
v___x_3775_ = lean_array_get_size(v_buckets_3771_);
v___x_3776_ = l_Lean_Lsp_instHashableRange_hash(v_a_3768_);
v___x_3777_ = 32ULL;
v___x_3778_ = lean_uint64_shift_right(v___x_3776_, v___x_3777_);
v_fold_3779_ = lean_uint64_xor(v___x_3776_, v___x_3778_);
v___x_3780_ = 16ULL;
v___x_3781_ = lean_uint64_shift_right(v_fold_3779_, v___x_3780_);
v___x_3782_ = lean_uint64_xor(v_fold_3779_, v___x_3781_);
v___x_3783_ = lean_uint64_to_usize(v___x_3782_);
v___x_3784_ = lean_usize_of_nat(v___x_3775_);
v___x_3785_ = ((size_t)1ULL);
v___x_3786_ = lean_usize_sub(v___x_3784_, v___x_3785_);
v___x_3787_ = lean_usize_land(v___x_3783_, v___x_3786_);
v_bkt_3788_ = lean_array_uget_borrowed(v_buckets_3771_, v___x_3787_);
v___x_3789_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3768_, v_bkt_3788_);
if (v___x_3789_ == 0)
{
lean_object* v___x_3790_; lean_object* v_size_x27_3791_; lean_object* v___x_3792_; lean_object* v_buckets_x27_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; uint8_t v___x_3799_; 
v___x_3790_ = lean_unsigned_to_nat(1u);
v_size_x27_3791_ = lean_nat_add(v_size_3770_, v___x_3790_);
lean_dec(v_size_3770_);
lean_inc(v_bkt_3788_);
v___x_3792_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3792_, 0, v_a_3768_);
lean_ctor_set(v___x_3792_, 1, v_b_3769_);
lean_ctor_set(v___x_3792_, 2, v_bkt_3788_);
v_buckets_x27_3793_ = lean_array_uset(v_buckets_3771_, v___x_3787_, v___x_3792_);
v___x_3794_ = lean_unsigned_to_nat(4u);
v___x_3795_ = lean_nat_mul(v_size_x27_3791_, v___x_3794_);
v___x_3796_ = lean_unsigned_to_nat(3u);
v___x_3797_ = lean_nat_div(v___x_3795_, v___x_3796_);
lean_dec(v___x_3795_);
v___x_3798_ = lean_array_get_size(v_buckets_x27_3793_);
v___x_3799_ = lean_nat_dec_le(v___x_3797_, v___x_3798_);
lean_dec(v___x_3797_);
if (v___x_3799_ == 0)
{
lean_object* v_val_3800_; lean_object* v___x_3802_; 
v_val_3800_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_3793_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v_val_3800_);
lean_ctor_set(v___x_3773_, 0, v_size_x27_3791_);
v___x_3802_ = v___x_3773_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_size_x27_3791_);
lean_ctor_set(v_reuseFailAlloc_3803_, 1, v_val_3800_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
else
{
lean_object* v___x_3805_; 
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v_buckets_x27_3793_);
lean_ctor_set(v___x_3773_, 0, v_size_x27_3791_);
v___x_3805_ = v___x_3773_;
goto v_reusejp_3804_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v_size_x27_3791_);
lean_ctor_set(v_reuseFailAlloc_3806_, 1, v_buckets_x27_3793_);
v___x_3805_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3804_;
}
v_reusejp_3804_:
{
return v___x_3805_;
}
}
}
else
{
lean_object* v___x_3807_; lean_object* v_buckets_x27_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3812_; 
lean_inc(v_bkt_3788_);
v___x_3807_ = lean_box(0);
v_buckets_x27_3808_ = lean_array_uset(v_buckets_3771_, v___x_3787_, v___x_3807_);
v___x_3809_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3768_, v_b_3769_, v_bkt_3788_);
v___x_3810_ = lean_array_uset(v_buckets_x27_3808_, v___x_3787_, v___x_3809_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v___x_3810_);
v___x_3812_ = v___x_3773_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v_size_3770_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v___x_3810_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_3815_, size_t v_sz_3816_, size_t v_i_3817_, lean_object* v_b_3818_){
_start:
{
lean_object* v_a_3820_; uint8_t v___x_3824_; 
v___x_3824_ = lean_usize_dec_lt(v_i_3817_, v_sz_3816_);
if (v___x_3824_ == 0)
{
return v_b_3818_;
}
else
{
lean_object* v_a_3825_; uint8_t v_isBinder_3826_; 
v_a_3825_ = lean_array_uget_borrowed(v_as_3815_, v_i_3817_);
v_isBinder_3826_ = lean_ctor_get_uint8(v_a_3825_, sizeof(void*)*6);
if (v_isBinder_3826_ == 1)
{
lean_object* v_ident_3827_; lean_object* v_range_3828_; lean_object* v___x_3829_; 
v_ident_3827_ = lean_ctor_get(v_a_3825_, 0);
v_range_3828_ = lean_ctor_get(v_a_3825_, 2);
lean_inc_ref(v_ident_3827_);
lean_inc_ref(v_range_3828_);
v___x_3829_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_3818_, v_range_3828_, v_ident_3827_);
v_a_3820_ = v___x_3829_;
goto v___jp_3819_;
}
else
{
v_a_3820_ = v_b_3818_;
goto v___jp_3819_;
}
}
v___jp_3819_:
{
size_t v___x_3821_; size_t v___x_3822_; 
v___x_3821_ = ((size_t)1ULL);
v___x_3822_ = lean_usize_add(v_i_3817_, v___x_3821_);
v_i_3817_ = v___x_3822_;
v_b_3818_ = v_a_3820_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_3830_, lean_object* v_sz_3831_, lean_object* v_i_3832_, lean_object* v_b_3833_){
_start:
{
size_t v_sz_boxed_3834_; size_t v_i_boxed_3835_; lean_object* v_res_3836_; 
v_sz_boxed_3834_ = lean_unbox_usize(v_sz_3831_);
lean_dec(v_sz_3831_);
v_i_boxed_3835_ = lean_unbox_usize(v_i_3832_);
lean_dec(v_i_3832_);
v_res_3836_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_3830_, v_sz_boxed_3834_, v_i_boxed_3835_, v_b_3833_);
lean_dec_ref(v_as_3830_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_3837_, lean_object* v_as_3838_, size_t v_sz_3839_, size_t v_i_3840_, lean_object* v_b_3841_){
_start:
{
lean_object* v_a_3843_; uint8_t v___x_3847_; 
v___x_3847_ = lean_usize_dec_lt(v_i_3840_, v_sz_3839_);
if (v___x_3847_ == 0)
{
return v_b_3841_;
}
else
{
lean_object* v_a_3848_; lean_object* v_ident_3849_; lean_object* v_range_3850_; lean_object* v_stx_3851_; lean_object* v_ci_3852_; lean_object* v_info_3853_; uint8_t v_isBinder_3854_; uint8_t v___x_3855_; 
v_a_3848_ = lean_array_uget(v_as_3838_, v_i_3840_);
v_ident_3849_ = lean_ctor_get(v_a_3848_, 0);
v_range_3850_ = lean_ctor_get(v_a_3848_, 2);
v_stx_3851_ = lean_ctor_get(v_a_3848_, 3);
v_ci_3852_ = lean_ctor_get(v_a_3848_, 4);
v_info_3853_ = lean_ctor_get(v_a_3848_, 5);
v_isBinder_3854_ = lean_ctor_get_uint8(v_a_3848_, sizeof(void*)*6);
v___x_3855_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_3837_, v_ident_3849_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; 
v___x_3856_ = lean_array_push(v_b_3841_, v_a_3848_);
v_a_3843_ = v___x_3856_;
goto v___jp_3842_;
}
else
{
lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3868_; 
lean_inc_ref(v_info_3853_);
lean_inc_ref(v_ci_3852_);
lean_inc(v_stx_3851_);
lean_inc_ref(v_range_3850_);
lean_inc_ref(v_ident_3849_);
v_isSharedCheck_3868_ = !lean_is_exclusive(v_a_3848_);
if (v_isSharedCheck_3868_ == 0)
{
lean_object* v_unused_3869_; lean_object* v_unused_3870_; lean_object* v_unused_3871_; lean_object* v_unused_3872_; lean_object* v_unused_3873_; lean_object* v_unused_3874_; 
v_unused_3869_ = lean_ctor_get(v_a_3848_, 5);
lean_dec(v_unused_3869_);
v_unused_3870_ = lean_ctor_get(v_a_3848_, 4);
lean_dec(v_unused_3870_);
v_unused_3871_ = lean_ctor_get(v_a_3848_, 3);
lean_dec(v_unused_3871_);
v_unused_3872_ = lean_ctor_get(v_a_3848_, 2);
lean_dec(v_unused_3872_);
v_unused_3873_ = lean_ctor_get(v_a_3848_, 1);
lean_dec(v_unused_3873_);
v_unused_3874_ = lean_ctor_get(v_a_3848_, 0);
lean_dec(v_unused_3874_);
v___x_3858_ = v_a_3848_;
v_isShared_3859_ = v_isSharedCheck_3868_;
goto v_resetjp_3857_;
}
else
{
lean_dec(v_a_3848_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3868_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3865_; 
lean_inc_ref(v_ident_3849_);
v___x_3860_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_3837_, v_ident_3849_);
v___x_3861_ = lean_unsigned_to_nat(1u);
v___x_3862_ = lean_mk_empty_array_with_capacity(v___x_3861_);
v___x_3863_ = lean_array_push(v___x_3862_, v_ident_3849_);
if (v_isShared_3859_ == 0)
{
lean_ctor_set(v___x_3858_, 1, v___x_3863_);
lean_ctor_set(v___x_3858_, 0, v___x_3860_);
v___x_3865_ = v___x_3858_;
goto v_reusejp_3864_;
}
else
{
lean_object* v_reuseFailAlloc_3867_; 
v_reuseFailAlloc_3867_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3867_, 0, v___x_3860_);
lean_ctor_set(v_reuseFailAlloc_3867_, 1, v___x_3863_);
lean_ctor_set(v_reuseFailAlloc_3867_, 2, v_range_3850_);
lean_ctor_set(v_reuseFailAlloc_3867_, 3, v_stx_3851_);
lean_ctor_set(v_reuseFailAlloc_3867_, 4, v_ci_3852_);
lean_ctor_set(v_reuseFailAlloc_3867_, 5, v_info_3853_);
lean_ctor_set_uint8(v_reuseFailAlloc_3867_, sizeof(void*)*6, v_isBinder_3854_);
v___x_3865_ = v_reuseFailAlloc_3867_;
goto v_reusejp_3864_;
}
v_reusejp_3864_:
{
lean_object* v___x_3866_; 
v___x_3866_ = lean_array_push(v_b_3841_, v___x_3865_);
v_a_3843_ = v___x_3866_;
goto v___jp_3842_;
}
}
}
}
v___jp_3842_:
{
size_t v___x_3844_; size_t v___x_3845_; 
v___x_3844_ = ((size_t)1ULL);
v___x_3845_ = lean_usize_add(v_i_3840_, v___x_3844_);
v_i_3840_ = v___x_3845_;
v_b_3841_ = v_a_3843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_3875_, lean_object* v_as_3876_, lean_object* v_sz_3877_, lean_object* v_i_3878_, lean_object* v_b_3879_){
_start:
{
size_t v_sz_boxed_3880_; size_t v_i_boxed_3881_; lean_object* v_res_3882_; 
v_sz_boxed_3880_ = lean_unbox_usize(v_sz_3877_);
lean_dec(v_sz_3877_);
v_i_boxed_3881_ = lean_unbox_usize(v_i_3878_);
lean_dec(v_i_3878_);
v_res_3882_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3875_, v_as_3876_, v_sz_boxed_3880_, v_i_boxed_3881_, v_b_3879_);
lean_dec_ref(v_as_3876_);
lean_dec_ref(v___x_3875_);
return v_res_3882_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3883_ = lean_box(0);
v___x_3884_ = lean_unsigned_to_nat(16u);
v___x_3885_ = lean_mk_array(v___x_3884_, v___x_3883_);
return v___x_3885_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v_posMap_3888_; 
v___x_3886_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_3887_ = lean_unsigned_to_nat(0u);
v_posMap_3888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_3888_, 0, v___x_3887_);
lean_ctor_set(v_posMap_3888_, 1, v___x_3886_);
return v_posMap_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_3889_, lean_object* v_refs_3890_){
_start:
{
lean_object* v_posMap_3891_; size_t v_sz_3892_; size_t v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; 
v_posMap_3891_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_3892_ = lean_array_size(v_refs_3890_);
v___x_3893_ = ((size_t)0ULL);
v___x_3894_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_3890_, v_sz_3892_, v___x_3893_, v_posMap_3891_);
v___x_3895_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3889_, v_refs_3890_, v___x_3894_);
lean_dec_ref(v___x_3894_);
v___x_3896_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_3895_);
lean_dec_ref(v___x_3895_);
v___x_3897_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3898_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3896_, v_refs_3890_, v_sz_3892_, v___x_3893_, v___x_3897_);
lean_dec_ref(v___x_3896_);
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_3899_, lean_object* v_refs_3900_){
_start:
{
lean_object* v_res_3901_; 
v_res_3901_ = l_Lean_Server_combineIdents(v_trees_3899_, v_refs_3900_);
lean_dec_ref(v_refs_3900_);
lean_dec_ref(v_trees_3899_);
return v_res_3901_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_3902_, lean_object* v_m_3903_, lean_object* v_a_3904_, lean_object* v_b_3905_){
_start:
{
lean_object* v___x_3906_; 
v___x_3906_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_3903_, v_a_3904_, v_b_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_3907_, lean_object* v_a_3908_, lean_object* v_x_3909_){
_start:
{
uint8_t v___x_3910_; 
v___x_3910_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3908_, v_x_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3911_, lean_object* v_a_3912_, lean_object* v_x_3913_){
_start:
{
uint8_t v_res_3914_; lean_object* v_r_3915_; 
v_res_3914_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_3911_, v_a_3912_, v_x_3913_);
lean_dec(v_x_3913_);
lean_dec_ref(v_a_3912_);
v_r_3915_ = lean_box(v_res_3914_);
return v_r_3915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_3916_, lean_object* v_data_3917_){
_start:
{
lean_object* v___x_3918_; 
v___x_3918_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_3917_);
return v___x_3918_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_3919_, lean_object* v_a_3920_, lean_object* v_b_3921_, lean_object* v_x_3922_){
_start:
{
lean_object* v___x_3923_; 
v___x_3923_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3920_, v_b_3921_, v_x_3922_);
return v___x_3923_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3924_, lean_object* v_i_3925_, lean_object* v_source_3926_, lean_object* v_target_3927_){
_start:
{
lean_object* v___x_3928_; 
v___x_3928_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_3925_, v_source_3926_, v_target_3927_);
return v___x_3928_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_3929_, lean_object* v_x_3930_, lean_object* v_x_3931_){
_start:
{
lean_object* v___x_3932_; 
v___x_3932_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_3930_, v_x_3931_);
return v___x_3932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object* v_hi_3933_, lean_object* v_pivot_3934_, lean_object* v_as_3935_, lean_object* v_i_3936_, lean_object* v_k_3937_){
_start:
{
uint8_t v___x_3942_; 
v___x_3942_ = lean_nat_dec_lt(v_k_3937_, v_hi_3933_);
if (v___x_3942_ == 0)
{
lean_object* v___x_3943_; lean_object* v___x_3944_; 
lean_dec(v_k_3937_);
v___x_3943_ = lean_array_fswap(v_as_3935_, v_i_3936_, v_hi_3933_);
v___x_3944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3944_, 0, v_i_3936_);
lean_ctor_set(v___x_3944_, 1, v___x_3943_);
return v___x_3944_;
}
else
{
lean_object* v___x_3945_; lean_object* v_range_3946_; lean_object* v_range_3947_; uint8_t v___x_3948_; 
v___x_3945_ = lean_array_fget_borrowed(v_as_3935_, v_k_3937_);
v_range_3946_ = lean_ctor_get(v___x_3945_, 2);
v_range_3947_ = lean_ctor_get(v_pivot_3934_, 2);
v___x_3948_ = l_Lean_Lsp_instOrdRange_ord(v_range_3946_, v_range_3947_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3949_ = lean_array_fswap(v_as_3935_, v_i_3936_, v_k_3937_);
v___x_3950_ = lean_unsigned_to_nat(1u);
v___x_3951_ = lean_nat_add(v_i_3936_, v___x_3950_);
lean_dec(v_i_3936_);
v___x_3952_ = lean_nat_add(v_k_3937_, v___x_3950_);
lean_dec(v_k_3937_);
v_as_3935_ = v___x_3949_;
v_i_3936_ = v___x_3951_;
v_k_3937_ = v___x_3952_;
goto _start;
}
else
{
goto v___jp_3938_;
}
}
v___jp_3938_:
{
lean_object* v___x_3939_; lean_object* v___x_3940_; 
v___x_3939_ = lean_unsigned_to_nat(1u);
v___x_3940_ = lean_nat_add(v_k_3937_, v___x_3939_);
lean_dec(v_k_3937_);
v_k_3937_ = v___x_3940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object* v_hi_3954_, lean_object* v_pivot_3955_, lean_object* v_as_3956_, lean_object* v_i_3957_, lean_object* v_k_3958_){
_start:
{
lean_object* v_res_3959_; 
v_res_3959_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3954_, v_pivot_3955_, v_as_3956_, v_i_3957_, v_k_3958_);
lean_dec_ref(v_pivot_3955_);
lean_dec(v_hi_3954_);
return v_res_3959_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_3960_, lean_object* v_x1_3961_, lean_object* v_x2_3962_){
_start:
{
lean_object* v_range_3963_; lean_object* v_range_3964_; uint8_t v___x_3965_; 
v_range_3963_ = lean_ctor_get(v_x1_3961_, 2);
v_range_3964_ = lean_ctor_get(v_x2_3962_, 2);
v___x_3965_ = l_Lean_Lsp_instOrdRange_ord(v_range_3963_, v_range_3964_);
if (v___x_3965_ == 0)
{
return v___x_3960_;
}
else
{
uint8_t v___x_3966_; 
v___x_3966_ = 0;
return v___x_3966_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_3967_, lean_object* v_x1_3968_, lean_object* v_x2_3969_){
_start:
{
uint8_t v___x_1792__boxed_3970_; uint8_t v_res_3971_; lean_object* v_r_3972_; 
v___x_1792__boxed_3970_ = lean_unbox(v___x_3967_);
v_res_3971_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_1792__boxed_3970_, v_x1_3968_, v_x2_3969_);
lean_dec_ref(v_x2_3969_);
lean_dec_ref(v_x1_3968_);
v_r_3972_ = lean_box(v_res_3971_);
return v_r_3972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_n_3973_, lean_object* v_as_3974_, lean_object* v_lo_3975_, lean_object* v_hi_3976_){
_start:
{
lean_object* v___y_3978_; uint8_t v___x_3988_; 
v___x_3988_ = lean_nat_dec_lt(v_lo_3975_, v_hi_3976_);
if (v___x_3988_ == 0)
{
lean_dec(v_lo_3975_);
return v_as_3974_;
}
else
{
lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v_mid_3991_; lean_object* v___y_3993_; lean_object* v___y_3999_; lean_object* v___x_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; 
v___x_3989_ = lean_nat_add(v_lo_3975_, v_hi_3976_);
v___x_3990_ = lean_unsigned_to_nat(1u);
v_mid_3991_ = lean_nat_shiftr(v___x_3989_, v___x_3990_);
lean_dec(v___x_3989_);
v___x_4004_ = lean_array_fget_borrowed(v_as_3974_, v_mid_3991_);
v___x_4005_ = lean_array_fget_borrowed(v_as_3974_, v_lo_3975_);
v___x_4006_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3988_, v___x_4004_, v___x_4005_);
if (v___x_4006_ == 0)
{
v___y_3999_ = v_as_3974_;
goto v___jp_3998_;
}
else
{
lean_object* v___x_4007_; 
v___x_4007_ = lean_array_fswap(v_as_3974_, v_lo_3975_, v_mid_3991_);
v___y_3999_ = v___x_4007_;
goto v___jp_3998_;
}
v___jp_3992_:
{
lean_object* v___x_3994_; lean_object* v___x_3995_; uint8_t v___x_3996_; 
v___x_3994_ = lean_array_fget_borrowed(v___y_3993_, v_mid_3991_);
v___x_3995_ = lean_array_fget_borrowed(v___y_3993_, v_hi_3976_);
v___x_3996_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3988_, v___x_3994_, v___x_3995_);
if (v___x_3996_ == 0)
{
lean_dec(v_mid_3991_);
v___y_3978_ = v___y_3993_;
goto v___jp_3977_;
}
else
{
lean_object* v___x_3997_; 
v___x_3997_ = lean_array_fswap(v___y_3993_, v_mid_3991_, v_hi_3976_);
lean_dec(v_mid_3991_);
v___y_3978_ = v___x_3997_;
goto v___jp_3977_;
}
}
v___jp_3998_:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; uint8_t v___x_4002_; 
v___x_4000_ = lean_array_fget_borrowed(v___y_3999_, v_hi_3976_);
v___x_4001_ = lean_array_fget_borrowed(v___y_3999_, v_lo_3975_);
v___x_4002_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3988_, v___x_4000_, v___x_4001_);
if (v___x_4002_ == 0)
{
v___y_3993_ = v___y_3999_;
goto v___jp_3992_;
}
else
{
lean_object* v___x_4003_; 
v___x_4003_ = lean_array_fswap(v___y_3999_, v_lo_3975_, v_hi_3976_);
v___y_3993_ = v___x_4003_;
goto v___jp_3992_;
}
}
}
v___jp_3977_:
{
lean_object* v_pivot_3979_; lean_object* v___x_3980_; lean_object* v_fst_3981_; lean_object* v_snd_3982_; uint8_t v___x_3983_; 
v_pivot_3979_ = lean_array_fget(v___y_3978_, v_hi_3976_);
lean_inc_n(v_lo_3975_, 2);
v___x_3980_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3976_, v_pivot_3979_, v___y_3978_, v_lo_3975_, v_lo_3975_);
lean_dec(v_pivot_3979_);
v_fst_3981_ = lean_ctor_get(v___x_3980_, 0);
lean_inc(v_fst_3981_);
v_snd_3982_ = lean_ctor_get(v___x_3980_, 1);
lean_inc(v_snd_3982_);
lean_dec_ref(v___x_3980_);
v___x_3983_ = lean_nat_dec_le(v_hi_3976_, v_fst_3981_);
if (v___x_3983_ == 0)
{
lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
v___x_3984_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_3973_, v_snd_3982_, v_lo_3975_, v_fst_3981_);
v___x_3985_ = lean_unsigned_to_nat(1u);
v___x_3986_ = lean_nat_add(v_fst_3981_, v___x_3985_);
lean_dec(v_fst_3981_);
v_as_3974_ = v___x_3984_;
v_lo_3975_ = v___x_3986_;
goto _start;
}
else
{
lean_dec(v_fst_3981_);
lean_dec(v_lo_3975_);
return v_snd_3982_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_n_4008_, lean_object* v_as_4009_, lean_object* v_lo_4010_, lean_object* v_hi_4011_){
_start:
{
lean_object* v_res_4012_; 
v_res_4012_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4008_, v_as_4009_, v_lo_4010_, v_hi_4011_);
lean_dec(v_hi_4011_);
lean_dec(v_n_4008_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object* v_x_4013_, lean_object* v_x_4014_){
_start:
{
if (!lean_is_scalar(v_x_4014_))
{
lean_object* v_key_4015_; lean_object* v_snd_4016_; lean_object* v_value_4017_; lean_object* v_tail_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4058_; 
v_key_4015_ = lean_ctor_get(v_x_4014_, 0);
lean_inc(v_key_4015_);
v_snd_4016_ = lean_ctor_get(v_key_4015_, 1);
v_value_4017_ = lean_ctor_get(v_x_4014_, 1);
v_tail_4018_ = lean_ctor_get(v_x_4014_, 2);
v_isSharedCheck_4058_ = !lean_is_exclusive(v_x_4014_);
if (v_isSharedCheck_4058_ == 0)
{
lean_object* v_unused_4059_; 
v_unused_4059_ = lean_ctor_get(v_x_4014_, 0);
lean_dec(v_unused_4059_);
v___x_4020_ = v_x_4014_;
v_isShared_4021_ = v_isSharedCheck_4058_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_tail_4018_);
lean_inc(v_value_4017_);
lean_dec(v_x_4014_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4058_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
lean_object* v_fst_4022_; lean_object* v_fst_4023_; lean_object* v_snd_4024_; lean_object* v___x_4025_; uint64_t v___x_4026_; uint64_t v___y_4028_; uint64_t v___y_4050_; 
v_fst_4022_ = lean_ctor_get(v_key_4015_, 0);
v_fst_4023_ = lean_ctor_get(v_snd_4016_, 0);
v_snd_4024_ = lean_ctor_get(v_snd_4016_, 1);
v___x_4025_ = lean_array_get_size(v_x_4013_);
v___x_4026_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4022_);
if (!lean_is_scalar(v_fst_4023_))
{
lean_object* v_val_4054_; uint8_t v___x_4055_; 
v_val_4054_ = lean_ctor_get(v_fst_4023_, 0);
v___x_4055_ = lean_unbox(v_val_4054_);
if (v___x_4055_ == 0)
{
uint64_t v___x_4056_; 
v___x_4056_ = 13ULL;
v___y_4050_ = v___x_4056_;
goto v___jp_4049_;
}
else
{
uint64_t v___x_4057_; 
v___x_4057_ = 11ULL;
v___y_4050_ = v___x_4057_;
goto v___jp_4049_;
}
}
else
{
uint64_t v___x_4053_; 
v___x_4053_ = 11ULL;
v___y_4028_ = v___x_4053_;
goto v___jp_4027_;
}
v___jp_4027_:
{
uint64_t v___x_4029_; uint64_t v___x_4030_; uint64_t v___x_4031_; uint64_t v___x_4032_; uint64_t v___x_4033_; uint64_t v_fold_4034_; uint64_t v___x_4035_; uint64_t v___x_4036_; uint64_t v___x_4037_; size_t v___x_4038_; size_t v___x_4039_; size_t v___x_4040_; size_t v___x_4041_; size_t v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4045_; 
v___x_4029_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4024_);
v___x_4030_ = lean_uint64_mix_hash(v___y_4028_, v___x_4029_);
v___x_4031_ = lean_uint64_mix_hash(v___x_4026_, v___x_4030_);
v___x_4032_ = 32ULL;
v___x_4033_ = lean_uint64_shift_right(v___x_4031_, v___x_4032_);
v_fold_4034_ = lean_uint64_xor(v___x_4031_, v___x_4033_);
v___x_4035_ = 16ULL;
v___x_4036_ = lean_uint64_shift_right(v_fold_4034_, v___x_4035_);
v___x_4037_ = lean_uint64_xor(v_fold_4034_, v___x_4036_);
v___x_4038_ = lean_uint64_to_usize(v___x_4037_);
v___x_4039_ = lean_usize_of_nat(v___x_4025_);
v___x_4040_ = ((size_t)1ULL);
v___x_4041_ = lean_usize_sub(v___x_4039_, v___x_4040_);
v___x_4042_ = lean_usize_land(v___x_4038_, v___x_4041_);
v___x_4043_ = lean_array_uget_borrowed(v_x_4013_, v___x_4042_);
lean_inc(v___x_4043_);
if (v_isShared_4021_ == 0)
{
lean_ctor_set(v___x_4020_, 2, v___x_4043_);
v___x_4045_ = v___x_4020_;
goto v_reusejp_4044_;
}
else
{
lean_object* v_reuseFailAlloc_4048_; 
v_reuseFailAlloc_4048_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4048_, 0, v_key_4015_);
lean_ctor_set(v_reuseFailAlloc_4048_, 1, v_value_4017_);
lean_ctor_set(v_reuseFailAlloc_4048_, 2, v___x_4043_);
v___x_4045_ = v_reuseFailAlloc_4048_;
goto v_reusejp_4044_;
}
v_reusejp_4044_:
{
lean_object* v___x_4046_; 
v___x_4046_ = lean_array_uset(v_x_4013_, v___x_4042_, v___x_4045_);
v_x_4013_ = v___x_4046_;
v_x_4014_ = v_tail_4018_;
goto _start;
}
}
v___jp_4049_:
{
uint64_t v___x_4051_; uint64_t v___x_4052_; 
v___x_4051_ = 13ULL;
v___x_4052_ = lean_uint64_mix_hash(v___y_4050_, v___x_4051_);
v___y_4028_ = v___x_4052_;
goto v___jp_4027_;
}
}
}
else
{
return v_x_4013_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object* v_i_4060_, lean_object* v_source_4061_, lean_object* v_target_4062_){
_start:
{
lean_object* v___x_4063_; uint8_t v___x_4064_; 
v___x_4063_ = lean_array_get_size(v_source_4061_);
v___x_4064_ = lean_nat_dec_lt(v_i_4060_, v___x_4063_);
if (v___x_4064_ == 0)
{
lean_dec_ref(v_source_4061_);
lean_dec(v_i_4060_);
return v_target_4062_;
}
else
{
lean_object* v_xs_4065_; lean_object* v_es_4066_; lean_object* v___x_4067_; lean_object* v_source_4068_; lean_object* v_target_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; 
v_xs_4065_ = lean_ensure_exclusive_array(v_source_4061_);
v_es_4066_ = lean_array_fget_borrowed(v_xs_4065_, v_i_4060_);
v___x_4067_ = lean_box(0);
v_source_4068_ = lean_array_fset_exclusive_no_dec(v_xs_4065_, v_i_4060_, v___x_4067_);
v_target_4069_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_target_4062_, v_es_4066_);
v___x_4070_ = lean_unsigned_to_nat(1u);
v___x_4071_ = lean_nat_add(v_i_4060_, v___x_4070_);
lean_dec(v_i_4060_);
v_i_4060_ = v___x_4071_;
v_source_4061_ = v_source_4068_;
v_target_4062_ = v_target_4069_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object* v_data_4073_){
_start:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v_nbuckets_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; 
v___x_4074_ = lean_array_get_size(v_data_4073_);
v___x_4075_ = lean_unsigned_to_nat(2u);
v_nbuckets_4076_ = lean_nat_mul(v___x_4074_, v___x_4075_);
v___x_4077_ = lean_unsigned_to_nat(0u);
v___x_4078_ = lean_box(0);
v___x_4079_ = lean_mk_array(v_nbuckets_4076_, v___x_4078_);
v___x_4080_ = lean_array_propagate_mark(v_data_4073_, v___x_4079_);
v___x_4081_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v___x_4077_, v_data_4073_, v___x_4080_);
return v___x_4081_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object* v_x_4082_, lean_object* v_x_4083_){
_start:
{
if (!lean_is_scalar(v_x_4082_))
{
if (!lean_is_scalar(v_x_4083_))
{
lean_object* v_val_4087_; uint8_t v___x_4088_; 
v_val_4087_ = lean_ctor_get(v_x_4083_, 0);
v___x_4088_ = lean_unbox(v_val_4087_);
if (v___x_4088_ == 0)
{
lean_object* v_val_4089_; uint8_t v___x_4090_; 
v_val_4089_ = lean_ctor_get(v_x_4082_, 0);
v___x_4090_ = lean_unbox(v_val_4089_);
if (v___x_4090_ == 0)
{
uint8_t v___x_4091_; 
v___x_4091_ = 1;
return v___x_4091_;
}
else
{
uint8_t v___x_4092_; 
v___x_4092_ = lean_unbox(v_val_4087_);
return v___x_4092_;
}
}
else
{
lean_object* v_val_4093_; uint8_t v___x_4094_; 
v_val_4093_ = lean_ctor_get(v_x_4082_, 0);
v___x_4094_ = lean_unbox(v_val_4093_);
return v___x_4094_;
}
}
else
{
uint8_t v___x_4086_; 
v___x_4086_ = 0;
return v___x_4086_;
}
}
else
{
if (!lean_is_scalar(v_x_4083_))
{
uint8_t v___x_4085_; 
v___x_4085_ = 0;
return v___x_4085_;
}
else
{
uint8_t v___x_4084_; 
v___x_4084_ = 1;
return v___x_4084_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object* v_x_4095_, lean_object* v_x_4096_){
_start:
{
uint8_t v_res_4097_; lean_object* v_r_4098_; 
v_res_4097_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_x_4095_, v_x_4096_);
lean_dec(v_x_4096_);
lean_dec(v_x_4095_);
v_r_4098_ = lean_box(v_res_4097_);
return v_r_4098_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object* v_a_4099_, lean_object* v_x_4100_){
_start:
{
if (!lean_is_scalar(v_x_4100_))
{
lean_object* v_val_4102_; lean_object* v___x_4104_; uint8_t v_isShared_4105_; uint8_t v_isSharedCheck_4130_; 
v_val_4102_ = lean_ctor_get(v_x_4100_, 0);
v_isSharedCheck_4130_ = !lean_is_exclusive(v_x_4100_);
if (v_isSharedCheck_4130_ == 0)
{
v___x_4104_ = v_x_4100_;
v_isShared_4105_ = v_isSharedCheck_4130_;
goto v_resetjp_4103_;
}
else
{
lean_inc(v_val_4102_);
lean_dec(v_x_4100_);
v___x_4104_ = lean_box(0);
v_isShared_4105_ = v_isSharedCheck_4130_;
goto v_resetjp_4103_;
}
v_resetjp_4103_:
{
lean_object* v_ident_4106_; lean_object* v_aliases_4107_; lean_object* v_range_4108_; lean_object* v_stx_4109_; lean_object* v_ci_4110_; lean_object* v_info_4111_; uint8_t v_isBinder_4112_; lean_object* v_aliases_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4124_; 
v_ident_4106_ = lean_ctor_get(v_val_4102_, 0);
lean_inc_ref(v_ident_4106_);
v_aliases_4107_ = lean_ctor_get(v_val_4102_, 1);
lean_inc_ref(v_aliases_4107_);
v_range_4108_ = lean_ctor_get(v_val_4102_, 2);
lean_inc_ref(v_range_4108_);
v_stx_4109_ = lean_ctor_get(v_val_4102_, 3);
lean_inc(v_stx_4109_);
v_ci_4110_ = lean_ctor_get(v_val_4102_, 4);
lean_inc_ref(v_ci_4110_);
v_info_4111_ = lean_ctor_get(v_val_4102_, 5);
lean_inc_ref(v_info_4111_);
v_isBinder_4112_ = lean_ctor_get_uint8(v_val_4102_, sizeof(void*)*6);
lean_dec(v_val_4102_);
v_aliases_4113_ = lean_ctor_get(v_a_4099_, 1);
v_isSharedCheck_4124_ = !lean_is_exclusive(v_a_4099_);
if (v_isSharedCheck_4124_ == 0)
{
lean_object* v_unused_4125_; lean_object* v_unused_4126_; lean_object* v_unused_4127_; lean_object* v_unused_4128_; lean_object* v_unused_4129_; 
v_unused_4125_ = lean_ctor_get(v_a_4099_, 5);
lean_dec(v_unused_4125_);
v_unused_4126_ = lean_ctor_get(v_a_4099_, 4);
lean_dec(v_unused_4126_);
v_unused_4127_ = lean_ctor_get(v_a_4099_, 3);
lean_dec(v_unused_4127_);
v_unused_4128_ = lean_ctor_get(v_a_4099_, 2);
lean_dec(v_unused_4128_);
v_unused_4129_ = lean_ctor_get(v_a_4099_, 0);
lean_dec(v_unused_4129_);
v___x_4115_ = v_a_4099_;
v_isShared_4116_ = v_isSharedCheck_4124_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_aliases_4113_);
lean_dec(v_a_4099_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4124_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4117_; lean_object* v___x_4119_; 
v___x_4117_ = l_Array_append___redArg(v_aliases_4107_, v_aliases_4113_);
lean_dec_ref(v_aliases_4113_);
if (v_isShared_4116_ == 0)
{
lean_ctor_set(v___x_4115_, 5, v_info_4111_);
lean_ctor_set(v___x_4115_, 4, v_ci_4110_);
lean_ctor_set(v___x_4115_, 3, v_stx_4109_);
lean_ctor_set(v___x_4115_, 2, v_range_4108_);
lean_ctor_set(v___x_4115_, 1, v___x_4117_);
lean_ctor_set(v___x_4115_, 0, v_ident_4106_);
v___x_4119_ = v___x_4115_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_ident_4106_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v___x_4117_);
lean_ctor_set(v_reuseFailAlloc_4123_, 2, v_range_4108_);
lean_ctor_set(v_reuseFailAlloc_4123_, 3, v_stx_4109_);
lean_ctor_set(v_reuseFailAlloc_4123_, 4, v_ci_4110_);
lean_ctor_set(v_reuseFailAlloc_4123_, 5, v_info_4111_);
v___x_4119_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4121_; 
lean_ctor_set_uint8(v___x_4119_, sizeof(void*)*6, v_isBinder_4112_);
if (v_isShared_4105_ == 0)
{
lean_ctor_set(v___x_4104_, 0, v___x_4119_);
v___x_4121_ = v___x_4104_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4122_; 
v_reuseFailAlloc_4122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4122_, 0, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4122_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
return v___x_4121_;
}
}
}
}
}
else
{
lean_object* v___x_4101_; 
v___x_4101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4101_, 0, v_a_4099_);
return v___x_4101_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object* v_a_4131_, lean_object* v_a_4132_, lean_object* v_x_4133_){
_start:
{
if (!lean_is_scalar(v_x_4133_))
{
lean_object* v_key_4138_; lean_object* v_value_4139_; lean_object* v_tail_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4164_; 
v_key_4138_ = lean_ctor_get(v_x_4133_, 0);
v_value_4139_ = lean_ctor_get(v_x_4133_, 1);
v_tail_4140_ = lean_ctor_get(v_x_4133_, 2);
v_isSharedCheck_4164_ = !lean_is_exclusive(v_x_4133_);
if (v_isSharedCheck_4164_ == 0)
{
v___x_4142_ = v_x_4133_;
v_isShared_4143_ = v_isSharedCheck_4164_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_tail_4140_);
lean_inc(v_value_4139_);
lean_inc(v_key_4138_);
lean_dec(v_x_4133_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4164_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v_fst_4149_; lean_object* v_snd_4150_; lean_object* v_fst_4151_; lean_object* v_snd_4152_; uint8_t v___x_4153_; 
v_fst_4149_ = lean_ctor_get(v_key_4138_, 0);
v_snd_4150_ = lean_ctor_get(v_key_4138_, 1);
v_fst_4151_ = lean_ctor_get(v_a_4132_, 0);
v_snd_4152_ = lean_ctor_get(v_a_4132_, 1);
v___x_4153_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4149_, v_fst_4151_);
if (v___x_4153_ == 0)
{
goto v___jp_4144_;
}
else
{
lean_object* v_fst_4154_; lean_object* v_snd_4155_; lean_object* v_fst_4156_; lean_object* v_snd_4157_; uint8_t v___x_4158_; 
v_fst_4154_ = lean_ctor_get(v_snd_4150_, 0);
v_snd_4155_ = lean_ctor_get(v_snd_4150_, 1);
v_fst_4156_ = lean_ctor_get(v_snd_4152_, 0);
v_snd_4157_ = lean_ctor_get(v_snd_4152_, 1);
v___x_4158_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4154_, v_fst_4156_);
if (v___x_4158_ == 0)
{
goto v___jp_4144_;
}
else
{
uint8_t v___x_4159_; 
v___x_4159_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4155_, v_snd_4157_);
if (v___x_4159_ == 0)
{
goto v___jp_4144_;
}
else
{
lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v_val_4162_; lean_object* v___x_4163_; 
lean_del_object(v___x_4142_);
lean_dec(v_key_4138_);
v___x_4160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4160_, 0, v_value_4139_);
v___x_4161_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4131_, v___x_4160_);
v_val_4162_ = lean_ctor_get(v___x_4161_, 0);
lean_inc(v_val_4162_);
lean_dec(v___x_4161_);
v___x_4163_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4163_, 0, v_a_4132_);
lean_ctor_set(v___x_4163_, 1, v_val_4162_);
lean_ctor_set(v___x_4163_, 2, v_tail_4140_);
return v___x_4163_;
}
}
}
v___jp_4144_:
{
lean_object* v_tail_4145_; lean_object* v___x_4147_; 
v_tail_4145_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4131_, v_a_4132_, v_tail_4140_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set(v___x_4142_, 2, v_tail_4145_);
v___x_4147_ = v___x_4142_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4148_; 
v_reuseFailAlloc_4148_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4148_, 0, v_key_4138_);
lean_ctor_set(v_reuseFailAlloc_4148_, 1, v_value_4139_);
lean_ctor_set(v_reuseFailAlloc_4148_, 2, v_tail_4145_);
v___x_4147_ = v_reuseFailAlloc_4148_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
return v___x_4147_;
}
}
}
}
else
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v_val_4136_; lean_object* v___x_4137_; 
v___x_4134_ = lean_box(0);
v___x_4135_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4131_, v___x_4134_);
v_val_4136_ = lean_ctor_get(v___x_4135_, 0);
lean_inc(v_val_4136_);
lean_dec(v___x_4135_);
v___x_4137_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4137_, 0, v_a_4132_);
lean_ctor_set(v___x_4137_, 1, v_val_4136_);
lean_ctor_set(v___x_4137_, 2, v_x_4133_);
return v___x_4137_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_a_4165_, lean_object* v_x_4166_){
_start:
{
if (!lean_is_scalar(v_x_4166_))
{
lean_object* v_key_4168_; lean_object* v_tail_4169_; lean_object* v_fst_4170_; lean_object* v_snd_4171_; lean_object* v_fst_4172_; lean_object* v_snd_4173_; uint8_t v___x_4174_; 
v_key_4168_ = lean_ctor_get(v_x_4166_, 0);
v_tail_4169_ = lean_ctor_get(v_x_4166_, 2);
v_fst_4170_ = lean_ctor_get(v_key_4168_, 0);
v_snd_4171_ = lean_ctor_get(v_key_4168_, 1);
v_fst_4172_ = lean_ctor_get(v_a_4165_, 0);
v_snd_4173_ = lean_ctor_get(v_a_4165_, 1);
v___x_4174_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4170_, v_fst_4172_);
if (v___x_4174_ == 0)
{
v_x_4166_ = v_tail_4169_;
goto _start;
}
else
{
lean_object* v_fst_4176_; lean_object* v_snd_4177_; lean_object* v_fst_4178_; lean_object* v_snd_4179_; uint8_t v___x_4180_; 
v_fst_4176_ = lean_ctor_get(v_snd_4171_, 0);
v_snd_4177_ = lean_ctor_get(v_snd_4171_, 1);
v_fst_4178_ = lean_ctor_get(v_snd_4173_, 0);
v_snd_4179_ = lean_ctor_get(v_snd_4173_, 1);
v___x_4180_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4176_, v_fst_4178_);
if (v___x_4180_ == 0)
{
v_x_4166_ = v_tail_4169_;
goto _start;
}
else
{
uint8_t v___x_4182_; 
v___x_4182_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4177_, v_snd_4179_);
if (v___x_4182_ == 0)
{
v_x_4166_ = v_tail_4169_;
goto _start;
}
else
{
return v___x_4182_;
}
}
}
}
else
{
uint8_t v___x_4167_; 
v___x_4167_ = 0;
return v___x_4167_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object* v_a_4184_, lean_object* v_x_4185_){
_start:
{
uint8_t v_res_4186_; lean_object* v_r_4187_; 
v_res_4186_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4184_, v_x_4185_);
lean_dec(v_x_4185_);
lean_dec_ref(v_a_4184_);
v_r_4187_ = lean_box(v_res_4186_);
return v_r_4187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_4188_, lean_object* v_m_4189_, lean_object* v_a_4190_){
_start:
{
lean_object* v___y_4192_; lean_object* v___y_4193_; size_t v___y_4194_; lean_object* v___y_4195_; lean_object* v_snd_4198_; lean_object* v_size_4199_; lean_object* v_buckets_4200_; lean_object* v___x_4202_; uint8_t v_isShared_4203_; uint8_t v_isSharedCheck_4259_; 
v_snd_4198_ = lean_ctor_get(v_a_4190_, 1);
v_size_4199_ = lean_ctor_get(v_m_4189_, 0);
v_buckets_4200_ = lean_ctor_get(v_m_4189_, 1);
v_isSharedCheck_4259_ = !lean_is_exclusive(v_m_4189_);
if (v_isSharedCheck_4259_ == 0)
{
v___x_4202_ = v_m_4189_;
v_isShared_4203_ = v_isSharedCheck_4259_;
goto v_resetjp_4201_;
}
else
{
lean_inc(v_buckets_4200_);
lean_inc(v_size_4199_);
lean_dec(v_m_4189_);
v___x_4202_ = lean_box(0);
v_isShared_4203_ = v_isSharedCheck_4259_;
goto v_resetjp_4201_;
}
v___jp_4191_:
{
lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4196_ = lean_array_uset(v___y_4193_, v___y_4194_, v___y_4192_);
v___x_4197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4197_, 0, v___y_4195_);
lean_ctor_set(v___x_4197_, 1, v___x_4196_);
return v___x_4197_;
}
v_resetjp_4201_:
{
lean_object* v_fst_4204_; lean_object* v_fst_4205_; lean_object* v_snd_4206_; lean_object* v___x_4207_; uint64_t v___x_4208_; uint64_t v___y_4210_; uint64_t v___y_4251_; 
v_fst_4204_ = lean_ctor_get(v_a_4190_, 0);
v_fst_4205_ = lean_ctor_get(v_snd_4198_, 0);
v_snd_4206_ = lean_ctor_get(v_snd_4198_, 1);
v___x_4207_ = lean_array_get_size(v_buckets_4200_);
v___x_4208_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4204_);
if (!lean_is_scalar(v_fst_4205_))
{
lean_object* v_val_4255_; uint8_t v___x_4256_; 
v_val_4255_ = lean_ctor_get(v_fst_4205_, 0);
v___x_4256_ = lean_unbox(v_val_4255_);
if (v___x_4256_ == 0)
{
uint64_t v___x_4257_; 
v___x_4257_ = 13ULL;
v___y_4251_ = v___x_4257_;
goto v___jp_4250_;
}
else
{
uint64_t v___x_4258_; 
v___x_4258_ = 11ULL;
v___y_4251_ = v___x_4258_;
goto v___jp_4250_;
}
}
else
{
uint64_t v___x_4254_; 
v___x_4254_ = 11ULL;
v___y_4210_ = v___x_4254_;
goto v___jp_4209_;
}
v___jp_4209_:
{
uint64_t v___x_4211_; uint64_t v___x_4212_; uint64_t v___x_4213_; uint64_t v___x_4214_; uint64_t v___x_4215_; uint64_t v_fold_4216_; uint64_t v___x_4217_; uint64_t v___x_4218_; uint64_t v___x_4219_; size_t v___x_4220_; size_t v___x_4221_; size_t v___x_4222_; size_t v___x_4223_; size_t v___x_4224_; lean_object* v_bkt_4225_; uint8_t v___x_4226_; 
v___x_4211_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4206_);
v___x_4212_ = lean_uint64_mix_hash(v___y_4210_, v___x_4211_);
v___x_4213_ = lean_uint64_mix_hash(v___x_4208_, v___x_4212_);
v___x_4214_ = 32ULL;
v___x_4215_ = lean_uint64_shift_right(v___x_4213_, v___x_4214_);
v_fold_4216_ = lean_uint64_xor(v___x_4213_, v___x_4215_);
v___x_4217_ = 16ULL;
v___x_4218_ = lean_uint64_shift_right(v_fold_4216_, v___x_4217_);
v___x_4219_ = lean_uint64_xor(v_fold_4216_, v___x_4218_);
v___x_4220_ = lean_uint64_to_usize(v___x_4219_);
v___x_4221_ = lean_usize_of_nat(v___x_4207_);
v___x_4222_ = ((size_t)1ULL);
v___x_4223_ = lean_usize_sub(v___x_4221_, v___x_4222_);
v___x_4224_ = lean_usize_land(v___x_4220_, v___x_4223_);
v_bkt_4225_ = lean_array_uget_borrowed(v_buckets_4200_, v___x_4224_);
v___x_4226_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4190_, v_bkt_4225_);
if (v___x_4226_ == 0)
{
lean_object* v___x_4227_; lean_object* v_size_x27_4228_; lean_object* v___x_4229_; lean_object* v_buckets_x27_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; uint8_t v___x_4236_; 
v___x_4227_ = lean_unsigned_to_nat(1u);
v_size_x27_4228_ = lean_nat_add(v_size_4199_, v___x_4227_);
lean_dec(v_size_4199_);
lean_inc(v_bkt_4225_);
v___x_4229_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4229_, 0, v_a_4190_);
lean_ctor_set(v___x_4229_, 1, v_a_4188_);
lean_ctor_set(v___x_4229_, 2, v_bkt_4225_);
v_buckets_x27_4230_ = lean_array_uset(v_buckets_4200_, v___x_4224_, v___x_4229_);
v___x_4231_ = lean_unsigned_to_nat(4u);
v___x_4232_ = lean_nat_mul(v_size_x27_4228_, v___x_4231_);
v___x_4233_ = lean_unsigned_to_nat(3u);
v___x_4234_ = lean_nat_div(v___x_4232_, v___x_4233_);
lean_dec(v___x_4232_);
v___x_4235_ = lean_array_get_size(v_buckets_x27_4230_);
v___x_4236_ = lean_nat_dec_le(v___x_4234_, v___x_4235_);
lean_dec(v___x_4234_);
if (v___x_4236_ == 0)
{
lean_object* v_val_4237_; lean_object* v___x_4239_; 
v_val_4237_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_buckets_x27_4230_);
if (v_isShared_4203_ == 0)
{
lean_ctor_set(v___x_4202_, 1, v_val_4237_);
lean_ctor_set(v___x_4202_, 0, v_size_x27_4228_);
v___x_4239_ = v___x_4202_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v_size_x27_4228_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v_val_4237_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
return v___x_4239_;
}
}
else
{
lean_object* v___x_4242_; 
if (v_isShared_4203_ == 0)
{
lean_ctor_set(v___x_4202_, 1, v_buckets_x27_4230_);
lean_ctor_set(v___x_4202_, 0, v_size_x27_4228_);
v___x_4242_ = v___x_4202_;
goto v_reusejp_4241_;
}
else
{
lean_object* v_reuseFailAlloc_4243_; 
v_reuseFailAlloc_4243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4243_, 0, v_size_x27_4228_);
lean_ctor_set(v_reuseFailAlloc_4243_, 1, v_buckets_x27_4230_);
v___x_4242_ = v_reuseFailAlloc_4243_;
goto v_reusejp_4241_;
}
v_reusejp_4241_:
{
return v___x_4242_;
}
}
}
else
{
lean_object* v___x_4244_; lean_object* v_buckets_x27_4245_; lean_object* v_bkt_x27_4246_; uint8_t v___x_4247_; 
lean_inc(v_bkt_4225_);
lean_del_object(v___x_4202_);
v___x_4244_ = lean_box(0);
v_buckets_x27_4245_ = lean_array_uset(v_buckets_4200_, v___x_4224_, v___x_4244_);
lean_inc_ref(v_a_4190_);
v_bkt_x27_4246_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4188_, v_a_4190_, v_bkt_4225_);
v___x_4247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4190_, v_bkt_x27_4246_);
lean_dec_ref(v_a_4190_);
if (v___x_4247_ == 0)
{
lean_object* v___x_4248_; lean_object* v___x_4249_; 
v___x_4248_ = lean_unsigned_to_nat(1u);
v___x_4249_ = lean_nat_sub(v_size_4199_, v___x_4248_);
lean_dec(v_size_4199_);
v___y_4192_ = v_bkt_x27_4246_;
v___y_4193_ = v_buckets_x27_4245_;
v___y_4194_ = v___x_4224_;
v___y_4195_ = v___x_4249_;
goto v___jp_4191_;
}
else
{
v___y_4192_ = v_bkt_x27_4246_;
v___y_4193_ = v_buckets_x27_4245_;
v___y_4194_ = v___x_4224_;
v___y_4195_ = v_size_4199_;
goto v___jp_4191_;
}
}
}
v___jp_4250_:
{
uint64_t v___x_4252_; uint64_t v___x_4253_; 
v___x_4252_ = 13ULL;
v___x_4253_ = lean_uint64_mix_hash(v___y_4251_, v___x_4252_);
v___y_4210_ = v___x_4253_;
goto v___jp_4209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_4260_, lean_object* v_as_4261_, size_t v_sz_4262_, size_t v_i_4263_, lean_object* v_b_4264_){
_start:
{
uint8_t v___x_4265_; 
v___x_4265_ = lean_usize_dec_lt(v_i_4263_, v_sz_4262_);
if (v___x_4265_ == 0)
{
return v_b_4264_;
}
else
{
lean_object* v_a_4266_; lean_object* v___y_4268_; 
v_a_4266_ = lean_array_uget_borrowed(v_as_4261_, v_i_4263_);
if (v_allowSimultaneousBinderUse_4260_ == 0)
{
lean_object* v___x_4277_; 
v___x_4277_ = lean_box(0);
v___y_4268_ = v___x_4277_;
goto v___jp_4267_;
}
else
{
uint8_t v_isBinder_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; 
v_isBinder_4278_ = lean_ctor_get_uint8(v_a_4266_, sizeof(void*)*6);
v___x_4279_ = lean_box(v_isBinder_4278_);
v___x_4280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4279_);
v___y_4268_ = v___x_4280_;
goto v___jp_4267_;
}
v___jp_4267_:
{
lean_object* v_ident_4269_; lean_object* v_range_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; size_t v___x_4274_; size_t v___x_4275_; 
v_ident_4269_ = lean_ctor_get(v_a_4266_, 0);
v_range_4270_ = lean_ctor_get(v_a_4266_, 2);
lean_inc_ref(v_range_4270_);
v___x_4271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4271_, 0, v___y_4268_);
lean_ctor_set(v___x_4271_, 1, v_range_4270_);
lean_inc_ref(v_ident_4269_);
v___x_4272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4272_, 0, v_ident_4269_);
lean_ctor_set(v___x_4272_, 1, v___x_4271_);
lean_inc(v_a_4266_);
v___x_4273_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_4266_, v_b_4264_, v___x_4272_);
v___x_4274_ = ((size_t)1ULL);
v___x_4275_ = lean_usize_add(v_i_4263_, v___x_4274_);
v_i_4263_ = v___x_4275_;
v_b_4264_ = v___x_4273_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_4281_, lean_object* v_as_4282_, lean_object* v_sz_4283_, lean_object* v_i_4284_, lean_object* v_b_4285_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4286_; size_t v_sz_boxed_4287_; size_t v_i_boxed_4288_; lean_object* v_res_4289_; 
v_allowSimultaneousBinderUse_boxed_4286_ = lean_unbox(v_allowSimultaneousBinderUse_4281_);
v_sz_boxed_4287_ = lean_unbox_usize(v_sz_4283_);
lean_dec(v_sz_4283_);
v_i_boxed_4288_ = lean_unbox_usize(v_i_4284_);
lean_dec(v_i_4284_);
v_res_4289_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_4286_, v_as_4282_, v_sz_boxed_4287_, v_i_boxed_4288_, v_b_4285_);
lean_dec_ref(v_as_4282_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_4290_, lean_object* v_x_4291_){
_start:
{
if (!lean_is_scalar(v_x_4291_))
{
lean_object* v_value_4292_; lean_object* v_tail_4293_; lean_object* v___x_4294_; 
v_value_4292_ = lean_ctor_get(v_x_4291_, 1);
lean_inc(v_value_4292_);
v_tail_4293_ = lean_ctor_get(v_x_4291_, 2);
lean_inc(v_tail_4293_);
lean_dec_ref_known(v_x_4291_, 3);
v___x_4294_ = lean_array_push(v_x_4290_, v_value_4292_);
v_x_4290_ = v___x_4294_;
v_x_4291_ = v_tail_4293_;
goto _start;
}
else
{
return v_x_4290_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_4296_, size_t v_i_4297_, size_t v_stop_4298_, lean_object* v_b_4299_){
_start:
{
uint8_t v___x_4300_; 
v___x_4300_ = lean_usize_dec_eq(v_i_4297_, v_stop_4298_);
if (v___x_4300_ == 0)
{
lean_object* v___x_4301_; lean_object* v___x_4302_; size_t v___x_4303_; size_t v___x_4304_; 
v___x_4301_ = lean_array_uget_borrowed(v_as_4296_, v_i_4297_);
lean_inc(v___x_4301_);
v___x_4302_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_4299_, v___x_4301_);
v___x_4303_ = ((size_t)1ULL);
v___x_4304_ = lean_usize_add(v_i_4297_, v___x_4303_);
v_i_4297_ = v___x_4304_;
v_b_4299_ = v___x_4302_;
goto _start;
}
else
{
return v_b_4299_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_4306_, lean_object* v_i_4307_, lean_object* v_stop_4308_, lean_object* v_b_4309_){
_start:
{
size_t v_i_boxed_4310_; size_t v_stop_boxed_4311_; lean_object* v_res_4312_; 
v_i_boxed_4310_ = lean_unbox_usize(v_i_4307_);
lean_dec(v_i_4307_);
v_stop_boxed_4311_ = lean_unbox_usize(v_stop_4308_);
lean_dec(v_stop_4308_);
v_res_4312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_4306_, v_i_boxed_4310_, v_stop_boxed_4311_, v_b_4309_);
lean_dec_ref(v_as_4306_);
return v_res_4312_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; 
v___x_4313_ = lean_box(0);
v___x_4314_ = lean_unsigned_to_nat(16u);
v___x_4315_ = lean_mk_array(v___x_4314_, v___x_4313_);
return v___x_4315_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v_refsByIdAndRange_4318_; 
v___x_4316_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_4317_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_4318_, 0, v___x_4317_);
lean_ctor_set(v_refsByIdAndRange_4318_, 1, v___x_4316_);
return v_refsByIdAndRange_4318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_4319_, uint8_t v_allowSimultaneousBinderUse_4320_){
_start:
{
lean_object* v___y_4322_; lean_object* v___y_4323_; lean_object* v___y_4324_; lean_object* v___y_4325_; lean_object* v___y_4330_; lean_object* v___x_4337_; lean_object* v_refsByIdAndRange_4338_; size_t v_sz_4339_; size_t v___x_4340_; lean_object* v___x_4341_; lean_object* v_buckets_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; uint8_t v___x_4345_; 
v___x_4337_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4338_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_4339_ = lean_array_size(v_refs_4319_);
v___x_4340_ = ((size_t)0ULL);
v___x_4341_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_4320_, v_refs_4319_, v_sz_4339_, v___x_4340_, v_refsByIdAndRange_4338_);
v_buckets_4342_ = lean_ctor_get(v___x_4341_, 1);
lean_inc_ref(v_buckets_4342_);
lean_dec_ref(v___x_4341_);
v___x_4343_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4344_ = lean_array_get_size(v_buckets_4342_);
v___x_4345_ = lean_nat_dec_lt(v___x_4337_, v___x_4344_);
if (v___x_4345_ == 0)
{
lean_dec_ref(v_buckets_4342_);
v___y_4330_ = v___x_4343_;
goto v___jp_4329_;
}
else
{
size_t v___x_4346_; lean_object* v___x_4347_; 
v___x_4346_ = lean_usize_of_nat(v___x_4344_);
v___x_4347_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_4342_, v___x_4340_, v___x_4346_, v___x_4343_);
lean_dec_ref(v_buckets_4342_);
v___y_4330_ = v___x_4347_;
goto v___jp_4329_;
}
v___jp_4321_:
{
uint8_t v___x_4326_; 
v___x_4326_ = lean_nat_dec_le(v___y_4325_, v___y_4322_);
if (v___x_4326_ == 0)
{
lean_object* v___x_4327_; 
lean_dec(v___y_4322_);
lean_inc(v___y_4325_);
v___x_4327_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4324_, v___y_4323_, v___y_4325_, v___y_4325_);
lean_dec(v___y_4325_);
lean_dec(v___y_4324_);
return v___x_4327_;
}
else
{
lean_object* v___x_4328_; 
v___x_4328_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4324_, v___y_4323_, v___y_4325_, v___y_4322_);
lean_dec(v___y_4322_);
lean_dec(v___y_4324_);
return v___x_4328_;
}
}
v___jp_4329_:
{
lean_object* v___x_4331_; lean_object* v___x_4332_; uint8_t v___x_4333_; 
v___x_4331_ = lean_array_get_size(v___y_4330_);
v___x_4332_ = lean_unsigned_to_nat(0u);
v___x_4333_ = lean_nat_dec_eq(v___x_4331_, v___x_4332_);
if (v___x_4333_ == 0)
{
lean_object* v___x_4334_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v___x_4334_ = lean_unsigned_to_nat(1u);
v___x_4335_ = lean_nat_sub(v___x_4331_, v___x_4334_);
v___x_4336_ = lean_nat_dec_le(v___x_4332_, v___x_4335_);
if (v___x_4336_ == 0)
{
lean_inc(v___x_4335_);
v___y_4322_ = v___x_4335_;
v___y_4323_ = v___y_4330_;
v___y_4324_ = v___x_4331_;
v___y_4325_ = v___x_4335_;
goto v___jp_4321_;
}
else
{
v___y_4322_ = v___x_4335_;
v___y_4323_ = v___y_4330_;
v___y_4324_ = v___x_4331_;
v___y_4325_ = v___x_4332_;
goto v___jp_4321_;
}
}
else
{
return v___y_4330_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_4348_, lean_object* v_allowSimultaneousBinderUse_4349_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4350_; lean_object* v_res_4351_; 
v_allowSimultaneousBinderUse_boxed_4350_ = lean_unbox(v_allowSimultaneousBinderUse_4349_);
v_res_4351_ = l_Lean_Server_dedupReferences(v_refs_4348_, v_allowSimultaneousBinderUse_boxed_4350_);
lean_dec_ref(v_refs_4348_);
return v_res_4351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_4352_, lean_object* v_as_4353_, lean_object* v_lo_4354_, lean_object* v_hi_4355_, lean_object* v_w_4356_, lean_object* v_hlo_4357_, lean_object* v_hhi_4358_){
_start:
{
lean_object* v___x_4359_; 
v___x_4359_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4352_, v_as_4353_, v_lo_4354_, v_hi_4355_);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_4360_, lean_object* v_as_4361_, lean_object* v_lo_4362_, lean_object* v_hi_4363_, lean_object* v_w_4364_, lean_object* v_hlo_4365_, lean_object* v_hhi_4366_){
_start:
{
lean_object* v_res_4367_; 
v_res_4367_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_4360_, v_as_4361_, v_lo_4362_, v_hi_4363_, v_w_4364_, v_hlo_4365_, v_hhi_4366_);
lean_dec(v_hi_4363_);
lean_dec(v_n_4360_);
return v_res_4367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object* v_n_4368_, lean_object* v_lo_4369_, lean_object* v_hi_4370_, lean_object* v_hhi_4371_, lean_object* v_pivot_4372_, lean_object* v_as_4373_, lean_object* v_i_4374_, lean_object* v_k_4375_, lean_object* v_ilo_4376_, lean_object* v_ik_4377_, lean_object* v_w_4378_){
_start:
{
lean_object* v___x_4379_; 
v___x_4379_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_4370_, v_pivot_4372_, v_as_4373_, v_i_4374_, v_k_4375_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object* v_n_4380_, lean_object* v_lo_4381_, lean_object* v_hi_4382_, lean_object* v_hhi_4383_, lean_object* v_pivot_4384_, lean_object* v_as_4385_, lean_object* v_i_4386_, lean_object* v_k_4387_, lean_object* v_ilo_4388_, lean_object* v_ik_4389_, lean_object* v_w_4390_){
_start:
{
lean_object* v_res_4391_; 
v_res_4391_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(v_n_4380_, v_lo_4381_, v_hi_4382_, v_hhi_4383_, v_pivot_4384_, v_as_4385_, v_i_4386_, v_k_4387_, v_ilo_4388_, v_ik_4389_, v_w_4390_);
lean_dec_ref(v_pivot_4384_);
lean_dec(v_hi_4382_);
lean_dec(v_lo_4381_);
lean_dec(v_n_4380_);
return v_res_4391_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_4392_, lean_object* v_a_4393_, lean_object* v_x_4394_){
_start:
{
uint8_t v___x_4395_; 
v___x_4395_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4393_, v_x_4394_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4396_, lean_object* v_a_4397_, lean_object* v_x_4398_){
_start:
{
uint8_t v_res_4399_; lean_object* v_r_4400_; 
v_res_4399_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(v_00_u03b2_4396_, v_a_4397_, v_x_4398_);
lean_dec(v_x_4398_);
lean_dec_ref(v_a_4397_);
v_r_4400_ = lean_box(v_res_4399_);
return v_r_4400_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_00_u03b2_4401_, lean_object* v_data_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_data_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4404_, lean_object* v_i_4405_, lean_object* v_source_4406_, lean_object* v_target_4407_){
_start:
{
lean_object* v___x_4408_; 
v___x_4408_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v_i_4405_, v_source_4406_, v_target_4407_);
return v___x_4408_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_4409_, lean_object* v_x_4410_, lean_object* v_x_4411_){
_start:
{
lean_object* v___x_4412_; 
v___x_4412_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_x_4410_, v_x_4411_);
return v___x_4412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_4413_, size_t v_i_4414_, size_t v_stop_4415_, lean_object* v_b_4416_){
_start:
{
uint8_t v___x_4417_; 
v___x_4417_ = lean_usize_dec_eq(v_i_4414_, v_stop_4415_);
if (v___x_4417_ == 0)
{
lean_object* v___x_4418_; lean_object* v___x_4419_; size_t v___x_4420_; size_t v___x_4421_; 
v___x_4418_ = lean_array_uget_borrowed(v_as_4413_, v_i_4414_);
lean_inc(v___x_4418_);
v___x_4419_ = l_Lean_Server_ModuleRefs_addRef(v_b_4416_, v___x_4418_);
v___x_4420_ = ((size_t)1ULL);
v___x_4421_ = lean_usize_add(v_i_4414_, v___x_4420_);
v_i_4414_ = v___x_4421_;
v_b_4416_ = v___x_4419_;
goto _start;
}
else
{
return v_b_4416_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_4423_, lean_object* v_i_4424_, lean_object* v_stop_4425_, lean_object* v_b_4426_){
_start:
{
size_t v_i_boxed_4427_; size_t v_stop_boxed_4428_; lean_object* v_res_4429_; 
v_i_boxed_4427_ = lean_unbox_usize(v_i_4424_);
lean_dec(v_i_4424_);
v_stop_boxed_4428_ = lean_unbox_usize(v_stop_4425_);
lean_dec(v_stop_4425_);
v_res_4429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_4423_, v_i_boxed_4427_, v_stop_boxed_4428_, v_b_4426_);
lean_dec_ref(v_as_4423_);
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_4430_, size_t v_i_4431_, size_t v_stop_4432_, lean_object* v_b_4433_){
_start:
{
lean_object* v___y_4435_; uint8_t v___x_4439_; 
v___x_4439_ = lean_usize_dec_eq(v_i_4431_, v_stop_4432_);
if (v___x_4439_ == 0)
{
lean_object* v___x_4440_; lean_object* v_ident_4441_; 
v___x_4440_ = lean_array_uget_borrowed(v_as_4430_, v_i_4431_);
v_ident_4441_ = lean_ctor_get(v___x_4440_, 0);
if (lean_ptr_tag(v_ident_4441_) == 1)
{
v___y_4435_ = v_b_4433_;
goto v___jp_4434_;
}
else
{
lean_object* v___x_4442_; 
lean_inc(v___x_4440_);
v___x_4442_ = lean_array_push(v_b_4433_, v___x_4440_);
v___y_4435_ = v___x_4442_;
goto v___jp_4434_;
}
}
else
{
return v_b_4433_;
}
v___jp_4434_:
{
size_t v___x_4436_; size_t v___x_4437_; 
v___x_4436_ = ((size_t)1ULL);
v___x_4437_ = lean_usize_add(v_i_4431_, v___x_4436_);
v_i_4431_ = v___x_4437_;
v_b_4433_ = v___y_4435_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_4443_, lean_object* v_i_4444_, lean_object* v_stop_4445_, lean_object* v_b_4446_){
_start:
{
size_t v_i_boxed_4447_; size_t v_stop_boxed_4448_; lean_object* v_res_4449_; 
v_i_boxed_4447_ = lean_unbox_usize(v_i_4444_);
lean_dec(v_i_4444_);
v_stop_boxed_4448_ = lean_unbox_usize(v_stop_4445_);
lean_dec(v_stop_4445_);
v_res_4449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_4443_, v_i_boxed_4447_, v_stop_boxed_4448_, v_b_4446_);
lean_dec_ref(v_as_4443_);
return v_res_4449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_4450_, lean_object* v_trees_4451_, uint8_t v_localVars_4452_, uint8_t v_allowSimultaneousBinderUse_4453_){
_start:
{
lean_object* v_refs_4455_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v_refs_4465_; 
v___x_4463_ = l_Lean_Server_findReferences(v_text_4450_, v_trees_4451_);
v___x_4464_ = l_Lean_Server_combineIdents(v_trees_4451_, v___x_4463_);
lean_dec_ref(v___x_4463_);
v_refs_4465_ = l_Lean_Server_dedupReferences(v___x_4464_, v_allowSimultaneousBinderUse_4453_);
lean_dec_ref(v___x_4464_);
if (v_localVars_4452_ == 0)
{
lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; uint8_t v___x_4469_; 
v___x_4466_ = lean_unsigned_to_nat(0u);
v___x_4467_ = lean_array_get_size(v_refs_4465_);
v___x_4468_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4469_ = lean_nat_dec_lt(v___x_4466_, v___x_4467_);
if (v___x_4469_ == 0)
{
lean_dec_ref(v_refs_4465_);
v_refs_4455_ = v___x_4468_;
goto v___jp_4454_;
}
else
{
size_t v___x_4470_; size_t v___x_4471_; lean_object* v___x_4472_; 
v___x_4470_ = ((size_t)0ULL);
v___x_4471_ = lean_usize_of_nat(v___x_4467_);
v___x_4472_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_4465_, v___x_4470_, v___x_4471_, v___x_4468_);
lean_dec_ref(v_refs_4465_);
v_refs_4455_ = v___x_4472_;
goto v___jp_4454_;
}
}
else
{
v_refs_4455_ = v_refs_4465_;
goto v___jp_4454_;
}
v___jp_4454_:
{
lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4456_ = lean_box(1);
v___x_4457_ = lean_unsigned_to_nat(0u);
v___x_4458_ = lean_array_get_size(v_refs_4455_);
v___x_4459_ = lean_nat_dec_lt(v___x_4457_, v___x_4458_);
if (v___x_4459_ == 0)
{
lean_dec_ref(v_refs_4455_);
return v___x_4456_;
}
else
{
size_t v___x_4460_; size_t v___x_4461_; lean_object* v___x_4462_; 
v___x_4460_ = ((size_t)0ULL);
v___x_4461_ = lean_usize_of_nat(v___x_4458_);
v___x_4462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_4455_, v___x_4460_, v___x_4461_, v___x_4456_);
lean_dec_ref(v_refs_4455_);
return v___x_4462_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_4473_, lean_object* v_trees_4474_, lean_object* v_localVars_4475_, lean_object* v_allowSimultaneousBinderUse_4476_){
_start:
{
uint8_t v_localVars_boxed_4477_; uint8_t v_allowSimultaneousBinderUse_boxed_4478_; lean_object* v_res_4479_; 
v_localVars_boxed_4477_ = lean_unbox(v_localVars_4475_);
v_allowSimultaneousBinderUse_boxed_4478_ = lean_unbox(v_allowSimultaneousBinderUse_4476_);
v_res_4479_ = l_Lean_Server_findModuleRefs(v_text_4473_, v_trees_4474_, v_localVars_boxed_4477_, v_allowSimultaneousBinderUse_boxed_4478_);
lean_dec_ref(v_trees_4474_);
return v_res_4479_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_4487_, uint8_t v_a_4488_){
_start:
{
switch(v_a_4487_)
{
case 0:
{
if (v_a_4488_ == 1)
{
uint8_t v___x_4489_; 
v___x_4489_ = 2;
return v___x_4489_;
}
else
{
return v_a_4488_;
}
}
case 1:
{
if (v_a_4488_ == 0)
{
uint8_t v___x_4490_; 
v___x_4490_ = 2;
return v___x_4490_;
}
else
{
return v_a_4488_;
}
}
default: 
{
return v_a_4487_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_4491_, lean_object* v_a_4492_){
_start:
{
uint8_t v_a_46__boxed_4493_; uint8_t v_a_47__boxed_4494_; uint8_t v_res_4495_; lean_object* v_r_4496_; 
v_a_46__boxed_4493_ = lean_unbox(v_a_4491_);
v_a_47__boxed_4494_ = lean_unbox(v_a_4492_);
v_res_4495_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_4493_, v_a_47__boxed_4494_);
v_r_4496_ = lean_box(v_res_4495_);
return v_r_4496_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_4497_, lean_object* v_identicalImports_4498_, lean_object* v_a_4499_, lean_object* v_b_4500_){
_start:
{
uint8_t v___x_4501_; 
v___x_4501_ = lean_nat_dec_lt(v_a_4499_, v_upperBound_4497_);
if (v___x_4501_ == 0)
{
lean_object* v___x_4502_; 
lean_dec(v_a_4499_);
v___x_4502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4502_, 0, v_b_4500_);
return v___x_4502_;
}
else
{
lean_object* v_module_4503_; lean_object* v_uri_4504_; uint8_t v_isAll_4505_; uint8_t v_isPrivate_4506_; uint8_t v_metaKind_4507_; lean_object* v___x_4508_; lean_object* v_module_4509_; lean_object* v_uri_4510_; uint8_t v_isAll_4511_; uint8_t v_isPrivate_4512_; uint8_t v_metaKind_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4533_; 
v_module_4503_ = lean_ctor_get(v_b_4500_, 0);
lean_inc(v_module_4503_);
v_uri_4504_ = lean_ctor_get(v_b_4500_, 1);
lean_inc_ref(v_uri_4504_);
v_isAll_4505_ = lean_ctor_get_uint8(v_b_4500_, sizeof(void*)*2);
v_isPrivate_4506_ = lean_ctor_get_uint8(v_b_4500_, sizeof(void*)*2 + 1);
v_metaKind_4507_ = lean_ctor_get_uint8(v_b_4500_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_4500_);
v___x_4508_ = lean_array_fget(v_identicalImports_4498_, v_a_4499_);
v_module_4509_ = lean_ctor_get(v___x_4508_, 0);
v_uri_4510_ = lean_ctor_get(v___x_4508_, 1);
v_isAll_4511_ = lean_ctor_get_uint8(v___x_4508_, sizeof(void*)*2);
v_isPrivate_4512_ = lean_ctor_get_uint8(v___x_4508_, sizeof(void*)*2 + 1);
v_metaKind_4513_ = lean_ctor_get_uint8(v___x_4508_, sizeof(void*)*2 + 2);
v_isSharedCheck_4533_ = !lean_is_exclusive(v___x_4508_);
if (v_isSharedCheck_4533_ == 0)
{
v___x_4515_ = v___x_4508_;
v_isShared_4516_ = v_isSharedCheck_4533_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_uri_4510_);
lean_inc(v_module_4509_);
lean_dec(v___x_4508_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4533_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
uint8_t v___y_4518_; uint8_t v___y_4519_; uint8_t v___y_4528_; uint8_t v___x_4529_; 
v___x_4529_ = lean_name_eq(v_module_4503_, v_module_4509_);
lean_dec(v_module_4509_);
if (v___x_4529_ == 0)
{
lean_object* v___x_4530_; 
lean_del_object(v___x_4515_);
lean_dec_ref(v_uri_4510_);
lean_dec_ref(v_uri_4504_);
lean_dec(v_module_4503_);
lean_dec(v_a_4499_);
v___x_4530_ = lean_box(0);
return v___x_4530_;
}
else
{
uint8_t v___x_4531_; 
v___x_4531_ = lean_string_dec_eq(v_uri_4504_, v_uri_4510_);
lean_dec_ref(v_uri_4510_);
if (v___x_4531_ == 0)
{
lean_object* v___x_4532_; 
lean_del_object(v___x_4515_);
lean_dec_ref(v_uri_4504_);
lean_dec(v_module_4503_);
lean_dec(v_a_4499_);
v___x_4532_ = lean_box(0);
return v___x_4532_;
}
else
{
if (v_isAll_4505_ == 0)
{
v___y_4528_ = v_isAll_4511_;
goto v___jp_4527_;
}
else
{
v___y_4528_ = v___x_4501_;
goto v___jp_4527_;
}
}
}
v___jp_4517_:
{
uint8_t v___x_4520_; lean_object* v___x_4522_; 
v___x_4520_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_4507_, v_metaKind_4513_);
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 1, v_uri_4504_);
lean_ctor_set(v___x_4515_, 0, v_module_4503_);
v___x_4522_ = v___x_4515_;
goto v_reusejp_4521_;
}
else
{
lean_object* v_reuseFailAlloc_4526_; 
v_reuseFailAlloc_4526_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4526_, 0, v_module_4503_);
lean_ctor_set(v_reuseFailAlloc_4526_, 1, v_uri_4504_);
v___x_4522_ = v_reuseFailAlloc_4526_;
goto v_reusejp_4521_;
}
v_reusejp_4521_:
{
lean_object* v___x_4523_; lean_object* v___x_4524_; 
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*2, v___y_4518_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*2 + 1, v___y_4519_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*2 + 2, v___x_4520_);
v___x_4523_ = lean_unsigned_to_nat(1u);
v___x_4524_ = lean_nat_add(v_a_4499_, v___x_4523_);
lean_dec(v_a_4499_);
v_a_4499_ = v___x_4524_;
v_b_4500_ = v___x_4522_;
goto _start;
}
}
v___jp_4527_:
{
if (v_isPrivate_4506_ == 0)
{
v___y_4518_ = v___y_4528_;
v___y_4519_ = v_isPrivate_4506_;
goto v___jp_4517_;
}
else
{
v___y_4518_ = v___y_4528_;
v___y_4519_ = v_isPrivate_4512_;
goto v___jp_4517_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_4534_, lean_object* v_identicalImports_4535_, lean_object* v_a_4536_, lean_object* v_b_4537_){
_start:
{
lean_object* v_res_4538_; 
v_res_4538_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4534_, v_identicalImports_4535_, v_a_4536_, v_b_4537_);
lean_dec_ref(v_identicalImports_4535_);
lean_dec(v_upperBound_4534_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_4539_){
_start:
{
lean_object* v___x_4540_; lean_object* v___x_4541_; uint8_t v___x_4542_; 
v___x_4540_ = lean_unsigned_to_nat(0u);
v___x_4541_ = lean_array_get_size(v_identicalImports_4539_);
v___x_4542_ = lean_nat_dec_lt(v___x_4540_, v___x_4541_);
if (v___x_4542_ == 0)
{
lean_object* v___x_4543_; 
v___x_4543_ = lean_box(0);
return v___x_4543_;
}
else
{
lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; 
v___x_4544_ = lean_unsigned_to_nat(1u);
v___x_4545_ = lean_array_fget_borrowed(v_identicalImports_4539_, v___x_4540_);
lean_inc(v___x_4545_);
v___x_4546_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_4541_, v_identicalImports_4539_, v___x_4544_, v___x_4545_);
return v___x_4546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_4547_);
lean_dec_ref(v_identicalImports_4547_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_4549_, lean_object* v_identicalImports_4550_, lean_object* v_inst_4551_, lean_object* v_R_4552_, lean_object* v_a_4553_, lean_object* v_b_4554_, lean_object* v_c_4555_){
_start:
{
lean_object* v___x_4556_; 
v___x_4556_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4549_, v_identicalImports_4550_, v_a_4553_, v_b_4554_);
return v___x_4556_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_4557_, lean_object* v_identicalImports_4558_, lean_object* v_inst_4559_, lean_object* v_R_4560_, lean_object* v_a_4561_, lean_object* v_b_4562_, lean_object* v_c_4563_){
_start:
{
lean_object* v_res_4564_; 
v_res_4564_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_4557_, v_identicalImports_4558_, v_inst_4559_, v_R_4560_, v_a_4561_, v_b_4562_, v_c_4563_);
lean_dec_ref(v_identicalImports_4558_);
lean_dec(v_upperBound_4557_);
return v_res_4564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_4571_){
_start:
{
lean_object* v_module_4572_; 
v_module_4572_ = lean_ctor_get(v_x_4571_, 0);
lean_inc(v_module_4572_);
return v_module_4572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_4573_){
_start:
{
lean_object* v_res_4574_; 
v_res_4574_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_4573_);
lean_dec_ref(v_x_4573_);
return v_res_4574_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_4575_, lean_object* v_x_4576_){
_start:
{
if (!lean_is_scalar(v_x_4576_))
{
lean_object* v_key_4577_; lean_object* v_value_4578_; lean_object* v_tail_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; 
v_key_4577_ = lean_ctor_get(v_x_4576_, 0);
v_value_4578_ = lean_ctor_get(v_x_4576_, 1);
v_tail_4579_ = lean_ctor_get(v_x_4576_, 2);
lean_inc(v_value_4578_);
lean_inc(v_key_4577_);
v___x_4580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4580_, 0, v_key_4577_);
lean_ctor_set(v___x_4580_, 1, v_value_4578_);
v___x_4581_ = lean_array_push(v_x_4575_, v___x_4580_);
v_x_4575_ = v___x_4581_;
v_x_4576_ = v_tail_4579_;
goto _start;
}
else
{
return v_x_4575_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_4583_, lean_object* v_x_4584_){
_start:
{
lean_object* v_res_4585_; 
v_res_4585_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_4583_, v_x_4584_);
lean_dec(v_x_4584_);
return v_res_4585_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_4586_, size_t v_i_4587_, size_t v_stop_4588_, lean_object* v_b_4589_){
_start:
{
uint8_t v___x_4590_; 
v___x_4590_ = lean_usize_dec_eq(v_i_4587_, v_stop_4588_);
if (v___x_4590_ == 0)
{
lean_object* v___x_4591_; lean_object* v___x_4592_; size_t v___x_4593_; size_t v___x_4594_; 
v___x_4591_ = lean_array_uget_borrowed(v_as_4586_, v_i_4587_);
v___x_4592_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_4589_, v___x_4591_);
v___x_4593_ = ((size_t)1ULL);
v___x_4594_ = lean_usize_add(v_i_4587_, v___x_4593_);
v_i_4587_ = v___x_4594_;
v_b_4589_ = v___x_4592_;
goto _start;
}
else
{
return v_b_4589_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_4596_, lean_object* v_i_4597_, lean_object* v_stop_4598_, lean_object* v_b_4599_){
_start:
{
size_t v_i_boxed_4600_; size_t v_stop_boxed_4601_; lean_object* v_res_4602_; 
v_i_boxed_4600_ = lean_unbox_usize(v_i_4597_);
lean_dec(v_i_4597_);
v_stop_boxed_4601_ = lean_unbox_usize(v_stop_4598_);
lean_dec(v_stop_4598_);
v_res_4602_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_4596_, v_i_boxed_4600_, v_stop_boxed_4601_, v_b_4599_);
lean_dec_ref(v_as_4596_);
return v_res_4602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_4603_, size_t v_i_4604_, size_t v_stop_4605_, lean_object* v_b_4606_){
_start:
{
lean_object* v_a_4609_; uint8_t v___x_4613_; 
v___x_4613_ = lean_usize_dec_eq(v_i_4604_, v_stop_4605_);
if (v___x_4613_ == 0)
{
lean_object* v___x_4614_; lean_object* v_module_4615_; uint8_t v_isPrivate_4616_; uint8_t v_isAll_4617_; uint8_t v_isMeta_4618_; lean_object* v_module_4619_; lean_object* v___x_4620_; 
v___x_4614_ = lean_array_uget_borrowed(v_as_4603_, v_i_4604_);
v_module_4615_ = lean_ctor_get(v___x_4614_, 0);
v_isPrivate_4616_ = lean_ctor_get_uint8(v___x_4614_, sizeof(void*)*1);
v_isAll_4617_ = lean_ctor_get_uint8(v___x_4614_, sizeof(void*)*1 + 1);
v_isMeta_4618_ = lean_ctor_get_uint8(v___x_4614_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_4615_);
v_module_4619_ = l_String_toName(v_module_4615_);
lean_inc(v_module_4619_);
v___x_4620_ = l_Lean_Server_documentUriFromModule_x3f(v_module_4619_);
if (lean_ptr_tag(v___x_4620_) == 0)
{
lean_object* v_a_4621_; 
v_a_4621_ = lean_ctor_get(v___x_4620_, 0);
lean_inc(v_a_4621_);
lean_dec_ref_known(v___x_4620_, 1);
if (lean_obj_tag(v_a_4621_) == 1)
{
lean_object* v_val_4622_; uint8_t v___y_4624_; 
v_val_4622_ = lean_ctor_get(v_a_4621_, 0);
lean_inc(v_val_4622_);
lean_dec_ref_known(v_a_4621_, 1);
if (v_isMeta_4618_ == 0)
{
uint8_t v___x_4627_; 
v___x_4627_ = 0;
v___y_4624_ = v___x_4627_;
goto v___jp_4623_;
}
else
{
uint8_t v___x_4628_; 
v___x_4628_ = 1;
v___y_4624_ = v___x_4628_;
goto v___jp_4623_;
}
v___jp_4623_:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; 
v___x_4625_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4625_, 0, v_module_4619_);
lean_ctor_set(v___x_4625_, 1, v_val_4622_);
lean_ctor_set_uint8(v___x_4625_, sizeof(void*)*2, v_isAll_4617_);
lean_ctor_set_uint8(v___x_4625_, sizeof(void*)*2 + 1, v_isPrivate_4616_);
lean_ctor_set_uint8(v___x_4625_, sizeof(void*)*2 + 2, v___y_4624_);
v___x_4626_ = lean_array_push(v_b_4606_, v___x_4625_);
v_a_4609_ = v___x_4626_;
goto v___jp_4608_;
}
}
else
{
lean_dec(v_a_4621_);
lean_dec(v_module_4619_);
v_a_4609_ = v_b_4606_;
goto v___jp_4608_;
}
}
else
{
lean_object* v_a_4629_; lean_object* v___x_4631_; uint8_t v_isShared_4632_; uint8_t v_isSharedCheck_4636_; 
lean_dec(v_module_4619_);
lean_dec_ref(v_b_4606_);
v_a_4629_ = lean_ctor_get(v___x_4620_, 0);
v_isSharedCheck_4636_ = !lean_is_exclusive(v___x_4620_);
if (v_isSharedCheck_4636_ == 0)
{
v___x_4631_ = v___x_4620_;
v_isShared_4632_ = v_isSharedCheck_4636_;
goto v_resetjp_4630_;
}
else
{
lean_inc(v_a_4629_);
lean_dec(v___x_4620_);
v___x_4631_ = lean_box(0);
v_isShared_4632_ = v_isSharedCheck_4636_;
goto v_resetjp_4630_;
}
v_resetjp_4630_:
{
lean_object* v___x_4634_; 
if (v_isShared_4632_ == 0)
{
v___x_4634_ = v___x_4631_;
goto v_reusejp_4633_;
}
else
{
lean_object* v_reuseFailAlloc_4635_; 
v_reuseFailAlloc_4635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4635_, 0, v_a_4629_);
v___x_4634_ = v_reuseFailAlloc_4635_;
goto v_reusejp_4633_;
}
v_reusejp_4633_:
{
return v___x_4634_;
}
}
}
}
else
{
lean_object* v___x_4637_; 
v___x_4637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4637_, 0, v_b_4606_);
return v___x_4637_;
}
v___jp_4608_:
{
size_t v___x_4610_; size_t v___x_4611_; 
v___x_4610_ = ((size_t)1ULL);
v___x_4611_ = lean_usize_add(v_i_4604_, v___x_4610_);
v_i_4604_ = v___x_4611_;
v_b_4606_ = v_a_4609_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_4638_, lean_object* v_i_4639_, lean_object* v_stop_4640_, lean_object* v_b_4641_, lean_object* v___y_4642_){
_start:
{
size_t v_i_boxed_4643_; size_t v_stop_boxed_4644_; lean_object* v_res_4645_; 
v_i_boxed_4643_ = lean_unbox_usize(v_i_4639_);
lean_dec(v_i_4639_);
v_stop_boxed_4644_ = lean_unbox_usize(v_stop_4640_);
lean_dec(v_stop_4640_);
v_res_4645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4638_, v_i_boxed_4643_, v_stop_boxed_4644_, v_b_4641_);
lean_dec_ref(v_as_4638_);
return v_res_4645_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_4646_, lean_object* v_start_4647_, lean_object* v_stop_4648_){
_start:
{
lean_object* v___x_4650_; uint8_t v___x_4651_; 
v___x_4650_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_4651_ = lean_nat_dec_lt(v_start_4647_, v_stop_4648_);
if (v___x_4651_ == 0)
{
lean_object* v___x_4652_; 
v___x_4652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4652_, 0, v___x_4650_);
return v___x_4652_;
}
else
{
lean_object* v___x_4653_; uint8_t v___x_4654_; 
v___x_4653_ = lean_array_get_size(v_as_4646_);
v___x_4654_ = lean_nat_dec_le(v_stop_4648_, v___x_4653_);
if (v___x_4654_ == 0)
{
uint8_t v___x_4655_; 
v___x_4655_ = lean_nat_dec_lt(v_start_4647_, v___x_4653_);
if (v___x_4655_ == 0)
{
lean_object* v___x_4656_; 
v___x_4656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4656_, 0, v___x_4650_);
return v___x_4656_;
}
else
{
size_t v___x_4657_; size_t v___x_4658_; lean_object* v___x_4659_; 
v___x_4657_ = lean_usize_of_nat(v_start_4647_);
v___x_4658_ = lean_usize_of_nat(v___x_4653_);
v___x_4659_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4646_, v___x_4657_, v___x_4658_, v___x_4650_);
return v___x_4659_;
}
}
else
{
size_t v___x_4660_; size_t v___x_4661_; lean_object* v___x_4662_; 
v___x_4660_ = lean_usize_of_nat(v_start_4647_);
v___x_4661_ = lean_usize_of_nat(v_stop_4648_);
v___x_4662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4646_, v___x_4660_, v___x_4661_, v___x_4650_);
return v___x_4662_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_4663_, lean_object* v_start_4664_, lean_object* v_stop_4665_, lean_object* v___y_4666_){
_start:
{
lean_object* v_res_4667_; 
v_res_4667_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_4663_, v_start_4664_, v_stop_4665_);
lean_dec(v_stop_4665_);
lean_dec(v_start_4664_);
lean_dec_ref(v_as_4663_);
return v_res_4667_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_4668_, lean_object* v_v_4669_, lean_object* v_t_4670_){
_start:
{
if (!lean_is_scalar(v_t_4670_))
{
lean_object* v_size_4671_; lean_object* v_k_4672_; lean_object* v_v_4673_; lean_object* v_l_4674_; lean_object* v_r_4675_; lean_object* v___x_4677_; uint8_t v_isShared_4678_; uint8_t v_isSharedCheck_4955_; 
v_size_4671_ = lean_ctor_get(v_t_4670_, 0);
v_k_4672_ = lean_ctor_get(v_t_4670_, 1);
v_v_4673_ = lean_ctor_get(v_t_4670_, 2);
v_l_4674_ = lean_ctor_get(v_t_4670_, 3);
v_r_4675_ = lean_ctor_get(v_t_4670_, 4);
v_isSharedCheck_4955_ = !lean_is_exclusive(v_t_4670_);
if (v_isSharedCheck_4955_ == 0)
{
v___x_4677_ = v_t_4670_;
v_isShared_4678_ = v_isSharedCheck_4955_;
goto v_resetjp_4676_;
}
else
{
lean_inc(v_r_4675_);
lean_inc(v_l_4674_);
lean_inc(v_v_4673_);
lean_inc(v_k_4672_);
lean_inc(v_size_4671_);
lean_dec(v_t_4670_);
v___x_4677_ = lean_box(0);
v_isShared_4678_ = v_isSharedCheck_4955_;
goto v_resetjp_4676_;
}
v_resetjp_4676_:
{
uint8_t v___x_4679_; 
v___x_4679_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4668_, v_k_4672_);
switch(v___x_4679_)
{
case 0:
{
lean_object* v_impl_4680_; lean_object* v___x_4681_; 
lean_dec(v_size_4671_);
v_impl_4680_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4668_, v_v_4669_, v_l_4674_);
v___x_4681_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4675_))
{
lean_object* v_size_4682_; lean_object* v_size_4683_; lean_object* v_k_4684_; lean_object* v_v_4685_; lean_object* v_l_4686_; lean_object* v_r_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; uint8_t v___x_4690_; 
v_size_4682_ = lean_ctor_get(v_r_4675_, 0);
v_size_4683_ = lean_ctor_get(v_impl_4680_, 0);
v_k_4684_ = lean_ctor_get(v_impl_4680_, 1);
v_v_4685_ = lean_ctor_get(v_impl_4680_, 2);
v_l_4686_ = lean_ctor_get(v_impl_4680_, 3);
v_r_4687_ = lean_ctor_get(v_impl_4680_, 4);
lean_inc(v_r_4687_);
v___x_4688_ = lean_unsigned_to_nat(3u);
v___x_4689_ = lean_nat_mul(v___x_4688_, v_size_4682_);
v___x_4690_ = lean_nat_dec_lt(v___x_4689_, v_size_4683_);
lean_dec(v___x_4689_);
if (v___x_4690_ == 0)
{
lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4694_; 
lean_dec(v_r_4687_);
v___x_4691_ = lean_nat_add(v___x_4681_, v_size_4683_);
v___x_4692_ = lean_nat_add(v___x_4691_, v_size_4682_);
lean_dec(v___x_4691_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 3, v_impl_4680_);
lean_ctor_set(v___x_4677_, 0, v___x_4692_);
v___x_4694_ = v___x_4677_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v___x_4692_);
lean_ctor_set(v_reuseFailAlloc_4695_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4695_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4695_, 3, v_impl_4680_);
lean_ctor_set(v_reuseFailAlloc_4695_, 4, v_r_4675_);
v___x_4694_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
return v___x_4694_;
}
}
else
{
lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4761_; 
lean_inc(v_l_4686_);
lean_inc(v_v_4685_);
lean_inc(v_k_4684_);
lean_inc(v_size_4683_);
v_isSharedCheck_4761_ = !lean_is_exclusive(v_impl_4680_);
if (v_isSharedCheck_4761_ == 0)
{
lean_object* v_unused_4762_; lean_object* v_unused_4763_; lean_object* v_unused_4764_; lean_object* v_unused_4765_; lean_object* v_unused_4766_; 
v_unused_4762_ = lean_ctor_get(v_impl_4680_, 4);
lean_dec(v_unused_4762_);
v_unused_4763_ = lean_ctor_get(v_impl_4680_, 3);
lean_dec(v_unused_4763_);
v_unused_4764_ = lean_ctor_get(v_impl_4680_, 2);
lean_dec(v_unused_4764_);
v_unused_4765_ = lean_ctor_get(v_impl_4680_, 1);
lean_dec(v_unused_4765_);
v_unused_4766_ = lean_ctor_get(v_impl_4680_, 0);
lean_dec(v_unused_4766_);
v___x_4697_ = v_impl_4680_;
v_isShared_4698_ = v_isSharedCheck_4761_;
goto v_resetjp_4696_;
}
else
{
lean_dec(v_impl_4680_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4761_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v_size_4699_; lean_object* v_size_4700_; lean_object* v_k_4701_; lean_object* v_v_4702_; lean_object* v_l_4703_; lean_object* v_r_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; uint8_t v___x_4707_; 
v_size_4699_ = lean_ctor_get(v_l_4686_, 0);
v_size_4700_ = lean_ctor_get(v_r_4687_, 0);
v_k_4701_ = lean_ctor_get(v_r_4687_, 1);
v_v_4702_ = lean_ctor_get(v_r_4687_, 2);
v_l_4703_ = lean_ctor_get(v_r_4687_, 3);
v_r_4704_ = lean_ctor_get(v_r_4687_, 4);
v___x_4705_ = lean_unsigned_to_nat(2u);
v___x_4706_ = lean_nat_mul(v___x_4705_, v_size_4699_);
v___x_4707_ = lean_nat_dec_lt(v_size_4700_, v___x_4706_);
lean_dec(v___x_4706_);
if (v___x_4707_ == 0)
{
lean_object* v___x_4709_; uint8_t v_isShared_4710_; uint8_t v_isSharedCheck_4736_; 
lean_inc(v_r_4704_);
lean_inc(v_l_4703_);
lean_inc(v_v_4702_);
lean_inc(v_k_4701_);
v_isSharedCheck_4736_ = !lean_is_exclusive(v_r_4687_);
if (v_isSharedCheck_4736_ == 0)
{
lean_object* v_unused_4737_; lean_object* v_unused_4738_; lean_object* v_unused_4739_; lean_object* v_unused_4740_; lean_object* v_unused_4741_; 
v_unused_4737_ = lean_ctor_get(v_r_4687_, 4);
lean_dec(v_unused_4737_);
v_unused_4738_ = lean_ctor_get(v_r_4687_, 3);
lean_dec(v_unused_4738_);
v_unused_4739_ = lean_ctor_get(v_r_4687_, 2);
lean_dec(v_unused_4739_);
v_unused_4740_ = lean_ctor_get(v_r_4687_, 1);
lean_dec(v_unused_4740_);
v_unused_4741_ = lean_ctor_get(v_r_4687_, 0);
lean_dec(v_unused_4741_);
v___x_4709_ = v_r_4687_;
v_isShared_4710_ = v_isSharedCheck_4736_;
goto v_resetjp_4708_;
}
else
{
lean_dec(v_r_4687_);
v___x_4709_ = lean_box(0);
v_isShared_4710_ = v_isSharedCheck_4736_;
goto v_resetjp_4708_;
}
v_resetjp_4708_:
{
lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___y_4714_; lean_object* v___y_4715_; lean_object* v___y_4716_; lean_object* v___x_4724_; lean_object* v___y_4726_; 
v___x_4711_ = lean_nat_add(v___x_4681_, v_size_4683_);
lean_dec(v_size_4683_);
v___x_4712_ = lean_nat_add(v___x_4711_, v_size_4682_);
lean_dec(v___x_4711_);
v___x_4724_ = lean_nat_add(v___x_4681_, v_size_4699_);
if (!lean_is_scalar(v_l_4703_))
{
lean_object* v_size_4734_; 
v_size_4734_ = lean_ctor_get(v_l_4703_, 0);
lean_inc(v_size_4734_);
v___y_4726_ = v_size_4734_;
goto v___jp_4725_;
}
else
{
lean_object* v___x_4735_; 
v___x_4735_ = lean_unsigned_to_nat(0u);
v___y_4726_ = v___x_4735_;
goto v___jp_4725_;
}
v___jp_4713_:
{
lean_object* v___x_4717_; lean_object* v___x_4719_; 
v___x_4717_ = lean_nat_add(v___y_4714_, v___y_4716_);
lean_dec(v___y_4716_);
lean_dec(v___y_4714_);
if (v_isShared_4710_ == 0)
{
lean_ctor_set(v___x_4709_, 4, v_r_4675_);
lean_ctor_set(v___x_4709_, 3, v_r_4704_);
lean_ctor_set(v___x_4709_, 2, v_v_4673_);
lean_ctor_set(v___x_4709_, 1, v_k_4672_);
lean_ctor_set(v___x_4709_, 0, v___x_4717_);
v___x_4719_ = v___x_4709_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4717_);
lean_ctor_set(v_reuseFailAlloc_4723_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4723_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4723_, 3, v_r_4704_);
lean_ctor_set(v_reuseFailAlloc_4723_, 4, v_r_4675_);
v___x_4719_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
lean_object* v___x_4721_; 
if (v_isShared_4698_ == 0)
{
lean_ctor_set(v___x_4697_, 4, v___x_4719_);
lean_ctor_set(v___x_4697_, 3, v___y_4715_);
lean_ctor_set(v___x_4697_, 2, v_v_4702_);
lean_ctor_set(v___x_4697_, 1, v_k_4701_);
lean_ctor_set(v___x_4697_, 0, v___x_4712_);
v___x_4721_ = v___x_4697_;
goto v_reusejp_4720_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v___x_4712_);
lean_ctor_set(v_reuseFailAlloc_4722_, 1, v_k_4701_);
lean_ctor_set(v_reuseFailAlloc_4722_, 2, v_v_4702_);
lean_ctor_set(v_reuseFailAlloc_4722_, 3, v___y_4715_);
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
v___jp_4725_:
{
lean_object* v___x_4727_; lean_object* v___x_4729_; 
v___x_4727_ = lean_nat_add(v___x_4724_, v___y_4726_);
lean_dec(v___y_4726_);
lean_dec(v___x_4724_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_l_4703_);
lean_ctor_set(v___x_4677_, 3, v_l_4686_);
lean_ctor_set(v___x_4677_, 2, v_v_4685_);
lean_ctor_set(v___x_4677_, 1, v_k_4684_);
lean_ctor_set(v___x_4677_, 0, v___x_4727_);
v___x_4729_ = v___x_4677_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4733_; 
v_reuseFailAlloc_4733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4733_, 0, v___x_4727_);
lean_ctor_set(v_reuseFailAlloc_4733_, 1, v_k_4684_);
lean_ctor_set(v_reuseFailAlloc_4733_, 2, v_v_4685_);
lean_ctor_set(v_reuseFailAlloc_4733_, 3, v_l_4686_);
lean_ctor_set(v_reuseFailAlloc_4733_, 4, v_l_4703_);
v___x_4729_ = v_reuseFailAlloc_4733_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
lean_object* v___x_4730_; 
v___x_4730_ = lean_nat_add(v___x_4681_, v_size_4682_);
if (!lean_is_scalar(v_r_4704_))
{
lean_object* v_size_4731_; 
v_size_4731_ = lean_ctor_get(v_r_4704_, 0);
lean_inc(v_size_4731_);
v___y_4714_ = v___x_4730_;
v___y_4715_ = v___x_4729_;
v___y_4716_ = v_size_4731_;
goto v___jp_4713_;
}
else
{
lean_object* v___x_4732_; 
v___x_4732_ = lean_unsigned_to_nat(0u);
v___y_4714_ = v___x_4730_;
v___y_4715_ = v___x_4729_;
v___y_4716_ = v___x_4732_;
goto v___jp_4713_;
}
}
}
}
}
else
{
lean_object* v___x_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4747_; 
lean_del_object(v___x_4677_);
v___x_4742_ = lean_nat_add(v___x_4681_, v_size_4683_);
lean_dec(v_size_4683_);
v___x_4743_ = lean_nat_add(v___x_4742_, v_size_4682_);
lean_dec(v___x_4742_);
v___x_4744_ = lean_nat_add(v___x_4681_, v_size_4682_);
v___x_4745_ = lean_nat_add(v___x_4744_, v_size_4700_);
lean_dec(v___x_4744_);
lean_inc_ref(v_r_4675_);
if (v_isShared_4698_ == 0)
{
lean_ctor_set(v___x_4697_, 4, v_r_4675_);
lean_ctor_set(v___x_4697_, 3, v_r_4687_);
lean_ctor_set(v___x_4697_, 2, v_v_4673_);
lean_ctor_set(v___x_4697_, 1, v_k_4672_);
lean_ctor_set(v___x_4697_, 0, v___x_4745_);
v___x_4747_ = v___x_4697_;
goto v_reusejp_4746_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v___x_4745_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4760_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4760_, 3, v_r_4687_);
lean_ctor_set(v_reuseFailAlloc_4760_, 4, v_r_4675_);
v___x_4747_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4746_;
}
v_reusejp_4746_:
{
lean_object* v___x_4749_; uint8_t v_isShared_4750_; uint8_t v_isSharedCheck_4754_; 
v_isSharedCheck_4754_ = !lean_is_exclusive(v_r_4675_);
if (v_isSharedCheck_4754_ == 0)
{
lean_object* v_unused_4755_; lean_object* v_unused_4756_; lean_object* v_unused_4757_; lean_object* v_unused_4758_; lean_object* v_unused_4759_; 
v_unused_4755_ = lean_ctor_get(v_r_4675_, 4);
lean_dec(v_unused_4755_);
v_unused_4756_ = lean_ctor_get(v_r_4675_, 3);
lean_dec(v_unused_4756_);
v_unused_4757_ = lean_ctor_get(v_r_4675_, 2);
lean_dec(v_unused_4757_);
v_unused_4758_ = lean_ctor_get(v_r_4675_, 1);
lean_dec(v_unused_4758_);
v_unused_4759_ = lean_ctor_get(v_r_4675_, 0);
lean_dec(v_unused_4759_);
v___x_4749_ = v_r_4675_;
v_isShared_4750_ = v_isSharedCheck_4754_;
goto v_resetjp_4748_;
}
else
{
lean_dec(v_r_4675_);
v___x_4749_ = lean_box(0);
v_isShared_4750_ = v_isSharedCheck_4754_;
goto v_resetjp_4748_;
}
v_resetjp_4748_:
{
lean_object* v___x_4752_; 
if (v_isShared_4750_ == 0)
{
lean_ctor_set(v___x_4749_, 4, v___x_4747_);
lean_ctor_set(v___x_4749_, 3, v_l_4686_);
lean_ctor_set(v___x_4749_, 2, v_v_4685_);
lean_ctor_set(v___x_4749_, 1, v_k_4684_);
lean_ctor_set(v___x_4749_, 0, v___x_4743_);
v___x_4752_ = v___x_4749_;
goto v_reusejp_4751_;
}
else
{
lean_object* v_reuseFailAlloc_4753_; 
v_reuseFailAlloc_4753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4753_, 0, v___x_4743_);
lean_ctor_set(v_reuseFailAlloc_4753_, 1, v_k_4684_);
lean_ctor_set(v_reuseFailAlloc_4753_, 2, v_v_4685_);
lean_ctor_set(v_reuseFailAlloc_4753_, 3, v_l_4686_);
lean_ctor_set(v_reuseFailAlloc_4753_, 4, v___x_4747_);
v___x_4752_ = v_reuseFailAlloc_4753_;
goto v_reusejp_4751_;
}
v_reusejp_4751_:
{
return v___x_4752_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4767_; 
v_l_4767_ = lean_ctor_get(v_impl_4680_, 3);
if (!lean_is_scalar(v_l_4767_))
{
lean_object* v_r_4768_; lean_object* v_k_4769_; lean_object* v_v_4770_; lean_object* v___x_4772_; uint8_t v_isShared_4773_; uint8_t v_isSharedCheck_4781_; 
lean_inc_ref(v_l_4767_);
v_r_4768_ = lean_ctor_get(v_impl_4680_, 4);
v_k_4769_ = lean_ctor_get(v_impl_4680_, 1);
v_v_4770_ = lean_ctor_get(v_impl_4680_, 2);
v_isSharedCheck_4781_ = !lean_is_exclusive(v_impl_4680_);
if (v_isSharedCheck_4781_ == 0)
{
lean_object* v_unused_4782_; lean_object* v_unused_4783_; 
v_unused_4782_ = lean_ctor_get(v_impl_4680_, 3);
lean_dec(v_unused_4782_);
v_unused_4783_ = lean_ctor_get(v_impl_4680_, 0);
lean_dec(v_unused_4783_);
v___x_4772_ = v_impl_4680_;
v_isShared_4773_ = v_isSharedCheck_4781_;
goto v_resetjp_4771_;
}
else
{
lean_inc(v_r_4768_);
lean_inc(v_v_4770_);
lean_inc(v_k_4769_);
lean_dec(v_impl_4680_);
v___x_4772_ = lean_box(0);
v_isShared_4773_ = v_isSharedCheck_4781_;
goto v_resetjp_4771_;
}
v_resetjp_4771_:
{
lean_object* v___x_4774_; lean_object* v___x_4776_; 
v___x_4774_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4768_);
if (v_isShared_4773_ == 0)
{
lean_ctor_set(v___x_4772_, 3, v_r_4768_);
lean_ctor_set(v___x_4772_, 2, v_v_4673_);
lean_ctor_set(v___x_4772_, 1, v_k_4672_);
lean_ctor_set(v___x_4772_, 0, v___x_4681_);
v___x_4776_ = v___x_4772_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4780_; 
v_reuseFailAlloc_4780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4780_, 0, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4780_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4780_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4780_, 3, v_r_4768_);
lean_ctor_set(v_reuseFailAlloc_4780_, 4, v_r_4768_);
v___x_4776_ = v_reuseFailAlloc_4780_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
lean_object* v___x_4778_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v___x_4776_);
lean_ctor_set(v___x_4677_, 3, v_l_4767_);
lean_ctor_set(v___x_4677_, 2, v_v_4770_);
lean_ctor_set(v___x_4677_, 1, v_k_4769_);
lean_ctor_set(v___x_4677_, 0, v___x_4774_);
v___x_4778_ = v___x_4677_;
goto v_reusejp_4777_;
}
else
{
lean_object* v_reuseFailAlloc_4779_; 
v_reuseFailAlloc_4779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4779_, 0, v___x_4774_);
lean_ctor_set(v_reuseFailAlloc_4779_, 1, v_k_4769_);
lean_ctor_set(v_reuseFailAlloc_4779_, 2, v_v_4770_);
lean_ctor_set(v_reuseFailAlloc_4779_, 3, v_l_4767_);
lean_ctor_set(v_reuseFailAlloc_4779_, 4, v___x_4776_);
v___x_4778_ = v_reuseFailAlloc_4779_;
goto v_reusejp_4777_;
}
v_reusejp_4777_:
{
return v___x_4778_;
}
}
}
}
else
{
lean_object* v_r_4784_; 
v_r_4784_ = lean_ctor_get(v_impl_4680_, 4);
lean_inc(v_r_4784_);
if (!lean_is_scalar(v_r_4784_))
{
lean_object* v_k_4785_; lean_object* v_v_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4809_; 
lean_inc(v_l_4767_);
v_k_4785_ = lean_ctor_get(v_impl_4680_, 1);
v_v_4786_ = lean_ctor_get(v_impl_4680_, 2);
v_isSharedCheck_4809_ = !lean_is_exclusive(v_impl_4680_);
if (v_isSharedCheck_4809_ == 0)
{
lean_object* v_unused_4810_; lean_object* v_unused_4811_; lean_object* v_unused_4812_; 
v_unused_4810_ = lean_ctor_get(v_impl_4680_, 4);
lean_dec(v_unused_4810_);
v_unused_4811_ = lean_ctor_get(v_impl_4680_, 3);
lean_dec(v_unused_4811_);
v_unused_4812_ = lean_ctor_get(v_impl_4680_, 0);
lean_dec(v_unused_4812_);
v___x_4788_ = v_impl_4680_;
v_isShared_4789_ = v_isSharedCheck_4809_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_v_4786_);
lean_inc(v_k_4785_);
lean_dec(v_impl_4680_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4809_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v_k_4790_; lean_object* v_v_4791_; lean_object* v___x_4793_; uint8_t v_isShared_4794_; uint8_t v_isSharedCheck_4805_; 
v_k_4790_ = lean_ctor_get(v_r_4784_, 1);
v_v_4791_ = lean_ctor_get(v_r_4784_, 2);
v_isSharedCheck_4805_ = !lean_is_exclusive(v_r_4784_);
if (v_isSharedCheck_4805_ == 0)
{
lean_object* v_unused_4806_; lean_object* v_unused_4807_; lean_object* v_unused_4808_; 
v_unused_4806_ = lean_ctor_get(v_r_4784_, 4);
lean_dec(v_unused_4806_);
v_unused_4807_ = lean_ctor_get(v_r_4784_, 3);
lean_dec(v_unused_4807_);
v_unused_4808_ = lean_ctor_get(v_r_4784_, 0);
lean_dec(v_unused_4808_);
v___x_4793_ = v_r_4784_;
v_isShared_4794_ = v_isSharedCheck_4805_;
goto v_resetjp_4792_;
}
else
{
lean_inc(v_v_4791_);
lean_inc(v_k_4790_);
lean_dec(v_r_4784_);
v___x_4793_ = lean_box(0);
v_isShared_4794_ = v_isSharedCheck_4805_;
goto v_resetjp_4792_;
}
v_resetjp_4792_:
{
lean_object* v___x_4795_; lean_object* v___x_4797_; 
v___x_4795_ = lean_unsigned_to_nat(3u);
if (v_isShared_4794_ == 0)
{
lean_ctor_set(v___x_4793_, 4, v_l_4767_);
lean_ctor_set(v___x_4793_, 3, v_l_4767_);
lean_ctor_set(v___x_4793_, 2, v_v_4786_);
lean_ctor_set(v___x_4793_, 1, v_k_4785_);
lean_ctor_set(v___x_4793_, 0, v___x_4681_);
v___x_4797_ = v___x_4793_;
goto v_reusejp_4796_;
}
else
{
lean_object* v_reuseFailAlloc_4804_; 
v_reuseFailAlloc_4804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4804_, 0, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4804_, 1, v_k_4785_);
lean_ctor_set(v_reuseFailAlloc_4804_, 2, v_v_4786_);
lean_ctor_set(v_reuseFailAlloc_4804_, 3, v_l_4767_);
lean_ctor_set(v_reuseFailAlloc_4804_, 4, v_l_4767_);
v___x_4797_ = v_reuseFailAlloc_4804_;
goto v_reusejp_4796_;
}
v_reusejp_4796_:
{
lean_object* v___x_4799_; 
if (v_isShared_4789_ == 0)
{
lean_ctor_set(v___x_4788_, 4, v_l_4767_);
lean_ctor_set(v___x_4788_, 2, v_v_4673_);
lean_ctor_set(v___x_4788_, 1, v_k_4672_);
lean_ctor_set(v___x_4788_, 0, v___x_4681_);
v___x_4799_ = v___x_4788_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4803_; 
v_reuseFailAlloc_4803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4803_, 0, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4803_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4803_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4803_, 3, v_l_4767_);
lean_ctor_set(v_reuseFailAlloc_4803_, 4, v_l_4767_);
v___x_4799_ = v_reuseFailAlloc_4803_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
lean_object* v___x_4801_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v___x_4799_);
lean_ctor_set(v___x_4677_, 3, v___x_4797_);
lean_ctor_set(v___x_4677_, 2, v_v_4791_);
lean_ctor_set(v___x_4677_, 1, v_k_4790_);
lean_ctor_set(v___x_4677_, 0, v___x_4795_);
v___x_4801_ = v___x_4677_;
goto v_reusejp_4800_;
}
else
{
lean_object* v_reuseFailAlloc_4802_; 
v_reuseFailAlloc_4802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4802_, 0, v___x_4795_);
lean_ctor_set(v_reuseFailAlloc_4802_, 1, v_k_4790_);
lean_ctor_set(v_reuseFailAlloc_4802_, 2, v_v_4791_);
lean_ctor_set(v_reuseFailAlloc_4802_, 3, v___x_4797_);
lean_ctor_set(v_reuseFailAlloc_4802_, 4, v___x_4799_);
v___x_4801_ = v_reuseFailAlloc_4802_;
goto v_reusejp_4800_;
}
v_reusejp_4800_:
{
return v___x_4801_;
}
}
}
}
}
}
else
{
lean_object* v___x_4813_; lean_object* v___x_4815_; 
v___x_4813_ = lean_unsigned_to_nat(2u);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_r_4784_);
lean_ctor_set(v___x_4677_, 3, v_impl_4680_);
lean_ctor_set(v___x_4677_, 0, v___x_4813_);
v___x_4815_ = v___x_4677_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v___x_4813_);
lean_ctor_set(v_reuseFailAlloc_4816_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4816_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4816_, 3, v_impl_4680_);
lean_ctor_set(v_reuseFailAlloc_4816_, 4, v_r_4784_);
v___x_4815_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
return v___x_4815_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4818_; 
lean_dec(v_v_4673_);
lean_dec(v_k_4672_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 2, v_v_4669_);
lean_ctor_set(v___x_4677_, 1, v_k_4668_);
v___x_4818_ = v___x_4677_;
goto v_reusejp_4817_;
}
else
{
lean_object* v_reuseFailAlloc_4819_; 
v_reuseFailAlloc_4819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4819_, 0, v_size_4671_);
lean_ctor_set(v_reuseFailAlloc_4819_, 1, v_k_4668_);
lean_ctor_set(v_reuseFailAlloc_4819_, 2, v_v_4669_);
lean_ctor_set(v_reuseFailAlloc_4819_, 3, v_l_4674_);
lean_ctor_set(v_reuseFailAlloc_4819_, 4, v_r_4675_);
v___x_4818_ = v_reuseFailAlloc_4819_;
goto v_reusejp_4817_;
}
v_reusejp_4817_:
{
return v___x_4818_;
}
}
default: 
{
lean_object* v_impl_4820_; lean_object* v___x_4821_; 
lean_dec(v_size_4671_);
v_impl_4820_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4668_, v_v_4669_, v_r_4675_);
v___x_4821_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4674_))
{
lean_object* v_size_4822_; lean_object* v_size_4823_; lean_object* v_k_4824_; lean_object* v_v_4825_; lean_object* v_l_4826_; lean_object* v_r_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; uint8_t v___x_4830_; 
v_size_4822_ = lean_ctor_get(v_l_4674_, 0);
v_size_4823_ = lean_ctor_get(v_impl_4820_, 0);
v_k_4824_ = lean_ctor_get(v_impl_4820_, 1);
v_v_4825_ = lean_ctor_get(v_impl_4820_, 2);
v_l_4826_ = lean_ctor_get(v_impl_4820_, 3);
lean_inc(v_l_4826_);
v_r_4827_ = lean_ctor_get(v_impl_4820_, 4);
v___x_4828_ = lean_unsigned_to_nat(3u);
v___x_4829_ = lean_nat_mul(v___x_4828_, v_size_4822_);
v___x_4830_ = lean_nat_dec_lt(v___x_4829_, v_size_4823_);
lean_dec(v___x_4829_);
if (v___x_4830_ == 0)
{
lean_object* v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4834_; 
lean_dec(v_l_4826_);
v___x_4831_ = lean_nat_add(v___x_4821_, v_size_4822_);
v___x_4832_ = lean_nat_add(v___x_4831_, v_size_4823_);
lean_dec(v___x_4831_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_impl_4820_);
lean_ctor_set(v___x_4677_, 0, v___x_4832_);
v___x_4834_ = v___x_4677_;
goto v_reusejp_4833_;
}
else
{
lean_object* v_reuseFailAlloc_4835_; 
v_reuseFailAlloc_4835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4835_, 0, v___x_4832_);
lean_ctor_set(v_reuseFailAlloc_4835_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4835_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4835_, 3, v_l_4674_);
lean_ctor_set(v_reuseFailAlloc_4835_, 4, v_impl_4820_);
v___x_4834_ = v_reuseFailAlloc_4835_;
goto v_reusejp_4833_;
}
v_reusejp_4833_:
{
return v___x_4834_;
}
}
else
{
lean_object* v___x_4837_; uint8_t v_isShared_4838_; uint8_t v_isSharedCheck_4899_; 
lean_inc(v_r_4827_);
lean_inc(v_v_4825_);
lean_inc(v_k_4824_);
lean_inc(v_size_4823_);
v_isSharedCheck_4899_ = !lean_is_exclusive(v_impl_4820_);
if (v_isSharedCheck_4899_ == 0)
{
lean_object* v_unused_4900_; lean_object* v_unused_4901_; lean_object* v_unused_4902_; lean_object* v_unused_4903_; lean_object* v_unused_4904_; 
v_unused_4900_ = lean_ctor_get(v_impl_4820_, 4);
lean_dec(v_unused_4900_);
v_unused_4901_ = lean_ctor_get(v_impl_4820_, 3);
lean_dec(v_unused_4901_);
v_unused_4902_ = lean_ctor_get(v_impl_4820_, 2);
lean_dec(v_unused_4902_);
v_unused_4903_ = lean_ctor_get(v_impl_4820_, 1);
lean_dec(v_unused_4903_);
v_unused_4904_ = lean_ctor_get(v_impl_4820_, 0);
lean_dec(v_unused_4904_);
v___x_4837_ = v_impl_4820_;
v_isShared_4838_ = v_isSharedCheck_4899_;
goto v_resetjp_4836_;
}
else
{
lean_dec(v_impl_4820_);
v___x_4837_ = lean_box(0);
v_isShared_4838_ = v_isSharedCheck_4899_;
goto v_resetjp_4836_;
}
v_resetjp_4836_:
{
lean_object* v_size_4839_; lean_object* v_k_4840_; lean_object* v_v_4841_; lean_object* v_l_4842_; lean_object* v_r_4843_; lean_object* v_size_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; uint8_t v___x_4847_; 
v_size_4839_ = lean_ctor_get(v_l_4826_, 0);
v_k_4840_ = lean_ctor_get(v_l_4826_, 1);
v_v_4841_ = lean_ctor_get(v_l_4826_, 2);
v_l_4842_ = lean_ctor_get(v_l_4826_, 3);
v_r_4843_ = lean_ctor_get(v_l_4826_, 4);
v_size_4844_ = lean_ctor_get(v_r_4827_, 0);
v___x_4845_ = lean_unsigned_to_nat(2u);
v___x_4846_ = lean_nat_mul(v___x_4845_, v_size_4844_);
v___x_4847_ = lean_nat_dec_lt(v_size_4839_, v___x_4846_);
lean_dec(v___x_4846_);
if (v___x_4847_ == 0)
{
lean_object* v___x_4849_; uint8_t v_isShared_4850_; uint8_t v_isSharedCheck_4875_; 
lean_inc(v_r_4843_);
lean_inc(v_l_4842_);
lean_inc(v_v_4841_);
lean_inc(v_k_4840_);
v_isSharedCheck_4875_ = !lean_is_exclusive(v_l_4826_);
if (v_isSharedCheck_4875_ == 0)
{
lean_object* v_unused_4876_; lean_object* v_unused_4877_; lean_object* v_unused_4878_; lean_object* v_unused_4879_; lean_object* v_unused_4880_; 
v_unused_4876_ = lean_ctor_get(v_l_4826_, 4);
lean_dec(v_unused_4876_);
v_unused_4877_ = lean_ctor_get(v_l_4826_, 3);
lean_dec(v_unused_4877_);
v_unused_4878_ = lean_ctor_get(v_l_4826_, 2);
lean_dec(v_unused_4878_);
v_unused_4879_ = lean_ctor_get(v_l_4826_, 1);
lean_dec(v_unused_4879_);
v_unused_4880_ = lean_ctor_get(v_l_4826_, 0);
lean_dec(v_unused_4880_);
v___x_4849_ = v_l_4826_;
v_isShared_4850_ = v_isSharedCheck_4875_;
goto v_resetjp_4848_;
}
else
{
lean_dec(v_l_4826_);
v___x_4849_ = lean_box(0);
v_isShared_4850_ = v_isSharedCheck_4875_;
goto v_resetjp_4848_;
}
v_resetjp_4848_:
{
lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v___y_4865_; 
v___x_4851_ = lean_nat_add(v___x_4821_, v_size_4822_);
v___x_4852_ = lean_nat_add(v___x_4851_, v_size_4823_);
lean_dec(v_size_4823_);
if (!lean_is_scalar(v_l_4842_))
{
lean_object* v_size_4873_; 
v_size_4873_ = lean_ctor_get(v_l_4842_, 0);
lean_inc(v_size_4873_);
v___y_4865_ = v_size_4873_;
goto v___jp_4864_;
}
else
{
lean_object* v___x_4874_; 
v___x_4874_ = lean_unsigned_to_nat(0u);
v___y_4865_ = v___x_4874_;
goto v___jp_4864_;
}
v___jp_4853_:
{
lean_object* v___x_4857_; lean_object* v___x_4859_; 
v___x_4857_ = lean_nat_add(v___y_4855_, v___y_4856_);
lean_dec(v___y_4856_);
lean_dec(v___y_4855_);
if (v_isShared_4850_ == 0)
{
lean_ctor_set(v___x_4849_, 4, v_r_4827_);
lean_ctor_set(v___x_4849_, 3, v_r_4843_);
lean_ctor_set(v___x_4849_, 2, v_v_4825_);
lean_ctor_set(v___x_4849_, 1, v_k_4824_);
lean_ctor_set(v___x_4849_, 0, v___x_4857_);
v___x_4859_ = v___x_4849_;
goto v_reusejp_4858_;
}
else
{
lean_object* v_reuseFailAlloc_4863_; 
v_reuseFailAlloc_4863_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4863_, 0, v___x_4857_);
lean_ctor_set(v_reuseFailAlloc_4863_, 1, v_k_4824_);
lean_ctor_set(v_reuseFailAlloc_4863_, 2, v_v_4825_);
lean_ctor_set(v_reuseFailAlloc_4863_, 3, v_r_4843_);
lean_ctor_set(v_reuseFailAlloc_4863_, 4, v_r_4827_);
v___x_4859_ = v_reuseFailAlloc_4863_;
goto v_reusejp_4858_;
}
v_reusejp_4858_:
{
lean_object* v___x_4861_; 
if (v_isShared_4838_ == 0)
{
lean_ctor_set(v___x_4837_, 4, v___x_4859_);
lean_ctor_set(v___x_4837_, 3, v___y_4854_);
lean_ctor_set(v___x_4837_, 2, v_v_4841_);
lean_ctor_set(v___x_4837_, 1, v_k_4840_);
lean_ctor_set(v___x_4837_, 0, v___x_4852_);
v___x_4861_ = v___x_4837_;
goto v_reusejp_4860_;
}
else
{
lean_object* v_reuseFailAlloc_4862_; 
v_reuseFailAlloc_4862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4862_, 0, v___x_4852_);
lean_ctor_set(v_reuseFailAlloc_4862_, 1, v_k_4840_);
lean_ctor_set(v_reuseFailAlloc_4862_, 2, v_v_4841_);
lean_ctor_set(v_reuseFailAlloc_4862_, 3, v___y_4854_);
lean_ctor_set(v_reuseFailAlloc_4862_, 4, v___x_4859_);
v___x_4861_ = v_reuseFailAlloc_4862_;
goto v_reusejp_4860_;
}
v_reusejp_4860_:
{
return v___x_4861_;
}
}
}
v___jp_4864_:
{
lean_object* v___x_4866_; lean_object* v___x_4868_; 
v___x_4866_ = lean_nat_add(v___x_4851_, v___y_4865_);
lean_dec(v___y_4865_);
lean_dec(v___x_4851_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_l_4842_);
lean_ctor_set(v___x_4677_, 0, v___x_4866_);
v___x_4868_ = v___x_4677_;
goto v_reusejp_4867_;
}
else
{
lean_object* v_reuseFailAlloc_4872_; 
v_reuseFailAlloc_4872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4872_, 0, v___x_4866_);
lean_ctor_set(v_reuseFailAlloc_4872_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4872_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4872_, 3, v_l_4674_);
lean_ctor_set(v_reuseFailAlloc_4872_, 4, v_l_4842_);
v___x_4868_ = v_reuseFailAlloc_4872_;
goto v_reusejp_4867_;
}
v_reusejp_4867_:
{
lean_object* v___x_4869_; 
v___x_4869_ = lean_nat_add(v___x_4821_, v_size_4844_);
if (!lean_is_scalar(v_r_4843_))
{
lean_object* v_size_4870_; 
v_size_4870_ = lean_ctor_get(v_r_4843_, 0);
lean_inc(v_size_4870_);
v___y_4854_ = v___x_4868_;
v___y_4855_ = v___x_4869_;
v___y_4856_ = v_size_4870_;
goto v___jp_4853_;
}
else
{
lean_object* v___x_4871_; 
v___x_4871_ = lean_unsigned_to_nat(0u);
v___y_4854_ = v___x_4868_;
v___y_4855_ = v___x_4869_;
v___y_4856_ = v___x_4871_;
goto v___jp_4853_;
}
}
}
}
}
else
{
lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4885_; 
lean_del_object(v___x_4677_);
v___x_4881_ = lean_nat_add(v___x_4821_, v_size_4822_);
v___x_4882_ = lean_nat_add(v___x_4881_, v_size_4823_);
lean_dec(v_size_4823_);
v___x_4883_ = lean_nat_add(v___x_4881_, v_size_4839_);
lean_dec(v___x_4881_);
lean_inc_ref(v_l_4674_);
if (v_isShared_4838_ == 0)
{
lean_ctor_set(v___x_4837_, 4, v_l_4826_);
lean_ctor_set(v___x_4837_, 3, v_l_4674_);
lean_ctor_set(v___x_4837_, 2, v_v_4673_);
lean_ctor_set(v___x_4837_, 1, v_k_4672_);
lean_ctor_set(v___x_4837_, 0, v___x_4883_);
v___x_4885_ = v___x_4837_;
goto v_reusejp_4884_;
}
else
{
lean_object* v_reuseFailAlloc_4898_; 
v_reuseFailAlloc_4898_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4898_, 0, v___x_4883_);
lean_ctor_set(v_reuseFailAlloc_4898_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4898_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4898_, 3, v_l_4674_);
lean_ctor_set(v_reuseFailAlloc_4898_, 4, v_l_4826_);
v___x_4885_ = v_reuseFailAlloc_4898_;
goto v_reusejp_4884_;
}
v_reusejp_4884_:
{
lean_object* v___x_4887_; uint8_t v_isShared_4888_; uint8_t v_isSharedCheck_4892_; 
v_isSharedCheck_4892_ = !lean_is_exclusive(v_l_4674_);
if (v_isSharedCheck_4892_ == 0)
{
lean_object* v_unused_4893_; lean_object* v_unused_4894_; lean_object* v_unused_4895_; lean_object* v_unused_4896_; lean_object* v_unused_4897_; 
v_unused_4893_ = lean_ctor_get(v_l_4674_, 4);
lean_dec(v_unused_4893_);
v_unused_4894_ = lean_ctor_get(v_l_4674_, 3);
lean_dec(v_unused_4894_);
v_unused_4895_ = lean_ctor_get(v_l_4674_, 2);
lean_dec(v_unused_4895_);
v_unused_4896_ = lean_ctor_get(v_l_4674_, 1);
lean_dec(v_unused_4896_);
v_unused_4897_ = lean_ctor_get(v_l_4674_, 0);
lean_dec(v_unused_4897_);
v___x_4887_ = v_l_4674_;
v_isShared_4888_ = v_isSharedCheck_4892_;
goto v_resetjp_4886_;
}
else
{
lean_dec(v_l_4674_);
v___x_4887_ = lean_box(0);
v_isShared_4888_ = v_isSharedCheck_4892_;
goto v_resetjp_4886_;
}
v_resetjp_4886_:
{
lean_object* v___x_4890_; 
if (v_isShared_4888_ == 0)
{
lean_ctor_set(v___x_4887_, 4, v_r_4827_);
lean_ctor_set(v___x_4887_, 3, v___x_4885_);
lean_ctor_set(v___x_4887_, 2, v_v_4825_);
lean_ctor_set(v___x_4887_, 1, v_k_4824_);
lean_ctor_set(v___x_4887_, 0, v___x_4882_);
v___x_4890_ = v___x_4887_;
goto v_reusejp_4889_;
}
else
{
lean_object* v_reuseFailAlloc_4891_; 
v_reuseFailAlloc_4891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4891_, 0, v___x_4882_);
lean_ctor_set(v_reuseFailAlloc_4891_, 1, v_k_4824_);
lean_ctor_set(v_reuseFailAlloc_4891_, 2, v_v_4825_);
lean_ctor_set(v_reuseFailAlloc_4891_, 3, v___x_4885_);
lean_ctor_set(v_reuseFailAlloc_4891_, 4, v_r_4827_);
v___x_4890_ = v_reuseFailAlloc_4891_;
goto v_reusejp_4889_;
}
v_reusejp_4889_:
{
return v___x_4890_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4905_; 
v_l_4905_ = lean_ctor_get(v_impl_4820_, 3);
lean_inc(v_l_4905_);
if (!lean_is_scalar(v_l_4905_))
{
lean_object* v_r_4906_; lean_object* v_k_4907_; lean_object* v_v_4908_; lean_object* v___x_4910_; uint8_t v_isShared_4911_; uint8_t v_isSharedCheck_4931_; 
v_r_4906_ = lean_ctor_get(v_impl_4820_, 4);
v_k_4907_ = lean_ctor_get(v_impl_4820_, 1);
v_v_4908_ = lean_ctor_get(v_impl_4820_, 2);
v_isSharedCheck_4931_ = !lean_is_exclusive(v_impl_4820_);
if (v_isSharedCheck_4931_ == 0)
{
lean_object* v_unused_4932_; lean_object* v_unused_4933_; 
v_unused_4932_ = lean_ctor_get(v_impl_4820_, 3);
lean_dec(v_unused_4932_);
v_unused_4933_ = lean_ctor_get(v_impl_4820_, 0);
lean_dec(v_unused_4933_);
v___x_4910_ = v_impl_4820_;
v_isShared_4911_ = v_isSharedCheck_4931_;
goto v_resetjp_4909_;
}
else
{
lean_inc(v_r_4906_);
lean_inc(v_v_4908_);
lean_inc(v_k_4907_);
lean_dec(v_impl_4820_);
v___x_4910_ = lean_box(0);
v_isShared_4911_ = v_isSharedCheck_4931_;
goto v_resetjp_4909_;
}
v_resetjp_4909_:
{
lean_object* v_k_4912_; lean_object* v_v_4913_; lean_object* v___x_4915_; uint8_t v_isShared_4916_; uint8_t v_isSharedCheck_4927_; 
v_k_4912_ = lean_ctor_get(v_l_4905_, 1);
v_v_4913_ = lean_ctor_get(v_l_4905_, 2);
v_isSharedCheck_4927_ = !lean_is_exclusive(v_l_4905_);
if (v_isSharedCheck_4927_ == 0)
{
lean_object* v_unused_4928_; lean_object* v_unused_4929_; lean_object* v_unused_4930_; 
v_unused_4928_ = lean_ctor_get(v_l_4905_, 4);
lean_dec(v_unused_4928_);
v_unused_4929_ = lean_ctor_get(v_l_4905_, 3);
lean_dec(v_unused_4929_);
v_unused_4930_ = lean_ctor_get(v_l_4905_, 0);
lean_dec(v_unused_4930_);
v___x_4915_ = v_l_4905_;
v_isShared_4916_ = v_isSharedCheck_4927_;
goto v_resetjp_4914_;
}
else
{
lean_inc(v_v_4913_);
lean_inc(v_k_4912_);
lean_dec(v_l_4905_);
v___x_4915_ = lean_box(0);
v_isShared_4916_ = v_isSharedCheck_4927_;
goto v_resetjp_4914_;
}
v_resetjp_4914_:
{
lean_object* v___x_4917_; lean_object* v___x_4919_; 
v___x_4917_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4906_, 2);
if (v_isShared_4916_ == 0)
{
lean_ctor_set(v___x_4915_, 4, v_r_4906_);
lean_ctor_set(v___x_4915_, 3, v_r_4906_);
lean_ctor_set(v___x_4915_, 2, v_v_4673_);
lean_ctor_set(v___x_4915_, 1, v_k_4672_);
lean_ctor_set(v___x_4915_, 0, v___x_4821_);
v___x_4919_ = v___x_4915_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_4926_; 
v_reuseFailAlloc_4926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4926_, 0, v___x_4821_);
lean_ctor_set(v_reuseFailAlloc_4926_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4926_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4926_, 3, v_r_4906_);
lean_ctor_set(v_reuseFailAlloc_4926_, 4, v_r_4906_);
v___x_4919_ = v_reuseFailAlloc_4926_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
lean_object* v___x_4921_; 
lean_inc(v_r_4906_);
if (v_isShared_4911_ == 0)
{
lean_ctor_set(v___x_4910_, 3, v_r_4906_);
lean_ctor_set(v___x_4910_, 0, v___x_4821_);
v___x_4921_ = v___x_4910_;
goto v_reusejp_4920_;
}
else
{
lean_object* v_reuseFailAlloc_4925_; 
v_reuseFailAlloc_4925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4925_, 0, v___x_4821_);
lean_ctor_set(v_reuseFailAlloc_4925_, 1, v_k_4907_);
lean_ctor_set(v_reuseFailAlloc_4925_, 2, v_v_4908_);
lean_ctor_set(v_reuseFailAlloc_4925_, 3, v_r_4906_);
lean_ctor_set(v_reuseFailAlloc_4925_, 4, v_r_4906_);
v___x_4921_ = v_reuseFailAlloc_4925_;
goto v_reusejp_4920_;
}
v_reusejp_4920_:
{
lean_object* v___x_4923_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v___x_4921_);
lean_ctor_set(v___x_4677_, 3, v___x_4919_);
lean_ctor_set(v___x_4677_, 2, v_v_4913_);
lean_ctor_set(v___x_4677_, 1, v_k_4912_);
lean_ctor_set(v___x_4677_, 0, v___x_4917_);
v___x_4923_ = v___x_4677_;
goto v_reusejp_4922_;
}
else
{
lean_object* v_reuseFailAlloc_4924_; 
v_reuseFailAlloc_4924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4924_, 0, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_4924_, 1, v_k_4912_);
lean_ctor_set(v_reuseFailAlloc_4924_, 2, v_v_4913_);
lean_ctor_set(v_reuseFailAlloc_4924_, 3, v___x_4919_);
lean_ctor_set(v_reuseFailAlloc_4924_, 4, v___x_4921_);
v___x_4923_ = v_reuseFailAlloc_4924_;
goto v_reusejp_4922_;
}
v_reusejp_4922_:
{
return v___x_4923_;
}
}
}
}
}
}
else
{
lean_object* v_r_4934_; 
v_r_4934_ = lean_ctor_get(v_impl_4820_, 4);
lean_inc(v_r_4934_);
if (!lean_is_scalar(v_r_4934_))
{
lean_object* v_k_4935_; lean_object* v_v_4936_; lean_object* v___x_4938_; uint8_t v_isShared_4939_; uint8_t v_isSharedCheck_4947_; 
v_k_4935_ = lean_ctor_get(v_impl_4820_, 1);
v_v_4936_ = lean_ctor_get(v_impl_4820_, 2);
v_isSharedCheck_4947_ = !lean_is_exclusive(v_impl_4820_);
if (v_isSharedCheck_4947_ == 0)
{
lean_object* v_unused_4948_; lean_object* v_unused_4949_; lean_object* v_unused_4950_; 
v_unused_4948_ = lean_ctor_get(v_impl_4820_, 4);
lean_dec(v_unused_4948_);
v_unused_4949_ = lean_ctor_get(v_impl_4820_, 3);
lean_dec(v_unused_4949_);
v_unused_4950_ = lean_ctor_get(v_impl_4820_, 0);
lean_dec(v_unused_4950_);
v___x_4938_ = v_impl_4820_;
v_isShared_4939_ = v_isSharedCheck_4947_;
goto v_resetjp_4937_;
}
else
{
lean_inc(v_v_4936_);
lean_inc(v_k_4935_);
lean_dec(v_impl_4820_);
v___x_4938_ = lean_box(0);
v_isShared_4939_ = v_isSharedCheck_4947_;
goto v_resetjp_4937_;
}
v_resetjp_4937_:
{
lean_object* v___x_4940_; lean_object* v___x_4942_; 
v___x_4940_ = lean_unsigned_to_nat(3u);
if (v_isShared_4939_ == 0)
{
lean_ctor_set(v___x_4938_, 4, v_l_4905_);
lean_ctor_set(v___x_4938_, 2, v_v_4673_);
lean_ctor_set(v___x_4938_, 1, v_k_4672_);
lean_ctor_set(v___x_4938_, 0, v___x_4821_);
v___x_4942_ = v___x_4938_;
goto v_reusejp_4941_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v___x_4821_);
lean_ctor_set(v_reuseFailAlloc_4946_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4946_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4946_, 3, v_l_4905_);
lean_ctor_set(v_reuseFailAlloc_4946_, 4, v_l_4905_);
v___x_4942_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4941_;
}
v_reusejp_4941_:
{
lean_object* v___x_4944_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_r_4934_);
lean_ctor_set(v___x_4677_, 3, v___x_4942_);
lean_ctor_set(v___x_4677_, 2, v_v_4936_);
lean_ctor_set(v___x_4677_, 1, v_k_4935_);
lean_ctor_set(v___x_4677_, 0, v___x_4940_);
v___x_4944_ = v___x_4677_;
goto v_reusejp_4943_;
}
else
{
lean_object* v_reuseFailAlloc_4945_; 
v_reuseFailAlloc_4945_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4945_, 0, v___x_4940_);
lean_ctor_set(v_reuseFailAlloc_4945_, 1, v_k_4935_);
lean_ctor_set(v_reuseFailAlloc_4945_, 2, v_v_4936_);
lean_ctor_set(v_reuseFailAlloc_4945_, 3, v___x_4942_);
lean_ctor_set(v_reuseFailAlloc_4945_, 4, v_r_4934_);
v___x_4944_ = v_reuseFailAlloc_4945_;
goto v_reusejp_4943_;
}
v_reusejp_4943_:
{
return v___x_4944_;
}
}
}
}
else
{
lean_object* v___x_4951_; lean_object* v___x_4953_; 
v___x_4951_ = lean_unsigned_to_nat(2u);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 4, v_impl_4820_);
lean_ctor_set(v___x_4677_, 3, v_r_4934_);
lean_ctor_set(v___x_4677_, 0, v___x_4951_);
v___x_4953_ = v___x_4677_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4954_; 
v_reuseFailAlloc_4954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4954_, 0, v___x_4951_);
lean_ctor_set(v_reuseFailAlloc_4954_, 1, v_k_4672_);
lean_ctor_set(v_reuseFailAlloc_4954_, 2, v_v_4673_);
lean_ctor_set(v_reuseFailAlloc_4954_, 3, v_r_4934_);
lean_ctor_set(v_reuseFailAlloc_4954_, 4, v_impl_4820_);
v___x_4953_ = v_reuseFailAlloc_4954_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
return v___x_4953_;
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
lean_object* v___x_4956_; lean_object* v___x_4957_; 
v___x_4956_ = lean_unsigned_to_nat(1u);
v___x_4957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4956_);
lean_ctor_set(v___x_4957_, 1, v_k_4668_);
lean_ctor_set(v___x_4957_, 2, v_v_4669_);
lean_ctor_set(v___x_4957_, 3, v_t_4670_);
lean_ctor_set(v___x_4957_, 4, v_t_4670_);
return v___x_4957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_4958_, size_t v_sz_4959_, size_t v_i_4960_, lean_object* v_b_4961_){
_start:
{
uint8_t v___x_4962_; 
v___x_4962_ = lean_usize_dec_lt(v_i_4960_, v_sz_4959_);
if (v___x_4962_ == 0)
{
return v_b_4961_;
}
else
{
lean_object* v_a_4963_; lean_object* v_fst_4964_; lean_object* v_snd_4965_; lean_object* v_r_4966_; size_t v___x_4967_; size_t v___x_4968_; 
v_a_4963_ = lean_array_uget_borrowed(v_as_4958_, v_i_4960_);
v_fst_4964_ = lean_ctor_get(v_a_4963_, 0);
v_snd_4965_ = lean_ctor_get(v_a_4963_, 1);
lean_inc(v_snd_4965_);
lean_inc(v_fst_4964_);
v_r_4966_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_4964_, v_snd_4965_, v_b_4961_);
v___x_4967_ = ((size_t)1ULL);
v___x_4968_ = lean_usize_add(v_i_4960_, v___x_4967_);
v_i_4960_ = v___x_4968_;
v_b_4961_ = v_r_4966_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_4970_, lean_object* v_sz_4971_, lean_object* v_i_4972_, lean_object* v_b_4973_){
_start:
{
size_t v_sz_boxed_4974_; size_t v_i_boxed_4975_; lean_object* v_res_4976_; 
v_sz_boxed_4974_ = lean_unbox_usize(v_sz_4971_);
lean_dec(v_sz_4971_);
v_i_boxed_4975_ = lean_unbox_usize(v_i_4972_);
lean_dec(v_i_4972_);
v_res_4976_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_4970_, v_sz_boxed_4974_, v_i_boxed_4975_, v_b_4973_);
lean_dec_ref(v_as_4970_);
return v_res_4976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_4979_, lean_object* v_x_4980_){
_start:
{
lean_object* v___y_4982_; 
if (!lean_is_scalar(v_x_4980_))
{
lean_object* v_val_4986_; 
v_val_4986_ = lean_ctor_get(v_x_4980_, 0);
lean_inc(v_val_4986_);
lean_dec_ref_known(v_x_4980_, 1);
v___y_4982_ = v_val_4986_;
goto v___jp_4981_;
}
else
{
lean_object* v___x_4985_; 
v___x_4985_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_4982_ = v___x_4985_;
goto v___jp_4981_;
}
v___jp_4981_:
{
lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4983_ = lean_array_push(v___y_4982_, v_a_4979_);
v___x_4984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4983_);
return v___x_4984_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_4987_, lean_object* v_a_4988_, lean_object* v_x_4989_){
_start:
{
if (!lean_is_scalar(v_x_4989_))
{
lean_object* v_key_4994_; lean_object* v_value_4995_; lean_object* v_tail_4996_; lean_object* v___x_4998_; uint8_t v_isShared_4999_; uint8_t v_isSharedCheck_5011_; 
v_key_4994_ = lean_ctor_get(v_x_4989_, 0);
v_value_4995_ = lean_ctor_get(v_x_4989_, 1);
v_tail_4996_ = lean_ctor_get(v_x_4989_, 2);
v_isSharedCheck_5011_ = !lean_is_exclusive(v_x_4989_);
if (v_isSharedCheck_5011_ == 0)
{
v___x_4998_ = v_x_4989_;
v_isShared_4999_ = v_isSharedCheck_5011_;
goto v_resetjp_4997_;
}
else
{
lean_inc(v_tail_4996_);
lean_inc(v_value_4995_);
lean_inc(v_key_4994_);
lean_dec(v_x_4989_);
v___x_4998_ = lean_box(0);
v_isShared_4999_ = v_isSharedCheck_5011_;
goto v_resetjp_4997_;
}
v_resetjp_4997_:
{
uint8_t v___x_5000_; 
v___x_5000_ = lean_name_eq(v_key_4994_, v_a_4988_);
if (v___x_5000_ == 0)
{
lean_object* v_tail_5001_; lean_object* v___x_5003_; 
v_tail_5001_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4987_, v_a_4988_, v_tail_4996_);
if (v_isShared_4999_ == 0)
{
lean_ctor_set(v___x_4998_, 2, v_tail_5001_);
v___x_5003_ = v___x_4998_;
goto v_reusejp_5002_;
}
else
{
lean_object* v_reuseFailAlloc_5004_; 
v_reuseFailAlloc_5004_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5004_, 0, v_key_4994_);
lean_ctor_set(v_reuseFailAlloc_5004_, 1, v_value_4995_);
lean_ctor_set(v_reuseFailAlloc_5004_, 2, v_tail_5001_);
v___x_5003_ = v_reuseFailAlloc_5004_;
goto v_reusejp_5002_;
}
v_reusejp_5002_:
{
return v___x_5003_;
}
}
else
{
lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v_val_5007_; lean_object* v___x_5009_; 
lean_dec(v_key_4994_);
v___x_5005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5005_, 0, v_value_4995_);
v___x_5006_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4987_, v___x_5005_);
v_val_5007_ = lean_ctor_get(v___x_5006_, 0);
lean_inc(v_val_5007_);
lean_dec(v___x_5006_);
if (v_isShared_4999_ == 0)
{
lean_ctor_set(v___x_4998_, 1, v_val_5007_);
lean_ctor_set(v___x_4998_, 0, v_a_4988_);
v___x_5009_ = v___x_4998_;
goto v_reusejp_5008_;
}
else
{
lean_object* v_reuseFailAlloc_5010_; 
v_reuseFailAlloc_5010_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5010_, 0, v_a_4988_);
lean_ctor_set(v_reuseFailAlloc_5010_, 1, v_val_5007_);
lean_ctor_set(v_reuseFailAlloc_5010_, 2, v_tail_4996_);
v___x_5009_ = v_reuseFailAlloc_5010_;
goto v_reusejp_5008_;
}
v_reusejp_5008_:
{
return v___x_5009_;
}
}
}
}
else
{
lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v_val_4992_; lean_object* v___x_4993_; 
v___x_4990_ = lean_box(0);
v___x_4991_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4987_, v___x_4990_);
v_val_4992_ = lean_ctor_get(v___x_4991_, 0);
lean_inc(v_val_4992_);
lean_dec(v___x_4991_);
v___x_4993_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4993_, 0, v_a_4988_);
lean_ctor_set(v___x_4993_, 1, v_val_4992_);
lean_ctor_set(v___x_4993_, 2, v_x_4989_);
return v___x_4993_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_5012_, lean_object* v_x_5013_){
_start:
{
if (!lean_is_scalar(v_x_5013_))
{
lean_object* v_key_5014_; lean_object* v_value_5015_; lean_object* v_tail_5016_; lean_object* v___x_5018_; uint8_t v_isShared_5019_; uint8_t v_isSharedCheck_5042_; 
v_key_5014_ = lean_ctor_get(v_x_5013_, 0);
v_value_5015_ = lean_ctor_get(v_x_5013_, 1);
v_tail_5016_ = lean_ctor_get(v_x_5013_, 2);
v_isSharedCheck_5042_ = !lean_is_exclusive(v_x_5013_);
if (v_isSharedCheck_5042_ == 0)
{
v___x_5018_ = v_x_5013_;
v_isShared_5019_ = v_isSharedCheck_5042_;
goto v_resetjp_5017_;
}
else
{
lean_inc(v_tail_5016_);
lean_inc(v_value_5015_);
lean_inc(v_key_5014_);
lean_dec(v_x_5013_);
v___x_5018_ = lean_box(0);
v_isShared_5019_ = v_isSharedCheck_5042_;
goto v_resetjp_5017_;
}
v_resetjp_5017_:
{
lean_object* v___x_5020_; uint64_t v___y_5022_; 
v___x_5020_ = lean_array_get_size(v_x_5012_);
if (lean_obj_tag(v_key_5014_) == 0)
{
uint64_t v___x_5040_; 
v___x_5040_ = 1723ULL;
v___y_5022_ = v___x_5040_;
goto v___jp_5021_;
}
else
{
uint64_t v_hash_5041_; 
v_hash_5041_ = lean_ctor_get_uint64(v_key_5014_, sizeof(void*)*2);
v___y_5022_ = v_hash_5041_;
goto v___jp_5021_;
}
v___jp_5021_:
{
uint64_t v___x_5023_; uint64_t v___x_5024_; uint64_t v_fold_5025_; uint64_t v___x_5026_; uint64_t v___x_5027_; uint64_t v___x_5028_; size_t v___x_5029_; size_t v___x_5030_; size_t v___x_5031_; size_t v___x_5032_; size_t v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5036_; 
v___x_5023_ = 32ULL;
v___x_5024_ = lean_uint64_shift_right(v___y_5022_, v___x_5023_);
v_fold_5025_ = lean_uint64_xor(v___y_5022_, v___x_5024_);
v___x_5026_ = 16ULL;
v___x_5027_ = lean_uint64_shift_right(v_fold_5025_, v___x_5026_);
v___x_5028_ = lean_uint64_xor(v_fold_5025_, v___x_5027_);
v___x_5029_ = lean_uint64_to_usize(v___x_5028_);
v___x_5030_ = lean_usize_of_nat(v___x_5020_);
v___x_5031_ = ((size_t)1ULL);
v___x_5032_ = lean_usize_sub(v___x_5030_, v___x_5031_);
v___x_5033_ = lean_usize_land(v___x_5029_, v___x_5032_);
v___x_5034_ = lean_array_uget_borrowed(v_x_5012_, v___x_5033_);
lean_inc(v___x_5034_);
if (v_isShared_5019_ == 0)
{
lean_ctor_set(v___x_5018_, 2, v___x_5034_);
v___x_5036_ = v___x_5018_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5039_; 
v_reuseFailAlloc_5039_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5039_, 0, v_key_5014_);
lean_ctor_set(v_reuseFailAlloc_5039_, 1, v_value_5015_);
lean_ctor_set(v_reuseFailAlloc_5039_, 2, v___x_5034_);
v___x_5036_ = v_reuseFailAlloc_5039_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
lean_object* v___x_5037_; 
v___x_5037_ = lean_array_uset(v_x_5012_, v___x_5033_, v___x_5036_);
v_x_5012_ = v___x_5037_;
v_x_5013_ = v_tail_5016_;
goto _start;
}
}
}
}
else
{
return v_x_5012_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_5043_, lean_object* v_source_5044_, lean_object* v_target_5045_){
_start:
{
lean_object* v___x_5046_; uint8_t v___x_5047_; 
v___x_5046_ = lean_array_get_size(v_source_5044_);
v___x_5047_ = lean_nat_dec_lt(v_i_5043_, v___x_5046_);
if (v___x_5047_ == 0)
{
lean_dec_ref(v_source_5044_);
lean_dec(v_i_5043_);
return v_target_5045_;
}
else
{
lean_object* v_xs_5048_; lean_object* v_es_5049_; lean_object* v___x_5050_; lean_object* v_source_5051_; lean_object* v_target_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; 
v_xs_5048_ = lean_ensure_exclusive_array(v_source_5044_);
v_es_5049_ = lean_array_fget_borrowed(v_xs_5048_, v_i_5043_);
v___x_5050_ = lean_box(0);
v_source_5051_ = lean_array_fset_exclusive_no_dec(v_xs_5048_, v_i_5043_, v___x_5050_);
v_target_5052_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_5045_, v_es_5049_);
v___x_5053_ = lean_unsigned_to_nat(1u);
v___x_5054_ = lean_nat_add(v_i_5043_, v___x_5053_);
lean_dec(v_i_5043_);
v_i_5043_ = v___x_5054_;
v_source_5044_ = v_source_5051_;
v_target_5045_ = v_target_5052_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_5056_){
_start:
{
lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v_nbuckets_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; 
v___x_5057_ = lean_array_get_size(v_data_5056_);
v___x_5058_ = lean_unsigned_to_nat(2u);
v_nbuckets_5059_ = lean_nat_mul(v___x_5057_, v___x_5058_);
v___x_5060_ = lean_unsigned_to_nat(0u);
v___x_5061_ = lean_box(0);
v___x_5062_ = lean_mk_array(v_nbuckets_5059_, v___x_5061_);
v___x_5063_ = lean_array_propagate_mark(v_data_5056_, v___x_5062_);
v___x_5064_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_5060_, v_data_5056_, v___x_5063_);
return v___x_5064_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_5065_, lean_object* v_x_5066_){
_start:
{
if (!lean_is_scalar(v_x_5066_))
{
lean_object* v_key_5068_; lean_object* v_tail_5069_; uint8_t v___x_5070_; 
v_key_5068_ = lean_ctor_get(v_x_5066_, 0);
v_tail_5069_ = lean_ctor_get(v_x_5066_, 2);
v___x_5070_ = lean_name_eq(v_key_5068_, v_a_5065_);
if (v___x_5070_ == 0)
{
v_x_5066_ = v_tail_5069_;
goto _start;
}
else
{
return v___x_5070_;
}
}
else
{
uint8_t v___x_5067_; 
v___x_5067_ = 0;
return v___x_5067_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_5072_, lean_object* v_x_5073_){
_start:
{
uint8_t v_res_5074_; lean_object* v_r_5075_; 
v_res_5074_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5072_, v_x_5073_);
lean_dec(v_x_5073_);
lean_dec(v_a_5072_);
v_r_5075_ = lean_box(v_res_5074_);
return v_r_5075_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_5076_, lean_object* v_m_5077_, lean_object* v_a_5078_){
_start:
{
size_t v___y_5080_; lean_object* v___y_5081_; lean_object* v___y_5082_; lean_object* v___y_5083_; lean_object* v_size_5086_; lean_object* v_buckets_5087_; lean_object* v___x_5089_; uint8_t v_isShared_5090_; uint8_t v_isSharedCheck_5134_; 
v_size_5086_ = lean_ctor_get(v_m_5077_, 0);
v_buckets_5087_ = lean_ctor_get(v_m_5077_, 1);
v_isSharedCheck_5134_ = !lean_is_exclusive(v_m_5077_);
if (v_isSharedCheck_5134_ == 0)
{
v___x_5089_ = v_m_5077_;
v_isShared_5090_ = v_isSharedCheck_5134_;
goto v_resetjp_5088_;
}
else
{
lean_inc(v_buckets_5087_);
lean_inc(v_size_5086_);
lean_dec(v_m_5077_);
v___x_5089_ = lean_box(0);
v_isShared_5090_ = v_isSharedCheck_5134_;
goto v_resetjp_5088_;
}
v___jp_5079_:
{
lean_object* v___x_5084_; lean_object* v___x_5085_; 
v___x_5084_ = lean_array_uset(v___y_5082_, v___y_5080_, v___y_5081_);
v___x_5085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5085_, 0, v___y_5083_);
lean_ctor_set(v___x_5085_, 1, v___x_5084_);
return v___x_5085_;
}
v_resetjp_5088_:
{
lean_object* v___x_5091_; uint64_t v___y_5093_; 
v___x_5091_ = lean_array_get_size(v_buckets_5087_);
if (lean_obj_tag(v_a_5078_) == 0)
{
uint64_t v___x_5132_; 
v___x_5132_ = 1723ULL;
v___y_5093_ = v___x_5132_;
goto v___jp_5092_;
}
else
{
uint64_t v_hash_5133_; 
v_hash_5133_ = lean_ctor_get_uint64(v_a_5078_, sizeof(void*)*2);
v___y_5093_ = v_hash_5133_;
goto v___jp_5092_;
}
v___jp_5092_:
{
uint64_t v___x_5094_; uint64_t v___x_5095_; uint64_t v_fold_5096_; uint64_t v___x_5097_; uint64_t v___x_5098_; uint64_t v___x_5099_; size_t v___x_5100_; size_t v___x_5101_; size_t v___x_5102_; size_t v___x_5103_; size_t v___x_5104_; lean_object* v_bkt_5105_; uint8_t v___x_5106_; 
v___x_5094_ = 32ULL;
v___x_5095_ = lean_uint64_shift_right(v___y_5093_, v___x_5094_);
v_fold_5096_ = lean_uint64_xor(v___y_5093_, v___x_5095_);
v___x_5097_ = 16ULL;
v___x_5098_ = lean_uint64_shift_right(v_fold_5096_, v___x_5097_);
v___x_5099_ = lean_uint64_xor(v_fold_5096_, v___x_5098_);
v___x_5100_ = lean_uint64_to_usize(v___x_5099_);
v___x_5101_ = lean_usize_of_nat(v___x_5091_);
v___x_5102_ = ((size_t)1ULL);
v___x_5103_ = lean_usize_sub(v___x_5101_, v___x_5102_);
v___x_5104_ = lean_usize_land(v___x_5100_, v___x_5103_);
v_bkt_5105_ = lean_array_uget_borrowed(v_buckets_5087_, v___x_5104_);
v___x_5106_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5078_, v_bkt_5105_);
if (v___x_5106_ == 0)
{
lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v_size_x27_5110_; lean_object* v___x_5111_; lean_object* v_buckets_x27_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; uint8_t v___x_5118_; 
v___x_5107_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_5108_ = lean_array_push(v___x_5107_, v_a_5076_);
v___x_5109_ = lean_unsigned_to_nat(1u);
v_size_x27_5110_ = lean_nat_add(v_size_5086_, v___x_5109_);
lean_dec(v_size_5086_);
lean_inc(v_bkt_5105_);
v___x_5111_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5111_, 0, v_a_5078_);
lean_ctor_set(v___x_5111_, 1, v___x_5108_);
lean_ctor_set(v___x_5111_, 2, v_bkt_5105_);
v_buckets_x27_5112_ = lean_array_uset(v_buckets_5087_, v___x_5104_, v___x_5111_);
v___x_5113_ = lean_unsigned_to_nat(4u);
v___x_5114_ = lean_nat_mul(v_size_x27_5110_, v___x_5113_);
v___x_5115_ = lean_unsigned_to_nat(3u);
v___x_5116_ = lean_nat_div(v___x_5114_, v___x_5115_);
lean_dec(v___x_5114_);
v___x_5117_ = lean_array_get_size(v_buckets_x27_5112_);
v___x_5118_ = lean_nat_dec_le(v___x_5116_, v___x_5117_);
lean_dec(v___x_5116_);
if (v___x_5118_ == 0)
{
lean_object* v_val_5119_; lean_object* v___x_5121_; 
v_val_5119_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_5112_);
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 1, v_val_5119_);
lean_ctor_set(v___x_5089_, 0, v_size_x27_5110_);
v___x_5121_ = v___x_5089_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_size_x27_5110_);
lean_ctor_set(v_reuseFailAlloc_5122_, 1, v_val_5119_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
return v___x_5121_;
}
}
else
{
lean_object* v___x_5124_; 
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 1, v_buckets_x27_5112_);
lean_ctor_set(v___x_5089_, 0, v_size_x27_5110_);
v___x_5124_ = v___x_5089_;
goto v_reusejp_5123_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v_size_x27_5110_);
lean_ctor_set(v_reuseFailAlloc_5125_, 1, v_buckets_x27_5112_);
v___x_5124_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5123_;
}
v_reusejp_5123_:
{
return v___x_5124_;
}
}
}
else
{
lean_object* v___x_5126_; lean_object* v_buckets_x27_5127_; lean_object* v_bkt_x27_5128_; uint8_t v___x_5129_; 
lean_inc(v_bkt_5105_);
lean_del_object(v___x_5089_);
v___x_5126_ = lean_box(0);
v_buckets_x27_5127_ = lean_array_uset(v_buckets_5087_, v___x_5104_, v___x_5126_);
lean_inc(v_a_5078_);
v_bkt_x27_5128_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5076_, v_a_5078_, v_bkt_5105_);
v___x_5129_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5078_, v_bkt_x27_5128_);
lean_dec(v_a_5078_);
if (v___x_5129_ == 0)
{
lean_object* v___x_5130_; lean_object* v___x_5131_; 
v___x_5130_ = lean_unsigned_to_nat(1u);
v___x_5131_ = lean_nat_sub(v_size_5086_, v___x_5130_);
lean_dec(v_size_5086_);
v___y_5080_ = v___x_5104_;
v___y_5081_ = v_bkt_x27_5128_;
v___y_5082_ = v_buckets_x27_5127_;
v___y_5083_ = v___x_5131_;
goto v___jp_5079_;
}
else
{
v___y_5080_ = v___x_5104_;
v___y_5081_ = v_bkt_x27_5128_;
v___y_5082_ = v_buckets_x27_5127_;
v___y_5083_ = v_size_5086_;
goto v___jp_5079_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_5135_, lean_object* v_as_5136_, size_t v_sz_5137_, size_t v_i_5138_, lean_object* v_b_5139_){
_start:
{
uint8_t v___x_5140_; 
v___x_5140_ = lean_usize_dec_lt(v_i_5138_, v_sz_5137_);
if (v___x_5140_ == 0)
{
lean_dec_ref(v_key_5135_);
return v_b_5139_;
}
else
{
lean_object* v_a_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; size_t v___x_5144_; size_t v___x_5145_; 
v_a_5141_ = lean_array_uget_borrowed(v_as_5136_, v_i_5138_);
lean_inc_ref(v_key_5135_);
lean_inc_n(v_a_5141_, 2);
v___x_5142_ = lean_apply_1(v_key_5135_, v_a_5141_);
v___x_5143_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5141_, v_b_5139_, v___x_5142_);
v___x_5144_ = ((size_t)1ULL);
v___x_5145_ = lean_usize_add(v_i_5138_, v___x_5144_);
v_i_5138_ = v___x_5145_;
v_b_5139_ = v___x_5143_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_5147_, lean_object* v_as_5148_, lean_object* v_sz_5149_, lean_object* v_i_5150_, lean_object* v_b_5151_){
_start:
{
size_t v_sz_boxed_5152_; size_t v_i_boxed_5153_; lean_object* v_res_5154_; 
v_sz_boxed_5152_ = lean_unbox_usize(v_sz_5149_);
lean_dec(v_sz_5149_);
v_i_boxed_5153_ = lean_unbox_usize(v_i_5150_);
lean_dec(v_i_5150_);
v_res_5154_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5147_, v_as_5148_, v_sz_boxed_5152_, v_i_boxed_5153_, v_b_5151_);
lean_dec_ref(v_as_5148_);
return v_res_5154_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; 
v___x_5155_ = lean_box(0);
v___x_5156_ = lean_unsigned_to_nat(16u);
v___x_5157_ = lean_mk_array(v___x_5156_, v___x_5155_);
return v___x_5157_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v_groups_5160_; 
v___x_5158_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_5159_ = lean_unsigned_to_nat(0u);
v_groups_5160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5160_, 0, v___x_5159_);
lean_ctor_set(v_groups_5160_, 1, v___x_5158_);
return v_groups_5160_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_5161_, lean_object* v_xs_5162_){
_start:
{
lean_object* v_groups_5163_; size_t v_sz_5164_; size_t v___x_5165_; lean_object* v___x_5166_; 
v_groups_5163_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_5164_ = lean_array_size(v_xs_5162_);
v___x_5165_ = ((size_t)0ULL);
v___x_5166_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5161_, v_xs_5162_, v_sz_5164_, v___x_5165_, v_groups_5163_);
return v___x_5166_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_5167_, lean_object* v_xs_5168_){
_start:
{
lean_object* v_res_5169_; 
v_res_5169_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5167_, v_xs_5168_);
lean_dec_ref(v_xs_5168_);
return v_res_5169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_5171_){
_start:
{
lean_object* v___f_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; 
v___f_5173_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_5174_ = lean_unsigned_to_nat(0u);
v___x_5175_ = lean_array_get_size(v_infos_5171_);
v___x_5176_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_5171_, v___x_5174_, v___x_5175_);
if (lean_ptr_tag(v___x_5176_) == 0)
{
lean_object* v_a_5177_; lean_object* v___x_5179_; uint8_t v_isShared_5180_; uint8_t v_isSharedCheck_5200_; 
v_a_5177_ = lean_ctor_get(v___x_5176_, 0);
v_isSharedCheck_5200_ = !lean_is_exclusive(v___x_5176_);
if (v_isSharedCheck_5200_ == 0)
{
v___x_5179_ = v___x_5176_;
v_isShared_5180_ = v_isSharedCheck_5200_;
goto v_resetjp_5178_;
}
else
{
lean_inc(v_a_5177_);
lean_dec(v___x_5176_);
v___x_5179_ = lean_box(0);
v_isShared_5180_ = v_isSharedCheck_5200_;
goto v_resetjp_5178_;
}
v_resetjp_5178_:
{
lean_object* v___y_5182_; lean_object* v___x_5191_; lean_object* v_size_5192_; lean_object* v_buckets_5193_; lean_object* v___x_5194_; lean_object* v___x_5195_; uint8_t v___x_5196_; 
v___x_5191_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_5173_, v_a_5177_);
v_size_5192_ = lean_ctor_get(v___x_5191_, 0);
lean_inc(v_size_5192_);
v_buckets_5193_ = lean_ctor_get(v___x_5191_, 1);
lean_inc_ref(v_buckets_5193_);
lean_dec_ref(v___x_5191_);
v___x_5194_ = lean_mk_empty_array_with_capacity(v_size_5192_);
lean_dec(v_size_5192_);
v___x_5195_ = lean_array_get_size(v_buckets_5193_);
v___x_5196_ = lean_nat_dec_lt(v___x_5174_, v___x_5195_);
if (v___x_5196_ == 0)
{
lean_dec_ref(v_buckets_5193_);
v___y_5182_ = v___x_5194_;
goto v___jp_5181_;
}
else
{
size_t v___x_5197_; size_t v___x_5198_; lean_object* v___x_5199_; 
v___x_5197_ = ((size_t)0ULL);
v___x_5198_ = lean_usize_of_nat(v___x_5195_);
v___x_5199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_5193_, v___x_5197_, v___x_5198_, v___x_5194_);
lean_dec_ref(v_buckets_5193_);
v___y_5182_ = v___x_5199_;
goto v___jp_5181_;
}
v___jp_5181_:
{
lean_object* v_r_5183_; size_t v_sz_5184_; size_t v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5189_; 
v_r_5183_ = lean_box(1);
v_sz_5184_ = lean_array_size(v___y_5182_);
v___x_5185_ = ((size_t)0ULL);
v___x_5186_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_5182_, v_sz_5184_, v___x_5185_, v_r_5183_);
lean_dec_ref(v___y_5182_);
v___x_5187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5187_, 0, v_a_5177_);
lean_ctor_set(v___x_5187_, 1, v___x_5186_);
if (v_isShared_5180_ == 0)
{
lean_ctor_set(v___x_5179_, 0, v___x_5187_);
v___x_5189_ = v___x_5179_;
goto v_reusejp_5188_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v___x_5187_);
v___x_5189_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5188_;
}
v_reusejp_5188_:
{
return v___x_5189_;
}
}
}
}
else
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5208_; 
v_a_5201_ = lean_ctor_get(v___x_5176_, 0);
v_isSharedCheck_5208_ = !lean_is_exclusive(v___x_5176_);
if (v_isSharedCheck_5208_ == 0)
{
v___x_5203_ = v___x_5176_;
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v___x_5176_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5206_; 
if (v_isShared_5204_ == 0)
{
v___x_5206_ = v___x_5203_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5207_; 
v_reuseFailAlloc_5207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5207_, 0, v_a_5201_);
v___x_5206_ = v_reuseFailAlloc_5207_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
return v___x_5206_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_5209_, lean_object* v_a_5210_){
_start:
{
lean_object* v_res_5211_; 
v_res_5211_ = l_Lean_Server_DirectImports_convertImportInfos(v_infos_5209_);
lean_dec_ref(v_infos_5209_);
return v_res_5211_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_5212_, lean_object* v_k_5213_, lean_object* v_v_5214_, lean_object* v_t_5215_, lean_object* v_hl_5216_){
_start:
{
lean_object* v___x_5217_; 
v___x_5217_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5213_, v_v_5214_, v_t_5215_);
return v___x_5217_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_5218_, lean_object* v_key_5219_, lean_object* v_xs_5220_){
_start:
{
lean_object* v___x_5221_; 
v___x_5221_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5219_, v_xs_5220_);
return v___x_5221_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_5222_, lean_object* v_key_5223_, lean_object* v_xs_5224_){
_start:
{
lean_object* v_res_5225_; 
v_res_5225_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_5222_, v_key_5223_, v_xs_5224_);
lean_dec_ref(v_xs_5224_);
return v_res_5225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_5226_, lean_object* v_a_5227_, lean_object* v_m_5228_, lean_object* v_a_5229_){
_start:
{
lean_object* v___x_5230_; 
v___x_5230_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5227_, v_m_5228_, v_a_5229_);
return v___x_5230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_5231_, lean_object* v_key_5232_, lean_object* v_as_5233_, size_t v_sz_5234_, size_t v_i_5235_, lean_object* v_b_5236_){
_start:
{
lean_object* v___x_5237_; 
v___x_5237_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5232_, v_as_5233_, v_sz_5234_, v_i_5235_, v_b_5236_);
return v___x_5237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_5238_, lean_object* v_key_5239_, lean_object* v_as_5240_, lean_object* v_sz_5241_, lean_object* v_i_5242_, lean_object* v_b_5243_){
_start:
{
size_t v_sz_boxed_5244_; size_t v_i_boxed_5245_; lean_object* v_res_5246_; 
v_sz_boxed_5244_ = lean_unbox_usize(v_sz_5241_);
lean_dec(v_sz_5241_);
v_i_boxed_5245_ = lean_unbox_usize(v_i_5242_);
lean_dec(v_i_5242_);
v_res_5246_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_5238_, v_key_5239_, v_as_5240_, v_sz_boxed_5244_, v_i_boxed_5245_, v_b_5243_);
lean_dec_ref(v_as_5240_);
return v_res_5246_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_5247_, lean_object* v_a_5248_, lean_object* v_x_5249_){
_start:
{
uint8_t v___x_5250_; 
v___x_5250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5248_, v_x_5249_);
return v___x_5250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_5251_, lean_object* v_a_5252_, lean_object* v_x_5253_){
_start:
{
uint8_t v_res_5254_; lean_object* v_r_5255_; 
v_res_5254_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_5251_, v_a_5252_, v_x_5253_);
lean_dec(v_x_5253_);
lean_dec(v_a_5252_);
v_r_5255_ = lean_box(v_res_5254_);
return v_r_5255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_5256_, lean_object* v_data_5257_){
_start:
{
lean_object* v___x_5258_; 
v___x_5258_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_5257_);
return v___x_5258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_5259_, lean_object* v_a_5260_, lean_object* v_a_5261_, lean_object* v_x_5262_){
_start:
{
lean_object* v___x_5263_; 
v___x_5263_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5260_, v_a_5261_, v_x_5262_);
return v___x_5263_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_5264_, lean_object* v_i_5265_, lean_object* v_source_5266_, lean_object* v_target_5267_){
_start:
{
lean_object* v___x_5268_; 
v___x_5268_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_5265_, v_source_5266_, v_target_5267_);
return v___x_5268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_5269_, lean_object* v_x_5270_, lean_object* v_x_5271_){
_start:
{
lean_object* v___x_5272_; 
v___x_5272_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_5270_, v_x_5271_);
return v___x_5272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_5273_){
_start:
{
lean_object* v_isSetupFailure_x3f_5274_; 
v_isSetupFailure_x3f_5274_ = lean_ctor_get(v_i_5273_, 3);
if (!lean_is_scalar(v_isSetupFailure_x3f_5274_))
{
lean_object* v_val_5276_; uint8_t v___x_5277_; 
v_val_5276_ = lean_ctor_get(v_isSetupFailure_x3f_5274_, 0);
v___x_5277_ = lean_unbox(v_val_5276_);
if (v___x_5277_ == 0)
{
uint8_t v___x_5278_; 
v___x_5278_ = 1;
return v___x_5278_;
}
else
{
uint8_t v___x_5279_; 
v___x_5279_ = 0;
return v___x_5279_;
}
}
else
{
uint8_t v___x_5275_; 
v___x_5275_ = 0;
return v___x_5275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_5280_){
_start:
{
uint8_t v_res_5281_; lean_object* v_r_5282_; 
v_res_5281_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_5280_);
lean_dec_ref(v_i_5280_);
v_r_5282_ = lean_box(v_res_5281_);
return v_r_5282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object* v_self_5288_, lean_object* v_path_5289_, lean_object* v_ilean_5290_){
_start:
{
lean_object* v_module_5292_; lean_object* v_directImports_5293_; lean_object* v_references_5294_; lean_object* v_decls_5295_; lean_object* v___x_5297_; uint8_t v_isShared_5298_; uint8_t v_isSharedCheck_5347_; 
v_module_5292_ = lean_ctor_get(v_ilean_5290_, 1);
v_directImports_5293_ = lean_ctor_get(v_ilean_5290_, 2);
v_references_5294_ = lean_ctor_get(v_ilean_5290_, 3);
v_decls_5295_ = lean_ctor_get(v_ilean_5290_, 4);
v_isSharedCheck_5347_ = !lean_is_exclusive(v_ilean_5290_);
if (v_isSharedCheck_5347_ == 0)
{
lean_object* v_unused_5348_; 
v_unused_5348_ = lean_ctor_get(v_ilean_5290_, 0);
lean_dec(v_unused_5348_);
v___x_5297_ = v_ilean_5290_;
v_isShared_5298_ = v_isSharedCheck_5347_;
goto v_resetjp_5296_;
}
else
{
lean_inc(v_decls_5295_);
lean_inc(v_references_5294_);
lean_inc(v_directImports_5293_);
lean_inc(v_module_5292_);
lean_dec(v_ilean_5290_);
v___x_5297_ = lean_box(0);
v_isShared_5298_ = v_isSharedCheck_5347_;
goto v_resetjp_5296_;
}
v_resetjp_5296_:
{
lean_object* v___x_5299_; 
lean_inc(v_module_5292_);
v___x_5299_ = l_Lean_Server_documentUriFromModule_x3f(v_module_5292_);
if (lean_ptr_tag(v___x_5299_) == 0)
{
lean_object* v_a_5300_; lean_object* v___x_5302_; uint8_t v_isShared_5303_; uint8_t v_isSharedCheck_5338_; 
v_a_5300_ = lean_ctor_get(v___x_5299_, 0);
v_isSharedCheck_5338_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5338_ == 0)
{
v___x_5302_ = v___x_5299_;
v_isShared_5303_ = v_isSharedCheck_5338_;
goto v_resetjp_5301_;
}
else
{
lean_inc(v_a_5300_);
lean_dec(v___x_5299_);
v___x_5302_ = lean_box(0);
v_isShared_5303_ = v_isSharedCheck_5338_;
goto v_resetjp_5301_;
}
v_resetjp_5301_:
{
if (lean_obj_tag(v_a_5300_) == 1)
{
lean_object* v_val_5304_; lean_object* v___x_5305_; 
lean_del_object(v___x_5302_);
v_val_5304_ = lean_ctor_get(v_a_5300_, 0);
lean_inc(v_val_5304_);
lean_dec_ref_known(v_a_5300_, 1);
v___x_5305_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_5293_);
lean_dec_ref(v_directImports_5293_);
if (lean_ptr_tag(v___x_5305_) == 0)
{
lean_object* v_a_5306_; lean_object* v___x_5308_; uint8_t v_isShared_5309_; uint8_t v_isSharedCheck_5326_; 
v_a_5306_ = lean_ctor_get(v___x_5305_, 0);
v_isSharedCheck_5326_ = !lean_is_exclusive(v___x_5305_);
if (v_isSharedCheck_5326_ == 0)
{
v___x_5308_ = v___x_5305_;
v_isShared_5309_ = v_isSharedCheck_5326_;
goto v_resetjp_5307_;
}
else
{
lean_inc(v_a_5306_);
lean_dec(v___x_5305_);
v___x_5308_ = lean_box(0);
v_isShared_5309_ = v_isSharedCheck_5326_;
goto v_resetjp_5307_;
}
v_resetjp_5307_:
{
lean_object* v_ileans_5310_; lean_object* v_workers_5311_; lean_object* v___x_5313_; uint8_t v_isShared_5314_; uint8_t v_isSharedCheck_5325_; 
v_ileans_5310_ = lean_ctor_get(v_self_5288_, 0);
v_workers_5311_ = lean_ctor_get(v_self_5288_, 1);
v_isSharedCheck_5325_ = !lean_is_exclusive(v_self_5288_);
if (v_isSharedCheck_5325_ == 0)
{
v___x_5313_ = v_self_5288_;
v_isShared_5314_ = v_isSharedCheck_5325_;
goto v_resetjp_5312_;
}
else
{
lean_inc(v_workers_5311_);
lean_inc(v_ileans_5310_);
lean_dec(v_self_5288_);
v___x_5313_ = lean_box(0);
v_isShared_5314_ = v_isSharedCheck_5325_;
goto v_resetjp_5312_;
}
v_resetjp_5312_:
{
lean_object* v___x_5316_; 
if (v_isShared_5298_ == 0)
{
lean_ctor_set(v___x_5297_, 2, v_a_5306_);
lean_ctor_set(v___x_5297_, 1, v_path_5289_);
lean_ctor_set(v___x_5297_, 0, v_val_5304_);
v___x_5316_ = v___x_5297_;
goto v_reusejp_5315_;
}
else
{
lean_object* v_reuseFailAlloc_5324_; 
v_reuseFailAlloc_5324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5324_, 0, v_val_5304_);
lean_ctor_set(v_reuseFailAlloc_5324_, 1, v_path_5289_);
lean_ctor_set(v_reuseFailAlloc_5324_, 2, v_a_5306_);
lean_ctor_set(v_reuseFailAlloc_5324_, 3, v_references_5294_);
lean_ctor_set(v_reuseFailAlloc_5324_, 4, v_decls_5295_);
v___x_5316_ = v_reuseFailAlloc_5324_;
goto v_reusejp_5315_;
}
v_reusejp_5315_:
{
lean_object* v___x_5317_; lean_object* v___x_5319_; 
v___x_5317_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_5292_, v___x_5316_, v_ileans_5310_);
if (v_isShared_5314_ == 0)
{
lean_ctor_set(v___x_5313_, 0, v___x_5317_);
v___x_5319_ = v___x_5313_;
goto v_reusejp_5318_;
}
else
{
lean_object* v_reuseFailAlloc_5323_; 
v_reuseFailAlloc_5323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5323_, 0, v___x_5317_);
lean_ctor_set(v_reuseFailAlloc_5323_, 1, v_workers_5311_);
v___x_5319_ = v_reuseFailAlloc_5323_;
goto v_reusejp_5318_;
}
v_reusejp_5318_:
{
lean_object* v___x_5321_; 
if (v_isShared_5309_ == 0)
{
lean_ctor_set(v___x_5308_, 0, v___x_5319_);
v___x_5321_ = v___x_5308_;
goto v_reusejp_5320_;
}
else
{
lean_object* v_reuseFailAlloc_5322_; 
v_reuseFailAlloc_5322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5322_, 0, v___x_5319_);
v___x_5321_ = v_reuseFailAlloc_5322_;
goto v_reusejp_5320_;
}
v_reusejp_5320_:
{
return v___x_5321_;
}
}
}
}
}
}
else
{
lean_object* v_a_5327_; lean_object* v___x_5329_; uint8_t v_isShared_5330_; uint8_t v_isSharedCheck_5334_; 
lean_dec(v_val_5304_);
lean_del_object(v___x_5297_);
lean_dec(v_decls_5295_);
lean_dec(v_references_5294_);
lean_dec(v_module_5292_);
lean_dec_ref(v_path_5289_);
lean_dec_ref(v_self_5288_);
v_a_5327_ = lean_ctor_get(v___x_5305_, 0);
v_isSharedCheck_5334_ = !lean_is_exclusive(v___x_5305_);
if (v_isSharedCheck_5334_ == 0)
{
v___x_5329_ = v___x_5305_;
v_isShared_5330_ = v_isSharedCheck_5334_;
goto v_resetjp_5328_;
}
else
{
lean_inc(v_a_5327_);
lean_dec(v___x_5305_);
v___x_5329_ = lean_box(0);
v_isShared_5330_ = v_isSharedCheck_5334_;
goto v_resetjp_5328_;
}
v_resetjp_5328_:
{
lean_object* v___x_5332_; 
if (v_isShared_5330_ == 0)
{
v___x_5332_ = v___x_5329_;
goto v_reusejp_5331_;
}
else
{
lean_object* v_reuseFailAlloc_5333_; 
v_reuseFailAlloc_5333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5333_, 0, v_a_5327_);
v___x_5332_ = v_reuseFailAlloc_5333_;
goto v_reusejp_5331_;
}
v_reusejp_5331_:
{
return v___x_5332_;
}
}
}
}
else
{
lean_object* v___x_5336_; 
lean_dec(v_a_5300_);
lean_del_object(v___x_5297_);
lean_dec(v_decls_5295_);
lean_dec(v_references_5294_);
lean_dec_ref(v_directImports_5293_);
lean_dec(v_module_5292_);
lean_dec_ref(v_path_5289_);
if (v_isShared_5303_ == 0)
{
lean_ctor_set(v___x_5302_, 0, v_self_5288_);
v___x_5336_ = v___x_5302_;
goto v_reusejp_5335_;
}
else
{
lean_object* v_reuseFailAlloc_5337_; 
v_reuseFailAlloc_5337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5337_, 0, v_self_5288_);
v___x_5336_ = v_reuseFailAlloc_5337_;
goto v_reusejp_5335_;
}
v_reusejp_5335_:
{
return v___x_5336_;
}
}
}
}
else
{
lean_object* v_a_5339_; lean_object* v___x_5341_; uint8_t v_isShared_5342_; uint8_t v_isSharedCheck_5346_; 
lean_del_object(v___x_5297_);
lean_dec(v_decls_5295_);
lean_dec(v_references_5294_);
lean_dec_ref(v_directImports_5293_);
lean_dec(v_module_5292_);
lean_dec_ref(v_path_5289_);
lean_dec_ref(v_self_5288_);
v_a_5339_ = lean_ctor_get(v___x_5299_, 0);
v_isSharedCheck_5346_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5346_ == 0)
{
v___x_5341_ = v___x_5299_;
v_isShared_5342_ = v_isSharedCheck_5346_;
goto v_resetjp_5340_;
}
else
{
lean_inc(v_a_5339_);
lean_dec(v___x_5299_);
v___x_5341_ = lean_box(0);
v_isShared_5342_ = v_isSharedCheck_5346_;
goto v_resetjp_5340_;
}
v_resetjp_5340_:
{
lean_object* v___x_5344_; 
if (v_isShared_5342_ == 0)
{
v___x_5344_ = v___x_5341_;
goto v_reusejp_5343_;
}
else
{
lean_object* v_reuseFailAlloc_5345_; 
v_reuseFailAlloc_5345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5345_, 0, v_a_5339_);
v___x_5344_ = v_reuseFailAlloc_5345_;
goto v_reusejp_5343_;
}
v_reusejp_5343_:
{
return v___x_5344_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_5349_, lean_object* v_path_5350_, lean_object* v_ilean_5351_, lean_object* v_a_5352_){
_start:
{
lean_object* v_res_5353_; 
v_res_5353_ = l_Lean_Server_References_addIlean(v_self_5349_, v_path_5350_, v_ilean_5351_);
return v_res_5353_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_5354_, lean_object* v_t_5355_){
_start:
{
if (!lean_is_scalar(v_t_5355_))
{
lean_object* v_v_5356_; lean_object* v_k_5357_; lean_object* v_l_5358_; lean_object* v_r_5359_; lean_object* v_ileanPath_5360_; uint8_t v___x_5361_; 
v_v_5356_ = lean_ctor_get(v_t_5355_, 2);
lean_inc(v_v_5356_);
v_k_5357_ = lean_ctor_get(v_t_5355_, 1);
lean_inc(v_k_5357_);
v_l_5358_ = lean_ctor_get(v_t_5355_, 3);
lean_inc(v_l_5358_);
v_r_5359_ = lean_ctor_get(v_t_5355_, 4);
lean_inc(v_r_5359_);
lean_dec_ref_known(v_t_5355_, 5);
v_ileanPath_5360_ = lean_ctor_get(v_v_5356_, 1);
v___x_5361_ = lean_string_dec_eq(v_ileanPath_5360_, v_path_5354_);
if (v___x_5361_ == 0)
{
lean_object* v_impl_5362_; lean_object* v_impl_5363_; lean_object* v___x_5364_; 
lean_dec(v_k_5357_);
lean_dec(v_v_5356_);
v_impl_5362_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5354_, v_l_5358_);
v_impl_5363_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5354_, v_r_5359_);
v___x_5364_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_5362_, v_impl_5363_);
return v___x_5364_;
}
else
{
lean_object* v_impl_5365_; lean_object* v_impl_5366_; lean_object* v___x_5367_; 
v_impl_5365_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5354_, v_l_5358_);
v_impl_5366_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5354_, v_r_5359_);
v___x_5367_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_5357_, v_v_5356_, v_impl_5365_, v_impl_5366_);
return v___x_5367_;
}
}
else
{
return v_t_5355_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_5368_, lean_object* v_t_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5368_, v_t_5369_);
lean_dec_ref(v_path_5368_);
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_5371_, lean_object* v_t_5372_){
_start:
{
if (!lean_is_scalar(v_t_5372_))
{
lean_object* v_k_5373_; lean_object* v_v_5374_; lean_object* v_l_5375_; lean_object* v_r_5376_; lean_object* v___x_5378_; uint8_t v_isShared_5379_; uint8_t v_isSharedCheck_6030_; 
v_k_5373_ = lean_ctor_get(v_t_5372_, 1);
v_v_5374_ = lean_ctor_get(v_t_5372_, 2);
v_l_5375_ = lean_ctor_get(v_t_5372_, 3);
v_r_5376_ = lean_ctor_get(v_t_5372_, 4);
v_isSharedCheck_6030_ = !lean_is_exclusive(v_t_5372_);
if (v_isSharedCheck_6030_ == 0)
{
lean_object* v_unused_6031_; 
v_unused_6031_ = lean_ctor_get(v_t_5372_, 0);
lean_dec(v_unused_6031_);
v___x_5378_ = v_t_5372_;
v_isShared_5379_ = v_isSharedCheck_6030_;
goto v_resetjp_5377_;
}
else
{
lean_inc(v_r_5376_);
lean_inc(v_l_5375_);
lean_inc(v_v_5374_);
lean_inc(v_k_5373_);
lean_dec(v_t_5372_);
v___x_5378_ = lean_box(0);
v_isShared_5379_ = v_isSharedCheck_6030_;
goto v_resetjp_5377_;
}
v_resetjp_5377_:
{
uint8_t v___x_5380_; 
v___x_5380_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5371_, v_k_5373_);
switch(v___x_5380_)
{
case 0:
{
lean_object* v_impl_5381_; lean_object* v___x_5382_; 
v_impl_5381_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5371_, v_l_5375_);
v___x_5382_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5381_))
{
if (!lean_is_scalar(v_r_5376_))
{
lean_object* v_size_5383_; lean_object* v_size_5384_; lean_object* v_k_5385_; lean_object* v_v_5386_; lean_object* v_l_5387_; lean_object* v_r_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; uint8_t v___x_5391_; 
v_size_5383_ = lean_ctor_get(v_impl_5381_, 0);
v_size_5384_ = lean_ctor_get(v_r_5376_, 0);
v_k_5385_ = lean_ctor_get(v_r_5376_, 1);
v_v_5386_ = lean_ctor_get(v_r_5376_, 2);
v_l_5387_ = lean_ctor_get(v_r_5376_, 3);
lean_inc(v_l_5387_);
v_r_5388_ = lean_ctor_get(v_r_5376_, 4);
v___x_5389_ = lean_unsigned_to_nat(3u);
v___x_5390_ = lean_nat_mul(v___x_5389_, v_size_5383_);
v___x_5391_ = lean_nat_dec_lt(v___x_5390_, v_size_5384_);
lean_dec(v___x_5390_);
if (v___x_5391_ == 0)
{
lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5395_; 
lean_dec(v_l_5387_);
v___x_5392_ = lean_nat_add(v___x_5382_, v_size_5383_);
v___x_5393_ = lean_nat_add(v___x_5392_, v_size_5384_);
lean_dec(v___x_5392_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 3, v_impl_5381_);
lean_ctor_set(v___x_5378_, 0, v___x_5393_);
v___x_5395_ = v___x_5378_;
goto v_reusejp_5394_;
}
else
{
lean_object* v_reuseFailAlloc_5396_; 
v_reuseFailAlloc_5396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5396_, 0, v___x_5393_);
lean_ctor_set(v_reuseFailAlloc_5396_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5396_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5396_, 3, v_impl_5381_);
lean_ctor_set(v_reuseFailAlloc_5396_, 4, v_r_5376_);
v___x_5395_ = v_reuseFailAlloc_5396_;
goto v_reusejp_5394_;
}
v_reusejp_5394_:
{
return v___x_5395_;
}
}
else
{
lean_object* v___x_5398_; uint8_t v_isShared_5399_; uint8_t v_isSharedCheck_5460_; 
lean_inc(v_r_5388_);
lean_inc(v_v_5386_);
lean_inc(v_k_5385_);
lean_inc(v_size_5384_);
v_isSharedCheck_5460_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5460_ == 0)
{
lean_object* v_unused_5461_; lean_object* v_unused_5462_; lean_object* v_unused_5463_; lean_object* v_unused_5464_; lean_object* v_unused_5465_; 
v_unused_5461_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5461_);
v_unused_5462_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5462_);
v_unused_5463_ = lean_ctor_get(v_r_5376_, 2);
lean_dec(v_unused_5463_);
v_unused_5464_ = lean_ctor_get(v_r_5376_, 1);
lean_dec(v_unused_5464_);
v_unused_5465_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5465_);
v___x_5398_ = v_r_5376_;
v_isShared_5399_ = v_isSharedCheck_5460_;
goto v_resetjp_5397_;
}
else
{
lean_dec(v_r_5376_);
v___x_5398_ = lean_box(0);
v_isShared_5399_ = v_isSharedCheck_5460_;
goto v_resetjp_5397_;
}
v_resetjp_5397_:
{
lean_object* v_size_5400_; lean_object* v_k_5401_; lean_object* v_v_5402_; lean_object* v_l_5403_; lean_object* v_r_5404_; lean_object* v_size_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; uint8_t v___x_5408_; 
v_size_5400_ = lean_ctor_get(v_l_5387_, 0);
v_k_5401_ = lean_ctor_get(v_l_5387_, 1);
v_v_5402_ = lean_ctor_get(v_l_5387_, 2);
v_l_5403_ = lean_ctor_get(v_l_5387_, 3);
v_r_5404_ = lean_ctor_get(v_l_5387_, 4);
v_size_5405_ = lean_ctor_get(v_r_5388_, 0);
v___x_5406_ = lean_unsigned_to_nat(2u);
v___x_5407_ = lean_nat_mul(v___x_5406_, v_size_5405_);
v___x_5408_ = lean_nat_dec_lt(v_size_5400_, v___x_5407_);
lean_dec(v___x_5407_);
if (v___x_5408_ == 0)
{
lean_object* v___x_5410_; uint8_t v_isShared_5411_; uint8_t v_isSharedCheck_5436_; 
lean_inc(v_r_5404_);
lean_inc(v_l_5403_);
lean_inc(v_v_5402_);
lean_inc(v_k_5401_);
v_isSharedCheck_5436_ = !lean_is_exclusive(v_l_5387_);
if (v_isSharedCheck_5436_ == 0)
{
lean_object* v_unused_5437_; lean_object* v_unused_5438_; lean_object* v_unused_5439_; lean_object* v_unused_5440_; lean_object* v_unused_5441_; 
v_unused_5437_ = lean_ctor_get(v_l_5387_, 4);
lean_dec(v_unused_5437_);
v_unused_5438_ = lean_ctor_get(v_l_5387_, 3);
lean_dec(v_unused_5438_);
v_unused_5439_ = lean_ctor_get(v_l_5387_, 2);
lean_dec(v_unused_5439_);
v_unused_5440_ = lean_ctor_get(v_l_5387_, 1);
lean_dec(v_unused_5440_);
v_unused_5441_ = lean_ctor_get(v_l_5387_, 0);
lean_dec(v_unused_5441_);
v___x_5410_ = v_l_5387_;
v_isShared_5411_ = v_isSharedCheck_5436_;
goto v_resetjp_5409_;
}
else
{
lean_dec(v_l_5387_);
v___x_5410_ = lean_box(0);
v_isShared_5411_ = v_isSharedCheck_5436_;
goto v_resetjp_5409_;
}
v_resetjp_5409_:
{
lean_object* v___x_5412_; lean_object* v___x_5413_; lean_object* v___y_5415_; lean_object* v___y_5416_; lean_object* v___y_5417_; lean_object* v___y_5426_; 
v___x_5412_ = lean_nat_add(v___x_5382_, v_size_5383_);
v___x_5413_ = lean_nat_add(v___x_5412_, v_size_5384_);
lean_dec(v_size_5384_);
if (!lean_is_scalar(v_l_5403_))
{
lean_object* v_size_5434_; 
v_size_5434_ = lean_ctor_get(v_l_5403_, 0);
lean_inc(v_size_5434_);
v___y_5426_ = v_size_5434_;
goto v___jp_5425_;
}
else
{
lean_object* v___x_5435_; 
v___x_5435_ = lean_unsigned_to_nat(0u);
v___y_5426_ = v___x_5435_;
goto v___jp_5425_;
}
v___jp_5414_:
{
lean_object* v___x_5418_; lean_object* v___x_5420_; 
v___x_5418_ = lean_nat_add(v___y_5416_, v___y_5417_);
lean_dec(v___y_5417_);
lean_dec(v___y_5416_);
if (v_isShared_5411_ == 0)
{
lean_ctor_set(v___x_5410_, 4, v_r_5388_);
lean_ctor_set(v___x_5410_, 3, v_r_5404_);
lean_ctor_set(v___x_5410_, 2, v_v_5386_);
lean_ctor_set(v___x_5410_, 1, v_k_5385_);
lean_ctor_set(v___x_5410_, 0, v___x_5418_);
v___x_5420_ = v___x_5410_;
goto v_reusejp_5419_;
}
else
{
lean_object* v_reuseFailAlloc_5424_; 
v_reuseFailAlloc_5424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5424_, 0, v___x_5418_);
lean_ctor_set(v_reuseFailAlloc_5424_, 1, v_k_5385_);
lean_ctor_set(v_reuseFailAlloc_5424_, 2, v_v_5386_);
lean_ctor_set(v_reuseFailAlloc_5424_, 3, v_r_5404_);
lean_ctor_set(v_reuseFailAlloc_5424_, 4, v_r_5388_);
v___x_5420_ = v_reuseFailAlloc_5424_;
goto v_reusejp_5419_;
}
v_reusejp_5419_:
{
lean_object* v___x_5422_; 
if (v_isShared_5399_ == 0)
{
lean_ctor_set(v___x_5398_, 4, v___x_5420_);
lean_ctor_set(v___x_5398_, 3, v___y_5415_);
lean_ctor_set(v___x_5398_, 2, v_v_5402_);
lean_ctor_set(v___x_5398_, 1, v_k_5401_);
lean_ctor_set(v___x_5398_, 0, v___x_5413_);
v___x_5422_ = v___x_5398_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v___x_5413_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v_k_5401_);
lean_ctor_set(v_reuseFailAlloc_5423_, 2, v_v_5402_);
lean_ctor_set(v_reuseFailAlloc_5423_, 3, v___y_5415_);
lean_ctor_set(v_reuseFailAlloc_5423_, 4, v___x_5420_);
v___x_5422_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
return v___x_5422_;
}
}
}
v___jp_5425_:
{
lean_object* v___x_5427_; lean_object* v___x_5429_; 
v___x_5427_ = lean_nat_add(v___x_5412_, v___y_5426_);
lean_dec(v___y_5426_);
lean_dec(v___x_5412_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_l_5403_);
lean_ctor_set(v___x_5378_, 3, v_impl_5381_);
lean_ctor_set(v___x_5378_, 0, v___x_5427_);
v___x_5429_ = v___x_5378_;
goto v_reusejp_5428_;
}
else
{
lean_object* v_reuseFailAlloc_5433_; 
v_reuseFailAlloc_5433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5433_, 0, v___x_5427_);
lean_ctor_set(v_reuseFailAlloc_5433_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5433_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5433_, 3, v_impl_5381_);
lean_ctor_set(v_reuseFailAlloc_5433_, 4, v_l_5403_);
v___x_5429_ = v_reuseFailAlloc_5433_;
goto v_reusejp_5428_;
}
v_reusejp_5428_:
{
lean_object* v___x_5430_; 
v___x_5430_ = lean_nat_add(v___x_5382_, v_size_5405_);
if (!lean_is_scalar(v_r_5404_))
{
lean_object* v_size_5431_; 
v_size_5431_ = lean_ctor_get(v_r_5404_, 0);
lean_inc(v_size_5431_);
v___y_5415_ = v___x_5429_;
v___y_5416_ = v___x_5430_;
v___y_5417_ = v_size_5431_;
goto v___jp_5414_;
}
else
{
lean_object* v___x_5432_; 
v___x_5432_ = lean_unsigned_to_nat(0u);
v___y_5415_ = v___x_5429_;
v___y_5416_ = v___x_5430_;
v___y_5417_ = v___x_5432_;
goto v___jp_5414_;
}
}
}
}
}
else
{
lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5446_; 
lean_del_object(v___x_5378_);
v___x_5442_ = lean_nat_add(v___x_5382_, v_size_5383_);
v___x_5443_ = lean_nat_add(v___x_5442_, v_size_5384_);
lean_dec(v_size_5384_);
v___x_5444_ = lean_nat_add(v___x_5442_, v_size_5400_);
lean_dec(v___x_5442_);
lean_inc_ref(v_impl_5381_);
if (v_isShared_5399_ == 0)
{
lean_ctor_set(v___x_5398_, 4, v_l_5387_);
lean_ctor_set(v___x_5398_, 3, v_impl_5381_);
lean_ctor_set(v___x_5398_, 2, v_v_5374_);
lean_ctor_set(v___x_5398_, 1, v_k_5373_);
lean_ctor_set(v___x_5398_, 0, v___x_5444_);
v___x_5446_ = v___x_5398_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5459_; 
v_reuseFailAlloc_5459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5459_, 0, v___x_5444_);
lean_ctor_set(v_reuseFailAlloc_5459_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5459_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5459_, 3, v_impl_5381_);
lean_ctor_set(v_reuseFailAlloc_5459_, 4, v_l_5387_);
v___x_5446_ = v_reuseFailAlloc_5459_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
lean_object* v___x_5448_; uint8_t v_isShared_5449_; uint8_t v_isSharedCheck_5453_; 
v_isSharedCheck_5453_ = !lean_is_exclusive(v_impl_5381_);
if (v_isSharedCheck_5453_ == 0)
{
lean_object* v_unused_5454_; lean_object* v_unused_5455_; lean_object* v_unused_5456_; lean_object* v_unused_5457_; lean_object* v_unused_5458_; 
v_unused_5454_ = lean_ctor_get(v_impl_5381_, 4);
lean_dec(v_unused_5454_);
v_unused_5455_ = lean_ctor_get(v_impl_5381_, 3);
lean_dec(v_unused_5455_);
v_unused_5456_ = lean_ctor_get(v_impl_5381_, 2);
lean_dec(v_unused_5456_);
v_unused_5457_ = lean_ctor_get(v_impl_5381_, 1);
lean_dec(v_unused_5457_);
v_unused_5458_ = lean_ctor_get(v_impl_5381_, 0);
lean_dec(v_unused_5458_);
v___x_5448_ = v_impl_5381_;
v_isShared_5449_ = v_isSharedCheck_5453_;
goto v_resetjp_5447_;
}
else
{
lean_dec(v_impl_5381_);
v___x_5448_ = lean_box(0);
v_isShared_5449_ = v_isSharedCheck_5453_;
goto v_resetjp_5447_;
}
v_resetjp_5447_:
{
lean_object* v___x_5451_; 
if (v_isShared_5449_ == 0)
{
lean_ctor_set(v___x_5448_, 4, v_r_5388_);
lean_ctor_set(v___x_5448_, 3, v___x_5446_);
lean_ctor_set(v___x_5448_, 2, v_v_5386_);
lean_ctor_set(v___x_5448_, 1, v_k_5385_);
lean_ctor_set(v___x_5448_, 0, v___x_5443_);
v___x_5451_ = v___x_5448_;
goto v_reusejp_5450_;
}
else
{
lean_object* v_reuseFailAlloc_5452_; 
v_reuseFailAlloc_5452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5452_, 0, v___x_5443_);
lean_ctor_set(v_reuseFailAlloc_5452_, 1, v_k_5385_);
lean_ctor_set(v_reuseFailAlloc_5452_, 2, v_v_5386_);
lean_ctor_set(v_reuseFailAlloc_5452_, 3, v___x_5446_);
lean_ctor_set(v_reuseFailAlloc_5452_, 4, v_r_5388_);
v___x_5451_ = v_reuseFailAlloc_5452_;
goto v_reusejp_5450_;
}
v_reusejp_5450_:
{
return v___x_5451_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5466_; lean_object* v___x_5467_; lean_object* v___x_5469_; 
v_size_5466_ = lean_ctor_get(v_impl_5381_, 0);
v___x_5467_ = lean_nat_add(v___x_5382_, v_size_5466_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 3, v_impl_5381_);
lean_ctor_set(v___x_5378_, 0, v___x_5467_);
v___x_5469_ = v___x_5378_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v___x_5467_);
lean_ctor_set(v_reuseFailAlloc_5470_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5470_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5470_, 3, v_impl_5381_);
lean_ctor_set(v_reuseFailAlloc_5470_, 4, v_r_5376_);
v___x_5469_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
return v___x_5469_;
}
}
}
else
{
if (!lean_is_scalar(v_r_5376_))
{
lean_object* v_l_5471_; 
v_l_5471_ = lean_ctor_get(v_r_5376_, 3);
lean_inc(v_l_5471_);
if (!lean_is_scalar(v_l_5471_))
{
lean_object* v_r_5472_; 
v_r_5472_ = lean_ctor_get(v_r_5376_, 4);
lean_inc(v_r_5472_);
if (!lean_is_scalar(v_r_5472_))
{
lean_object* v_size_5473_; lean_object* v_k_5474_; lean_object* v_v_5475_; lean_object* v___x_5477_; uint8_t v_isShared_5478_; uint8_t v_isSharedCheck_5488_; 
v_size_5473_ = lean_ctor_get(v_r_5376_, 0);
v_k_5474_ = lean_ctor_get(v_r_5376_, 1);
v_v_5475_ = lean_ctor_get(v_r_5376_, 2);
v_isSharedCheck_5488_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5488_ == 0)
{
lean_object* v_unused_5489_; lean_object* v_unused_5490_; 
v_unused_5489_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5489_);
v_unused_5490_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5490_);
v___x_5477_ = v_r_5376_;
v_isShared_5478_ = v_isSharedCheck_5488_;
goto v_resetjp_5476_;
}
else
{
lean_inc(v_v_5475_);
lean_inc(v_k_5474_);
lean_inc(v_size_5473_);
lean_dec(v_r_5376_);
v___x_5477_ = lean_box(0);
v_isShared_5478_ = v_isSharedCheck_5488_;
goto v_resetjp_5476_;
}
v_resetjp_5476_:
{
lean_object* v_size_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5483_; 
v_size_5479_ = lean_ctor_get(v_l_5471_, 0);
v___x_5480_ = lean_nat_add(v___x_5382_, v_size_5473_);
lean_dec(v_size_5473_);
v___x_5481_ = lean_nat_add(v___x_5382_, v_size_5479_);
if (v_isShared_5478_ == 0)
{
lean_ctor_set(v___x_5477_, 4, v_l_5471_);
lean_ctor_set(v___x_5477_, 3, v_impl_5381_);
lean_ctor_set(v___x_5477_, 2, v_v_5374_);
lean_ctor_set(v___x_5477_, 1, v_k_5373_);
lean_ctor_set(v___x_5477_, 0, v___x_5481_);
v___x_5483_ = v___x_5477_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5487_; 
v_reuseFailAlloc_5487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5487_, 0, v___x_5481_);
lean_ctor_set(v_reuseFailAlloc_5487_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5487_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5487_, 3, v_impl_5381_);
lean_ctor_set(v_reuseFailAlloc_5487_, 4, v_l_5471_);
v___x_5483_ = v_reuseFailAlloc_5487_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
lean_object* v___x_5485_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_r_5472_);
lean_ctor_set(v___x_5378_, 3, v___x_5483_);
lean_ctor_set(v___x_5378_, 2, v_v_5475_);
lean_ctor_set(v___x_5378_, 1, v_k_5474_);
lean_ctor_set(v___x_5378_, 0, v___x_5480_);
v___x_5485_ = v___x_5378_;
goto v_reusejp_5484_;
}
else
{
lean_object* v_reuseFailAlloc_5486_; 
v_reuseFailAlloc_5486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5486_, 0, v___x_5480_);
lean_ctor_set(v_reuseFailAlloc_5486_, 1, v_k_5474_);
lean_ctor_set(v_reuseFailAlloc_5486_, 2, v_v_5475_);
lean_ctor_set(v_reuseFailAlloc_5486_, 3, v___x_5483_);
lean_ctor_set(v_reuseFailAlloc_5486_, 4, v_r_5472_);
v___x_5485_ = v_reuseFailAlloc_5486_;
goto v_reusejp_5484_;
}
v_reusejp_5484_:
{
return v___x_5485_;
}
}
}
}
else
{
lean_object* v_k_5491_; lean_object* v_v_5492_; lean_object* v___x_5494_; uint8_t v_isShared_5495_; uint8_t v_isSharedCheck_5515_; 
v_k_5491_ = lean_ctor_get(v_r_5376_, 1);
v_v_5492_ = lean_ctor_get(v_r_5376_, 2);
v_isSharedCheck_5515_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5515_ == 0)
{
lean_object* v_unused_5516_; lean_object* v_unused_5517_; lean_object* v_unused_5518_; 
v_unused_5516_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5516_);
v_unused_5517_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5517_);
v_unused_5518_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5518_);
v___x_5494_ = v_r_5376_;
v_isShared_5495_ = v_isSharedCheck_5515_;
goto v_resetjp_5493_;
}
else
{
lean_inc(v_v_5492_);
lean_inc(v_k_5491_);
lean_dec(v_r_5376_);
v___x_5494_ = lean_box(0);
v_isShared_5495_ = v_isSharedCheck_5515_;
goto v_resetjp_5493_;
}
v_resetjp_5493_:
{
lean_object* v_k_5496_; lean_object* v_v_5497_; lean_object* v___x_5499_; uint8_t v_isShared_5500_; uint8_t v_isSharedCheck_5511_; 
v_k_5496_ = lean_ctor_get(v_l_5471_, 1);
v_v_5497_ = lean_ctor_get(v_l_5471_, 2);
v_isSharedCheck_5511_ = !lean_is_exclusive(v_l_5471_);
if (v_isSharedCheck_5511_ == 0)
{
lean_object* v_unused_5512_; lean_object* v_unused_5513_; lean_object* v_unused_5514_; 
v_unused_5512_ = lean_ctor_get(v_l_5471_, 4);
lean_dec(v_unused_5512_);
v_unused_5513_ = lean_ctor_get(v_l_5471_, 3);
lean_dec(v_unused_5513_);
v_unused_5514_ = lean_ctor_get(v_l_5471_, 0);
lean_dec(v_unused_5514_);
v___x_5499_ = v_l_5471_;
v_isShared_5500_ = v_isSharedCheck_5511_;
goto v_resetjp_5498_;
}
else
{
lean_inc(v_v_5497_);
lean_inc(v_k_5496_);
lean_dec(v_l_5471_);
v___x_5499_ = lean_box(0);
v_isShared_5500_ = v_isSharedCheck_5511_;
goto v_resetjp_5498_;
}
v_resetjp_5498_:
{
lean_object* v___x_5501_; lean_object* v___x_5503_; 
v___x_5501_ = lean_unsigned_to_nat(3u);
if (v_isShared_5500_ == 0)
{
lean_ctor_set(v___x_5499_, 4, v_r_5472_);
lean_ctor_set(v___x_5499_, 3, v_r_5472_);
lean_ctor_set(v___x_5499_, 2, v_v_5374_);
lean_ctor_set(v___x_5499_, 1, v_k_5373_);
lean_ctor_set(v___x_5499_, 0, v___x_5382_);
v___x_5503_ = v___x_5499_;
goto v_reusejp_5502_;
}
else
{
lean_object* v_reuseFailAlloc_5510_; 
v_reuseFailAlloc_5510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5510_, 0, v___x_5382_);
lean_ctor_set(v_reuseFailAlloc_5510_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5510_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5510_, 3, v_r_5472_);
lean_ctor_set(v_reuseFailAlloc_5510_, 4, v_r_5472_);
v___x_5503_ = v_reuseFailAlloc_5510_;
goto v_reusejp_5502_;
}
v_reusejp_5502_:
{
lean_object* v___x_5505_; 
if (v_isShared_5495_ == 0)
{
lean_ctor_set(v___x_5494_, 3, v_r_5472_);
lean_ctor_set(v___x_5494_, 0, v___x_5382_);
v___x_5505_ = v___x_5494_;
goto v_reusejp_5504_;
}
else
{
lean_object* v_reuseFailAlloc_5509_; 
v_reuseFailAlloc_5509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5509_, 0, v___x_5382_);
lean_ctor_set(v_reuseFailAlloc_5509_, 1, v_k_5491_);
lean_ctor_set(v_reuseFailAlloc_5509_, 2, v_v_5492_);
lean_ctor_set(v_reuseFailAlloc_5509_, 3, v_r_5472_);
lean_ctor_set(v_reuseFailAlloc_5509_, 4, v_r_5472_);
v___x_5505_ = v_reuseFailAlloc_5509_;
goto v_reusejp_5504_;
}
v_reusejp_5504_:
{
lean_object* v___x_5507_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v___x_5505_);
lean_ctor_set(v___x_5378_, 3, v___x_5503_);
lean_ctor_set(v___x_5378_, 2, v_v_5497_);
lean_ctor_set(v___x_5378_, 1, v_k_5496_);
lean_ctor_set(v___x_5378_, 0, v___x_5501_);
v___x_5507_ = v___x_5378_;
goto v_reusejp_5506_;
}
else
{
lean_object* v_reuseFailAlloc_5508_; 
v_reuseFailAlloc_5508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5508_, 0, v___x_5501_);
lean_ctor_set(v_reuseFailAlloc_5508_, 1, v_k_5496_);
lean_ctor_set(v_reuseFailAlloc_5508_, 2, v_v_5497_);
lean_ctor_set(v_reuseFailAlloc_5508_, 3, v___x_5503_);
lean_ctor_set(v_reuseFailAlloc_5508_, 4, v___x_5505_);
v___x_5507_ = v_reuseFailAlloc_5508_;
goto v_reusejp_5506_;
}
v_reusejp_5506_:
{
return v___x_5507_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_5519_; 
v_r_5519_ = lean_ctor_get(v_r_5376_, 4);
lean_inc(v_r_5519_);
if (!lean_is_scalar(v_r_5519_))
{
lean_object* v_k_5520_; lean_object* v_v_5521_; lean_object* v___x_5523_; uint8_t v_isShared_5524_; uint8_t v_isSharedCheck_5532_; 
v_k_5520_ = lean_ctor_get(v_r_5376_, 1);
v_v_5521_ = lean_ctor_get(v_r_5376_, 2);
v_isSharedCheck_5532_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5532_ == 0)
{
lean_object* v_unused_5533_; lean_object* v_unused_5534_; lean_object* v_unused_5535_; 
v_unused_5533_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5533_);
v_unused_5534_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5534_);
v_unused_5535_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5535_);
v___x_5523_ = v_r_5376_;
v_isShared_5524_ = v_isSharedCheck_5532_;
goto v_resetjp_5522_;
}
else
{
lean_inc(v_v_5521_);
lean_inc(v_k_5520_);
lean_dec(v_r_5376_);
v___x_5523_ = lean_box(0);
v_isShared_5524_ = v_isSharedCheck_5532_;
goto v_resetjp_5522_;
}
v_resetjp_5522_:
{
lean_object* v___x_5525_; lean_object* v___x_5527_; 
v___x_5525_ = lean_unsigned_to_nat(3u);
if (v_isShared_5524_ == 0)
{
lean_ctor_set(v___x_5523_, 4, v_l_5471_);
lean_ctor_set(v___x_5523_, 2, v_v_5374_);
lean_ctor_set(v___x_5523_, 1, v_k_5373_);
lean_ctor_set(v___x_5523_, 0, v___x_5382_);
v___x_5527_ = v___x_5523_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5531_; 
v_reuseFailAlloc_5531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5531_, 0, v___x_5382_);
lean_ctor_set(v_reuseFailAlloc_5531_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5531_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5531_, 3, v_l_5471_);
lean_ctor_set(v_reuseFailAlloc_5531_, 4, v_l_5471_);
v___x_5527_ = v_reuseFailAlloc_5531_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
lean_object* v___x_5529_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_r_5519_);
lean_ctor_set(v___x_5378_, 3, v___x_5527_);
lean_ctor_set(v___x_5378_, 2, v_v_5521_);
lean_ctor_set(v___x_5378_, 1, v_k_5520_);
lean_ctor_set(v___x_5378_, 0, v___x_5525_);
v___x_5529_ = v___x_5378_;
goto v_reusejp_5528_;
}
else
{
lean_object* v_reuseFailAlloc_5530_; 
v_reuseFailAlloc_5530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5530_, 0, v___x_5525_);
lean_ctor_set(v_reuseFailAlloc_5530_, 1, v_k_5520_);
lean_ctor_set(v_reuseFailAlloc_5530_, 2, v_v_5521_);
lean_ctor_set(v_reuseFailAlloc_5530_, 3, v___x_5527_);
lean_ctor_set(v_reuseFailAlloc_5530_, 4, v_r_5519_);
v___x_5529_ = v_reuseFailAlloc_5530_;
goto v_reusejp_5528_;
}
v_reusejp_5528_:
{
return v___x_5529_;
}
}
}
}
else
{
lean_object* v_size_5536_; lean_object* v_k_5537_; lean_object* v_v_5538_; lean_object* v___x_5540_; uint8_t v_isShared_5541_; uint8_t v_isSharedCheck_5549_; 
v_size_5536_ = lean_ctor_get(v_r_5376_, 0);
v_k_5537_ = lean_ctor_get(v_r_5376_, 1);
v_v_5538_ = lean_ctor_get(v_r_5376_, 2);
v_isSharedCheck_5549_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5549_ == 0)
{
lean_object* v_unused_5550_; lean_object* v_unused_5551_; 
v_unused_5550_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5550_);
v_unused_5551_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5551_);
v___x_5540_ = v_r_5376_;
v_isShared_5541_ = v_isSharedCheck_5549_;
goto v_resetjp_5539_;
}
else
{
lean_inc(v_v_5538_);
lean_inc(v_k_5537_);
lean_inc(v_size_5536_);
lean_dec(v_r_5376_);
v___x_5540_ = lean_box(0);
v_isShared_5541_ = v_isSharedCheck_5549_;
goto v_resetjp_5539_;
}
v_resetjp_5539_:
{
lean_object* v___x_5543_; 
if (v_isShared_5541_ == 0)
{
lean_ctor_set(v___x_5540_, 3, v_r_5519_);
v___x_5543_ = v___x_5540_;
goto v_reusejp_5542_;
}
else
{
lean_object* v_reuseFailAlloc_5548_; 
v_reuseFailAlloc_5548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5548_, 0, v_size_5536_);
lean_ctor_set(v_reuseFailAlloc_5548_, 1, v_k_5537_);
lean_ctor_set(v_reuseFailAlloc_5548_, 2, v_v_5538_);
lean_ctor_set(v_reuseFailAlloc_5548_, 3, v_r_5519_);
lean_ctor_set(v_reuseFailAlloc_5548_, 4, v_r_5519_);
v___x_5543_ = v_reuseFailAlloc_5548_;
goto v_reusejp_5542_;
}
v_reusejp_5542_:
{
lean_object* v___x_5544_; lean_object* v___x_5546_; 
v___x_5544_ = lean_unsigned_to_nat(2u);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v___x_5543_);
lean_ctor_set(v___x_5378_, 3, v_r_5519_);
lean_ctor_set(v___x_5378_, 0, v___x_5544_);
v___x_5546_ = v___x_5378_;
goto v_reusejp_5545_;
}
else
{
lean_object* v_reuseFailAlloc_5547_; 
v_reuseFailAlloc_5547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5547_, 0, v___x_5544_);
lean_ctor_set(v_reuseFailAlloc_5547_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5547_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5547_, 3, v_r_5519_);
lean_ctor_set(v_reuseFailAlloc_5547_, 4, v___x_5543_);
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
}
else
{
lean_object* v___x_5553_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 3, v_r_5376_);
lean_ctor_set(v___x_5378_, 0, v___x_5382_);
v___x_5553_ = v___x_5378_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5554_; 
v_reuseFailAlloc_5554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5554_, 0, v___x_5382_);
lean_ctor_set(v_reuseFailAlloc_5554_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5554_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5554_, 3, v_r_5376_);
lean_ctor_set(v_reuseFailAlloc_5554_, 4, v_r_5376_);
v___x_5553_ = v_reuseFailAlloc_5554_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
return v___x_5553_;
}
}
}
}
case 1:
{
lean_del_object(v___x_5378_);
lean_dec(v_v_5374_);
lean_dec(v_k_5373_);
if (!lean_is_scalar(v_l_5375_))
{
if (!lean_is_scalar(v_r_5376_))
{
lean_object* v_size_5555_; lean_object* v_k_5556_; lean_object* v_v_5557_; lean_object* v_l_5558_; lean_object* v_r_5559_; lean_object* v_size_5560_; lean_object* v_k_5561_; lean_object* v_v_5562_; lean_object* v_l_5563_; lean_object* v_r_5564_; lean_object* v___x_5565_; uint8_t v___x_5566_; 
v_size_5555_ = lean_ctor_get(v_l_5375_, 0);
v_k_5556_ = lean_ctor_get(v_l_5375_, 1);
v_v_5557_ = lean_ctor_get(v_l_5375_, 2);
v_l_5558_ = lean_ctor_get(v_l_5375_, 3);
v_r_5559_ = lean_ctor_get(v_l_5375_, 4);
lean_inc(v_r_5559_);
v_size_5560_ = lean_ctor_get(v_r_5376_, 0);
v_k_5561_ = lean_ctor_get(v_r_5376_, 1);
v_v_5562_ = lean_ctor_get(v_r_5376_, 2);
v_l_5563_ = lean_ctor_get(v_r_5376_, 3);
lean_inc(v_l_5563_);
v_r_5564_ = lean_ctor_get(v_r_5376_, 4);
v___x_5565_ = lean_unsigned_to_nat(1u);
v___x_5566_ = lean_nat_dec_lt(v_size_5555_, v_size_5560_);
if (v___x_5566_ == 0)
{
lean_object* v___x_5568_; uint8_t v_isShared_5569_; uint8_t v_isSharedCheck_5702_; 
lean_inc(v_l_5558_);
lean_inc(v_v_5557_);
lean_inc(v_k_5556_);
v_isSharedCheck_5702_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5702_ == 0)
{
lean_object* v_unused_5703_; lean_object* v_unused_5704_; lean_object* v_unused_5705_; lean_object* v_unused_5706_; lean_object* v_unused_5707_; 
v_unused_5703_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5703_);
v_unused_5704_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5704_);
v_unused_5705_ = lean_ctor_get(v_l_5375_, 2);
lean_dec(v_unused_5705_);
v_unused_5706_ = lean_ctor_get(v_l_5375_, 1);
lean_dec(v_unused_5706_);
v_unused_5707_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5707_);
v___x_5568_ = v_l_5375_;
v_isShared_5569_ = v_isSharedCheck_5702_;
goto v_resetjp_5567_;
}
else
{
lean_dec(v_l_5375_);
v___x_5568_ = lean_box(0);
v_isShared_5569_ = v_isSharedCheck_5702_;
goto v_resetjp_5567_;
}
v_resetjp_5567_:
{
lean_object* v___x_5570_; lean_object* v_tree_5571_; 
v___x_5570_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_5556_, v_v_5557_, v_l_5558_, v_r_5559_);
v_tree_5571_ = lean_ctor_get(v___x_5570_, 2);
if (!lean_is_scalar(v_tree_5571_))
{
lean_object* v_k_5572_; lean_object* v_v_5573_; lean_object* v_size_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; uint8_t v___x_5577_; 
lean_inc_ref(v_tree_5571_);
v_k_5572_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_k_5572_);
v_v_5573_ = lean_ctor_get(v___x_5570_, 1);
lean_inc(v_v_5573_);
lean_dec_ref(v___x_5570_);
v_size_5574_ = lean_ctor_get(v_tree_5571_, 0);
v___x_5575_ = lean_unsigned_to_nat(3u);
v___x_5576_ = lean_nat_mul(v___x_5575_, v_size_5574_);
v___x_5577_ = lean_nat_dec_lt(v___x_5576_, v_size_5560_);
lean_dec(v___x_5576_);
if (v___x_5577_ == 0)
{
lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5581_; 
lean_dec(v_l_5563_);
v___x_5578_ = lean_nat_add(v___x_5565_, v_size_5574_);
v___x_5579_ = lean_nat_add(v___x_5578_, v_size_5560_);
lean_dec(v___x_5578_);
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v_r_5376_);
lean_ctor_set(v___x_5568_, 3, v_tree_5571_);
lean_ctor_set(v___x_5568_, 2, v_v_5573_);
lean_ctor_set(v___x_5568_, 1, v_k_5572_);
lean_ctor_set(v___x_5568_, 0, v___x_5579_);
v___x_5581_ = v___x_5568_;
goto v_reusejp_5580_;
}
else
{
lean_object* v_reuseFailAlloc_5582_; 
v_reuseFailAlloc_5582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5582_, 0, v___x_5579_);
lean_ctor_set(v_reuseFailAlloc_5582_, 1, v_k_5572_);
lean_ctor_set(v_reuseFailAlloc_5582_, 2, v_v_5573_);
lean_ctor_set(v_reuseFailAlloc_5582_, 3, v_tree_5571_);
lean_ctor_set(v_reuseFailAlloc_5582_, 4, v_r_5376_);
v___x_5581_ = v_reuseFailAlloc_5582_;
goto v_reusejp_5580_;
}
v_reusejp_5580_:
{
return v___x_5581_;
}
}
else
{
lean_object* v___x_5584_; uint8_t v_isShared_5585_; uint8_t v_isSharedCheck_5637_; 
lean_inc(v_r_5564_);
lean_inc(v_v_5562_);
lean_inc(v_k_5561_);
lean_inc(v_size_5560_);
v_isSharedCheck_5637_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5637_ == 0)
{
lean_object* v_unused_5638_; lean_object* v_unused_5639_; lean_object* v_unused_5640_; lean_object* v_unused_5641_; lean_object* v_unused_5642_; 
v_unused_5638_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5638_);
v_unused_5639_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5639_);
v_unused_5640_ = lean_ctor_get(v_r_5376_, 2);
lean_dec(v_unused_5640_);
v_unused_5641_ = lean_ctor_get(v_r_5376_, 1);
lean_dec(v_unused_5641_);
v_unused_5642_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5642_);
v___x_5584_ = v_r_5376_;
v_isShared_5585_ = v_isSharedCheck_5637_;
goto v_resetjp_5583_;
}
else
{
lean_dec(v_r_5376_);
v___x_5584_ = lean_box(0);
v_isShared_5585_ = v_isSharedCheck_5637_;
goto v_resetjp_5583_;
}
v_resetjp_5583_:
{
lean_object* v_size_5586_; lean_object* v_k_5587_; lean_object* v_v_5588_; lean_object* v_l_5589_; lean_object* v_r_5590_; lean_object* v_size_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; uint8_t v___x_5594_; 
v_size_5586_ = lean_ctor_get(v_l_5563_, 0);
v_k_5587_ = lean_ctor_get(v_l_5563_, 1);
v_v_5588_ = lean_ctor_get(v_l_5563_, 2);
v_l_5589_ = lean_ctor_get(v_l_5563_, 3);
v_r_5590_ = lean_ctor_get(v_l_5563_, 4);
v_size_5591_ = lean_ctor_get(v_r_5564_, 0);
v___x_5592_ = lean_unsigned_to_nat(2u);
v___x_5593_ = lean_nat_mul(v___x_5592_, v_size_5591_);
v___x_5594_ = lean_nat_dec_lt(v_size_5586_, v___x_5593_);
lean_dec(v___x_5593_);
if (v___x_5594_ == 0)
{
lean_object* v___x_5596_; uint8_t v_isShared_5597_; uint8_t v_isSharedCheck_5622_; 
lean_inc(v_r_5590_);
lean_inc(v_l_5589_);
lean_inc(v_v_5588_);
lean_inc(v_k_5587_);
v_isSharedCheck_5622_ = !lean_is_exclusive(v_l_5563_);
if (v_isSharedCheck_5622_ == 0)
{
lean_object* v_unused_5623_; lean_object* v_unused_5624_; lean_object* v_unused_5625_; lean_object* v_unused_5626_; lean_object* v_unused_5627_; 
v_unused_5623_ = lean_ctor_get(v_l_5563_, 4);
lean_dec(v_unused_5623_);
v_unused_5624_ = lean_ctor_get(v_l_5563_, 3);
lean_dec(v_unused_5624_);
v_unused_5625_ = lean_ctor_get(v_l_5563_, 2);
lean_dec(v_unused_5625_);
v_unused_5626_ = lean_ctor_get(v_l_5563_, 1);
lean_dec(v_unused_5626_);
v_unused_5627_ = lean_ctor_get(v_l_5563_, 0);
lean_dec(v_unused_5627_);
v___x_5596_ = v_l_5563_;
v_isShared_5597_ = v_isSharedCheck_5622_;
goto v_resetjp_5595_;
}
else
{
lean_dec(v_l_5563_);
v___x_5596_ = lean_box(0);
v_isShared_5597_ = v_isSharedCheck_5622_;
goto v_resetjp_5595_;
}
v_resetjp_5595_:
{
lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___y_5601_; lean_object* v___y_5602_; lean_object* v___y_5603_; lean_object* v___y_5612_; 
v___x_5598_ = lean_nat_add(v___x_5565_, v_size_5574_);
v___x_5599_ = lean_nat_add(v___x_5598_, v_size_5560_);
lean_dec(v_size_5560_);
if (!lean_is_scalar(v_l_5589_))
{
lean_object* v_size_5620_; 
v_size_5620_ = lean_ctor_get(v_l_5589_, 0);
lean_inc(v_size_5620_);
v___y_5612_ = v_size_5620_;
goto v___jp_5611_;
}
else
{
lean_object* v___x_5621_; 
v___x_5621_ = lean_unsigned_to_nat(0u);
v___y_5612_ = v___x_5621_;
goto v___jp_5611_;
}
v___jp_5600_:
{
lean_object* v___x_5604_; lean_object* v___x_5606_; 
v___x_5604_ = lean_nat_add(v___y_5601_, v___y_5603_);
lean_dec(v___y_5603_);
lean_dec(v___y_5601_);
if (v_isShared_5597_ == 0)
{
lean_ctor_set(v___x_5596_, 4, v_r_5564_);
lean_ctor_set(v___x_5596_, 3, v_r_5590_);
lean_ctor_set(v___x_5596_, 2, v_v_5562_);
lean_ctor_set(v___x_5596_, 1, v_k_5561_);
lean_ctor_set(v___x_5596_, 0, v___x_5604_);
v___x_5606_ = v___x_5596_;
goto v_reusejp_5605_;
}
else
{
lean_object* v_reuseFailAlloc_5610_; 
v_reuseFailAlloc_5610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5610_, 0, v___x_5604_);
lean_ctor_set(v_reuseFailAlloc_5610_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5610_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5610_, 3, v_r_5590_);
lean_ctor_set(v_reuseFailAlloc_5610_, 4, v_r_5564_);
v___x_5606_ = v_reuseFailAlloc_5610_;
goto v_reusejp_5605_;
}
v_reusejp_5605_:
{
lean_object* v___x_5608_; 
if (v_isShared_5585_ == 0)
{
lean_ctor_set(v___x_5584_, 4, v___x_5606_);
lean_ctor_set(v___x_5584_, 3, v___y_5602_);
lean_ctor_set(v___x_5584_, 2, v_v_5588_);
lean_ctor_set(v___x_5584_, 1, v_k_5587_);
lean_ctor_set(v___x_5584_, 0, v___x_5599_);
v___x_5608_ = v___x_5584_;
goto v_reusejp_5607_;
}
else
{
lean_object* v_reuseFailAlloc_5609_; 
v_reuseFailAlloc_5609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5609_, 0, v___x_5599_);
lean_ctor_set(v_reuseFailAlloc_5609_, 1, v_k_5587_);
lean_ctor_set(v_reuseFailAlloc_5609_, 2, v_v_5588_);
lean_ctor_set(v_reuseFailAlloc_5609_, 3, v___y_5602_);
lean_ctor_set(v_reuseFailAlloc_5609_, 4, v___x_5606_);
v___x_5608_ = v_reuseFailAlloc_5609_;
goto v_reusejp_5607_;
}
v_reusejp_5607_:
{
return v___x_5608_;
}
}
}
v___jp_5611_:
{
lean_object* v___x_5613_; lean_object* v___x_5615_; 
v___x_5613_ = lean_nat_add(v___x_5598_, v___y_5612_);
lean_dec(v___y_5612_);
lean_dec(v___x_5598_);
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v_l_5589_);
lean_ctor_set(v___x_5568_, 3, v_tree_5571_);
lean_ctor_set(v___x_5568_, 2, v_v_5573_);
lean_ctor_set(v___x_5568_, 1, v_k_5572_);
lean_ctor_set(v___x_5568_, 0, v___x_5613_);
v___x_5615_ = v___x_5568_;
goto v_reusejp_5614_;
}
else
{
lean_object* v_reuseFailAlloc_5619_; 
v_reuseFailAlloc_5619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5619_, 0, v___x_5613_);
lean_ctor_set(v_reuseFailAlloc_5619_, 1, v_k_5572_);
lean_ctor_set(v_reuseFailAlloc_5619_, 2, v_v_5573_);
lean_ctor_set(v_reuseFailAlloc_5619_, 3, v_tree_5571_);
lean_ctor_set(v_reuseFailAlloc_5619_, 4, v_l_5589_);
v___x_5615_ = v_reuseFailAlloc_5619_;
goto v_reusejp_5614_;
}
v_reusejp_5614_:
{
lean_object* v___x_5616_; 
v___x_5616_ = lean_nat_add(v___x_5565_, v_size_5591_);
if (!lean_is_scalar(v_r_5590_))
{
lean_object* v_size_5617_; 
v_size_5617_ = lean_ctor_get(v_r_5590_, 0);
lean_inc(v_size_5617_);
v___y_5601_ = v___x_5616_;
v___y_5602_ = v___x_5615_;
v___y_5603_ = v_size_5617_;
goto v___jp_5600_;
}
else
{
lean_object* v___x_5618_; 
v___x_5618_ = lean_unsigned_to_nat(0u);
v___y_5601_ = v___x_5616_;
v___y_5602_ = v___x_5615_;
v___y_5603_ = v___x_5618_;
goto v___jp_5600_;
}
}
}
}
}
else
{
lean_object* v___x_5628_; lean_object* v___x_5629_; lean_object* v___x_5630_; lean_object* v___x_5632_; 
v___x_5628_ = lean_nat_add(v___x_5565_, v_size_5574_);
v___x_5629_ = lean_nat_add(v___x_5628_, v_size_5560_);
lean_dec(v_size_5560_);
v___x_5630_ = lean_nat_add(v___x_5628_, v_size_5586_);
lean_dec(v___x_5628_);
if (v_isShared_5585_ == 0)
{
lean_ctor_set(v___x_5584_, 4, v_l_5563_);
lean_ctor_set(v___x_5584_, 3, v_tree_5571_);
lean_ctor_set(v___x_5584_, 2, v_v_5573_);
lean_ctor_set(v___x_5584_, 1, v_k_5572_);
lean_ctor_set(v___x_5584_, 0, v___x_5630_);
v___x_5632_ = v___x_5584_;
goto v_reusejp_5631_;
}
else
{
lean_object* v_reuseFailAlloc_5636_; 
v_reuseFailAlloc_5636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5636_, 0, v___x_5630_);
lean_ctor_set(v_reuseFailAlloc_5636_, 1, v_k_5572_);
lean_ctor_set(v_reuseFailAlloc_5636_, 2, v_v_5573_);
lean_ctor_set(v_reuseFailAlloc_5636_, 3, v_tree_5571_);
lean_ctor_set(v_reuseFailAlloc_5636_, 4, v_l_5563_);
v___x_5632_ = v_reuseFailAlloc_5636_;
goto v_reusejp_5631_;
}
v_reusejp_5631_:
{
lean_object* v___x_5634_; 
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v_r_5564_);
lean_ctor_set(v___x_5568_, 3, v___x_5632_);
lean_ctor_set(v___x_5568_, 2, v_v_5562_);
lean_ctor_set(v___x_5568_, 1, v_k_5561_);
lean_ctor_set(v___x_5568_, 0, v___x_5629_);
v___x_5634_ = v___x_5568_;
goto v_reusejp_5633_;
}
else
{
lean_object* v_reuseFailAlloc_5635_; 
v_reuseFailAlloc_5635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5635_, 0, v___x_5629_);
lean_ctor_set(v_reuseFailAlloc_5635_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5635_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5635_, 3, v___x_5632_);
lean_ctor_set(v_reuseFailAlloc_5635_, 4, v_r_5564_);
v___x_5634_ = v_reuseFailAlloc_5635_;
goto v_reusejp_5633_;
}
v_reusejp_5633_:
{
return v___x_5634_;
}
}
}
}
}
}
else
{
lean_object* v___x_5644_; uint8_t v_isShared_5645_; uint8_t v_isSharedCheck_5696_; 
lean_inc(v_r_5564_);
lean_inc(v_v_5562_);
lean_inc(v_k_5561_);
lean_inc(v_size_5560_);
v_isSharedCheck_5696_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5696_ == 0)
{
lean_object* v_unused_5697_; lean_object* v_unused_5698_; lean_object* v_unused_5699_; lean_object* v_unused_5700_; lean_object* v_unused_5701_; 
v_unused_5697_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5697_);
v_unused_5698_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5698_);
v_unused_5699_ = lean_ctor_get(v_r_5376_, 2);
lean_dec(v_unused_5699_);
v_unused_5700_ = lean_ctor_get(v_r_5376_, 1);
lean_dec(v_unused_5700_);
v_unused_5701_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5701_);
v___x_5644_ = v_r_5376_;
v_isShared_5645_ = v_isSharedCheck_5696_;
goto v_resetjp_5643_;
}
else
{
lean_dec(v_r_5376_);
v___x_5644_ = lean_box(0);
v_isShared_5645_ = v_isSharedCheck_5696_;
goto v_resetjp_5643_;
}
v_resetjp_5643_:
{
if (!lean_is_scalar(v_l_5563_))
{
if (!lean_is_scalar(v_r_5564_))
{
lean_object* v_k_5646_; lean_object* v_v_5647_; lean_object* v_size_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5652_; 
lean_inc(v_tree_5571_);
v_k_5646_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_k_5646_);
v_v_5647_ = lean_ctor_get(v___x_5570_, 1);
lean_inc(v_v_5647_);
lean_dec_ref(v___x_5570_);
v_size_5648_ = lean_ctor_get(v_l_5563_, 0);
v___x_5649_ = lean_nat_add(v___x_5565_, v_size_5560_);
lean_dec(v_size_5560_);
v___x_5650_ = lean_nat_add(v___x_5565_, v_size_5648_);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 4, v_l_5563_);
lean_ctor_set(v___x_5644_, 3, v_tree_5571_);
lean_ctor_set(v___x_5644_, 2, v_v_5647_);
lean_ctor_set(v___x_5644_, 1, v_k_5646_);
lean_ctor_set(v___x_5644_, 0, v___x_5650_);
v___x_5652_ = v___x_5644_;
goto v_reusejp_5651_;
}
else
{
lean_object* v_reuseFailAlloc_5656_; 
v_reuseFailAlloc_5656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5656_, 0, v___x_5650_);
lean_ctor_set(v_reuseFailAlloc_5656_, 1, v_k_5646_);
lean_ctor_set(v_reuseFailAlloc_5656_, 2, v_v_5647_);
lean_ctor_set(v_reuseFailAlloc_5656_, 3, v_tree_5571_);
lean_ctor_set(v_reuseFailAlloc_5656_, 4, v_l_5563_);
v___x_5652_ = v_reuseFailAlloc_5656_;
goto v_reusejp_5651_;
}
v_reusejp_5651_:
{
lean_object* v___x_5654_; 
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v_r_5564_);
lean_ctor_set(v___x_5568_, 3, v___x_5652_);
lean_ctor_set(v___x_5568_, 2, v_v_5562_);
lean_ctor_set(v___x_5568_, 1, v_k_5561_);
lean_ctor_set(v___x_5568_, 0, v___x_5649_);
v___x_5654_ = v___x_5568_;
goto v_reusejp_5653_;
}
else
{
lean_object* v_reuseFailAlloc_5655_; 
v_reuseFailAlloc_5655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5655_, 0, v___x_5649_);
lean_ctor_set(v_reuseFailAlloc_5655_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5655_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5655_, 3, v___x_5652_);
lean_ctor_set(v_reuseFailAlloc_5655_, 4, v_r_5564_);
v___x_5654_ = v_reuseFailAlloc_5655_;
goto v_reusejp_5653_;
}
v_reusejp_5653_:
{
return v___x_5654_;
}
}
}
else
{
lean_object* v_k_5657_; lean_object* v_v_5658_; lean_object* v_k_5659_; lean_object* v_v_5660_; lean_object* v___x_5662_; uint8_t v_isShared_5663_; uint8_t v_isSharedCheck_5674_; 
lean_dec(v_size_5560_);
v_k_5657_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_k_5657_);
v_v_5658_ = lean_ctor_get(v___x_5570_, 1);
lean_inc(v_v_5658_);
lean_dec_ref(v___x_5570_);
v_k_5659_ = lean_ctor_get(v_l_5563_, 1);
v_v_5660_ = lean_ctor_get(v_l_5563_, 2);
v_isSharedCheck_5674_ = !lean_is_exclusive(v_l_5563_);
if (v_isSharedCheck_5674_ == 0)
{
lean_object* v_unused_5675_; lean_object* v_unused_5676_; lean_object* v_unused_5677_; 
v_unused_5675_ = lean_ctor_get(v_l_5563_, 4);
lean_dec(v_unused_5675_);
v_unused_5676_ = lean_ctor_get(v_l_5563_, 3);
lean_dec(v_unused_5676_);
v_unused_5677_ = lean_ctor_get(v_l_5563_, 0);
lean_dec(v_unused_5677_);
v___x_5662_ = v_l_5563_;
v_isShared_5663_ = v_isSharedCheck_5674_;
goto v_resetjp_5661_;
}
else
{
lean_inc(v_v_5660_);
lean_inc(v_k_5659_);
lean_dec(v_l_5563_);
v___x_5662_ = lean_box(0);
v_isShared_5663_ = v_isSharedCheck_5674_;
goto v_resetjp_5661_;
}
v_resetjp_5661_:
{
lean_object* v___x_5664_; lean_object* v___x_5666_; 
v___x_5664_ = lean_unsigned_to_nat(3u);
if (v_isShared_5663_ == 0)
{
lean_ctor_set(v___x_5662_, 4, v_r_5564_);
lean_ctor_set(v___x_5662_, 3, v_r_5564_);
lean_ctor_set(v___x_5662_, 2, v_v_5658_);
lean_ctor_set(v___x_5662_, 1, v_k_5657_);
lean_ctor_set(v___x_5662_, 0, v___x_5565_);
v___x_5666_ = v___x_5662_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5673_; 
v_reuseFailAlloc_5673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5673_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5673_, 1, v_k_5657_);
lean_ctor_set(v_reuseFailAlloc_5673_, 2, v_v_5658_);
lean_ctor_set(v_reuseFailAlloc_5673_, 3, v_r_5564_);
lean_ctor_set(v_reuseFailAlloc_5673_, 4, v_r_5564_);
v___x_5666_ = v_reuseFailAlloc_5673_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
lean_object* v___x_5668_; 
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 3, v_r_5564_);
lean_ctor_set(v___x_5644_, 0, v___x_5565_);
v___x_5668_ = v___x_5644_;
goto v_reusejp_5667_;
}
else
{
lean_object* v_reuseFailAlloc_5672_; 
v_reuseFailAlloc_5672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5672_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5672_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5672_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5672_, 3, v_r_5564_);
lean_ctor_set(v_reuseFailAlloc_5672_, 4, v_r_5564_);
v___x_5668_ = v_reuseFailAlloc_5672_;
goto v_reusejp_5667_;
}
v_reusejp_5667_:
{
lean_object* v___x_5670_; 
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v___x_5668_);
lean_ctor_set(v___x_5568_, 3, v___x_5666_);
lean_ctor_set(v___x_5568_, 2, v_v_5660_);
lean_ctor_set(v___x_5568_, 1, v_k_5659_);
lean_ctor_set(v___x_5568_, 0, v___x_5664_);
v___x_5670_ = v___x_5568_;
goto v_reusejp_5669_;
}
else
{
lean_object* v_reuseFailAlloc_5671_; 
v_reuseFailAlloc_5671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5671_, 0, v___x_5664_);
lean_ctor_set(v_reuseFailAlloc_5671_, 1, v_k_5659_);
lean_ctor_set(v_reuseFailAlloc_5671_, 2, v_v_5660_);
lean_ctor_set(v_reuseFailAlloc_5671_, 3, v___x_5666_);
lean_ctor_set(v_reuseFailAlloc_5671_, 4, v___x_5668_);
v___x_5670_ = v_reuseFailAlloc_5671_;
goto v_reusejp_5669_;
}
v_reusejp_5669_:
{
return v___x_5670_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_5564_))
{
lean_object* v_k_5678_; lean_object* v_v_5679_; lean_object* v___x_5680_; lean_object* v___x_5682_; 
lean_dec(v_size_5560_);
v_k_5678_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_k_5678_);
v_v_5679_ = lean_ctor_get(v___x_5570_, 1);
lean_inc(v_v_5679_);
lean_dec_ref(v___x_5570_);
v___x_5680_ = lean_unsigned_to_nat(3u);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 4, v_l_5563_);
lean_ctor_set(v___x_5644_, 2, v_v_5679_);
lean_ctor_set(v___x_5644_, 1, v_k_5678_);
lean_ctor_set(v___x_5644_, 0, v___x_5565_);
v___x_5682_ = v___x_5644_;
goto v_reusejp_5681_;
}
else
{
lean_object* v_reuseFailAlloc_5686_; 
v_reuseFailAlloc_5686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5686_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5686_, 1, v_k_5678_);
lean_ctor_set(v_reuseFailAlloc_5686_, 2, v_v_5679_);
lean_ctor_set(v_reuseFailAlloc_5686_, 3, v_l_5563_);
lean_ctor_set(v_reuseFailAlloc_5686_, 4, v_l_5563_);
v___x_5682_ = v_reuseFailAlloc_5686_;
goto v_reusejp_5681_;
}
v_reusejp_5681_:
{
lean_object* v___x_5684_; 
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v_r_5564_);
lean_ctor_set(v___x_5568_, 3, v___x_5682_);
lean_ctor_set(v___x_5568_, 2, v_v_5562_);
lean_ctor_set(v___x_5568_, 1, v_k_5561_);
lean_ctor_set(v___x_5568_, 0, v___x_5680_);
v___x_5684_ = v___x_5568_;
goto v_reusejp_5683_;
}
else
{
lean_object* v_reuseFailAlloc_5685_; 
v_reuseFailAlloc_5685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5685_, 0, v___x_5680_);
lean_ctor_set(v_reuseFailAlloc_5685_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5685_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5685_, 3, v___x_5682_);
lean_ctor_set(v_reuseFailAlloc_5685_, 4, v_r_5564_);
v___x_5684_ = v_reuseFailAlloc_5685_;
goto v_reusejp_5683_;
}
v_reusejp_5683_:
{
return v___x_5684_;
}
}
}
else
{
lean_object* v_k_5687_; lean_object* v_v_5688_; lean_object* v___x_5690_; 
v_k_5687_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_k_5687_);
v_v_5688_ = lean_ctor_get(v___x_5570_, 1);
lean_inc(v_v_5688_);
lean_dec_ref(v___x_5570_);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 3, v_r_5564_);
v___x_5690_ = v___x_5644_;
goto v_reusejp_5689_;
}
else
{
lean_object* v_reuseFailAlloc_5695_; 
v_reuseFailAlloc_5695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5695_, 0, v_size_5560_);
lean_ctor_set(v_reuseFailAlloc_5695_, 1, v_k_5561_);
lean_ctor_set(v_reuseFailAlloc_5695_, 2, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5695_, 3, v_r_5564_);
lean_ctor_set(v_reuseFailAlloc_5695_, 4, v_r_5564_);
v___x_5690_ = v_reuseFailAlloc_5695_;
goto v_reusejp_5689_;
}
v_reusejp_5689_:
{
lean_object* v___x_5691_; lean_object* v___x_5693_; 
v___x_5691_ = lean_unsigned_to_nat(2u);
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 4, v___x_5690_);
lean_ctor_set(v___x_5568_, 3, v_r_5564_);
lean_ctor_set(v___x_5568_, 2, v_v_5688_);
lean_ctor_set(v___x_5568_, 1, v_k_5687_);
lean_ctor_set(v___x_5568_, 0, v___x_5691_);
v___x_5693_ = v___x_5568_;
goto v_reusejp_5692_;
}
else
{
lean_object* v_reuseFailAlloc_5694_; 
v_reuseFailAlloc_5694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5694_, 0, v___x_5691_);
lean_ctor_set(v_reuseFailAlloc_5694_, 1, v_k_5687_);
lean_ctor_set(v_reuseFailAlloc_5694_, 2, v_v_5688_);
lean_ctor_set(v_reuseFailAlloc_5694_, 3, v_r_5564_);
lean_ctor_set(v_reuseFailAlloc_5694_, 4, v___x_5690_);
v___x_5693_ = v_reuseFailAlloc_5694_;
goto v_reusejp_5692_;
}
v_reusejp_5692_:
{
return v___x_5693_;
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
lean_object* v___x_5709_; uint8_t v_isShared_5710_; uint8_t v_isSharedCheck_5860_; 
lean_inc(v_r_5564_);
lean_inc(v_v_5562_);
lean_inc(v_k_5561_);
v_isSharedCheck_5860_ = !lean_is_exclusive(v_r_5376_);
if (v_isSharedCheck_5860_ == 0)
{
lean_object* v_unused_5861_; lean_object* v_unused_5862_; lean_object* v_unused_5863_; lean_object* v_unused_5864_; lean_object* v_unused_5865_; 
v_unused_5861_ = lean_ctor_get(v_r_5376_, 4);
lean_dec(v_unused_5861_);
v_unused_5862_ = lean_ctor_get(v_r_5376_, 3);
lean_dec(v_unused_5862_);
v_unused_5863_ = lean_ctor_get(v_r_5376_, 2);
lean_dec(v_unused_5863_);
v_unused_5864_ = lean_ctor_get(v_r_5376_, 1);
lean_dec(v_unused_5864_);
v_unused_5865_ = lean_ctor_get(v_r_5376_, 0);
lean_dec(v_unused_5865_);
v___x_5709_ = v_r_5376_;
v_isShared_5710_ = v_isSharedCheck_5860_;
goto v_resetjp_5708_;
}
else
{
lean_dec(v_r_5376_);
v___x_5709_ = lean_box(0);
v_isShared_5710_ = v_isSharedCheck_5860_;
goto v_resetjp_5708_;
}
v_resetjp_5708_:
{
lean_object* v___x_5711_; lean_object* v_tree_5712_; 
v___x_5711_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_5561_, v_v_5562_, v_l_5563_, v_r_5564_);
v_tree_5712_ = lean_ctor_get(v___x_5711_, 2);
lean_inc(v_tree_5712_);
if (!lean_is_scalar(v_tree_5712_))
{
lean_object* v_k_5713_; lean_object* v_v_5714_; lean_object* v_size_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; uint8_t v___x_5718_; 
v_k_5713_ = lean_ctor_get(v___x_5711_, 0);
lean_inc(v_k_5713_);
v_v_5714_ = lean_ctor_get(v___x_5711_, 1);
lean_inc(v_v_5714_);
lean_dec_ref(v___x_5711_);
v_size_5715_ = lean_ctor_get(v_tree_5712_, 0);
v___x_5716_ = lean_unsigned_to_nat(3u);
v___x_5717_ = lean_nat_mul(v___x_5716_, v_size_5715_);
v___x_5718_ = lean_nat_dec_lt(v___x_5717_, v_size_5555_);
lean_dec(v___x_5717_);
if (v___x_5718_ == 0)
{
lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5722_; 
lean_dec(v_r_5559_);
v___x_5719_ = lean_nat_add(v___x_5565_, v_size_5555_);
v___x_5720_ = lean_nat_add(v___x_5719_, v_size_5715_);
lean_dec(v___x_5719_);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_tree_5712_);
lean_ctor_set(v___x_5709_, 3, v_l_5375_);
lean_ctor_set(v___x_5709_, 2, v_v_5714_);
lean_ctor_set(v___x_5709_, 1, v_k_5713_);
lean_ctor_set(v___x_5709_, 0, v___x_5720_);
v___x_5722_ = v___x_5709_;
goto v_reusejp_5721_;
}
else
{
lean_object* v_reuseFailAlloc_5723_; 
v_reuseFailAlloc_5723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5723_, 0, v___x_5720_);
lean_ctor_set(v_reuseFailAlloc_5723_, 1, v_k_5713_);
lean_ctor_set(v_reuseFailAlloc_5723_, 2, v_v_5714_);
lean_ctor_set(v_reuseFailAlloc_5723_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_5723_, 4, v_tree_5712_);
v___x_5722_ = v_reuseFailAlloc_5723_;
goto v_reusejp_5721_;
}
v_reusejp_5721_:
{
return v___x_5722_;
}
}
else
{
lean_object* v___x_5725_; uint8_t v_isShared_5726_; uint8_t v_isSharedCheck_5789_; 
lean_inc(v_l_5558_);
lean_inc(v_v_5557_);
lean_inc(v_k_5556_);
lean_inc(v_size_5555_);
v_isSharedCheck_5789_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5789_ == 0)
{
lean_object* v_unused_5790_; lean_object* v_unused_5791_; lean_object* v_unused_5792_; lean_object* v_unused_5793_; lean_object* v_unused_5794_; 
v_unused_5790_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5790_);
v_unused_5791_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5791_);
v_unused_5792_ = lean_ctor_get(v_l_5375_, 2);
lean_dec(v_unused_5792_);
v_unused_5793_ = lean_ctor_get(v_l_5375_, 1);
lean_dec(v_unused_5793_);
v_unused_5794_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5794_);
v___x_5725_ = v_l_5375_;
v_isShared_5726_ = v_isSharedCheck_5789_;
goto v_resetjp_5724_;
}
else
{
lean_dec(v_l_5375_);
v___x_5725_ = lean_box(0);
v_isShared_5726_ = v_isSharedCheck_5789_;
goto v_resetjp_5724_;
}
v_resetjp_5724_:
{
lean_object* v_size_5727_; lean_object* v_size_5728_; lean_object* v_k_5729_; lean_object* v_v_5730_; lean_object* v_l_5731_; lean_object* v_r_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; uint8_t v___x_5735_; 
v_size_5727_ = lean_ctor_get(v_l_5558_, 0);
v_size_5728_ = lean_ctor_get(v_r_5559_, 0);
v_k_5729_ = lean_ctor_get(v_r_5559_, 1);
v_v_5730_ = lean_ctor_get(v_r_5559_, 2);
v_l_5731_ = lean_ctor_get(v_r_5559_, 3);
v_r_5732_ = lean_ctor_get(v_r_5559_, 4);
v___x_5733_ = lean_unsigned_to_nat(2u);
v___x_5734_ = lean_nat_mul(v___x_5733_, v_size_5727_);
v___x_5735_ = lean_nat_dec_lt(v_size_5728_, v___x_5734_);
lean_dec(v___x_5734_);
if (v___x_5735_ == 0)
{
lean_object* v___x_5737_; uint8_t v_isShared_5738_; uint8_t v_isSharedCheck_5773_; 
lean_inc(v_r_5732_);
lean_inc(v_l_5731_);
lean_inc(v_v_5730_);
lean_inc(v_k_5729_);
lean_del_object(v___x_5725_);
v_isSharedCheck_5773_ = !lean_is_exclusive(v_r_5559_);
if (v_isSharedCheck_5773_ == 0)
{
lean_object* v_unused_5774_; lean_object* v_unused_5775_; lean_object* v_unused_5776_; lean_object* v_unused_5777_; lean_object* v_unused_5778_; 
v_unused_5774_ = lean_ctor_get(v_r_5559_, 4);
lean_dec(v_unused_5774_);
v_unused_5775_ = lean_ctor_get(v_r_5559_, 3);
lean_dec(v_unused_5775_);
v_unused_5776_ = lean_ctor_get(v_r_5559_, 2);
lean_dec(v_unused_5776_);
v_unused_5777_ = lean_ctor_get(v_r_5559_, 1);
lean_dec(v_unused_5777_);
v_unused_5778_ = lean_ctor_get(v_r_5559_, 0);
lean_dec(v_unused_5778_);
v___x_5737_ = v_r_5559_;
v_isShared_5738_ = v_isSharedCheck_5773_;
goto v_resetjp_5736_;
}
else
{
lean_dec(v_r_5559_);
v___x_5737_ = lean_box(0);
v_isShared_5738_ = v_isSharedCheck_5773_;
goto v_resetjp_5736_;
}
v_resetjp_5736_:
{
lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___x_5761_; lean_object* v___y_5763_; 
v___x_5739_ = lean_nat_add(v___x_5565_, v_size_5555_);
lean_dec(v_size_5555_);
v___x_5740_ = lean_nat_add(v___x_5739_, v_size_5715_);
lean_dec(v___x_5739_);
v___x_5761_ = lean_nat_add(v___x_5565_, v_size_5727_);
if (!lean_is_scalar(v_l_5731_))
{
lean_object* v_size_5771_; 
v_size_5771_ = lean_ctor_get(v_l_5731_, 0);
lean_inc(v_size_5771_);
v___y_5763_ = v_size_5771_;
goto v___jp_5762_;
}
else
{
lean_object* v___x_5772_; 
v___x_5772_ = lean_unsigned_to_nat(0u);
v___y_5763_ = v___x_5772_;
goto v___jp_5762_;
}
v___jp_5741_:
{
lean_object* v___x_5745_; lean_object* v___x_5747_; 
v___x_5745_ = lean_nat_add(v___y_5743_, v___y_5744_);
lean_dec(v___y_5744_);
lean_dec(v___y_5743_);
lean_inc_ref(v_tree_5712_);
if (v_isShared_5738_ == 0)
{
lean_ctor_set(v___x_5737_, 4, v_tree_5712_);
lean_ctor_set(v___x_5737_, 3, v_r_5732_);
lean_ctor_set(v___x_5737_, 2, v_v_5714_);
lean_ctor_set(v___x_5737_, 1, v_k_5713_);
lean_ctor_set(v___x_5737_, 0, v___x_5745_);
v___x_5747_ = v___x_5737_;
goto v_reusejp_5746_;
}
else
{
lean_object* v_reuseFailAlloc_5760_; 
v_reuseFailAlloc_5760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5760_, 0, v___x_5745_);
lean_ctor_set(v_reuseFailAlloc_5760_, 1, v_k_5713_);
lean_ctor_set(v_reuseFailAlloc_5760_, 2, v_v_5714_);
lean_ctor_set(v_reuseFailAlloc_5760_, 3, v_r_5732_);
lean_ctor_set(v_reuseFailAlloc_5760_, 4, v_tree_5712_);
v___x_5747_ = v_reuseFailAlloc_5760_;
goto v_reusejp_5746_;
}
v_reusejp_5746_:
{
lean_object* v___x_5749_; uint8_t v_isShared_5750_; uint8_t v_isSharedCheck_5754_; 
v_isSharedCheck_5754_ = !lean_is_exclusive(v_tree_5712_);
if (v_isSharedCheck_5754_ == 0)
{
lean_object* v_unused_5755_; lean_object* v_unused_5756_; lean_object* v_unused_5757_; lean_object* v_unused_5758_; lean_object* v_unused_5759_; 
v_unused_5755_ = lean_ctor_get(v_tree_5712_, 4);
lean_dec(v_unused_5755_);
v_unused_5756_ = lean_ctor_get(v_tree_5712_, 3);
lean_dec(v_unused_5756_);
v_unused_5757_ = lean_ctor_get(v_tree_5712_, 2);
lean_dec(v_unused_5757_);
v_unused_5758_ = lean_ctor_get(v_tree_5712_, 1);
lean_dec(v_unused_5758_);
v_unused_5759_ = lean_ctor_get(v_tree_5712_, 0);
lean_dec(v_unused_5759_);
v___x_5749_ = v_tree_5712_;
v_isShared_5750_ = v_isSharedCheck_5754_;
goto v_resetjp_5748_;
}
else
{
lean_dec(v_tree_5712_);
v___x_5749_ = lean_box(0);
v_isShared_5750_ = v_isSharedCheck_5754_;
goto v_resetjp_5748_;
}
v_resetjp_5748_:
{
lean_object* v___x_5752_; 
if (v_isShared_5750_ == 0)
{
lean_ctor_set(v___x_5749_, 4, v___x_5747_);
lean_ctor_set(v___x_5749_, 3, v___y_5742_);
lean_ctor_set(v___x_5749_, 2, v_v_5730_);
lean_ctor_set(v___x_5749_, 1, v_k_5729_);
lean_ctor_set(v___x_5749_, 0, v___x_5740_);
v___x_5752_ = v___x_5749_;
goto v_reusejp_5751_;
}
else
{
lean_object* v_reuseFailAlloc_5753_; 
v_reuseFailAlloc_5753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5753_, 0, v___x_5740_);
lean_ctor_set(v_reuseFailAlloc_5753_, 1, v_k_5729_);
lean_ctor_set(v_reuseFailAlloc_5753_, 2, v_v_5730_);
lean_ctor_set(v_reuseFailAlloc_5753_, 3, v___y_5742_);
lean_ctor_set(v_reuseFailAlloc_5753_, 4, v___x_5747_);
v___x_5752_ = v_reuseFailAlloc_5753_;
goto v_reusejp_5751_;
}
v_reusejp_5751_:
{
return v___x_5752_;
}
}
}
}
v___jp_5762_:
{
lean_object* v___x_5764_; lean_object* v___x_5766_; 
v___x_5764_ = lean_nat_add(v___x_5761_, v___y_5763_);
lean_dec(v___y_5763_);
lean_dec(v___x_5761_);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_l_5731_);
lean_ctor_set(v___x_5709_, 3, v_l_5558_);
lean_ctor_set(v___x_5709_, 2, v_v_5557_);
lean_ctor_set(v___x_5709_, 1, v_k_5556_);
lean_ctor_set(v___x_5709_, 0, v___x_5764_);
v___x_5766_ = v___x_5709_;
goto v_reusejp_5765_;
}
else
{
lean_object* v_reuseFailAlloc_5770_; 
v_reuseFailAlloc_5770_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5770_, 0, v___x_5764_);
lean_ctor_set(v_reuseFailAlloc_5770_, 1, v_k_5556_);
lean_ctor_set(v_reuseFailAlloc_5770_, 2, v_v_5557_);
lean_ctor_set(v_reuseFailAlloc_5770_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5770_, 4, v_l_5731_);
v___x_5766_ = v_reuseFailAlloc_5770_;
goto v_reusejp_5765_;
}
v_reusejp_5765_:
{
lean_object* v___x_5767_; 
v___x_5767_ = lean_nat_add(v___x_5565_, v_size_5715_);
if (!lean_is_scalar(v_r_5732_))
{
lean_object* v_size_5768_; 
v_size_5768_ = lean_ctor_get(v_r_5732_, 0);
lean_inc(v_size_5768_);
v___y_5742_ = v___x_5766_;
v___y_5743_ = v___x_5767_;
v___y_5744_ = v_size_5768_;
goto v___jp_5741_;
}
else
{
lean_object* v___x_5769_; 
v___x_5769_ = lean_unsigned_to_nat(0u);
v___y_5742_ = v___x_5766_;
v___y_5743_ = v___x_5767_;
v___y_5744_ = v___x_5769_;
goto v___jp_5741_;
}
}
}
}
}
else
{
lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5784_; 
v___x_5779_ = lean_nat_add(v___x_5565_, v_size_5555_);
lean_dec(v_size_5555_);
v___x_5780_ = lean_nat_add(v___x_5779_, v_size_5715_);
lean_dec(v___x_5779_);
v___x_5781_ = lean_nat_add(v___x_5565_, v_size_5715_);
v___x_5782_ = lean_nat_add(v___x_5781_, v_size_5728_);
lean_dec(v___x_5781_);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_tree_5712_);
lean_ctor_set(v___x_5709_, 3, v_r_5559_);
lean_ctor_set(v___x_5709_, 2, v_v_5714_);
lean_ctor_set(v___x_5709_, 1, v_k_5713_);
lean_ctor_set(v___x_5709_, 0, v___x_5782_);
v___x_5784_ = v___x_5709_;
goto v_reusejp_5783_;
}
else
{
lean_object* v_reuseFailAlloc_5788_; 
v_reuseFailAlloc_5788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5788_, 0, v___x_5782_);
lean_ctor_set(v_reuseFailAlloc_5788_, 1, v_k_5713_);
lean_ctor_set(v_reuseFailAlloc_5788_, 2, v_v_5714_);
lean_ctor_set(v_reuseFailAlloc_5788_, 3, v_r_5559_);
lean_ctor_set(v_reuseFailAlloc_5788_, 4, v_tree_5712_);
v___x_5784_ = v_reuseFailAlloc_5788_;
goto v_reusejp_5783_;
}
v_reusejp_5783_:
{
lean_object* v___x_5786_; 
if (v_isShared_5726_ == 0)
{
lean_ctor_set(v___x_5725_, 4, v___x_5784_);
lean_ctor_set(v___x_5725_, 0, v___x_5780_);
v___x_5786_ = v___x_5725_;
goto v_reusejp_5785_;
}
else
{
lean_object* v_reuseFailAlloc_5787_; 
v_reuseFailAlloc_5787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5787_, 0, v___x_5780_);
lean_ctor_set(v_reuseFailAlloc_5787_, 1, v_k_5556_);
lean_ctor_set(v_reuseFailAlloc_5787_, 2, v_v_5557_);
lean_ctor_set(v_reuseFailAlloc_5787_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5787_, 4, v___x_5784_);
v___x_5786_ = v_reuseFailAlloc_5787_;
goto v_reusejp_5785_;
}
v_reusejp_5785_:
{
return v___x_5786_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_5558_))
{
lean_object* v___x_5796_; uint8_t v_isShared_5797_; uint8_t v_isSharedCheck_5818_; 
lean_inc_ref(v_l_5558_);
lean_inc(v_v_5557_);
lean_inc(v_k_5556_);
lean_inc(v_size_5555_);
v_isSharedCheck_5818_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5818_ == 0)
{
lean_object* v_unused_5819_; lean_object* v_unused_5820_; lean_object* v_unused_5821_; lean_object* v_unused_5822_; lean_object* v_unused_5823_; 
v_unused_5819_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5819_);
v_unused_5820_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5820_);
v_unused_5821_ = lean_ctor_get(v_l_5375_, 2);
lean_dec(v_unused_5821_);
v_unused_5822_ = lean_ctor_get(v_l_5375_, 1);
lean_dec(v_unused_5822_);
v_unused_5823_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5823_);
v___x_5796_ = v_l_5375_;
v_isShared_5797_ = v_isSharedCheck_5818_;
goto v_resetjp_5795_;
}
else
{
lean_dec(v_l_5375_);
v___x_5796_ = lean_box(0);
v_isShared_5797_ = v_isSharedCheck_5818_;
goto v_resetjp_5795_;
}
v_resetjp_5795_:
{
if (!lean_is_scalar(v_r_5559_))
{
lean_object* v_k_5798_; lean_object* v_v_5799_; lean_object* v_size_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5804_; 
v_k_5798_ = lean_ctor_get(v___x_5711_, 0);
lean_inc(v_k_5798_);
v_v_5799_ = lean_ctor_get(v___x_5711_, 1);
lean_inc(v_v_5799_);
lean_dec_ref(v___x_5711_);
v_size_5800_ = lean_ctor_get(v_r_5559_, 0);
v___x_5801_ = lean_nat_add(v___x_5565_, v_size_5555_);
lean_dec(v_size_5555_);
v___x_5802_ = lean_nat_add(v___x_5565_, v_size_5800_);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_tree_5712_);
lean_ctor_set(v___x_5709_, 3, v_r_5559_);
lean_ctor_set(v___x_5709_, 2, v_v_5799_);
lean_ctor_set(v___x_5709_, 1, v_k_5798_);
lean_ctor_set(v___x_5709_, 0, v___x_5802_);
v___x_5804_ = v___x_5709_;
goto v_reusejp_5803_;
}
else
{
lean_object* v_reuseFailAlloc_5808_; 
v_reuseFailAlloc_5808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5808_, 0, v___x_5802_);
lean_ctor_set(v_reuseFailAlloc_5808_, 1, v_k_5798_);
lean_ctor_set(v_reuseFailAlloc_5808_, 2, v_v_5799_);
lean_ctor_set(v_reuseFailAlloc_5808_, 3, v_r_5559_);
lean_ctor_set(v_reuseFailAlloc_5808_, 4, v_tree_5712_);
v___x_5804_ = v_reuseFailAlloc_5808_;
goto v_reusejp_5803_;
}
v_reusejp_5803_:
{
lean_object* v___x_5806_; 
if (v_isShared_5797_ == 0)
{
lean_ctor_set(v___x_5796_, 4, v___x_5804_);
lean_ctor_set(v___x_5796_, 0, v___x_5801_);
v___x_5806_ = v___x_5796_;
goto v_reusejp_5805_;
}
else
{
lean_object* v_reuseFailAlloc_5807_; 
v_reuseFailAlloc_5807_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5807_, 0, v___x_5801_);
lean_ctor_set(v_reuseFailAlloc_5807_, 1, v_k_5556_);
lean_ctor_set(v_reuseFailAlloc_5807_, 2, v_v_5557_);
lean_ctor_set(v_reuseFailAlloc_5807_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5807_, 4, v___x_5804_);
v___x_5806_ = v_reuseFailAlloc_5807_;
goto v_reusejp_5805_;
}
v_reusejp_5805_:
{
return v___x_5806_;
}
}
}
else
{
lean_object* v_k_5809_; lean_object* v_v_5810_; lean_object* v___x_5811_; lean_object* v___x_5813_; 
lean_dec(v_size_5555_);
v_k_5809_ = lean_ctor_get(v___x_5711_, 0);
lean_inc(v_k_5809_);
v_v_5810_ = lean_ctor_get(v___x_5711_, 1);
lean_inc(v_v_5810_);
lean_dec_ref(v___x_5711_);
v___x_5811_ = lean_unsigned_to_nat(3u);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_r_5559_);
lean_ctor_set(v___x_5709_, 3, v_r_5559_);
lean_ctor_set(v___x_5709_, 2, v_v_5810_);
lean_ctor_set(v___x_5709_, 1, v_k_5809_);
lean_ctor_set(v___x_5709_, 0, v___x_5565_);
v___x_5813_ = v___x_5709_;
goto v_reusejp_5812_;
}
else
{
lean_object* v_reuseFailAlloc_5817_; 
v_reuseFailAlloc_5817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5817_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5817_, 1, v_k_5809_);
lean_ctor_set(v_reuseFailAlloc_5817_, 2, v_v_5810_);
lean_ctor_set(v_reuseFailAlloc_5817_, 3, v_r_5559_);
lean_ctor_set(v_reuseFailAlloc_5817_, 4, v_r_5559_);
v___x_5813_ = v_reuseFailAlloc_5817_;
goto v_reusejp_5812_;
}
v_reusejp_5812_:
{
lean_object* v___x_5815_; 
if (v_isShared_5797_ == 0)
{
lean_ctor_set(v___x_5796_, 4, v___x_5813_);
lean_ctor_set(v___x_5796_, 0, v___x_5811_);
v___x_5815_ = v___x_5796_;
goto v_reusejp_5814_;
}
else
{
lean_object* v_reuseFailAlloc_5816_; 
v_reuseFailAlloc_5816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5816_, 0, v___x_5811_);
lean_ctor_set(v_reuseFailAlloc_5816_, 1, v_k_5556_);
lean_ctor_set(v_reuseFailAlloc_5816_, 2, v_v_5557_);
lean_ctor_set(v_reuseFailAlloc_5816_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5816_, 4, v___x_5813_);
v___x_5815_ = v_reuseFailAlloc_5816_;
goto v_reusejp_5814_;
}
v_reusejp_5814_:
{
return v___x_5815_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_5559_))
{
lean_object* v___x_5825_; uint8_t v_isShared_5826_; uint8_t v_isSharedCheck_5848_; 
lean_inc(v_l_5558_);
lean_inc(v_v_5557_);
lean_inc(v_k_5556_);
v_isSharedCheck_5848_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5848_ == 0)
{
lean_object* v_unused_5849_; lean_object* v_unused_5850_; lean_object* v_unused_5851_; lean_object* v_unused_5852_; lean_object* v_unused_5853_; 
v_unused_5849_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5849_);
v_unused_5850_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5850_);
v_unused_5851_ = lean_ctor_get(v_l_5375_, 2);
lean_dec(v_unused_5851_);
v_unused_5852_ = lean_ctor_get(v_l_5375_, 1);
lean_dec(v_unused_5852_);
v_unused_5853_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5853_);
v___x_5825_ = v_l_5375_;
v_isShared_5826_ = v_isSharedCheck_5848_;
goto v_resetjp_5824_;
}
else
{
lean_dec(v_l_5375_);
v___x_5825_ = lean_box(0);
v_isShared_5826_ = v_isSharedCheck_5848_;
goto v_resetjp_5824_;
}
v_resetjp_5824_:
{
lean_object* v_k_5827_; lean_object* v_v_5828_; lean_object* v_k_5829_; lean_object* v_v_5830_; lean_object* v___x_5832_; uint8_t v_isShared_5833_; uint8_t v_isSharedCheck_5844_; 
v_k_5827_ = lean_ctor_get(v___x_5711_, 0);
lean_inc(v_k_5827_);
v_v_5828_ = lean_ctor_get(v___x_5711_, 1);
lean_inc(v_v_5828_);
lean_dec_ref(v___x_5711_);
v_k_5829_ = lean_ctor_get(v_r_5559_, 1);
v_v_5830_ = lean_ctor_get(v_r_5559_, 2);
v_isSharedCheck_5844_ = !lean_is_exclusive(v_r_5559_);
if (v_isSharedCheck_5844_ == 0)
{
lean_object* v_unused_5845_; lean_object* v_unused_5846_; lean_object* v_unused_5847_; 
v_unused_5845_ = lean_ctor_get(v_r_5559_, 4);
lean_dec(v_unused_5845_);
v_unused_5846_ = lean_ctor_get(v_r_5559_, 3);
lean_dec(v_unused_5846_);
v_unused_5847_ = lean_ctor_get(v_r_5559_, 0);
lean_dec(v_unused_5847_);
v___x_5832_ = v_r_5559_;
v_isShared_5833_ = v_isSharedCheck_5844_;
goto v_resetjp_5831_;
}
else
{
lean_inc(v_v_5830_);
lean_inc(v_k_5829_);
lean_dec(v_r_5559_);
v___x_5832_ = lean_box(0);
v_isShared_5833_ = v_isSharedCheck_5844_;
goto v_resetjp_5831_;
}
v_resetjp_5831_:
{
lean_object* v___x_5834_; lean_object* v___x_5836_; 
v___x_5834_ = lean_unsigned_to_nat(3u);
if (v_isShared_5833_ == 0)
{
lean_ctor_set(v___x_5832_, 4, v_l_5558_);
lean_ctor_set(v___x_5832_, 3, v_l_5558_);
lean_ctor_set(v___x_5832_, 2, v_v_5557_);
lean_ctor_set(v___x_5832_, 1, v_k_5556_);
lean_ctor_set(v___x_5832_, 0, v___x_5565_);
v___x_5836_ = v___x_5832_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5843_; 
v_reuseFailAlloc_5843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5843_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5843_, 1, v_k_5556_);
lean_ctor_set(v_reuseFailAlloc_5843_, 2, v_v_5557_);
lean_ctor_set(v_reuseFailAlloc_5843_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5843_, 4, v_l_5558_);
v___x_5836_ = v_reuseFailAlloc_5843_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
lean_object* v___x_5838_; 
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_l_5558_);
lean_ctor_set(v___x_5709_, 3, v_l_5558_);
lean_ctor_set(v___x_5709_, 2, v_v_5828_);
lean_ctor_set(v___x_5709_, 1, v_k_5827_);
lean_ctor_set(v___x_5709_, 0, v___x_5565_);
v___x_5838_ = v___x_5709_;
goto v_reusejp_5837_;
}
else
{
lean_object* v_reuseFailAlloc_5842_; 
v_reuseFailAlloc_5842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5842_, 0, v___x_5565_);
lean_ctor_set(v_reuseFailAlloc_5842_, 1, v_k_5827_);
lean_ctor_set(v_reuseFailAlloc_5842_, 2, v_v_5828_);
lean_ctor_set(v_reuseFailAlloc_5842_, 3, v_l_5558_);
lean_ctor_set(v_reuseFailAlloc_5842_, 4, v_l_5558_);
v___x_5838_ = v_reuseFailAlloc_5842_;
goto v_reusejp_5837_;
}
v_reusejp_5837_:
{
lean_object* v___x_5840_; 
if (v_isShared_5826_ == 0)
{
lean_ctor_set(v___x_5825_, 4, v___x_5838_);
lean_ctor_set(v___x_5825_, 3, v___x_5836_);
lean_ctor_set(v___x_5825_, 2, v_v_5830_);
lean_ctor_set(v___x_5825_, 1, v_k_5829_);
lean_ctor_set(v___x_5825_, 0, v___x_5834_);
v___x_5840_ = v___x_5825_;
goto v_reusejp_5839_;
}
else
{
lean_object* v_reuseFailAlloc_5841_; 
v_reuseFailAlloc_5841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5841_, 0, v___x_5834_);
lean_ctor_set(v_reuseFailAlloc_5841_, 1, v_k_5829_);
lean_ctor_set(v_reuseFailAlloc_5841_, 2, v_v_5830_);
lean_ctor_set(v_reuseFailAlloc_5841_, 3, v___x_5836_);
lean_ctor_set(v_reuseFailAlloc_5841_, 4, v___x_5838_);
v___x_5840_ = v_reuseFailAlloc_5841_;
goto v_reusejp_5839_;
}
v_reusejp_5839_:
{
return v___x_5840_;
}
}
}
}
}
}
else
{
lean_object* v_k_5854_; lean_object* v_v_5855_; lean_object* v___x_5856_; lean_object* v___x_5858_; 
v_k_5854_ = lean_ctor_get(v___x_5711_, 0);
lean_inc(v_k_5854_);
v_v_5855_ = lean_ctor_get(v___x_5711_, 1);
lean_inc(v_v_5855_);
lean_dec_ref(v___x_5711_);
v___x_5856_ = lean_unsigned_to_nat(2u);
if (v_isShared_5710_ == 0)
{
lean_ctor_set(v___x_5709_, 4, v_r_5559_);
lean_ctor_set(v___x_5709_, 3, v_l_5375_);
lean_ctor_set(v___x_5709_, 2, v_v_5855_);
lean_ctor_set(v___x_5709_, 1, v_k_5854_);
lean_ctor_set(v___x_5709_, 0, v___x_5856_);
v___x_5858_ = v___x_5709_;
goto v_reusejp_5857_;
}
else
{
lean_object* v_reuseFailAlloc_5859_; 
v_reuseFailAlloc_5859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5859_, 0, v___x_5856_);
lean_ctor_set(v_reuseFailAlloc_5859_, 1, v_k_5854_);
lean_ctor_set(v_reuseFailAlloc_5859_, 2, v_v_5855_);
lean_ctor_set(v_reuseFailAlloc_5859_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_5859_, 4, v_r_5559_);
v___x_5858_ = v_reuseFailAlloc_5859_;
goto v_reusejp_5857_;
}
v_reusejp_5857_:
{
return v___x_5858_;
}
}
}
}
}
}
}
else
{
return v_l_5375_;
}
}
else
{
return v_r_5376_;
}
}
default: 
{
lean_object* v_impl_5866_; lean_object* v___x_5867_; 
v_impl_5866_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5371_, v_r_5376_);
v___x_5867_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5866_))
{
if (!lean_is_scalar(v_l_5375_))
{
lean_object* v_size_5868_; lean_object* v_size_5869_; lean_object* v_k_5870_; lean_object* v_v_5871_; lean_object* v_l_5872_; lean_object* v_r_5873_; lean_object* v___x_5874_; lean_object* v___x_5875_; uint8_t v___x_5876_; 
v_size_5868_ = lean_ctor_get(v_impl_5866_, 0);
v_size_5869_ = lean_ctor_get(v_l_5375_, 0);
v_k_5870_ = lean_ctor_get(v_l_5375_, 1);
v_v_5871_ = lean_ctor_get(v_l_5375_, 2);
v_l_5872_ = lean_ctor_get(v_l_5375_, 3);
v_r_5873_ = lean_ctor_get(v_l_5375_, 4);
lean_inc(v_r_5873_);
v___x_5874_ = lean_unsigned_to_nat(3u);
v___x_5875_ = lean_nat_mul(v___x_5874_, v_size_5868_);
v___x_5876_ = lean_nat_dec_lt(v___x_5875_, v_size_5869_);
lean_dec(v___x_5875_);
if (v___x_5876_ == 0)
{
lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5880_; 
lean_dec(v_r_5873_);
v___x_5877_ = lean_nat_add(v___x_5867_, v_size_5869_);
v___x_5878_ = lean_nat_add(v___x_5877_, v_size_5868_);
lean_dec(v___x_5877_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_impl_5866_);
lean_ctor_set(v___x_5378_, 0, v___x_5878_);
v___x_5880_ = v___x_5378_;
goto v_reusejp_5879_;
}
else
{
lean_object* v_reuseFailAlloc_5881_; 
v_reuseFailAlloc_5881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5881_, 0, v___x_5878_);
lean_ctor_set(v_reuseFailAlloc_5881_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5881_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5881_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_5881_, 4, v_impl_5866_);
v___x_5880_ = v_reuseFailAlloc_5881_;
goto v_reusejp_5879_;
}
v_reusejp_5879_:
{
return v___x_5880_;
}
}
else
{
lean_object* v___x_5883_; uint8_t v_isShared_5884_; uint8_t v_isSharedCheck_5947_; 
lean_inc(v_l_5872_);
lean_inc(v_v_5871_);
lean_inc(v_k_5870_);
lean_inc(v_size_5869_);
v_isSharedCheck_5947_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5947_ == 0)
{
lean_object* v_unused_5948_; lean_object* v_unused_5949_; lean_object* v_unused_5950_; lean_object* v_unused_5951_; lean_object* v_unused_5952_; 
v_unused_5948_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5948_);
v_unused_5949_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5949_);
v_unused_5950_ = lean_ctor_get(v_l_5375_, 2);
lean_dec(v_unused_5950_);
v_unused_5951_ = lean_ctor_get(v_l_5375_, 1);
lean_dec(v_unused_5951_);
v_unused_5952_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5952_);
v___x_5883_ = v_l_5375_;
v_isShared_5884_ = v_isSharedCheck_5947_;
goto v_resetjp_5882_;
}
else
{
lean_dec(v_l_5375_);
v___x_5883_ = lean_box(0);
v_isShared_5884_ = v_isSharedCheck_5947_;
goto v_resetjp_5882_;
}
v_resetjp_5882_:
{
lean_object* v_size_5885_; lean_object* v_size_5886_; lean_object* v_k_5887_; lean_object* v_v_5888_; lean_object* v_l_5889_; lean_object* v_r_5890_; lean_object* v___x_5891_; lean_object* v___x_5892_; uint8_t v___x_5893_; 
v_size_5885_ = lean_ctor_get(v_l_5872_, 0);
v_size_5886_ = lean_ctor_get(v_r_5873_, 0);
v_k_5887_ = lean_ctor_get(v_r_5873_, 1);
v_v_5888_ = lean_ctor_get(v_r_5873_, 2);
v_l_5889_ = lean_ctor_get(v_r_5873_, 3);
v_r_5890_ = lean_ctor_get(v_r_5873_, 4);
v___x_5891_ = lean_unsigned_to_nat(2u);
v___x_5892_ = lean_nat_mul(v___x_5891_, v_size_5885_);
v___x_5893_ = lean_nat_dec_lt(v_size_5886_, v___x_5892_);
lean_dec(v___x_5892_);
if (v___x_5893_ == 0)
{
lean_object* v___x_5895_; uint8_t v_isShared_5896_; uint8_t v_isSharedCheck_5922_; 
lean_inc(v_r_5890_);
lean_inc(v_l_5889_);
lean_inc(v_v_5888_);
lean_inc(v_k_5887_);
v_isSharedCheck_5922_ = !lean_is_exclusive(v_r_5873_);
if (v_isSharedCheck_5922_ == 0)
{
lean_object* v_unused_5923_; lean_object* v_unused_5924_; lean_object* v_unused_5925_; lean_object* v_unused_5926_; lean_object* v_unused_5927_; 
v_unused_5923_ = lean_ctor_get(v_r_5873_, 4);
lean_dec(v_unused_5923_);
v_unused_5924_ = lean_ctor_get(v_r_5873_, 3);
lean_dec(v_unused_5924_);
v_unused_5925_ = lean_ctor_get(v_r_5873_, 2);
lean_dec(v_unused_5925_);
v_unused_5926_ = lean_ctor_get(v_r_5873_, 1);
lean_dec(v_unused_5926_);
v_unused_5927_ = lean_ctor_get(v_r_5873_, 0);
lean_dec(v_unused_5927_);
v___x_5895_ = v_r_5873_;
v_isShared_5896_ = v_isSharedCheck_5922_;
goto v_resetjp_5894_;
}
else
{
lean_dec(v_r_5873_);
v___x_5895_ = lean_box(0);
v_isShared_5896_ = v_isSharedCheck_5922_;
goto v_resetjp_5894_;
}
v_resetjp_5894_:
{
lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___y_5900_; lean_object* v___y_5901_; lean_object* v___y_5902_; lean_object* v___x_5910_; lean_object* v___y_5912_; 
v___x_5897_ = lean_nat_add(v___x_5867_, v_size_5869_);
lean_dec(v_size_5869_);
v___x_5898_ = lean_nat_add(v___x_5897_, v_size_5868_);
lean_dec(v___x_5897_);
v___x_5910_ = lean_nat_add(v___x_5867_, v_size_5885_);
if (!lean_is_scalar(v_l_5889_))
{
lean_object* v_size_5920_; 
v_size_5920_ = lean_ctor_get(v_l_5889_, 0);
lean_inc(v_size_5920_);
v___y_5912_ = v_size_5920_;
goto v___jp_5911_;
}
else
{
lean_object* v___x_5921_; 
v___x_5921_ = lean_unsigned_to_nat(0u);
v___y_5912_ = v___x_5921_;
goto v___jp_5911_;
}
v___jp_5899_:
{
lean_object* v___x_5903_; lean_object* v___x_5905_; 
v___x_5903_ = lean_nat_add(v___y_5900_, v___y_5902_);
lean_dec(v___y_5902_);
lean_dec(v___y_5900_);
if (v_isShared_5896_ == 0)
{
lean_ctor_set(v___x_5895_, 4, v_impl_5866_);
lean_ctor_set(v___x_5895_, 3, v_r_5890_);
lean_ctor_set(v___x_5895_, 2, v_v_5374_);
lean_ctor_set(v___x_5895_, 1, v_k_5373_);
lean_ctor_set(v___x_5895_, 0, v___x_5903_);
v___x_5905_ = v___x_5895_;
goto v_reusejp_5904_;
}
else
{
lean_object* v_reuseFailAlloc_5909_; 
v_reuseFailAlloc_5909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5909_, 0, v___x_5903_);
lean_ctor_set(v_reuseFailAlloc_5909_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5909_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5909_, 3, v_r_5890_);
lean_ctor_set(v_reuseFailAlloc_5909_, 4, v_impl_5866_);
v___x_5905_ = v_reuseFailAlloc_5909_;
goto v_reusejp_5904_;
}
v_reusejp_5904_:
{
lean_object* v___x_5907_; 
if (v_isShared_5884_ == 0)
{
lean_ctor_set(v___x_5883_, 4, v___x_5905_);
lean_ctor_set(v___x_5883_, 3, v___y_5901_);
lean_ctor_set(v___x_5883_, 2, v_v_5888_);
lean_ctor_set(v___x_5883_, 1, v_k_5887_);
lean_ctor_set(v___x_5883_, 0, v___x_5898_);
v___x_5907_ = v___x_5883_;
goto v_reusejp_5906_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v___x_5898_);
lean_ctor_set(v_reuseFailAlloc_5908_, 1, v_k_5887_);
lean_ctor_set(v_reuseFailAlloc_5908_, 2, v_v_5888_);
lean_ctor_set(v_reuseFailAlloc_5908_, 3, v___y_5901_);
lean_ctor_set(v_reuseFailAlloc_5908_, 4, v___x_5905_);
v___x_5907_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5906_;
}
v_reusejp_5906_:
{
return v___x_5907_;
}
}
}
v___jp_5911_:
{
lean_object* v___x_5913_; lean_object* v___x_5915_; 
v___x_5913_ = lean_nat_add(v___x_5910_, v___y_5912_);
lean_dec(v___y_5912_);
lean_dec(v___x_5910_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_l_5889_);
lean_ctor_set(v___x_5378_, 3, v_l_5872_);
lean_ctor_set(v___x_5378_, 2, v_v_5871_);
lean_ctor_set(v___x_5378_, 1, v_k_5870_);
lean_ctor_set(v___x_5378_, 0, v___x_5913_);
v___x_5915_ = v___x_5378_;
goto v_reusejp_5914_;
}
else
{
lean_object* v_reuseFailAlloc_5919_; 
v_reuseFailAlloc_5919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5919_, 0, v___x_5913_);
lean_ctor_set(v_reuseFailAlloc_5919_, 1, v_k_5870_);
lean_ctor_set(v_reuseFailAlloc_5919_, 2, v_v_5871_);
lean_ctor_set(v_reuseFailAlloc_5919_, 3, v_l_5872_);
lean_ctor_set(v_reuseFailAlloc_5919_, 4, v_l_5889_);
v___x_5915_ = v_reuseFailAlloc_5919_;
goto v_reusejp_5914_;
}
v_reusejp_5914_:
{
lean_object* v___x_5916_; 
v___x_5916_ = lean_nat_add(v___x_5867_, v_size_5868_);
if (!lean_is_scalar(v_r_5890_))
{
lean_object* v_size_5917_; 
v_size_5917_ = lean_ctor_get(v_r_5890_, 0);
lean_inc(v_size_5917_);
v___y_5900_ = v___x_5916_;
v___y_5901_ = v___x_5915_;
v___y_5902_ = v_size_5917_;
goto v___jp_5899_;
}
else
{
lean_object* v___x_5918_; 
v___x_5918_ = lean_unsigned_to_nat(0u);
v___y_5900_ = v___x_5916_;
v___y_5901_ = v___x_5915_;
v___y_5902_ = v___x_5918_;
goto v___jp_5899_;
}
}
}
}
}
else
{
lean_object* v___x_5928_; lean_object* v___x_5929_; lean_object* v___x_5930_; lean_object* v___x_5931_; lean_object* v___x_5933_; 
lean_del_object(v___x_5378_);
v___x_5928_ = lean_nat_add(v___x_5867_, v_size_5869_);
lean_dec(v_size_5869_);
v___x_5929_ = lean_nat_add(v___x_5928_, v_size_5868_);
lean_dec(v___x_5928_);
v___x_5930_ = lean_nat_add(v___x_5867_, v_size_5868_);
v___x_5931_ = lean_nat_add(v___x_5930_, v_size_5886_);
lean_dec(v___x_5930_);
lean_inc_ref(v_impl_5866_);
if (v_isShared_5884_ == 0)
{
lean_ctor_set(v___x_5883_, 4, v_impl_5866_);
lean_ctor_set(v___x_5883_, 3, v_r_5873_);
lean_ctor_set(v___x_5883_, 2, v_v_5374_);
lean_ctor_set(v___x_5883_, 1, v_k_5373_);
lean_ctor_set(v___x_5883_, 0, v___x_5931_);
v___x_5933_ = v___x_5883_;
goto v_reusejp_5932_;
}
else
{
lean_object* v_reuseFailAlloc_5946_; 
v_reuseFailAlloc_5946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5946_, 0, v___x_5931_);
lean_ctor_set(v_reuseFailAlloc_5946_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5946_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5946_, 3, v_r_5873_);
lean_ctor_set(v_reuseFailAlloc_5946_, 4, v_impl_5866_);
v___x_5933_ = v_reuseFailAlloc_5946_;
goto v_reusejp_5932_;
}
v_reusejp_5932_:
{
lean_object* v___x_5935_; uint8_t v_isShared_5936_; uint8_t v_isSharedCheck_5940_; 
v_isSharedCheck_5940_ = !lean_is_exclusive(v_impl_5866_);
if (v_isSharedCheck_5940_ == 0)
{
lean_object* v_unused_5941_; lean_object* v_unused_5942_; lean_object* v_unused_5943_; lean_object* v_unused_5944_; lean_object* v_unused_5945_; 
v_unused_5941_ = lean_ctor_get(v_impl_5866_, 4);
lean_dec(v_unused_5941_);
v_unused_5942_ = lean_ctor_get(v_impl_5866_, 3);
lean_dec(v_unused_5942_);
v_unused_5943_ = lean_ctor_get(v_impl_5866_, 2);
lean_dec(v_unused_5943_);
v_unused_5944_ = lean_ctor_get(v_impl_5866_, 1);
lean_dec(v_unused_5944_);
v_unused_5945_ = lean_ctor_get(v_impl_5866_, 0);
lean_dec(v_unused_5945_);
v___x_5935_ = v_impl_5866_;
v_isShared_5936_ = v_isSharedCheck_5940_;
goto v_resetjp_5934_;
}
else
{
lean_dec(v_impl_5866_);
v___x_5935_ = lean_box(0);
v_isShared_5936_ = v_isSharedCheck_5940_;
goto v_resetjp_5934_;
}
v_resetjp_5934_:
{
lean_object* v___x_5938_; 
if (v_isShared_5936_ == 0)
{
lean_ctor_set(v___x_5935_, 4, v___x_5933_);
lean_ctor_set(v___x_5935_, 3, v_l_5872_);
lean_ctor_set(v___x_5935_, 2, v_v_5871_);
lean_ctor_set(v___x_5935_, 1, v_k_5870_);
lean_ctor_set(v___x_5935_, 0, v___x_5929_);
v___x_5938_ = v___x_5935_;
goto v_reusejp_5937_;
}
else
{
lean_object* v_reuseFailAlloc_5939_; 
v_reuseFailAlloc_5939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5939_, 0, v___x_5929_);
lean_ctor_set(v_reuseFailAlloc_5939_, 1, v_k_5870_);
lean_ctor_set(v_reuseFailAlloc_5939_, 2, v_v_5871_);
lean_ctor_set(v_reuseFailAlloc_5939_, 3, v_l_5872_);
lean_ctor_set(v_reuseFailAlloc_5939_, 4, v___x_5933_);
v___x_5938_ = v_reuseFailAlloc_5939_;
goto v_reusejp_5937_;
}
v_reusejp_5937_:
{
return v___x_5938_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5953_; lean_object* v___x_5954_; lean_object* v___x_5956_; 
v_size_5953_ = lean_ctor_get(v_impl_5866_, 0);
v___x_5954_ = lean_nat_add(v___x_5867_, v_size_5953_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_impl_5866_);
lean_ctor_set(v___x_5378_, 0, v___x_5954_);
v___x_5956_ = v___x_5378_;
goto v_reusejp_5955_;
}
else
{
lean_object* v_reuseFailAlloc_5957_; 
v_reuseFailAlloc_5957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5957_, 0, v___x_5954_);
lean_ctor_set(v_reuseFailAlloc_5957_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5957_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5957_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_5957_, 4, v_impl_5866_);
v___x_5956_ = v_reuseFailAlloc_5957_;
goto v_reusejp_5955_;
}
v_reusejp_5955_:
{
return v___x_5956_;
}
}
}
else
{
if (!lean_is_scalar(v_l_5375_))
{
lean_object* v_l_5958_; 
v_l_5958_ = lean_ctor_get(v_l_5375_, 3);
if (!lean_is_scalar(v_l_5958_))
{
lean_object* v_r_5959_; 
lean_inc_ref(v_l_5958_);
v_r_5959_ = lean_ctor_get(v_l_5375_, 4);
lean_inc(v_r_5959_);
if (!lean_is_scalar(v_r_5959_))
{
lean_object* v_size_5960_; lean_object* v_k_5961_; lean_object* v_v_5962_; lean_object* v___x_5964_; uint8_t v_isShared_5965_; uint8_t v_isSharedCheck_5975_; 
v_size_5960_ = lean_ctor_get(v_l_5375_, 0);
v_k_5961_ = lean_ctor_get(v_l_5375_, 1);
v_v_5962_ = lean_ctor_get(v_l_5375_, 2);
v_isSharedCheck_5975_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5975_ == 0)
{
lean_object* v_unused_5976_; lean_object* v_unused_5977_; 
v_unused_5976_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5976_);
v_unused_5977_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5977_);
v___x_5964_ = v_l_5375_;
v_isShared_5965_ = v_isSharedCheck_5975_;
goto v_resetjp_5963_;
}
else
{
lean_inc(v_v_5962_);
lean_inc(v_k_5961_);
lean_inc(v_size_5960_);
lean_dec(v_l_5375_);
v___x_5964_ = lean_box(0);
v_isShared_5965_ = v_isSharedCheck_5975_;
goto v_resetjp_5963_;
}
v_resetjp_5963_:
{
lean_object* v_size_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5970_; 
v_size_5966_ = lean_ctor_get(v_r_5959_, 0);
v___x_5967_ = lean_nat_add(v___x_5867_, v_size_5960_);
lean_dec(v_size_5960_);
v___x_5968_ = lean_nat_add(v___x_5867_, v_size_5966_);
if (v_isShared_5965_ == 0)
{
lean_ctor_set(v___x_5964_, 4, v_impl_5866_);
lean_ctor_set(v___x_5964_, 3, v_r_5959_);
lean_ctor_set(v___x_5964_, 2, v_v_5374_);
lean_ctor_set(v___x_5964_, 1, v_k_5373_);
lean_ctor_set(v___x_5964_, 0, v___x_5968_);
v___x_5970_ = v___x_5964_;
goto v_reusejp_5969_;
}
else
{
lean_object* v_reuseFailAlloc_5974_; 
v_reuseFailAlloc_5974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5974_, 0, v___x_5968_);
lean_ctor_set(v_reuseFailAlloc_5974_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5974_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5974_, 3, v_r_5959_);
lean_ctor_set(v_reuseFailAlloc_5974_, 4, v_impl_5866_);
v___x_5970_ = v_reuseFailAlloc_5974_;
goto v_reusejp_5969_;
}
v_reusejp_5969_:
{
lean_object* v___x_5972_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v___x_5970_);
lean_ctor_set(v___x_5378_, 3, v_l_5958_);
lean_ctor_set(v___x_5378_, 2, v_v_5962_);
lean_ctor_set(v___x_5378_, 1, v_k_5961_);
lean_ctor_set(v___x_5378_, 0, v___x_5967_);
v___x_5972_ = v___x_5378_;
goto v_reusejp_5971_;
}
else
{
lean_object* v_reuseFailAlloc_5973_; 
v_reuseFailAlloc_5973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5973_, 0, v___x_5967_);
lean_ctor_set(v_reuseFailAlloc_5973_, 1, v_k_5961_);
lean_ctor_set(v_reuseFailAlloc_5973_, 2, v_v_5962_);
lean_ctor_set(v_reuseFailAlloc_5973_, 3, v_l_5958_);
lean_ctor_set(v_reuseFailAlloc_5973_, 4, v___x_5970_);
v___x_5972_ = v_reuseFailAlloc_5973_;
goto v_reusejp_5971_;
}
v_reusejp_5971_:
{
return v___x_5972_;
}
}
}
}
else
{
lean_object* v_k_5978_; lean_object* v_v_5979_; lean_object* v___x_5981_; uint8_t v_isShared_5982_; uint8_t v_isSharedCheck_5990_; 
v_k_5978_ = lean_ctor_get(v_l_5375_, 1);
v_v_5979_ = lean_ctor_get(v_l_5375_, 2);
v_isSharedCheck_5990_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_5990_ == 0)
{
lean_object* v_unused_5991_; lean_object* v_unused_5992_; lean_object* v_unused_5993_; 
v_unused_5991_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_5991_);
v_unused_5992_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_5992_);
v_unused_5993_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_5993_);
v___x_5981_ = v_l_5375_;
v_isShared_5982_ = v_isSharedCheck_5990_;
goto v_resetjp_5980_;
}
else
{
lean_inc(v_v_5979_);
lean_inc(v_k_5978_);
lean_dec(v_l_5375_);
v___x_5981_ = lean_box(0);
v_isShared_5982_ = v_isSharedCheck_5990_;
goto v_resetjp_5980_;
}
v_resetjp_5980_:
{
lean_object* v___x_5983_; lean_object* v___x_5985_; 
v___x_5983_ = lean_unsigned_to_nat(3u);
if (v_isShared_5982_ == 0)
{
lean_ctor_set(v___x_5981_, 3, v_r_5959_);
lean_ctor_set(v___x_5981_, 2, v_v_5374_);
lean_ctor_set(v___x_5981_, 1, v_k_5373_);
lean_ctor_set(v___x_5981_, 0, v___x_5867_);
v___x_5985_ = v___x_5981_;
goto v_reusejp_5984_;
}
else
{
lean_object* v_reuseFailAlloc_5989_; 
v_reuseFailAlloc_5989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5989_, 0, v___x_5867_);
lean_ctor_set(v_reuseFailAlloc_5989_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_5989_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_5989_, 3, v_r_5959_);
lean_ctor_set(v_reuseFailAlloc_5989_, 4, v_r_5959_);
v___x_5985_ = v_reuseFailAlloc_5989_;
goto v_reusejp_5984_;
}
v_reusejp_5984_:
{
lean_object* v___x_5987_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v___x_5985_);
lean_ctor_set(v___x_5378_, 3, v_l_5958_);
lean_ctor_set(v___x_5378_, 2, v_v_5979_);
lean_ctor_set(v___x_5378_, 1, v_k_5978_);
lean_ctor_set(v___x_5378_, 0, v___x_5983_);
v___x_5987_ = v___x_5378_;
goto v_reusejp_5986_;
}
else
{
lean_object* v_reuseFailAlloc_5988_; 
v_reuseFailAlloc_5988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5988_, 0, v___x_5983_);
lean_ctor_set(v_reuseFailAlloc_5988_, 1, v_k_5978_);
lean_ctor_set(v_reuseFailAlloc_5988_, 2, v_v_5979_);
lean_ctor_set(v_reuseFailAlloc_5988_, 3, v_l_5958_);
lean_ctor_set(v_reuseFailAlloc_5988_, 4, v___x_5985_);
v___x_5987_ = v_reuseFailAlloc_5988_;
goto v_reusejp_5986_;
}
v_reusejp_5986_:
{
return v___x_5987_;
}
}
}
}
}
else
{
lean_object* v_r_5994_; 
v_r_5994_ = lean_ctor_get(v_l_5375_, 4);
lean_inc(v_r_5994_);
if (!lean_is_scalar(v_r_5994_))
{
lean_object* v_k_5995_; lean_object* v_v_5996_; lean_object* v___x_5998_; uint8_t v_isShared_5999_; uint8_t v_isSharedCheck_6019_; 
lean_inc(v_l_5958_);
v_k_5995_ = lean_ctor_get(v_l_5375_, 1);
v_v_5996_ = lean_ctor_get(v_l_5375_, 2);
v_isSharedCheck_6019_ = !lean_is_exclusive(v_l_5375_);
if (v_isSharedCheck_6019_ == 0)
{
lean_object* v_unused_6020_; lean_object* v_unused_6021_; lean_object* v_unused_6022_; 
v_unused_6020_ = lean_ctor_get(v_l_5375_, 4);
lean_dec(v_unused_6020_);
v_unused_6021_ = lean_ctor_get(v_l_5375_, 3);
lean_dec(v_unused_6021_);
v_unused_6022_ = lean_ctor_get(v_l_5375_, 0);
lean_dec(v_unused_6022_);
v___x_5998_ = v_l_5375_;
v_isShared_5999_ = v_isSharedCheck_6019_;
goto v_resetjp_5997_;
}
else
{
lean_inc(v_v_5996_);
lean_inc(v_k_5995_);
lean_dec(v_l_5375_);
v___x_5998_ = lean_box(0);
v_isShared_5999_ = v_isSharedCheck_6019_;
goto v_resetjp_5997_;
}
v_resetjp_5997_:
{
lean_object* v_k_6000_; lean_object* v_v_6001_; lean_object* v___x_6003_; uint8_t v_isShared_6004_; uint8_t v_isSharedCheck_6015_; 
v_k_6000_ = lean_ctor_get(v_r_5994_, 1);
v_v_6001_ = lean_ctor_get(v_r_5994_, 2);
v_isSharedCheck_6015_ = !lean_is_exclusive(v_r_5994_);
if (v_isSharedCheck_6015_ == 0)
{
lean_object* v_unused_6016_; lean_object* v_unused_6017_; lean_object* v_unused_6018_; 
v_unused_6016_ = lean_ctor_get(v_r_5994_, 4);
lean_dec(v_unused_6016_);
v_unused_6017_ = lean_ctor_get(v_r_5994_, 3);
lean_dec(v_unused_6017_);
v_unused_6018_ = lean_ctor_get(v_r_5994_, 0);
lean_dec(v_unused_6018_);
v___x_6003_ = v_r_5994_;
v_isShared_6004_ = v_isSharedCheck_6015_;
goto v_resetjp_6002_;
}
else
{
lean_inc(v_v_6001_);
lean_inc(v_k_6000_);
lean_dec(v_r_5994_);
v___x_6003_ = lean_box(0);
v_isShared_6004_ = v_isSharedCheck_6015_;
goto v_resetjp_6002_;
}
v_resetjp_6002_:
{
lean_object* v___x_6005_; lean_object* v___x_6007_; 
v___x_6005_ = lean_unsigned_to_nat(3u);
if (v_isShared_6004_ == 0)
{
lean_ctor_set(v___x_6003_, 4, v_l_5958_);
lean_ctor_set(v___x_6003_, 3, v_l_5958_);
lean_ctor_set(v___x_6003_, 2, v_v_5996_);
lean_ctor_set(v___x_6003_, 1, v_k_5995_);
lean_ctor_set(v___x_6003_, 0, v___x_5867_);
v___x_6007_ = v___x_6003_;
goto v_reusejp_6006_;
}
else
{
lean_object* v_reuseFailAlloc_6014_; 
v_reuseFailAlloc_6014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6014_, 0, v___x_5867_);
lean_ctor_set(v_reuseFailAlloc_6014_, 1, v_k_5995_);
lean_ctor_set(v_reuseFailAlloc_6014_, 2, v_v_5996_);
lean_ctor_set(v_reuseFailAlloc_6014_, 3, v_l_5958_);
lean_ctor_set(v_reuseFailAlloc_6014_, 4, v_l_5958_);
v___x_6007_ = v_reuseFailAlloc_6014_;
goto v_reusejp_6006_;
}
v_reusejp_6006_:
{
lean_object* v___x_6009_; 
if (v_isShared_5999_ == 0)
{
lean_ctor_set(v___x_5998_, 4, v_l_5958_);
lean_ctor_set(v___x_5998_, 2, v_v_5374_);
lean_ctor_set(v___x_5998_, 1, v_k_5373_);
lean_ctor_set(v___x_5998_, 0, v___x_5867_);
v___x_6009_ = v___x_5998_;
goto v_reusejp_6008_;
}
else
{
lean_object* v_reuseFailAlloc_6013_; 
v_reuseFailAlloc_6013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6013_, 0, v___x_5867_);
lean_ctor_set(v_reuseFailAlloc_6013_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_6013_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_6013_, 3, v_l_5958_);
lean_ctor_set(v_reuseFailAlloc_6013_, 4, v_l_5958_);
v___x_6009_ = v_reuseFailAlloc_6013_;
goto v_reusejp_6008_;
}
v_reusejp_6008_:
{
lean_object* v___x_6011_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v___x_6009_);
lean_ctor_set(v___x_5378_, 3, v___x_6007_);
lean_ctor_set(v___x_5378_, 2, v_v_6001_);
lean_ctor_set(v___x_5378_, 1, v_k_6000_);
lean_ctor_set(v___x_5378_, 0, v___x_6005_);
v___x_6011_ = v___x_5378_;
goto v_reusejp_6010_;
}
else
{
lean_object* v_reuseFailAlloc_6012_; 
v_reuseFailAlloc_6012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6012_, 0, v___x_6005_);
lean_ctor_set(v_reuseFailAlloc_6012_, 1, v_k_6000_);
lean_ctor_set(v_reuseFailAlloc_6012_, 2, v_v_6001_);
lean_ctor_set(v_reuseFailAlloc_6012_, 3, v___x_6007_);
lean_ctor_set(v_reuseFailAlloc_6012_, 4, v___x_6009_);
v___x_6011_ = v_reuseFailAlloc_6012_;
goto v_reusejp_6010_;
}
v_reusejp_6010_:
{
return v___x_6011_;
}
}
}
}
}
}
else
{
lean_object* v___x_6023_; lean_object* v___x_6025_; 
v___x_6023_ = lean_unsigned_to_nat(2u);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_r_5994_);
lean_ctor_set(v___x_5378_, 0, v___x_6023_);
v___x_6025_ = v___x_5378_;
goto v_reusejp_6024_;
}
else
{
lean_object* v_reuseFailAlloc_6026_; 
v_reuseFailAlloc_6026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6026_, 0, v___x_6023_);
lean_ctor_set(v_reuseFailAlloc_6026_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_6026_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_6026_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_6026_, 4, v_r_5994_);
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
else
{
lean_object* v___x_6028_; 
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 4, v_l_5375_);
lean_ctor_set(v___x_5378_, 0, v___x_5867_);
v___x_6028_ = v___x_5378_;
goto v_reusejp_6027_;
}
else
{
lean_object* v_reuseFailAlloc_6029_; 
v_reuseFailAlloc_6029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6029_, 0, v___x_5867_);
lean_ctor_set(v_reuseFailAlloc_6029_, 1, v_k_5373_);
lean_ctor_set(v_reuseFailAlloc_6029_, 2, v_v_5374_);
lean_ctor_set(v_reuseFailAlloc_6029_, 3, v_l_5375_);
lean_ctor_set(v_reuseFailAlloc_6029_, 4, v_l_5375_);
v___x_6028_ = v_reuseFailAlloc_6029_;
goto v_reusejp_6027_;
}
v_reusejp_6027_:
{
return v___x_6028_;
}
}
}
}
}
}
}
else
{
return v_t_5372_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_6032_, lean_object* v_t_6033_){
_start:
{
lean_object* v_res_6034_; 
v_res_6034_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6032_, v_t_6033_);
lean_dec(v_k_6032_);
return v_res_6034_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_6035_, lean_object* v_x_6036_){
_start:
{
if (!lean_is_scalar(v_x_6036_))
{
lean_object* v_k_6037_; lean_object* v_l_6038_; lean_object* v_r_6039_; lean_object* v___x_6040_; lean_object* v_ileans_6041_; lean_object* v_workers_6042_; lean_object* v___x_6044_; uint8_t v_isShared_6045_; uint8_t v_isSharedCheck_6051_; 
v_k_6037_ = lean_ctor_get(v_x_6036_, 1);
v_l_6038_ = lean_ctor_get(v_x_6036_, 3);
v_r_6039_ = lean_ctor_get(v_x_6036_, 4);
v___x_6040_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6035_, v_l_6038_);
v_ileans_6041_ = lean_ctor_get(v___x_6040_, 0);
v_workers_6042_ = lean_ctor_get(v___x_6040_, 1);
v_isSharedCheck_6051_ = !lean_is_exclusive(v___x_6040_);
if (v_isSharedCheck_6051_ == 0)
{
v___x_6044_ = v___x_6040_;
v_isShared_6045_ = v_isSharedCheck_6051_;
goto v_resetjp_6043_;
}
else
{
lean_inc(v_workers_6042_);
lean_inc(v_ileans_6041_);
lean_dec(v___x_6040_);
v___x_6044_ = lean_box(0);
v_isShared_6045_ = v_isSharedCheck_6051_;
goto v_resetjp_6043_;
}
v_resetjp_6043_:
{
lean_object* v___x_6046_; lean_object* v___x_6048_; 
v___x_6046_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6037_, v_ileans_6041_);
if (v_isShared_6045_ == 0)
{
lean_ctor_set(v___x_6044_, 0, v___x_6046_);
v___x_6048_ = v___x_6044_;
goto v_reusejp_6047_;
}
else
{
lean_object* v_reuseFailAlloc_6050_; 
v_reuseFailAlloc_6050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6050_, 0, v___x_6046_);
lean_ctor_set(v_reuseFailAlloc_6050_, 1, v_workers_6042_);
v___x_6048_ = v_reuseFailAlloc_6050_;
goto v_reusejp_6047_;
}
v_reusejp_6047_:
{
v_init_6035_ = v___x_6048_;
v_x_6036_ = v_r_6039_;
goto _start;
}
}
}
else
{
return v_init_6035_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_6052_, lean_object* v_x_6053_){
_start:
{
lean_object* v_res_6054_; 
v_res_6054_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6052_, v_x_6053_);
lean_dec(v_x_6053_);
return v_res_6054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_6055_, lean_object* v_path_6056_){
_start:
{
lean_object* v_ileans_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; 
v_ileans_6057_ = lean_ctor_get(v_self_6055_, 0);
lean_inc(v_ileans_6057_);
v___x_6058_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6056_, v_ileans_6057_);
v___x_6059_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_6055_, v___x_6058_);
lean_dec(v___x_6058_);
return v___x_6059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_6060_, lean_object* v_path_6061_){
_start:
{
lean_object* v_res_6062_; 
v_res_6062_ = l_Lean_Server_References_removeIlean(v_self_6060_, v_path_6061_);
lean_dec_ref(v_path_6061_);
return v_res_6062_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_6063_, lean_object* v_k_6064_, lean_object* v_t_6065_, lean_object* v_h_6066_){
_start:
{
lean_object* v___x_6067_; 
v___x_6067_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6064_, v_t_6065_);
return v___x_6067_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_6068_, lean_object* v_k_6069_, lean_object* v_t_6070_, lean_object* v_h_6071_){
_start:
{
lean_object* v_res_6072_; 
v_res_6072_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_6068_, v_k_6069_, v_t_6070_, v_h_6071_);
lean_dec(v_k_6069_);
return v_res_6072_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_6073_, lean_object* v_t_6074_, lean_object* v_hl_6075_){
_start:
{
lean_object* v___x_6076_; 
v___x_6076_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6073_, v_t_6074_);
return v___x_6076_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_6077_, lean_object* v_t_6078_, lean_object* v_hl_6079_){
_start:
{
lean_object* v_res_6080_; 
v_res_6080_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_6077_, v_t_6078_, v_hl_6079_);
lean_dec_ref(v_path_6077_);
return v_res_6080_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_6081_, lean_object* v_t_6082_){
_start:
{
lean_object* v___x_6083_; 
v___x_6083_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6081_, v_t_6082_);
return v___x_6083_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_6084_, lean_object* v_t_6085_){
_start:
{
lean_object* v_res_6086_; 
v_res_6086_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_6084_, v_t_6085_);
lean_dec(v_t_6085_);
return v_res_6086_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_6087_, lean_object* v_k_6088_){
_start:
{
if (!lean_is_scalar(v_t_6087_))
{
lean_object* v_k_6089_; lean_object* v_v_6090_; lean_object* v_l_6091_; lean_object* v_r_6092_; uint8_t v___x_6093_; 
v_k_6089_ = lean_ctor_get(v_t_6087_, 1);
v_v_6090_ = lean_ctor_get(v_t_6087_, 2);
v_l_6091_ = lean_ctor_get(v_t_6087_, 3);
v_r_6092_ = lean_ctor_get(v_t_6087_, 4);
v___x_6093_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_6088_, v_k_6089_);
switch(v___x_6093_)
{
case 0:
{
v_t_6087_ = v_l_6091_;
goto _start;
}
case 1:
{
lean_object* v___x_6095_; 
lean_inc(v_v_6090_);
v___x_6095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6095_, 0, v_v_6090_);
return v___x_6095_;
}
default: 
{
v_t_6087_ = v_r_6092_;
goto _start;
}
}
}
else
{
lean_object* v___x_6097_; 
v___x_6097_ = lean_box(0);
return v___x_6097_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_6098_, lean_object* v_k_6099_){
_start:
{
lean_object* v_res_6100_; 
v_res_6100_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6098_, v_k_6099_);
lean_dec(v_k_6099_);
lean_dec(v_t_6098_);
return v_res_6100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_6101_, lean_object* v_name_6102_, lean_object* v_moduleUri_6103_, lean_object* v_version_6104_, lean_object* v_directImports_6105_, uint8_t v_isSetupFailure_6106_){
_start:
{
lean_object* v___x_6108_; lean_object* v___x_6109_; 
v___x_6108_ = lean_box(1);
v___x_6109_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_6105_);
if (lean_ptr_tag(v___x_6109_) == 0)
{
lean_object* v_a_6110_; lean_object* v___x_6112_; uint8_t v_isShared_6113_; uint8_t v_isSharedCheck_6175_; 
v_a_6110_ = lean_ctor_get(v___x_6109_, 0);
v_isSharedCheck_6175_ = !lean_is_exclusive(v___x_6109_);
if (v_isSharedCheck_6175_ == 0)
{
v___x_6112_ = v___x_6109_;
v_isShared_6113_ = v_isSharedCheck_6175_;
goto v_resetjp_6111_;
}
else
{
lean_inc(v_a_6110_);
lean_dec(v___x_6109_);
v___x_6112_ = lean_box(0);
v_isShared_6113_ = v_isSharedCheck_6175_;
goto v_resetjp_6111_;
}
v_resetjp_6111_:
{
lean_object* v_ileans_6114_; lean_object* v_workers_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; 
v_ileans_6114_ = lean_ctor_get(v_self_6101_, 0);
v_workers_6115_ = lean_ctor_get(v_self_6101_, 1);
v___x_6116_ = lean_box(v_isSetupFailure_6106_);
v___x_6117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6117_, 0, v___x_6116_);
v___x_6118_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6115_, v_name_6102_);
if (lean_obj_tag(v___x_6118_) == 1)
{
lean_object* v_val_6119_; lean_object* v_version_6120_; lean_object* v_refs_6121_; lean_object* v_decls_6122_; lean_object* v___x_6124_; uint8_t v_isShared_6125_; uint8_t v_isSharedCheck_6157_; 
v_val_6119_ = lean_ctor_get(v___x_6118_, 0);
lean_inc(v_val_6119_);
lean_dec_ref_known(v___x_6118_, 1);
v_version_6120_ = lean_ctor_get(v_val_6119_, 1);
v_refs_6121_ = lean_ctor_get(v_val_6119_, 4);
v_decls_6122_ = lean_ctor_get(v_val_6119_, 5);
v_isSharedCheck_6157_ = !lean_is_exclusive(v_val_6119_);
if (v_isSharedCheck_6157_ == 0)
{
lean_object* v_unused_6158_; lean_object* v_unused_6159_; lean_object* v_unused_6160_; 
v_unused_6158_ = lean_ctor_get(v_val_6119_, 3);
lean_dec(v_unused_6158_);
v_unused_6159_ = lean_ctor_get(v_val_6119_, 2);
lean_dec(v_unused_6159_);
v_unused_6160_ = lean_ctor_get(v_val_6119_, 0);
lean_dec(v_unused_6160_);
v___x_6124_ = v_val_6119_;
v_isShared_6125_ = v_isSharedCheck_6157_;
goto v_resetjp_6123_;
}
else
{
lean_inc(v_decls_6122_);
lean_inc(v_refs_6121_);
lean_inc(v_version_6120_);
lean_dec(v_val_6119_);
v___x_6124_ = lean_box(0);
v_isShared_6125_ = v_isSharedCheck_6157_;
goto v_resetjp_6123_;
}
v_resetjp_6123_:
{
uint8_t v___x_6126_; 
v___x_6126_ = lean_nat_dec_lt(v_version_6104_, v_version_6120_);
if (v___x_6126_ == 0)
{
lean_object* v___x_6128_; uint8_t v_isShared_6129_; uint8_t v_isSharedCheck_6151_; 
lean_inc(v_workers_6115_);
lean_inc(v_ileans_6114_);
v_isSharedCheck_6151_ = !lean_is_exclusive(v_self_6101_);
if (v_isSharedCheck_6151_ == 0)
{
lean_object* v_unused_6152_; lean_object* v_unused_6153_; 
v_unused_6152_ = lean_ctor_get(v_self_6101_, 1);
lean_dec(v_unused_6152_);
v_unused_6153_ = lean_ctor_get(v_self_6101_, 0);
lean_dec(v_unused_6153_);
v___x_6128_ = v_self_6101_;
v_isShared_6129_ = v_isSharedCheck_6151_;
goto v_resetjp_6127_;
}
else
{
lean_dec(v_self_6101_);
v___x_6128_ = lean_box(0);
v_isShared_6129_ = v_isSharedCheck_6151_;
goto v_resetjp_6127_;
}
v_resetjp_6127_:
{
uint8_t v___x_6130_; 
v___x_6130_ = lean_nat_dec_eq(v_version_6104_, v_version_6120_);
lean_dec(v_version_6120_);
if (v___x_6130_ == 0)
{
lean_object* v___x_6132_; 
lean_dec(v_decls_6122_);
lean_dec(v_refs_6121_);
if (v_isShared_6125_ == 0)
{
lean_ctor_set(v___x_6124_, 5, v___x_6108_);
lean_ctor_set(v___x_6124_, 4, v___x_6108_);
lean_ctor_set(v___x_6124_, 3, v___x_6117_);
lean_ctor_set(v___x_6124_, 2, v_a_6110_);
lean_ctor_set(v___x_6124_, 1, v_version_6104_);
lean_ctor_set(v___x_6124_, 0, v_moduleUri_6103_);
v___x_6132_ = v___x_6124_;
goto v_reusejp_6131_;
}
else
{
lean_object* v_reuseFailAlloc_6140_; 
v_reuseFailAlloc_6140_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6140_, 0, v_moduleUri_6103_);
lean_ctor_set(v_reuseFailAlloc_6140_, 1, v_version_6104_);
lean_ctor_set(v_reuseFailAlloc_6140_, 2, v_a_6110_);
lean_ctor_set(v_reuseFailAlloc_6140_, 3, v___x_6117_);
lean_ctor_set(v_reuseFailAlloc_6140_, 4, v___x_6108_);
lean_ctor_set(v_reuseFailAlloc_6140_, 5, v___x_6108_);
v___x_6132_ = v_reuseFailAlloc_6140_;
goto v_reusejp_6131_;
}
v_reusejp_6131_:
{
lean_object* v___x_6133_; lean_object* v___x_6135_; 
v___x_6133_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6102_, v___x_6132_, v_workers_6115_);
if (v_isShared_6129_ == 0)
{
lean_ctor_set(v___x_6128_, 1, v___x_6133_);
v___x_6135_ = v___x_6128_;
goto v_reusejp_6134_;
}
else
{
lean_object* v_reuseFailAlloc_6139_; 
v_reuseFailAlloc_6139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6139_, 0, v_ileans_6114_);
lean_ctor_set(v_reuseFailAlloc_6139_, 1, v___x_6133_);
v___x_6135_ = v_reuseFailAlloc_6139_;
goto v_reusejp_6134_;
}
v_reusejp_6134_:
{
lean_object* v___x_6137_; 
if (v_isShared_6113_ == 0)
{
lean_ctor_set(v___x_6112_, 0, v___x_6135_);
v___x_6137_ = v___x_6112_;
goto v_reusejp_6136_;
}
else
{
lean_object* v_reuseFailAlloc_6138_; 
v_reuseFailAlloc_6138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6138_, 0, v___x_6135_);
v___x_6137_ = v_reuseFailAlloc_6138_;
goto v_reusejp_6136_;
}
v_reusejp_6136_:
{
return v___x_6137_;
}
}
}
}
else
{
lean_object* v___x_6142_; 
if (v_isShared_6125_ == 0)
{
lean_ctor_set(v___x_6124_, 3, v___x_6117_);
lean_ctor_set(v___x_6124_, 2, v_a_6110_);
lean_ctor_set(v___x_6124_, 1, v_version_6104_);
lean_ctor_set(v___x_6124_, 0, v_moduleUri_6103_);
v___x_6142_ = v___x_6124_;
goto v_reusejp_6141_;
}
else
{
lean_object* v_reuseFailAlloc_6150_; 
v_reuseFailAlloc_6150_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6150_, 0, v_moduleUri_6103_);
lean_ctor_set(v_reuseFailAlloc_6150_, 1, v_version_6104_);
lean_ctor_set(v_reuseFailAlloc_6150_, 2, v_a_6110_);
lean_ctor_set(v_reuseFailAlloc_6150_, 3, v___x_6117_);
lean_ctor_set(v_reuseFailAlloc_6150_, 4, v_refs_6121_);
lean_ctor_set(v_reuseFailAlloc_6150_, 5, v_decls_6122_);
v___x_6142_ = v_reuseFailAlloc_6150_;
goto v_reusejp_6141_;
}
v_reusejp_6141_:
{
lean_object* v___x_6143_; lean_object* v___x_6145_; 
v___x_6143_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6102_, v___x_6142_, v_workers_6115_);
if (v_isShared_6129_ == 0)
{
lean_ctor_set(v___x_6128_, 1, v___x_6143_);
v___x_6145_ = v___x_6128_;
goto v_reusejp_6144_;
}
else
{
lean_object* v_reuseFailAlloc_6149_; 
v_reuseFailAlloc_6149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6149_, 0, v_ileans_6114_);
lean_ctor_set(v_reuseFailAlloc_6149_, 1, v___x_6143_);
v___x_6145_ = v_reuseFailAlloc_6149_;
goto v_reusejp_6144_;
}
v_reusejp_6144_:
{
lean_object* v___x_6147_; 
if (v_isShared_6113_ == 0)
{
lean_ctor_set(v___x_6112_, 0, v___x_6145_);
v___x_6147_ = v___x_6112_;
goto v_reusejp_6146_;
}
else
{
lean_object* v_reuseFailAlloc_6148_; 
v_reuseFailAlloc_6148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6148_, 0, v___x_6145_);
v___x_6147_ = v_reuseFailAlloc_6148_;
goto v_reusejp_6146_;
}
v_reusejp_6146_:
{
return v___x_6147_;
}
}
}
}
}
}
else
{
lean_object* v___x_6155_; 
lean_del_object(v___x_6124_);
lean_dec(v_decls_6122_);
lean_dec(v_refs_6121_);
lean_dec(v_version_6120_);
lean_dec_ref_known(v___x_6117_, 1);
lean_dec(v_a_6110_);
lean_dec(v_version_6104_);
lean_dec_ref(v_moduleUri_6103_);
lean_dec(v_name_6102_);
if (v_isShared_6113_ == 0)
{
lean_ctor_set(v___x_6112_, 0, v_self_6101_);
v___x_6155_ = v___x_6112_;
goto v_reusejp_6154_;
}
else
{
lean_object* v_reuseFailAlloc_6156_; 
v_reuseFailAlloc_6156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6156_, 0, v_self_6101_);
v___x_6155_ = v_reuseFailAlloc_6156_;
goto v_reusejp_6154_;
}
v_reusejp_6154_:
{
return v___x_6155_;
}
}
}
}
else
{
lean_object* v___x_6162_; uint8_t v_isShared_6163_; uint8_t v_isSharedCheck_6172_; 
lean_inc(v_workers_6115_);
lean_inc(v_ileans_6114_);
lean_dec(v___x_6118_);
v_isSharedCheck_6172_ = !lean_is_exclusive(v_self_6101_);
if (v_isSharedCheck_6172_ == 0)
{
lean_object* v_unused_6173_; lean_object* v_unused_6174_; 
v_unused_6173_ = lean_ctor_get(v_self_6101_, 1);
lean_dec(v_unused_6173_);
v_unused_6174_ = lean_ctor_get(v_self_6101_, 0);
lean_dec(v_unused_6174_);
v___x_6162_ = v_self_6101_;
v_isShared_6163_ = v_isSharedCheck_6172_;
goto v_resetjp_6161_;
}
else
{
lean_dec(v_self_6101_);
v___x_6162_ = lean_box(0);
v_isShared_6163_ = v_isSharedCheck_6172_;
goto v_resetjp_6161_;
}
v_resetjp_6161_:
{
lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6167_; 
v___x_6164_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6164_, 0, v_moduleUri_6103_);
lean_ctor_set(v___x_6164_, 1, v_version_6104_);
lean_ctor_set(v___x_6164_, 2, v_a_6110_);
lean_ctor_set(v___x_6164_, 3, v___x_6117_);
lean_ctor_set(v___x_6164_, 4, v___x_6108_);
lean_ctor_set(v___x_6164_, 5, v___x_6108_);
v___x_6165_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6102_, v___x_6164_, v_workers_6115_);
if (v_isShared_6163_ == 0)
{
lean_ctor_set(v___x_6162_, 1, v___x_6165_);
v___x_6167_ = v___x_6162_;
goto v_reusejp_6166_;
}
else
{
lean_object* v_reuseFailAlloc_6171_; 
v_reuseFailAlloc_6171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6171_, 0, v_ileans_6114_);
lean_ctor_set(v_reuseFailAlloc_6171_, 1, v___x_6165_);
v___x_6167_ = v_reuseFailAlloc_6171_;
goto v_reusejp_6166_;
}
v_reusejp_6166_:
{
lean_object* v___x_6169_; 
if (v_isShared_6113_ == 0)
{
lean_ctor_set(v___x_6112_, 0, v___x_6167_);
v___x_6169_ = v___x_6112_;
goto v_reusejp_6168_;
}
else
{
lean_object* v_reuseFailAlloc_6170_; 
v_reuseFailAlloc_6170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6170_, 0, v___x_6167_);
v___x_6169_ = v_reuseFailAlloc_6170_;
goto v_reusejp_6168_;
}
v_reusejp_6168_:
{
return v___x_6169_;
}
}
}
}
}
}
else
{
lean_object* v_a_6176_; lean_object* v___x_6178_; uint8_t v_isShared_6179_; uint8_t v_isSharedCheck_6183_; 
lean_dec(v_version_6104_);
lean_dec_ref(v_moduleUri_6103_);
lean_dec(v_name_6102_);
lean_dec_ref(v_self_6101_);
v_a_6176_ = lean_ctor_get(v___x_6109_, 0);
v_isSharedCheck_6183_ = !lean_is_exclusive(v___x_6109_);
if (v_isSharedCheck_6183_ == 0)
{
v___x_6178_ = v___x_6109_;
v_isShared_6179_ = v_isSharedCheck_6183_;
goto v_resetjp_6177_;
}
else
{
lean_inc(v_a_6176_);
lean_dec(v___x_6109_);
v___x_6178_ = lean_box(0);
v_isShared_6179_ = v_isSharedCheck_6183_;
goto v_resetjp_6177_;
}
v_resetjp_6177_:
{
lean_object* v___x_6181_; 
if (v_isShared_6179_ == 0)
{
v___x_6181_ = v___x_6178_;
goto v_reusejp_6180_;
}
else
{
lean_object* v_reuseFailAlloc_6182_; 
v_reuseFailAlloc_6182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6182_, 0, v_a_6176_);
v___x_6181_ = v_reuseFailAlloc_6182_;
goto v_reusejp_6180_;
}
v_reusejp_6180_:
{
return v___x_6181_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_6184_, lean_object* v_name_6185_, lean_object* v_moduleUri_6186_, lean_object* v_version_6187_, lean_object* v_directImports_6188_, lean_object* v_isSetupFailure_6189_, lean_object* v_a_6190_){
_start:
{
uint8_t v_isSetupFailure_boxed_6191_; lean_object* v_res_6192_; 
v_isSetupFailure_boxed_6191_ = lean_unbox(v_isSetupFailure_6189_);
v_res_6192_ = l_Lean_Server_References_updateWorkerSetupInfo(v_self_6184_, v_name_6185_, v_moduleUri_6186_, v_version_6187_, v_directImports_6188_, v_isSetupFailure_boxed_6191_);
lean_dec_ref(v_directImports_6188_);
return v_res_6192_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_6193_, lean_object* v_t_6194_, lean_object* v_k_6195_){
_start:
{
lean_object* v___x_6196_; 
v___x_6196_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6194_, v_k_6195_);
return v___x_6196_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_6197_, lean_object* v_t_6198_, lean_object* v_k_6199_){
_start:
{
lean_object* v_res_6200_; 
v_res_6200_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_6197_, v_t_6198_, v_k_6199_);
lean_dec(v_k_6199_);
lean_dec(v_t_6198_);
return v_res_6200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_6201_, lean_object* v_____s_6202_){
_start:
{
lean_object* v_fst_6203_; lean_object* v_snd_6204_; lean_object* v_r_6205_; lean_object* v___x_6206_; 
v_fst_6203_ = lean_ctor_get(v_x_6201_, 0);
lean_inc(v_fst_6203_);
v_snd_6204_ = lean_ctor_get(v_x_6201_, 1);
lean_inc(v_snd_6204_);
lean_dec_ref(v_x_6201_);
v_r_6205_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_6203_, v_snd_6204_, v_____s_6202_);
v___x_6206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6206_, 0, v_r_6205_);
return v___x_6206_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_6207_, lean_object* v_k_6208_, lean_object* v_fallback_6209_){
_start:
{
if (!lean_is_scalar(v_t_6207_))
{
lean_object* v_k_6210_; lean_object* v_v_6211_; lean_object* v_l_6212_; lean_object* v_r_6213_; uint8_t v___x_6214_; 
v_k_6210_ = lean_ctor_get(v_t_6207_, 1);
v_v_6211_ = lean_ctor_get(v_t_6207_, 2);
v_l_6212_ = lean_ctor_get(v_t_6207_, 3);
v_r_6213_ = lean_ctor_get(v_t_6207_, 4);
v___x_6214_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6208_, v_k_6210_);
switch(v___x_6214_)
{
case 0:
{
v_t_6207_ = v_l_6212_;
goto _start;
}
case 1:
{
lean_inc(v_v_6211_);
return v_v_6211_;
}
default: 
{
v_t_6207_ = v_r_6213_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_6209_);
return v_fallback_6209_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_6217_, lean_object* v_k_6218_, lean_object* v_fallback_6219_){
_start:
{
lean_object* v_res_6220_; 
v_res_6220_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6217_, v_k_6218_, v_fallback_6219_);
lean_dec(v_fallback_6219_);
lean_dec_ref(v_k_6218_);
lean_dec(v_t_6217_);
return v_res_6220_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_6221_, lean_object* v_x_6222_){
_start:
{
if (!lean_is_scalar(v_x_6222_))
{
lean_object* v_k_6223_; lean_object* v_v_6224_; lean_object* v_l_6225_; lean_object* v_r_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; 
v_k_6223_ = lean_ctor_get(v_x_6222_, 1);
lean_inc(v_k_6223_);
v_v_6224_ = lean_ctor_get(v_x_6222_, 2);
lean_inc(v_v_6224_);
v_l_6225_ = lean_ctor_get(v_x_6222_, 3);
lean_inc(v_l_6225_);
v_r_6226_ = lean_ctor_get(v_x_6222_, 4);
lean_inc(v_r_6226_);
lean_dec_ref_known(v_x_6222_, 5);
v___x_6227_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6221_, v_l_6225_);
v___x_6228_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_6229_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_6227_, v_k_6223_, v___x_6228_);
v___x_6230_ = l_Lean_Lsp_RefInfo_merge(v___x_6229_, v_v_6224_);
v___x_6231_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_6223_, v___x_6230_, v___x_6227_);
v_init_6221_ = v___x_6231_;
v_x_6222_ = v_r_6226_;
goto _start;
}
else
{
return v_init_6221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_6234_, lean_object* v_name_6235_, lean_object* v_moduleUri_6236_, lean_object* v_version_6237_, lean_object* v_refs_6238_, lean_object* v_decls_6239_){
_start:
{
lean_object* v_ileans_6241_; lean_object* v_workers_6242_; lean_object* v___x_6243_; 
v_ileans_6241_ = lean_ctor_get(v_self_6234_, 0);
v_workers_6242_ = lean_ctor_get(v_self_6234_, 1);
v___x_6243_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6242_, v_name_6235_);
if (lean_obj_tag(v___x_6243_) == 1)
{
lean_object* v_val_6244_; lean_object* v___x_6246_; uint8_t v_isShared_6247_; uint8_t v_isSharedCheck_6292_; 
v_val_6244_ = lean_ctor_get(v___x_6243_, 0);
v_isSharedCheck_6292_ = !lean_is_exclusive(v___x_6243_);
if (v_isSharedCheck_6292_ == 0)
{
v___x_6246_ = v___x_6243_;
v_isShared_6247_ = v_isSharedCheck_6292_;
goto v_resetjp_6245_;
}
else
{
lean_inc(v_val_6244_);
lean_dec(v___x_6243_);
v___x_6246_ = lean_box(0);
v_isShared_6247_ = v_isSharedCheck_6292_;
goto v_resetjp_6245_;
}
v_resetjp_6245_:
{
lean_object* v_version_6248_; lean_object* v_directImports_6249_; lean_object* v_isSetupFailure_x3f_6250_; lean_object* v_refs_6251_; lean_object* v_decls_6252_; lean_object* v___x_6254_; uint8_t v_isShared_6255_; uint8_t v_isSharedCheck_6290_; 
v_version_6248_ = lean_ctor_get(v_val_6244_, 1);
v_directImports_6249_ = lean_ctor_get(v_val_6244_, 2);
v_isSetupFailure_x3f_6250_ = lean_ctor_get(v_val_6244_, 3);
v_refs_6251_ = lean_ctor_get(v_val_6244_, 4);
v_decls_6252_ = lean_ctor_get(v_val_6244_, 5);
v_isSharedCheck_6290_ = !lean_is_exclusive(v_val_6244_);
if (v_isSharedCheck_6290_ == 0)
{
lean_object* v_unused_6291_; 
v_unused_6291_ = lean_ctor_get(v_val_6244_, 0);
lean_dec(v_unused_6291_);
v___x_6254_ = v_val_6244_;
v_isShared_6255_ = v_isSharedCheck_6290_;
goto v_resetjp_6253_;
}
else
{
lean_inc(v_decls_6252_);
lean_inc(v_refs_6251_);
lean_inc(v_isSetupFailure_x3f_6250_);
lean_inc(v_directImports_6249_);
lean_inc(v_version_6248_);
lean_dec(v_val_6244_);
v___x_6254_ = lean_box(0);
v_isShared_6255_ = v_isSharedCheck_6290_;
goto v_resetjp_6253_;
}
v_resetjp_6253_:
{
uint8_t v___x_6256_; 
v___x_6256_ = lean_nat_dec_lt(v_version_6237_, v_version_6248_);
if (v___x_6256_ == 0)
{
lean_object* v___x_6258_; uint8_t v_isShared_6259_; uint8_t v_isSharedCheck_6284_; 
lean_inc(v_workers_6242_);
lean_inc(v_ileans_6241_);
v_isSharedCheck_6284_ = !lean_is_exclusive(v_self_6234_);
if (v_isSharedCheck_6284_ == 0)
{
lean_object* v_unused_6285_; lean_object* v_unused_6286_; 
v_unused_6285_ = lean_ctor_get(v_self_6234_, 1);
lean_dec(v_unused_6285_);
v_unused_6286_ = lean_ctor_get(v_self_6234_, 0);
lean_dec(v_unused_6286_);
v___x_6258_ = v_self_6234_;
v_isShared_6259_ = v_isSharedCheck_6284_;
goto v_resetjp_6257_;
}
else
{
lean_dec(v_self_6234_);
v___x_6258_ = lean_box(0);
v_isShared_6259_ = v_isSharedCheck_6284_;
goto v_resetjp_6257_;
}
v_resetjp_6257_:
{
uint8_t v___x_6260_; 
v___x_6260_ = lean_nat_dec_eq(v_version_6237_, v_version_6248_);
lean_dec(v_version_6248_);
if (v___x_6260_ == 0)
{
lean_object* v___x_6262_; 
lean_dec(v_decls_6252_);
lean_dec(v_refs_6251_);
if (v_isShared_6255_ == 0)
{
lean_ctor_set(v___x_6254_, 5, v_decls_6239_);
lean_ctor_set(v___x_6254_, 4, v_refs_6238_);
lean_ctor_set(v___x_6254_, 1, v_version_6237_);
lean_ctor_set(v___x_6254_, 0, v_moduleUri_6236_);
v___x_6262_ = v___x_6254_;
goto v_reusejp_6261_;
}
else
{
lean_object* v_reuseFailAlloc_6270_; 
v_reuseFailAlloc_6270_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6270_, 0, v_moduleUri_6236_);
lean_ctor_set(v_reuseFailAlloc_6270_, 1, v_version_6237_);
lean_ctor_set(v_reuseFailAlloc_6270_, 2, v_directImports_6249_);
lean_ctor_set(v_reuseFailAlloc_6270_, 3, v_isSetupFailure_x3f_6250_);
lean_ctor_set(v_reuseFailAlloc_6270_, 4, v_refs_6238_);
lean_ctor_set(v_reuseFailAlloc_6270_, 5, v_decls_6239_);
v___x_6262_ = v_reuseFailAlloc_6270_;
goto v_reusejp_6261_;
}
v_reusejp_6261_:
{
lean_object* v___x_6263_; lean_object* v___x_6265_; 
v___x_6263_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6235_, v___x_6262_, v_workers_6242_);
if (v_isShared_6259_ == 0)
{
lean_ctor_set(v___x_6258_, 1, v___x_6263_);
v___x_6265_ = v___x_6258_;
goto v_reusejp_6264_;
}
else
{
lean_object* v_reuseFailAlloc_6269_; 
v_reuseFailAlloc_6269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6269_, 0, v_ileans_6241_);
lean_ctor_set(v_reuseFailAlloc_6269_, 1, v___x_6263_);
v___x_6265_ = v_reuseFailAlloc_6269_;
goto v_reusejp_6264_;
}
v_reusejp_6264_:
{
lean_object* v___x_6267_; 
if (v_isShared_6247_ == 0)
{
lean_ctor_set_tag(v___x_6246_, 0);
lean_ctor_set(v___x_6246_, 0, v___x_6265_);
v___x_6267_ = v___x_6246_;
goto v_reusejp_6266_;
}
else
{
lean_object* v_reuseFailAlloc_6268_; 
v_reuseFailAlloc_6268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6268_, 0, v___x_6265_);
v___x_6267_ = v_reuseFailAlloc_6268_;
goto v_reusejp_6266_;
}
v_reusejp_6266_:
{
return v___x_6267_;
}
}
}
}
else
{
lean_object* v___f_6271_; lean_object* v_mergedRefs_6272_; lean_object* v_mergedDecls_6273_; lean_object* v___x_6275_; 
v___f_6271_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_6272_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_6251_, v_refs_6238_);
v_mergedDecls_6273_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_6239_, v_decls_6252_, v___f_6271_);
lean_dec(v_decls_6239_);
if (v_isShared_6255_ == 0)
{
lean_ctor_set(v___x_6254_, 5, v_mergedDecls_6273_);
lean_ctor_set(v___x_6254_, 4, v_mergedRefs_6272_);
lean_ctor_set(v___x_6254_, 1, v_version_6237_);
lean_ctor_set(v___x_6254_, 0, v_moduleUri_6236_);
v___x_6275_ = v___x_6254_;
goto v_reusejp_6274_;
}
else
{
lean_object* v_reuseFailAlloc_6283_; 
v_reuseFailAlloc_6283_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6283_, 0, v_moduleUri_6236_);
lean_ctor_set(v_reuseFailAlloc_6283_, 1, v_version_6237_);
lean_ctor_set(v_reuseFailAlloc_6283_, 2, v_directImports_6249_);
lean_ctor_set(v_reuseFailAlloc_6283_, 3, v_isSetupFailure_x3f_6250_);
lean_ctor_set(v_reuseFailAlloc_6283_, 4, v_mergedRefs_6272_);
lean_ctor_set(v_reuseFailAlloc_6283_, 5, v_mergedDecls_6273_);
v___x_6275_ = v_reuseFailAlloc_6283_;
goto v_reusejp_6274_;
}
v_reusejp_6274_:
{
lean_object* v___x_6276_; lean_object* v___x_6278_; 
v___x_6276_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6235_, v___x_6275_, v_workers_6242_);
if (v_isShared_6259_ == 0)
{
lean_ctor_set(v___x_6258_, 1, v___x_6276_);
v___x_6278_ = v___x_6258_;
goto v_reusejp_6277_;
}
else
{
lean_object* v_reuseFailAlloc_6282_; 
v_reuseFailAlloc_6282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6282_, 0, v_ileans_6241_);
lean_ctor_set(v_reuseFailAlloc_6282_, 1, v___x_6276_);
v___x_6278_ = v_reuseFailAlloc_6282_;
goto v_reusejp_6277_;
}
v_reusejp_6277_:
{
lean_object* v___x_6280_; 
if (v_isShared_6247_ == 0)
{
lean_ctor_set_tag(v___x_6246_, 0);
lean_ctor_set(v___x_6246_, 0, v___x_6278_);
v___x_6280_ = v___x_6246_;
goto v_reusejp_6279_;
}
else
{
lean_object* v_reuseFailAlloc_6281_; 
v_reuseFailAlloc_6281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6281_, 0, v___x_6278_);
v___x_6280_ = v_reuseFailAlloc_6281_;
goto v_reusejp_6279_;
}
v_reusejp_6279_:
{
return v___x_6280_;
}
}
}
}
}
}
else
{
lean_object* v___x_6288_; 
lean_del_object(v___x_6254_);
lean_dec(v_decls_6252_);
lean_dec(v_refs_6251_);
lean_dec(v_isSetupFailure_x3f_6250_);
lean_dec_ref(v_directImports_6249_);
lean_dec(v_version_6248_);
lean_dec(v_decls_6239_);
lean_dec(v_refs_6238_);
lean_dec(v_version_6237_);
lean_dec_ref(v_moduleUri_6236_);
lean_dec(v_name_6235_);
if (v_isShared_6247_ == 0)
{
lean_ctor_set_tag(v___x_6246_, 0);
lean_ctor_set(v___x_6246_, 0, v_self_6234_);
v___x_6288_ = v___x_6246_;
goto v_reusejp_6287_;
}
else
{
lean_object* v_reuseFailAlloc_6289_; 
v_reuseFailAlloc_6289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6289_, 0, v_self_6234_);
v___x_6288_ = v_reuseFailAlloc_6289_;
goto v_reusejp_6287_;
}
v_reusejp_6287_:
{
return v___x_6288_;
}
}
}
}
}
else
{
lean_object* v___x_6294_; uint8_t v_isShared_6295_; uint8_t v_isSharedCheck_6304_; 
lean_inc(v_workers_6242_);
lean_inc(v_ileans_6241_);
lean_dec(v___x_6243_);
v_isSharedCheck_6304_ = !lean_is_exclusive(v_self_6234_);
if (v_isSharedCheck_6304_ == 0)
{
lean_object* v_unused_6305_; lean_object* v_unused_6306_; 
v_unused_6305_ = lean_ctor_get(v_self_6234_, 1);
lean_dec(v_unused_6305_);
v_unused_6306_ = lean_ctor_get(v_self_6234_, 0);
lean_dec(v_unused_6306_);
v___x_6294_ = v_self_6234_;
v_isShared_6295_ = v_isSharedCheck_6304_;
goto v_resetjp_6293_;
}
else
{
lean_dec(v_self_6234_);
v___x_6294_ = lean_box(0);
v_isShared_6295_ = v_isSharedCheck_6304_;
goto v_resetjp_6293_;
}
v_resetjp_6293_:
{
lean_object* v___x_6296_; lean_object* v___x_6297_; lean_object* v___x_6298_; lean_object* v___x_6299_; lean_object* v___x_6301_; 
v___x_6296_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6297_ = lean_box(0);
v___x_6298_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6298_, 0, v_moduleUri_6236_);
lean_ctor_set(v___x_6298_, 1, v_version_6237_);
lean_ctor_set(v___x_6298_, 2, v___x_6296_);
lean_ctor_set(v___x_6298_, 3, v___x_6297_);
lean_ctor_set(v___x_6298_, 4, v_refs_6238_);
lean_ctor_set(v___x_6298_, 5, v_decls_6239_);
v___x_6299_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6235_, v___x_6298_, v_workers_6242_);
if (v_isShared_6295_ == 0)
{
lean_ctor_set(v___x_6294_, 1, v___x_6299_);
v___x_6301_ = v___x_6294_;
goto v_reusejp_6300_;
}
else
{
lean_object* v_reuseFailAlloc_6303_; 
v_reuseFailAlloc_6303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6303_, 0, v_ileans_6241_);
lean_ctor_set(v_reuseFailAlloc_6303_, 1, v___x_6299_);
v___x_6301_ = v_reuseFailAlloc_6303_;
goto v_reusejp_6300_;
}
v_reusejp_6300_:
{
lean_object* v___x_6302_; 
v___x_6302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6302_, 0, v___x_6301_);
return v___x_6302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_6307_, lean_object* v_name_6308_, lean_object* v_moduleUri_6309_, lean_object* v_version_6310_, lean_object* v_refs_6311_, lean_object* v_decls_6312_, lean_object* v_a_6313_){
_start:
{
lean_object* v_res_6314_; 
v_res_6314_ = l_Lean_Server_References_updateWorkerRefs(v_self_6307_, v_name_6308_, v_moduleUri_6309_, v_version_6310_, v_refs_6311_, v_decls_6312_);
return v_res_6314_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_6315_, lean_object* v_t_6316_, lean_object* v_k_6317_, lean_object* v_fallback_6318_){
_start:
{
lean_object* v___x_6319_; 
v___x_6319_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6316_, v_k_6317_, v_fallback_6318_);
return v___x_6319_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_6320_, lean_object* v_t_6321_, lean_object* v_k_6322_, lean_object* v_fallback_6323_){
_start:
{
lean_object* v_res_6324_; 
v_res_6324_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_6320_, v_t_6321_, v_k_6322_, v_fallback_6323_);
lean_dec(v_fallback_6323_);
lean_dec_ref(v_k_6322_);
lean_dec(v_t_6321_);
return v_res_6324_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_6325_, lean_object* v_t_6326_){
_start:
{
lean_object* v___x_6327_; 
v___x_6327_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6325_, v_t_6326_);
return v___x_6327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_6328_, lean_object* v_name_6329_, lean_object* v_moduleUri_6330_, lean_object* v_version_6331_, lean_object* v_refs_6332_, lean_object* v_decls_6333_){
_start:
{
lean_object* v_ileans_6335_; lean_object* v_workers_6336_; lean_object* v___x_6337_; 
v_ileans_6335_ = lean_ctor_get(v_self_6328_, 0);
v_workers_6336_ = lean_ctor_get(v_self_6328_, 1);
v___x_6337_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6336_, v_name_6329_);
if (lean_obj_tag(v___x_6337_) == 1)
{
lean_object* v_val_6338_; lean_object* v___x_6340_; uint8_t v_isShared_6341_; uint8_t v_isSharedCheck_6372_; 
v_val_6338_ = lean_ctor_get(v___x_6337_, 0);
v_isSharedCheck_6372_ = !lean_is_exclusive(v___x_6337_);
if (v_isSharedCheck_6372_ == 0)
{
v___x_6340_ = v___x_6337_;
v_isShared_6341_ = v_isSharedCheck_6372_;
goto v_resetjp_6339_;
}
else
{
lean_inc(v_val_6338_);
lean_dec(v___x_6337_);
v___x_6340_ = lean_box(0);
v_isShared_6341_ = v_isSharedCheck_6372_;
goto v_resetjp_6339_;
}
v_resetjp_6339_:
{
lean_object* v_version_6342_; lean_object* v_directImports_6343_; lean_object* v_isSetupFailure_x3f_6344_; lean_object* v___x_6346_; uint8_t v_isShared_6347_; uint8_t v_isSharedCheck_6368_; 
v_version_6342_ = lean_ctor_get(v_val_6338_, 1);
v_directImports_6343_ = lean_ctor_get(v_val_6338_, 2);
v_isSetupFailure_x3f_6344_ = lean_ctor_get(v_val_6338_, 3);
v_isSharedCheck_6368_ = !lean_is_exclusive(v_val_6338_);
if (v_isSharedCheck_6368_ == 0)
{
lean_object* v_unused_6369_; lean_object* v_unused_6370_; lean_object* v_unused_6371_; 
v_unused_6369_ = lean_ctor_get(v_val_6338_, 5);
lean_dec(v_unused_6369_);
v_unused_6370_ = lean_ctor_get(v_val_6338_, 4);
lean_dec(v_unused_6370_);
v_unused_6371_ = lean_ctor_get(v_val_6338_, 0);
lean_dec(v_unused_6371_);
v___x_6346_ = v_val_6338_;
v_isShared_6347_ = v_isSharedCheck_6368_;
goto v_resetjp_6345_;
}
else
{
lean_inc(v_isSetupFailure_x3f_6344_);
lean_inc(v_directImports_6343_);
lean_inc(v_version_6342_);
lean_dec(v_val_6338_);
v___x_6346_ = lean_box(0);
v_isShared_6347_ = v_isSharedCheck_6368_;
goto v_resetjp_6345_;
}
v_resetjp_6345_:
{
uint8_t v___x_6348_; 
v___x_6348_ = lean_nat_dec_lt(v_version_6331_, v_version_6342_);
lean_dec(v_version_6342_);
if (v___x_6348_ == 0)
{
lean_object* v___x_6350_; uint8_t v_isShared_6351_; uint8_t v_isSharedCheck_6362_; 
lean_inc(v_workers_6336_);
lean_inc(v_ileans_6335_);
v_isSharedCheck_6362_ = !lean_is_exclusive(v_self_6328_);
if (v_isSharedCheck_6362_ == 0)
{
lean_object* v_unused_6363_; lean_object* v_unused_6364_; 
v_unused_6363_ = lean_ctor_get(v_self_6328_, 1);
lean_dec(v_unused_6363_);
v_unused_6364_ = lean_ctor_get(v_self_6328_, 0);
lean_dec(v_unused_6364_);
v___x_6350_ = v_self_6328_;
v_isShared_6351_ = v_isSharedCheck_6362_;
goto v_resetjp_6349_;
}
else
{
lean_dec(v_self_6328_);
v___x_6350_ = lean_box(0);
v_isShared_6351_ = v_isSharedCheck_6362_;
goto v_resetjp_6349_;
}
v_resetjp_6349_:
{
lean_object* v___x_6353_; 
if (v_isShared_6347_ == 0)
{
lean_ctor_set(v___x_6346_, 5, v_decls_6333_);
lean_ctor_set(v___x_6346_, 4, v_refs_6332_);
lean_ctor_set(v___x_6346_, 1, v_version_6331_);
lean_ctor_set(v___x_6346_, 0, v_moduleUri_6330_);
v___x_6353_ = v___x_6346_;
goto v_reusejp_6352_;
}
else
{
lean_object* v_reuseFailAlloc_6361_; 
v_reuseFailAlloc_6361_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6361_, 0, v_moduleUri_6330_);
lean_ctor_set(v_reuseFailAlloc_6361_, 1, v_version_6331_);
lean_ctor_set(v_reuseFailAlloc_6361_, 2, v_directImports_6343_);
lean_ctor_set(v_reuseFailAlloc_6361_, 3, v_isSetupFailure_x3f_6344_);
lean_ctor_set(v_reuseFailAlloc_6361_, 4, v_refs_6332_);
lean_ctor_set(v_reuseFailAlloc_6361_, 5, v_decls_6333_);
v___x_6353_ = v_reuseFailAlloc_6361_;
goto v_reusejp_6352_;
}
v_reusejp_6352_:
{
lean_object* v___x_6354_; lean_object* v___x_6356_; 
v___x_6354_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6329_, v___x_6353_, v_workers_6336_);
if (v_isShared_6351_ == 0)
{
lean_ctor_set(v___x_6350_, 1, v___x_6354_);
v___x_6356_ = v___x_6350_;
goto v_reusejp_6355_;
}
else
{
lean_object* v_reuseFailAlloc_6360_; 
v_reuseFailAlloc_6360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6360_, 0, v_ileans_6335_);
lean_ctor_set(v_reuseFailAlloc_6360_, 1, v___x_6354_);
v___x_6356_ = v_reuseFailAlloc_6360_;
goto v_reusejp_6355_;
}
v_reusejp_6355_:
{
lean_object* v___x_6358_; 
if (v_isShared_6341_ == 0)
{
lean_ctor_set_tag(v___x_6340_, 0);
lean_ctor_set(v___x_6340_, 0, v___x_6356_);
v___x_6358_ = v___x_6340_;
goto v_reusejp_6357_;
}
else
{
lean_object* v_reuseFailAlloc_6359_; 
v_reuseFailAlloc_6359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6359_, 0, v___x_6356_);
v___x_6358_ = v_reuseFailAlloc_6359_;
goto v_reusejp_6357_;
}
v_reusejp_6357_:
{
return v___x_6358_;
}
}
}
}
}
else
{
lean_object* v___x_6366_; 
lean_del_object(v___x_6346_);
lean_dec(v_isSetupFailure_x3f_6344_);
lean_dec_ref(v_directImports_6343_);
lean_dec(v_decls_6333_);
lean_dec(v_refs_6332_);
lean_dec(v_version_6331_);
lean_dec_ref(v_moduleUri_6330_);
lean_dec(v_name_6329_);
if (v_isShared_6341_ == 0)
{
lean_ctor_set_tag(v___x_6340_, 0);
lean_ctor_set(v___x_6340_, 0, v_self_6328_);
v___x_6366_ = v___x_6340_;
goto v_reusejp_6365_;
}
else
{
lean_object* v_reuseFailAlloc_6367_; 
v_reuseFailAlloc_6367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6367_, 0, v_self_6328_);
v___x_6366_ = v_reuseFailAlloc_6367_;
goto v_reusejp_6365_;
}
v_reusejp_6365_:
{
return v___x_6366_;
}
}
}
}
}
else
{
lean_object* v___x_6374_; uint8_t v_isShared_6375_; uint8_t v_isSharedCheck_6384_; 
lean_inc(v_workers_6336_);
lean_inc(v_ileans_6335_);
lean_dec(v___x_6337_);
v_isSharedCheck_6384_ = !lean_is_exclusive(v_self_6328_);
if (v_isSharedCheck_6384_ == 0)
{
lean_object* v_unused_6385_; lean_object* v_unused_6386_; 
v_unused_6385_ = lean_ctor_get(v_self_6328_, 1);
lean_dec(v_unused_6385_);
v_unused_6386_ = lean_ctor_get(v_self_6328_, 0);
lean_dec(v_unused_6386_);
v___x_6374_ = v_self_6328_;
v_isShared_6375_ = v_isSharedCheck_6384_;
goto v_resetjp_6373_;
}
else
{
lean_dec(v_self_6328_);
v___x_6374_ = lean_box(0);
v_isShared_6375_ = v_isSharedCheck_6384_;
goto v_resetjp_6373_;
}
v_resetjp_6373_:
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; lean_object* v___x_6381_; 
v___x_6376_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6377_ = lean_box(0);
v___x_6378_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6378_, 0, v_moduleUri_6330_);
lean_ctor_set(v___x_6378_, 1, v_version_6331_);
lean_ctor_set(v___x_6378_, 2, v___x_6376_);
lean_ctor_set(v___x_6378_, 3, v___x_6377_);
lean_ctor_set(v___x_6378_, 4, v_refs_6332_);
lean_ctor_set(v___x_6378_, 5, v_decls_6333_);
v___x_6379_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6329_, v___x_6378_, v_workers_6336_);
if (v_isShared_6375_ == 0)
{
lean_ctor_set(v___x_6374_, 1, v___x_6379_);
v___x_6381_ = v___x_6374_;
goto v_reusejp_6380_;
}
else
{
lean_object* v_reuseFailAlloc_6383_; 
v_reuseFailAlloc_6383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6383_, 0, v_ileans_6335_);
lean_ctor_set(v_reuseFailAlloc_6383_, 1, v___x_6379_);
v___x_6381_ = v_reuseFailAlloc_6383_;
goto v_reusejp_6380_;
}
v_reusejp_6380_:
{
lean_object* v___x_6382_; 
v___x_6382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6382_, 0, v___x_6381_);
return v___x_6382_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_6387_, lean_object* v_name_6388_, lean_object* v_moduleUri_6389_, lean_object* v_version_6390_, lean_object* v_refs_6391_, lean_object* v_decls_6392_, lean_object* v_a_6393_){
_start:
{
lean_object* v_res_6394_; 
v_res_6394_ = l_Lean_Server_References_finalizeWorkerRefs(v_self_6387_, v_name_6388_, v_moduleUri_6389_, v_version_6390_, v_refs_6391_, v_decls_6392_);
return v_res_6394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_6395_, lean_object* v_name_6396_){
_start:
{
lean_object* v_ileans_6397_; lean_object* v_workers_6398_; lean_object* v___x_6400_; uint8_t v_isShared_6401_; uint8_t v_isSharedCheck_6406_; 
v_ileans_6397_ = lean_ctor_get(v_self_6395_, 0);
v_workers_6398_ = lean_ctor_get(v_self_6395_, 1);
v_isSharedCheck_6406_ = !lean_is_exclusive(v_self_6395_);
if (v_isSharedCheck_6406_ == 0)
{
v___x_6400_ = v_self_6395_;
v_isShared_6401_ = v_isSharedCheck_6406_;
goto v_resetjp_6399_;
}
else
{
lean_inc(v_workers_6398_);
lean_inc(v_ileans_6397_);
lean_dec(v_self_6395_);
v___x_6400_ = lean_box(0);
v_isShared_6401_ = v_isSharedCheck_6406_;
goto v_resetjp_6399_;
}
v_resetjp_6399_:
{
lean_object* v___x_6402_; lean_object* v___x_6404_; 
v___x_6402_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_6396_, v_workers_6398_);
if (v_isShared_6401_ == 0)
{
lean_ctor_set(v___x_6400_, 1, v___x_6402_);
v___x_6404_ = v___x_6400_;
goto v_reusejp_6403_;
}
else
{
lean_object* v_reuseFailAlloc_6405_; 
v_reuseFailAlloc_6405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6405_, 0, v_ileans_6397_);
lean_ctor_set(v_reuseFailAlloc_6405_, 1, v___x_6402_);
v___x_6404_ = v_reuseFailAlloc_6405_;
goto v_reusejp_6403_;
}
v_reusejp_6403_:
{
return v___x_6404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_6407_, lean_object* v_name_6408_){
_start:
{
lean_object* v_res_6409_; 
v_res_6409_ = l_Lean_Server_References_removeWorkerRefs(v_self_6407_, v_name_6408_);
lean_dec(v_name_6408_);
return v_res_6409_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_6410_, lean_object* v_x_6411_){
_start:
{
if (!lean_is_scalar(v_x_6411_))
{
lean_object* v_v_6412_; lean_object* v_k_6413_; lean_object* v_l_6414_; lean_object* v_r_6415_; lean_object* v_moduleUri_6416_; lean_object* v_refs_6417_; lean_object* v_decls_6418_; lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; 
v_v_6412_ = lean_ctor_get(v_x_6411_, 2);
lean_inc(v_v_6412_);
v_k_6413_ = lean_ctor_get(v_x_6411_, 1);
lean_inc(v_k_6413_);
v_l_6414_ = lean_ctor_get(v_x_6411_, 3);
lean_inc(v_l_6414_);
v_r_6415_ = lean_ctor_get(v_x_6411_, 4);
lean_inc(v_r_6415_);
lean_dec_ref_known(v_x_6411_, 5);
v_moduleUri_6416_ = lean_ctor_get(v_v_6412_, 0);
lean_inc_ref(v_moduleUri_6416_);
v_refs_6417_ = lean_ctor_get(v_v_6412_, 3);
lean_inc(v_refs_6417_);
v_decls_6418_ = lean_ctor_get(v_v_6412_, 4);
lean_inc(v_decls_6418_);
lean_dec(v_v_6412_);
v___x_6419_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6410_, v_l_6414_);
v___x_6420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6420_, 0, v_refs_6417_);
lean_ctor_set(v___x_6420_, 1, v_decls_6418_);
v___x_6421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6421_, 0, v_moduleUri_6416_);
lean_ctor_set(v___x_6421_, 1, v___x_6420_);
v___x_6422_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6413_, v___x_6421_, v___x_6419_);
v_init_6410_ = v___x_6422_;
v_x_6411_ = v_r_6415_;
goto _start;
}
else
{
return v_init_6410_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_6424_, lean_object* v_x_6425_){
_start:
{
if (!lean_is_scalar(v_x_6425_))
{
lean_object* v_v_6426_; lean_object* v_k_6427_; lean_object* v_l_6428_; lean_object* v_r_6429_; lean_object* v_moduleUri_6430_; lean_object* v_refs_6431_; lean_object* v_decls_6432_; lean_object* v___x_6433_; uint8_t v___x_6434_; 
v_v_6426_ = lean_ctor_get(v_x_6425_, 2);
lean_inc(v_v_6426_);
v_k_6427_ = lean_ctor_get(v_x_6425_, 1);
lean_inc(v_k_6427_);
v_l_6428_ = lean_ctor_get(v_x_6425_, 3);
lean_inc(v_l_6428_);
v_r_6429_ = lean_ctor_get(v_x_6425_, 4);
lean_inc(v_r_6429_);
lean_dec_ref_known(v_x_6425_, 5);
v_moduleUri_6430_ = lean_ctor_get(v_v_6426_, 0);
lean_inc_ref(v_moduleUri_6430_);
v_refs_6431_ = lean_ctor_get(v_v_6426_, 4);
lean_inc(v_refs_6431_);
v_decls_6432_ = lean_ctor_get(v_v_6426_, 5);
lean_inc(v_decls_6432_);
v___x_6433_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6424_, v_l_6428_);
v___x_6434_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6426_);
lean_dec(v_v_6426_);
if (v___x_6434_ == 0)
{
lean_dec(v_decls_6432_);
lean_dec(v_refs_6431_);
lean_dec_ref(v_moduleUri_6430_);
lean_dec(v_k_6427_);
v_init_6424_ = v___x_6433_;
v_x_6425_ = v_r_6429_;
goto _start;
}
else
{
lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; 
v___x_6436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6436_, 0, v_refs_6431_);
lean_ctor_set(v___x_6436_, 1, v_decls_6432_);
v___x_6437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6437_, 0, v_moduleUri_6430_);
lean_ctor_set(v___x_6437_, 1, v___x_6436_);
v___x_6438_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6427_, v___x_6437_, v___x_6433_);
v_init_6424_ = v___x_6438_;
v_x_6425_ = v_r_6429_;
goto _start;
}
}
else
{
return v_init_6424_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_6440_){
_start:
{
lean_object* v_ileans_6441_; lean_object* v_workers_6442_; lean_object* v___x_6443_; lean_object* v_ileanRefs_6444_; lean_object* v___x_6445_; 
v_ileans_6441_ = lean_ctor_get(v_self_6440_, 0);
lean_inc(v_ileans_6441_);
v_workers_6442_ = lean_ctor_get(v_self_6440_, 1);
lean_inc(v_workers_6442_);
lean_dec_ref(v_self_6440_);
v___x_6443_ = lean_box(1);
v_ileanRefs_6444_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_6443_, v_ileans_6441_);
v___x_6445_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_6444_, v_workers_6442_);
return v___x_6445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_6446_, lean_object* v_t_6447_){
_start:
{
lean_object* v___x_6448_; 
v___x_6448_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6446_, v_t_6447_);
return v___x_6448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_6449_, lean_object* v_t_6450_){
_start:
{
lean_object* v___x_6451_; 
v___x_6451_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6449_, v_t_6450_);
return v___x_6451_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_6452_, lean_object* v_x_6453_){
_start:
{
if (!lean_is_scalar(v_x_6453_))
{
lean_object* v_k_6454_; lean_object* v_v_6455_; lean_object* v_l_6456_; lean_object* v_r_6457_; lean_object* v___x_6458_; lean_object* v_a_6459_; uint8_t v___x_6460_; 
v_k_6454_ = lean_ctor_get(v_x_6453_, 1);
lean_inc(v_k_6454_);
v_v_6455_ = lean_ctor_get(v_x_6453_, 2);
lean_inc(v_v_6455_);
v_l_6456_ = lean_ctor_get(v_x_6453_, 3);
lean_inc(v_l_6456_);
v_r_6457_ = lean_ctor_get(v_x_6453_, 4);
lean_inc(v_r_6457_);
lean_dec_ref_known(v_x_6453_, 5);
v___x_6458_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_6452_, v_l_6456_);
v_a_6459_ = lean_ctor_get(v___x_6458_, 0);
lean_inc(v_a_6459_);
lean_dec_ref(v___x_6458_);
v___x_6460_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6455_);
if (v___x_6460_ == 0)
{
lean_dec(v_v_6455_);
lean_dec(v_k_6454_);
v_init_6452_ = v_a_6459_;
v_x_6453_ = v_r_6457_;
goto _start;
}
else
{
lean_object* v_moduleUri_6462_; lean_object* v_directImports_6463_; lean_object* v___x_6464_; lean_object* v___x_6465_; 
v_moduleUri_6462_ = lean_ctor_get(v_v_6455_, 0);
lean_inc_ref(v_moduleUri_6462_);
v_directImports_6463_ = lean_ctor_get(v_v_6455_, 2);
lean_inc_ref(v_directImports_6463_);
lean_dec(v_v_6455_);
v___x_6464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6464_, 0, v_moduleUri_6462_);
lean_ctor_set(v___x_6464_, 1, v_directImports_6463_);
v___x_6465_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6454_, v___x_6464_, v_a_6459_);
v_init_6452_ = v___x_6465_;
v_x_6453_ = v_r_6457_;
goto _start;
}
}
else
{
lean_object* v___x_6467_; 
v___x_6467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6467_, 0, v_init_6452_);
return v___x_6467_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_6468_, lean_object* v_x_6469_){
_start:
{
if (!lean_is_scalar(v_x_6469_))
{
lean_object* v_k_6470_; lean_object* v_v_6471_; lean_object* v_l_6472_; lean_object* v_r_6473_; lean_object* v___x_6474_; lean_object* v_a_6475_; lean_object* v_moduleUri_6476_; lean_object* v_directImports_6477_; lean_object* v___x_6478_; lean_object* v___x_6479_; 
v_k_6470_ = lean_ctor_get(v_x_6469_, 1);
lean_inc(v_k_6470_);
v_v_6471_ = lean_ctor_get(v_x_6469_, 2);
lean_inc(v_v_6471_);
v_l_6472_ = lean_ctor_get(v_x_6469_, 3);
lean_inc(v_l_6472_);
v_r_6473_ = lean_ctor_get(v_x_6469_, 4);
lean_inc(v_r_6473_);
lean_dec_ref_known(v_x_6469_, 5);
v___x_6474_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_6468_, v_l_6472_);
v_a_6475_ = lean_ctor_get(v___x_6474_, 0);
lean_inc(v_a_6475_);
lean_dec_ref(v___x_6474_);
v_moduleUri_6476_ = lean_ctor_get(v_v_6471_, 0);
lean_inc_ref(v_moduleUri_6476_);
v_directImports_6477_ = lean_ctor_get(v_v_6471_, 2);
lean_inc_ref(v_directImports_6477_);
lean_dec(v_v_6471_);
v___x_6478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6478_, 0, v_moduleUri_6476_);
lean_ctor_set(v___x_6478_, 1, v_directImports_6477_);
v___x_6479_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6470_, v___x_6478_, v_a_6475_);
v_init_6468_ = v___x_6479_;
v_x_6469_ = v_r_6473_;
goto _start;
}
else
{
lean_object* v___x_6481_; 
v___x_6481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6481_, 0, v_init_6468_);
return v___x_6481_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_6482_){
_start:
{
lean_object* v_ileans_6483_; lean_object* v_workers_6484_; lean_object* v___y_6486_; lean_object* v_allDirectImports_6489_; lean_object* v___x_6490_; lean_object* v_a_6491_; 
v_ileans_6483_ = lean_ctor_get(v_self_6482_, 0);
lean_inc(v_ileans_6483_);
v_workers_6484_ = lean_ctor_get(v_self_6482_, 1);
lean_inc(v_workers_6484_);
lean_dec_ref(v_self_6482_);
v_allDirectImports_6489_ = lean_box(1);
v___x_6490_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_6489_, v_ileans_6483_);
v_a_6491_ = lean_ctor_get(v___x_6490_, 0);
lean_inc(v_a_6491_);
lean_dec_ref(v___x_6490_);
v___y_6486_ = v_a_6491_;
goto v___jp_6485_;
v___jp_6485_:
{
lean_object* v___x_6487_; lean_object* v_a_6488_; 
v___x_6487_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_6486_, v_workers_6484_);
v_a_6488_ = lean_ctor_get(v___x_6487_, 0);
lean_inc(v_a_6488_);
lean_dec_ref(v___x_6487_);
return v_a_6488_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_6492_, lean_object* v_mod_6493_){
_start:
{
lean_object* v_ileans_6494_; lean_object* v_workers_6495_; lean_object* v___x_6497_; uint8_t v_isShared_6498_; uint8_t v_isSharedCheck_6532_; 
v_ileans_6494_ = lean_ctor_get(v_self_6492_, 0);
v_workers_6495_ = lean_ctor_get(v_self_6492_, 1);
v_isSharedCheck_6532_ = !lean_is_exclusive(v_self_6492_);
if (v_isSharedCheck_6532_ == 0)
{
v___x_6497_ = v_self_6492_;
v_isShared_6498_ = v_isSharedCheck_6532_;
goto v_resetjp_6496_;
}
else
{
lean_inc(v_workers_6495_);
lean_inc(v_ileans_6494_);
lean_dec(v_self_6492_);
v___x_6497_ = lean_box(0);
v_isShared_6498_ = v_isSharedCheck_6532_;
goto v_resetjp_6496_;
}
v_resetjp_6496_:
{
lean_object* v___x_6517_; 
v___x_6517_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6495_, v_mod_6493_);
lean_dec(v_workers_6495_);
if (lean_obj_tag(v___x_6517_) == 1)
{
lean_object* v_val_6518_; lean_object* v___x_6520_; uint8_t v_isShared_6521_; uint8_t v_isSharedCheck_6531_; 
v_val_6518_ = lean_ctor_get(v___x_6517_, 0);
v_isSharedCheck_6531_ = !lean_is_exclusive(v___x_6517_);
if (v_isSharedCheck_6531_ == 0)
{
v___x_6520_ = v___x_6517_;
v_isShared_6521_ = v_isSharedCheck_6531_;
goto v_resetjp_6519_;
}
else
{
lean_inc(v_val_6518_);
lean_dec(v___x_6517_);
v___x_6520_ = lean_box(0);
v_isShared_6521_ = v_isSharedCheck_6531_;
goto v_resetjp_6519_;
}
v_resetjp_6519_:
{
uint8_t v___x_6522_; 
v___x_6522_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6518_);
if (v___x_6522_ == 0)
{
lean_del_object(v___x_6520_);
lean_dec(v_val_6518_);
goto v___jp_6499_;
}
else
{
lean_object* v_moduleUri_6523_; lean_object* v_refs_6524_; lean_object* v_decls_6525_; lean_object* v___x_6526_; lean_object* v___x_6527_; lean_object* v___x_6529_; 
lean_del_object(v___x_6497_);
lean_dec(v_ileans_6494_);
v_moduleUri_6523_ = lean_ctor_get(v_val_6518_, 0);
lean_inc_ref(v_moduleUri_6523_);
v_refs_6524_ = lean_ctor_get(v_val_6518_, 4);
lean_inc(v_refs_6524_);
v_decls_6525_ = lean_ctor_get(v_val_6518_, 5);
lean_inc(v_decls_6525_);
lean_dec(v_val_6518_);
v___x_6526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6526_, 0, v_refs_6524_);
lean_ctor_set(v___x_6526_, 1, v_decls_6525_);
v___x_6527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6527_, 0, v_moduleUri_6523_);
lean_ctor_set(v___x_6527_, 1, v___x_6526_);
if (v_isShared_6521_ == 0)
{
lean_ctor_set(v___x_6520_, 0, v___x_6527_);
v___x_6529_ = v___x_6520_;
goto v_reusejp_6528_;
}
else
{
lean_object* v_reuseFailAlloc_6530_; 
v_reuseFailAlloc_6530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6530_, 0, v___x_6527_);
v___x_6529_ = v_reuseFailAlloc_6530_;
goto v_reusejp_6528_;
}
v_reusejp_6528_:
{
return v___x_6529_;
}
}
}
}
else
{
lean_dec(v___x_6517_);
goto v___jp_6499_;
}
v___jp_6499_:
{
lean_object* v___x_6500_; 
v___x_6500_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6494_, v_mod_6493_);
lean_dec(v_ileans_6494_);
if (lean_obj_tag(v___x_6500_) == 1)
{
lean_object* v_val_6501_; lean_object* v___x_6503_; uint8_t v_isShared_6504_; uint8_t v_isSharedCheck_6515_; 
v_val_6501_ = lean_ctor_get(v___x_6500_, 0);
v_isSharedCheck_6515_ = !lean_is_exclusive(v___x_6500_);
if (v_isSharedCheck_6515_ == 0)
{
v___x_6503_ = v___x_6500_;
v_isShared_6504_ = v_isSharedCheck_6515_;
goto v_resetjp_6502_;
}
else
{
lean_inc(v_val_6501_);
lean_dec(v___x_6500_);
v___x_6503_ = lean_box(0);
v_isShared_6504_ = v_isSharedCheck_6515_;
goto v_resetjp_6502_;
}
v_resetjp_6502_:
{
lean_object* v_moduleUri_6505_; lean_object* v_refs_6506_; lean_object* v_decls_6507_; lean_object* v___x_6509_; 
v_moduleUri_6505_ = lean_ctor_get(v_val_6501_, 0);
lean_inc_ref(v_moduleUri_6505_);
v_refs_6506_ = lean_ctor_get(v_val_6501_, 3);
lean_inc(v_refs_6506_);
v_decls_6507_ = lean_ctor_get(v_val_6501_, 4);
lean_inc(v_decls_6507_);
lean_dec(v_val_6501_);
if (v_isShared_6498_ == 0)
{
lean_ctor_set(v___x_6497_, 1, v_decls_6507_);
lean_ctor_set(v___x_6497_, 0, v_refs_6506_);
v___x_6509_ = v___x_6497_;
goto v_reusejp_6508_;
}
else
{
lean_object* v_reuseFailAlloc_6514_; 
v_reuseFailAlloc_6514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6514_, 0, v_refs_6506_);
lean_ctor_set(v_reuseFailAlloc_6514_, 1, v_decls_6507_);
v___x_6509_ = v_reuseFailAlloc_6514_;
goto v_reusejp_6508_;
}
v_reusejp_6508_:
{
lean_object* v___x_6510_; lean_object* v___x_6512_; 
v___x_6510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6510_, 0, v_moduleUri_6505_);
lean_ctor_set(v___x_6510_, 1, v___x_6509_);
if (v_isShared_6504_ == 0)
{
lean_ctor_set(v___x_6503_, 0, v___x_6510_);
v___x_6512_ = v___x_6503_;
goto v_reusejp_6511_;
}
else
{
lean_object* v_reuseFailAlloc_6513_; 
v_reuseFailAlloc_6513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6513_, 0, v___x_6510_);
v___x_6512_ = v_reuseFailAlloc_6513_;
goto v_reusejp_6511_;
}
v_reusejp_6511_:
{
return v___x_6512_;
}
}
}
}
else
{
lean_object* v___x_6516_; 
lean_dec(v___x_6500_);
lean_del_object(v___x_6497_);
v___x_6516_ = lean_box(0);
return v___x_6516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_6533_, lean_object* v_mod_6534_){
_start:
{
lean_object* v_res_6535_; 
v_res_6535_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6533_, v_mod_6534_);
lean_dec(v_mod_6534_);
return v_res_6535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_6536_, lean_object* v_mod_6537_){
_start:
{
lean_object* v_ileans_6538_; lean_object* v_workers_6539_; lean_object* v___x_6552_; 
v_ileans_6538_ = lean_ctor_get(v_self_6536_, 0);
v_workers_6539_ = lean_ctor_get(v_self_6536_, 1);
v___x_6552_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6539_, v_mod_6537_);
if (lean_obj_tag(v___x_6552_) == 1)
{
lean_object* v_val_6553_; lean_object* v___x_6555_; uint8_t v_isShared_6556_; uint8_t v_isSharedCheck_6562_; 
v_val_6553_ = lean_ctor_get(v___x_6552_, 0);
v_isSharedCheck_6562_ = !lean_is_exclusive(v___x_6552_);
if (v_isSharedCheck_6562_ == 0)
{
v___x_6555_ = v___x_6552_;
v_isShared_6556_ = v_isSharedCheck_6562_;
goto v_resetjp_6554_;
}
else
{
lean_inc(v_val_6553_);
lean_dec(v___x_6552_);
v___x_6555_ = lean_box(0);
v_isShared_6556_ = v_isSharedCheck_6562_;
goto v_resetjp_6554_;
}
v_resetjp_6554_:
{
uint8_t v___x_6557_; 
v___x_6557_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6553_);
if (v___x_6557_ == 0)
{
lean_del_object(v___x_6555_);
lean_dec(v_val_6553_);
goto v___jp_6540_;
}
else
{
lean_object* v_directImports_6558_; lean_object* v___x_6560_; 
v_directImports_6558_ = lean_ctor_get(v_val_6553_, 2);
lean_inc_ref(v_directImports_6558_);
lean_dec(v_val_6553_);
if (v_isShared_6556_ == 0)
{
lean_ctor_set(v___x_6555_, 0, v_directImports_6558_);
v___x_6560_ = v___x_6555_;
goto v_reusejp_6559_;
}
else
{
lean_object* v_reuseFailAlloc_6561_; 
v_reuseFailAlloc_6561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6561_, 0, v_directImports_6558_);
v___x_6560_ = v_reuseFailAlloc_6561_;
goto v_reusejp_6559_;
}
v_reusejp_6559_:
{
return v___x_6560_;
}
}
}
}
else
{
lean_dec(v___x_6552_);
goto v___jp_6540_;
}
v___jp_6540_:
{
lean_object* v___x_6541_; 
v___x_6541_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6538_, v_mod_6537_);
if (lean_obj_tag(v___x_6541_) == 1)
{
lean_object* v_val_6542_; lean_object* v___x_6544_; uint8_t v_isShared_6545_; uint8_t v_isSharedCheck_6550_; 
v_val_6542_ = lean_ctor_get(v___x_6541_, 0);
v_isSharedCheck_6550_ = !lean_is_exclusive(v___x_6541_);
if (v_isSharedCheck_6550_ == 0)
{
v___x_6544_ = v___x_6541_;
v_isShared_6545_ = v_isSharedCheck_6550_;
goto v_resetjp_6543_;
}
else
{
lean_inc(v_val_6542_);
lean_dec(v___x_6541_);
v___x_6544_ = lean_box(0);
v_isShared_6545_ = v_isSharedCheck_6550_;
goto v_resetjp_6543_;
}
v_resetjp_6543_:
{
lean_object* v_directImports_6546_; lean_object* v___x_6548_; 
v_directImports_6546_ = lean_ctor_get(v_val_6542_, 2);
lean_inc_ref(v_directImports_6546_);
lean_dec(v_val_6542_);
if (v_isShared_6545_ == 0)
{
lean_ctor_set(v___x_6544_, 0, v_directImports_6546_);
v___x_6548_ = v___x_6544_;
goto v_reusejp_6547_;
}
else
{
lean_object* v_reuseFailAlloc_6549_; 
v_reuseFailAlloc_6549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6549_, 0, v_directImports_6546_);
v___x_6548_ = v_reuseFailAlloc_6549_;
goto v_reusejp_6547_;
}
v_reusejp_6547_:
{
return v___x_6548_;
}
}
}
else
{
lean_object* v___x_6551_; 
lean_dec(v___x_6541_);
v___x_6551_ = lean_box(0);
return v___x_6551_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_6563_, lean_object* v_mod_6564_){
_start:
{
lean_object* v_res_6565_; 
v_res_6565_ = l_Lean_Server_References_getDirectImports_x3f(v_self_6563_, v_mod_6564_);
lean_dec(v_mod_6564_);
lean_dec_ref(v_self_6563_);
return v_res_6565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_6566_, lean_object* v_mod_6567_){
_start:
{
lean_object* v_ileans_6568_; lean_object* v_workers_6569_; lean_object* v___x_6582_; 
v_ileans_6568_ = lean_ctor_get(v_self_6566_, 0);
v_workers_6569_ = lean_ctor_get(v_self_6566_, 1);
v___x_6582_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6569_, v_mod_6567_);
if (lean_obj_tag(v___x_6582_) == 1)
{
lean_object* v_val_6583_; lean_object* v___x_6585_; uint8_t v_isShared_6586_; uint8_t v_isSharedCheck_6592_; 
v_val_6583_ = lean_ctor_get(v___x_6582_, 0);
v_isSharedCheck_6592_ = !lean_is_exclusive(v___x_6582_);
if (v_isSharedCheck_6592_ == 0)
{
v___x_6585_ = v___x_6582_;
v_isShared_6586_ = v_isSharedCheck_6592_;
goto v_resetjp_6584_;
}
else
{
lean_inc(v_val_6583_);
lean_dec(v___x_6582_);
v___x_6585_ = lean_box(0);
v_isShared_6586_ = v_isSharedCheck_6592_;
goto v_resetjp_6584_;
}
v_resetjp_6584_:
{
uint8_t v___x_6587_; 
v___x_6587_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6583_);
if (v___x_6587_ == 0)
{
lean_del_object(v___x_6585_);
lean_dec(v_val_6583_);
goto v___jp_6570_;
}
else
{
lean_object* v_decls_6588_; lean_object* v___x_6590_; 
v_decls_6588_ = lean_ctor_get(v_val_6583_, 5);
lean_inc(v_decls_6588_);
lean_dec(v_val_6583_);
if (v_isShared_6586_ == 0)
{
lean_ctor_set(v___x_6585_, 0, v_decls_6588_);
v___x_6590_ = v___x_6585_;
goto v_reusejp_6589_;
}
else
{
lean_object* v_reuseFailAlloc_6591_; 
v_reuseFailAlloc_6591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6591_, 0, v_decls_6588_);
v___x_6590_ = v_reuseFailAlloc_6591_;
goto v_reusejp_6589_;
}
v_reusejp_6589_:
{
return v___x_6590_;
}
}
}
}
else
{
lean_dec(v___x_6582_);
goto v___jp_6570_;
}
v___jp_6570_:
{
lean_object* v___x_6571_; 
v___x_6571_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6568_, v_mod_6567_);
if (lean_obj_tag(v___x_6571_) == 1)
{
lean_object* v_val_6572_; lean_object* v___x_6574_; uint8_t v_isShared_6575_; uint8_t v_isSharedCheck_6580_; 
v_val_6572_ = lean_ctor_get(v___x_6571_, 0);
v_isSharedCheck_6580_ = !lean_is_exclusive(v___x_6571_);
if (v_isSharedCheck_6580_ == 0)
{
v___x_6574_ = v___x_6571_;
v_isShared_6575_ = v_isSharedCheck_6580_;
goto v_resetjp_6573_;
}
else
{
lean_inc(v_val_6572_);
lean_dec(v___x_6571_);
v___x_6574_ = lean_box(0);
v_isShared_6575_ = v_isSharedCheck_6580_;
goto v_resetjp_6573_;
}
v_resetjp_6573_:
{
lean_object* v_decls_6576_; lean_object* v___x_6578_; 
v_decls_6576_ = lean_ctor_get(v_val_6572_, 4);
lean_inc(v_decls_6576_);
lean_dec(v_val_6572_);
if (v_isShared_6575_ == 0)
{
lean_ctor_set(v___x_6574_, 0, v_decls_6576_);
v___x_6578_ = v___x_6574_;
goto v_reusejp_6577_;
}
else
{
lean_object* v_reuseFailAlloc_6579_; 
v_reuseFailAlloc_6579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6579_, 0, v_decls_6576_);
v___x_6578_ = v_reuseFailAlloc_6579_;
goto v_reusejp_6577_;
}
v_reusejp_6577_:
{
return v___x_6578_;
}
}
}
else
{
lean_object* v___x_6581_; 
lean_dec(v___x_6571_);
v___x_6581_ = lean_box(0);
return v___x_6581_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_6593_, lean_object* v_mod_6594_){
_start:
{
lean_object* v_res_6595_; 
v_res_6595_ = l_Lean_Server_References_getDecls_x3f(v_self_6593_, v_mod_6594_);
lean_dec(v_mod_6594_);
lean_dec_ref(v_self_6593_);
return v_res_6595_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_6596_, lean_object* v_x_6597_){
_start:
{
if (!lean_is_scalar(v_x_6597_))
{
lean_object* v_k_6598_; lean_object* v_v_6599_; lean_object* v_l_6600_; lean_object* v_r_6601_; lean_object* v___x_6602_; lean_object* v___x_6603_; lean_object* v___x_6604_; 
v_k_6598_ = lean_ctor_get(v_x_6597_, 1);
v_v_6599_ = lean_ctor_get(v_x_6597_, 2);
v_l_6600_ = lean_ctor_get(v_x_6597_, 3);
v_r_6601_ = lean_ctor_get(v_x_6597_, 4);
v___x_6602_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6596_, v_l_6600_);
lean_inc(v_v_6599_);
lean_inc(v_k_6598_);
v___x_6603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6603_, 0, v_k_6598_);
lean_ctor_set(v___x_6603_, 1, v_v_6599_);
v___x_6604_ = lean_array_push(v___x_6602_, v___x_6603_);
v_init_6596_ = v___x_6604_;
v_x_6597_ = v_r_6601_;
goto _start;
}
else
{
return v_init_6596_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_6606_, lean_object* v_x_6607_){
_start:
{
lean_object* v_res_6608_; 
v_res_6608_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6606_, v_x_6607_);
lean_dec(v_x_6607_);
return v_res_6608_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_6609_, lean_object* v_k_6610_){
_start:
{
if (!lean_is_scalar(v_t_6609_))
{
lean_object* v_k_6611_; lean_object* v_v_6612_; lean_object* v_l_6613_; lean_object* v_r_6614_; uint8_t v___x_6615_; 
v_k_6611_ = lean_ctor_get(v_t_6609_, 1);
v_v_6612_ = lean_ctor_get(v_t_6609_, 2);
v_l_6613_ = lean_ctor_get(v_t_6609_, 3);
v_r_6614_ = lean_ctor_get(v_t_6609_, 4);
v___x_6615_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6610_, v_k_6611_);
switch(v___x_6615_)
{
case 0:
{
v_t_6609_ = v_l_6613_;
goto _start;
}
case 1:
{
lean_object* v___x_6617_; 
lean_inc(v_v_6612_);
v___x_6617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6617_, 0, v_v_6612_);
return v___x_6617_;
}
default: 
{
v_t_6609_ = v_r_6614_;
goto _start;
}
}
}
else
{
lean_object* v___x_6619_; 
v___x_6619_ = lean_box(0);
return v___x_6619_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_6620_, lean_object* v_k_6621_){
_start:
{
lean_object* v_res_6622_; 
v_res_6622_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6620_, v_k_6621_);
lean_dec_ref(v_k_6621_);
lean_dec(v_t_6620_);
return v_res_6622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_6623_, lean_object* v_as_6624_, size_t v_sz_6625_, size_t v_i_6626_, lean_object* v_b_6627_){
_start:
{
lean_object* v_a_6629_; uint8_t v___x_6633_; 
v___x_6633_ = lean_usize_dec_lt(v_i_6626_, v_sz_6625_);
if (v___x_6633_ == 0)
{
return v_b_6627_;
}
else
{
lean_object* v_a_6634_; lean_object* v_snd_6635_; lean_object* v_snd_6636_; lean_object* v_fst_6637_; lean_object* v___x_6639_; uint8_t v_isShared_6640_; uint8_t v_isSharedCheck_6665_; 
v_a_6634_ = lean_array_uget(v_as_6624_, v_i_6626_);
v_snd_6635_ = lean_ctor_get(v_a_6634_, 1);
lean_inc(v_snd_6635_);
v_snd_6636_ = lean_ctor_get(v_snd_6635_, 1);
lean_inc(v_snd_6636_);
v_fst_6637_ = lean_ctor_get(v_a_6634_, 0);
v_isSharedCheck_6665_ = !lean_is_exclusive(v_a_6634_);
if (v_isSharedCheck_6665_ == 0)
{
lean_object* v_unused_6666_; 
v_unused_6666_ = lean_ctor_get(v_a_6634_, 1);
lean_dec(v_unused_6666_);
v___x_6639_ = v_a_6634_;
v_isShared_6640_ = v_isSharedCheck_6665_;
goto v_resetjp_6638_;
}
else
{
lean_inc(v_fst_6637_);
lean_dec(v_a_6634_);
v___x_6639_ = lean_box(0);
v_isShared_6640_ = v_isSharedCheck_6665_;
goto v_resetjp_6638_;
}
v_resetjp_6638_:
{
lean_object* v_fst_6641_; lean_object* v___x_6643_; uint8_t v_isShared_6644_; uint8_t v_isSharedCheck_6663_; 
v_fst_6641_ = lean_ctor_get(v_snd_6635_, 0);
v_isSharedCheck_6663_ = !lean_is_exclusive(v_snd_6635_);
if (v_isSharedCheck_6663_ == 0)
{
lean_object* v_unused_6664_; 
v_unused_6664_ = lean_ctor_get(v_snd_6635_, 1);
lean_dec(v_unused_6664_);
v___x_6643_ = v_snd_6635_;
v_isShared_6644_ = v_isSharedCheck_6663_;
goto v_resetjp_6642_;
}
else
{
lean_inc(v_fst_6641_);
lean_dec(v_snd_6635_);
v___x_6643_ = lean_box(0);
v_isShared_6644_ = v_isSharedCheck_6663_;
goto v_resetjp_6642_;
}
v_resetjp_6642_:
{
lean_object* v_fst_6645_; lean_object* v_snd_6646_; lean_object* v___x_6648_; uint8_t v_isShared_6649_; uint8_t v_isSharedCheck_6662_; 
v_fst_6645_ = lean_ctor_get(v_snd_6636_, 0);
v_snd_6646_ = lean_ctor_get(v_snd_6636_, 1);
v_isSharedCheck_6662_ = !lean_is_exclusive(v_snd_6636_);
if (v_isSharedCheck_6662_ == 0)
{
v___x_6648_ = v_snd_6636_;
v_isShared_6649_ = v_isSharedCheck_6662_;
goto v_resetjp_6647_;
}
else
{
lean_inc(v_snd_6646_);
lean_inc(v_fst_6645_);
lean_dec(v_snd_6636_);
v___x_6648_ = lean_box(0);
v_isShared_6649_ = v_isSharedCheck_6662_;
goto v_resetjp_6647_;
}
v_resetjp_6647_:
{
lean_object* v___x_6650_; 
v___x_6650_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_6645_, v_ident_6623_);
lean_dec(v_fst_6645_);
if (lean_obj_tag(v___x_6650_) == 1)
{
lean_object* v_val_6651_; lean_object* v___x_6653_; 
v_val_6651_ = lean_ctor_get(v___x_6650_, 0);
lean_inc(v_val_6651_);
lean_dec_ref_known(v___x_6650_, 1);
if (v_isShared_6649_ == 0)
{
lean_ctor_set(v___x_6648_, 0, v_val_6651_);
v___x_6653_ = v___x_6648_;
goto v_reusejp_6652_;
}
else
{
lean_object* v_reuseFailAlloc_6661_; 
v_reuseFailAlloc_6661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6661_, 0, v_val_6651_);
lean_ctor_set(v_reuseFailAlloc_6661_, 1, v_snd_6646_);
v___x_6653_ = v_reuseFailAlloc_6661_;
goto v_reusejp_6652_;
}
v_reusejp_6652_:
{
lean_object* v___x_6655_; 
if (v_isShared_6644_ == 0)
{
lean_ctor_set(v___x_6643_, 1, v___x_6653_);
lean_ctor_set(v___x_6643_, 0, v_fst_6637_);
v___x_6655_ = v___x_6643_;
goto v_reusejp_6654_;
}
else
{
lean_object* v_reuseFailAlloc_6660_; 
v_reuseFailAlloc_6660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6660_, 0, v_fst_6637_);
lean_ctor_set(v_reuseFailAlloc_6660_, 1, v___x_6653_);
v___x_6655_ = v_reuseFailAlloc_6660_;
goto v_reusejp_6654_;
}
v_reusejp_6654_:
{
lean_object* v___x_6657_; 
if (v_isShared_6640_ == 0)
{
lean_ctor_set(v___x_6639_, 1, v___x_6655_);
lean_ctor_set(v___x_6639_, 0, v_fst_6641_);
v___x_6657_ = v___x_6639_;
goto v_reusejp_6656_;
}
else
{
lean_object* v_reuseFailAlloc_6659_; 
v_reuseFailAlloc_6659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6659_, 0, v_fst_6641_);
lean_ctor_set(v_reuseFailAlloc_6659_, 1, v___x_6655_);
v___x_6657_ = v_reuseFailAlloc_6659_;
goto v_reusejp_6656_;
}
v_reusejp_6656_:
{
lean_object* v___x_6658_; 
v___x_6658_ = lean_array_push(v_b_6627_, v___x_6657_);
v_a_6629_ = v___x_6658_;
goto v___jp_6628_;
}
}
}
}
else
{
lean_dec(v___x_6650_);
lean_del_object(v___x_6648_);
lean_dec(v_snd_6646_);
lean_del_object(v___x_6643_);
lean_dec(v_fst_6641_);
lean_del_object(v___x_6639_);
lean_dec(v_fst_6637_);
v_a_6629_ = v_b_6627_;
goto v___jp_6628_;
}
}
}
}
}
v___jp_6628_:
{
size_t v___x_6630_; size_t v___x_6631_; 
v___x_6630_ = ((size_t)1ULL);
v___x_6631_ = lean_usize_add(v_i_6626_, v___x_6630_);
v_i_6626_ = v___x_6631_;
v_b_6627_ = v_a_6629_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_6667_, lean_object* v_as_6668_, lean_object* v_sz_6669_, lean_object* v_i_6670_, lean_object* v_b_6671_){
_start:
{
size_t v_sz_boxed_6672_; size_t v_i_boxed_6673_; lean_object* v_res_6674_; 
v_sz_boxed_6672_ = lean_unbox_usize(v_sz_6669_);
lean_dec(v_sz_6669_);
v_i_boxed_6673_ = lean_unbox_usize(v_i_6670_);
lean_dec(v_i_6670_);
v_res_6674_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6667_, v_as_6668_, v_sz_boxed_6672_, v_i_boxed_6673_, v_b_6671_);
lean_dec_ref(v_as_6668_);
lean_dec_ref(v_ident_6667_);
return v_res_6674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_6681_, lean_object* v_ident_6682_){
_start:
{
lean_object* v___y_6684_; 
if (lean_ptr_tag(v_ident_6682_) == 0)
{
lean_object* v___x_6689_; lean_object* v___x_6690_; lean_object* v___x_6691_; 
v___x_6689_ = l_Lean_Server_References_allRefs(v_self_6681_);
v___x_6690_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_6691_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_6690_, v___x_6689_);
lean_dec(v___x_6689_);
v___y_6684_ = v___x_6691_;
goto v___jp_6683_;
}
else
{
lean_object* v_moduleName_6692_; lean_object* v_identModuleName_6693_; lean_object* v___x_6694_; 
v_moduleName_6692_ = lean_ctor_get(v_ident_6682_, 0);
lean_inc_ref(v_moduleName_6692_);
v_identModuleName_6693_ = l_String_toName(v_moduleName_6692_);
v___x_6694_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6681_, v_identModuleName_6693_);
if (!lean_is_scalar(v___x_6694_))
{
lean_object* v_val_6696_; lean_object* v___x_6697_; lean_object* v___x_6698_; lean_object* v___x_6699_; lean_object* v___x_6700_; 
v_val_6696_ = lean_ctor_get(v___x_6694_, 0);
lean_inc(v_val_6696_);
lean_dec_ref_known(v___x_6694_, 1);
v___x_6697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6697_, 0, v_identModuleName_6693_);
lean_ctor_set(v___x_6697_, 1, v_val_6696_);
v___x_6698_ = lean_unsigned_to_nat(1u);
v___x_6699_ = lean_mk_empty_array_with_capacity(v___x_6698_);
v___x_6700_ = lean_array_push(v___x_6699_, v___x_6697_);
v___y_6684_ = v___x_6700_;
goto v___jp_6683_;
}
else
{
lean_object* v___x_6695_; 
lean_dec(v_identModuleName_6693_);
v___x_6695_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_6684_ = v___x_6695_;
goto v___jp_6683_;
}
}
v___jp_6683_:
{
lean_object* v_result_6685_; size_t v_sz_6686_; size_t v___x_6687_; lean_object* v___x_6688_; 
v_result_6685_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_6686_ = lean_array_size(v___y_6684_);
v___x_6687_ = ((size_t)0ULL);
v___x_6688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6682_, v___y_6684_, v_sz_6686_, v___x_6687_, v_result_6685_);
lean_dec_ref(v___y_6684_);
lean_dec_ref(v_ident_6682_);
return v___x_6688_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_6701_, lean_object* v_t_6702_, lean_object* v_k_6703_){
_start:
{
lean_object* v___x_6704_; 
v___x_6704_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6702_, v_k_6703_);
return v___x_6704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_6705_, lean_object* v_t_6706_, lean_object* v_k_6707_){
_start:
{
lean_object* v_res_6708_; 
v_res_6708_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_6705_, v_t_6706_, v_k_6707_);
lean_dec_ref(v_k_6707_);
lean_dec(v_t_6706_);
return v_res_6708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_6709_, lean_object* v_t_6710_){
_start:
{
lean_object* v___x_6711_; 
v___x_6711_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6709_, v_t_6710_);
return v___x_6711_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_6712_, lean_object* v_t_6713_){
_start:
{
lean_object* v_res_6714_; 
v_res_6714_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_6712_, v_t_6713_);
lean_dec(v_t_6713_);
return v_res_6714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_6715_, lean_object* v_module_6716_, lean_object* v_pos_6717_, uint8_t v_includeStop_6718_){
_start:
{
lean_object* v___x_6719_; 
v___x_6719_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6715_, v_module_6716_);
if (lean_obj_tag(v___x_6719_) == 1)
{
lean_object* v_val_6720_; lean_object* v_snd_6721_; lean_object* v_fst_6722_; lean_object* v___x_6723_; 
v_val_6720_ = lean_ctor_get(v___x_6719_, 0);
lean_inc(v_val_6720_);
lean_dec_ref_known(v___x_6719_, 1);
v_snd_6721_ = lean_ctor_get(v_val_6720_, 1);
lean_inc(v_snd_6721_);
lean_dec(v_val_6720_);
v_fst_6722_ = lean_ctor_get(v_snd_6721_, 0);
lean_inc(v_fst_6722_);
lean_dec(v_snd_6721_);
v___x_6723_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_6722_, v_pos_6717_, v_includeStop_6718_);
return v___x_6723_;
}
else
{
lean_object* v___x_6724_; 
lean_dec(v___x_6719_);
v___x_6724_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_6724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_6725_, lean_object* v_module_6726_, lean_object* v_pos_6727_, lean_object* v_includeStop_6728_){
_start:
{
uint8_t v_includeStop_boxed_6729_; lean_object* v_res_6730_; 
v_includeStop_boxed_6729_ = lean_unbox(v_includeStop_6728_);
v_res_6730_ = l_Lean_Server_References_findAt(v_self_6725_, v_module_6726_, v_pos_6727_, v_includeStop_boxed_6729_);
lean_dec_ref(v_pos_6727_);
lean_dec(v_module_6726_);
return v_res_6730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_6731_, lean_object* v_module_6732_, lean_object* v_pos_6733_, uint8_t v_includeStop_6734_){
_start:
{
lean_object* v___x_6735_; 
v___x_6735_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6731_, v_module_6732_);
if (!lean_is_scalar(v___x_6735_))
{
lean_object* v_val_6737_; lean_object* v_snd_6738_; lean_object* v_fst_6739_; lean_object* v___x_6740_; 
v_val_6737_ = lean_ctor_get(v___x_6735_, 0);
lean_inc(v_val_6737_);
lean_dec_ref_known(v___x_6735_, 1);
v_snd_6738_ = lean_ctor_get(v_val_6737_, 1);
lean_inc(v_snd_6738_);
lean_dec(v_val_6737_);
v_fst_6739_ = lean_ctor_get(v_snd_6738_, 0);
lean_inc(v_fst_6739_);
lean_dec(v_snd_6738_);
v___x_6740_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_6739_, v_pos_6733_, v_includeStop_6734_);
lean_dec(v_fst_6739_);
return v___x_6740_;
}
else
{
lean_object* v___x_6736_; 
v___x_6736_ = lean_box(0);
return v___x_6736_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_6741_, lean_object* v_module_6742_, lean_object* v_pos_6743_, lean_object* v_includeStop_6744_){
_start:
{
uint8_t v_includeStop_boxed_6745_; lean_object* v_res_6746_; 
v_includeStop_boxed_6745_ = lean_unbox(v_includeStop_6744_);
v_res_6746_ = l_Lean_Server_References_findRange_x3f(v_self_6741_, v_module_6742_, v_pos_6743_, v_includeStop_boxed_6745_);
lean_dec_ref(v_pos_6743_);
lean_dec(v_module_6742_);
return v_res_6746_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_6747_, lean_object* v_k_6748_){
_start:
{
if (!lean_is_scalar(v_t_6747_))
{
lean_object* v_k_6749_; lean_object* v_v_6750_; lean_object* v_l_6751_; lean_object* v_r_6752_; uint8_t v___x_6753_; 
v_k_6749_ = lean_ctor_get(v_t_6747_, 1);
v_v_6750_ = lean_ctor_get(v_t_6747_, 2);
v_l_6751_ = lean_ctor_get(v_t_6747_, 3);
v_r_6752_ = lean_ctor_get(v_t_6747_, 4);
v___x_6753_ = lean_string_compare(v_k_6748_, v_k_6749_);
switch(v___x_6753_)
{
case 0:
{
v_t_6747_ = v_l_6751_;
goto _start;
}
case 1:
{
lean_object* v___x_6755_; 
lean_inc(v_v_6750_);
v___x_6755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6755_, 0, v_v_6750_);
return v___x_6755_;
}
default: 
{
v_t_6747_ = v_r_6752_;
goto _start;
}
}
}
else
{
lean_object* v___x_6757_; 
v___x_6757_ = lean_box(0);
return v___x_6757_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_6758_, lean_object* v_k_6759_){
_start:
{
lean_object* v_res_6760_; 
v_res_6760_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6758_, v_k_6759_);
lean_dec_ref(v_k_6759_);
lean_dec(v_t_6758_);
return v_res_6760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_6761_, lean_object* v_name_6762_){
_start:
{
lean_object* v___x_6763_; 
v___x_6763_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_6761_, v_name_6762_);
if (!lean_is_scalar(v___x_6763_))
{
lean_object* v_val_6765_; lean_object* v___x_6767_; uint8_t v_isShared_6768_; uint8_t v_isSharedCheck_6775_; 
v_val_6765_ = lean_ctor_get(v___x_6763_, 0);
v_isSharedCheck_6775_ = !lean_is_exclusive(v___x_6763_);
if (v_isSharedCheck_6775_ == 0)
{
v___x_6767_ = v___x_6763_;
v_isShared_6768_ = v_isSharedCheck_6775_;
goto v_resetjp_6766_;
}
else
{
lean_inc(v_val_6765_);
lean_dec(v___x_6763_);
v___x_6767_ = lean_box(0);
v_isShared_6768_ = v_isSharedCheck_6775_;
goto v_resetjp_6766_;
}
v_resetjp_6766_:
{
lean_object* v___x_6769_; lean_object* v___x_6770_; lean_object* v___x_6771_; lean_object* v___x_6773_; 
v___x_6769_ = l_Lean_Lsp_DeclInfo_range(v_val_6765_);
v___x_6770_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_6765_);
lean_dec(v_val_6765_);
v___x_6771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6771_, 0, v_name_6762_);
lean_ctor_set(v___x_6771_, 1, v___x_6769_);
lean_ctor_set(v___x_6771_, 2, v___x_6770_);
if (v_isShared_6768_ == 0)
{
lean_ctor_set(v___x_6767_, 0, v___x_6771_);
v___x_6773_ = v___x_6767_;
goto v_reusejp_6772_;
}
else
{
lean_object* v_reuseFailAlloc_6774_; 
v_reuseFailAlloc_6774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6774_, 0, v___x_6771_);
v___x_6773_ = v_reuseFailAlloc_6774_;
goto v_reusejp_6772_;
}
v_reusejp_6772_:
{
return v___x_6773_;
}
}
}
else
{
lean_object* v___x_6764_; 
lean_dec_ref(v_name_6762_);
v___x_6764_ = lean_box(0);
return v___x_6764_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_6776_, lean_object* v_name_6777_){
_start:
{
lean_object* v_res_6778_; 
v_res_6778_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_6776_, v_name_6777_);
lean_dec(v_ds_6776_);
return v_res_6778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_6779_, lean_object* v_t_6780_, lean_object* v_k_6781_){
_start:
{
lean_object* v___x_6782_; 
v___x_6782_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6780_, v_k_6781_);
return v___x_6782_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_6783_, lean_object* v_t_6784_, lean_object* v_k_6785_){
_start:
{
lean_object* v_res_6786_; 
v_res_6786_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_6783_, v_t_6784_, v_k_6785_);
lean_dec_ref(v_k_6785_);
lean_dec(v_t_6784_);
return v_res_6786_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_6787_, lean_object* v_fst_6788_, lean_object* v_snd_6789_, lean_object* v_as_6790_, size_t v_sz_6791_, size_t v_i_6792_, lean_object* v_b_6793_){
_start:
{
uint8_t v___x_6794_; 
v___x_6794_ = lean_usize_dec_lt(v_i_6792_, v_sz_6791_);
if (v___x_6794_ == 0)
{
lean_dec(v_fst_6788_);
lean_dec_ref(v_fst_6787_);
return v_b_6793_;
}
else
{
lean_object* v_a_6795_; lean_object* v___y_6797_; lean_object* v___x_6805_; 
v_a_6795_ = lean_array_uget_borrowed(v_as_6790_, v_i_6792_);
v___x_6805_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_6795_);
if (!lean_is_scalar(v___x_6805_))
{
lean_object* v_val_6807_; lean_object* v___x_6808_; 
v_val_6807_ = lean_ctor_get(v___x_6805_, 0);
lean_inc(v_val_6807_);
lean_dec_ref_known(v___x_6805_, 1);
v___x_6808_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6789_, v_val_6807_);
v___y_6797_ = v___x_6808_;
goto v___jp_6796_;
}
else
{
lean_object* v___x_6806_; 
v___x_6806_ = lean_box(0);
v___y_6797_ = v___x_6806_;
goto v___jp_6796_;
}
v___jp_6796_:
{
lean_object* v___x_6798_; lean_object* v___x_6799_; lean_object* v___x_6800_; lean_object* v___x_6801_; size_t v___x_6802_; size_t v___x_6803_; 
v___x_6798_ = l_Lean_Lsp_RefInfo_Location_range(v_a_6795_);
lean_inc_ref(v_fst_6787_);
v___x_6799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6799_, 0, v_fst_6787_);
lean_ctor_set(v___x_6799_, 1, v___x_6798_);
lean_inc(v_fst_6788_);
v___x_6800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6800_, 0, v___x_6799_);
lean_ctor_set(v___x_6800_, 1, v_fst_6788_);
lean_ctor_set(v___x_6800_, 2, v___y_6797_);
v___x_6801_ = lean_array_push(v_b_6793_, v___x_6800_);
v___x_6802_ = ((size_t)1ULL);
v___x_6803_ = lean_usize_add(v_i_6792_, v___x_6802_);
v_i_6792_ = v___x_6803_;
v_b_6793_ = v___x_6801_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_6809_, lean_object* v_fst_6810_, lean_object* v_snd_6811_, lean_object* v_as_6812_, lean_object* v_sz_6813_, lean_object* v_i_6814_, lean_object* v_b_6815_){
_start:
{
size_t v_sz_boxed_6816_; size_t v_i_boxed_6817_; lean_object* v_res_6818_; 
v_sz_boxed_6816_ = lean_unbox_usize(v_sz_6813_);
lean_dec(v_sz_6813_);
v_i_boxed_6817_ = lean_unbox_usize(v_i_6814_);
lean_dec(v_i_6814_);
v_res_6818_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6809_, v_fst_6810_, v_snd_6811_, v_as_6812_, v_sz_boxed_6816_, v_i_boxed_6817_, v_b_6815_);
lean_dec_ref(v_as_6812_);
lean_dec(v_snd_6811_);
return v_res_6818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_6819_, lean_object* v_as_6820_, size_t v_sz_6821_, size_t v_i_6822_, lean_object* v_b_6823_){
_start:
{
uint8_t v___x_6824_; 
v___x_6824_ = lean_usize_dec_lt(v_i_6822_, v_sz_6821_);
if (v___x_6824_ == 0)
{
return v_b_6823_;
}
else
{
lean_object* v_a_6825_; lean_object* v_snd_6826_; lean_object* v_snd_6827_; lean_object* v_fst_6828_; lean_object* v_fst_6829_; lean_object* v_fst_6830_; lean_object* v_snd_6831_; lean_object* v___x_6833_; uint8_t v_isShared_6834_; uint8_t v_isSharedCheck_6858_; 
v_a_6825_ = lean_array_uget_borrowed(v_as_6820_, v_i_6822_);
v_snd_6826_ = lean_ctor_get(v_a_6825_, 1);
v_snd_6827_ = lean_ctor_get(v_snd_6826_, 1);
lean_inc(v_snd_6827_);
v_fst_6828_ = lean_ctor_get(v_a_6825_, 0);
v_fst_6829_ = lean_ctor_get(v_snd_6826_, 0);
v_fst_6830_ = lean_ctor_get(v_snd_6827_, 0);
v_snd_6831_ = lean_ctor_get(v_snd_6827_, 1);
v_isSharedCheck_6858_ = !lean_is_exclusive(v_snd_6827_);
if (v_isSharedCheck_6858_ == 0)
{
v___x_6833_ = v_snd_6827_;
v_isShared_6834_ = v_isSharedCheck_6858_;
goto v_resetjp_6832_;
}
else
{
lean_inc(v_snd_6831_);
lean_inc(v_fst_6830_);
lean_dec(v_snd_6827_);
v___x_6833_ = lean_box(0);
v_isShared_6834_ = v_isSharedCheck_6858_;
goto v_resetjp_6832_;
}
v_resetjp_6832_:
{
lean_object* v_result_6836_; 
if (v_includeDefinition_6819_ == 0)
{
lean_del_object(v___x_6833_);
v_result_6836_ = v_b_6823_;
goto v___jp_6835_;
}
else
{
lean_object* v_definition_x3f_6844_; 
v_definition_x3f_6844_ = lean_ctor_get(v_fst_6830_, 0);
if (lean_obj_tag(v_definition_x3f_6844_) == 1)
{
lean_object* v_val_6845_; lean_object* v___y_6847_; lean_object* v___x_6854_; 
v_val_6845_ = lean_ctor_get(v_definition_x3f_6844_, 0);
v___x_6854_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6845_);
if (!lean_is_scalar(v___x_6854_))
{
lean_object* v_val_6856_; lean_object* v___x_6857_; 
v_val_6856_ = lean_ctor_get(v___x_6854_, 0);
lean_inc(v_val_6856_);
lean_dec_ref_known(v___x_6854_, 1);
v___x_6857_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6831_, v_val_6856_);
v___y_6847_ = v___x_6857_;
goto v___jp_6846_;
}
else
{
lean_object* v___x_6855_; 
v___x_6855_ = lean_box(0);
v___y_6847_ = v___x_6855_;
goto v___jp_6846_;
}
v___jp_6846_:
{
lean_object* v___x_6848_; lean_object* v___x_6850_; 
v___x_6848_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6845_);
lean_inc(v_fst_6828_);
if (v_isShared_6834_ == 0)
{
lean_ctor_set(v___x_6833_, 1, v___x_6848_);
lean_ctor_set(v___x_6833_, 0, v_fst_6828_);
v___x_6850_ = v___x_6833_;
goto v_reusejp_6849_;
}
else
{
lean_object* v_reuseFailAlloc_6853_; 
v_reuseFailAlloc_6853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6853_, 0, v_fst_6828_);
lean_ctor_set(v_reuseFailAlloc_6853_, 1, v___x_6848_);
v___x_6850_ = v_reuseFailAlloc_6853_;
goto v_reusejp_6849_;
}
v_reusejp_6849_:
{
lean_object* v___x_6851_; lean_object* v___x_6852_; 
lean_inc(v_fst_6829_);
v___x_6851_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6851_, 0, v___x_6850_);
lean_ctor_set(v___x_6851_, 1, v_fst_6829_);
lean_ctor_set(v___x_6851_, 2, v___y_6847_);
v___x_6852_ = lean_array_push(v_b_6823_, v___x_6851_);
v_result_6836_ = v___x_6852_;
goto v___jp_6835_;
}
}
}
else
{
lean_del_object(v___x_6833_);
v_result_6836_ = v_b_6823_;
goto v___jp_6835_;
}
}
v___jp_6835_:
{
lean_object* v_usages_6837_; size_t v_sz_6838_; size_t v___x_6839_; lean_object* v___x_6840_; size_t v___x_6841_; size_t v___x_6842_; 
v_usages_6837_ = lean_ctor_get(v_fst_6830_, 1);
lean_inc_ref(v_usages_6837_);
lean_dec(v_fst_6830_);
v_sz_6838_ = lean_array_size(v_usages_6837_);
v___x_6839_ = ((size_t)0ULL);
lean_inc(v_fst_6829_);
lean_inc(v_fst_6828_);
v___x_6840_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6828_, v_fst_6829_, v_snd_6831_, v_usages_6837_, v_sz_6838_, v___x_6839_, v_result_6836_);
lean_dec_ref(v_usages_6837_);
lean_dec(v_snd_6831_);
v___x_6841_ = ((size_t)1ULL);
v___x_6842_ = lean_usize_add(v_i_6822_, v___x_6841_);
v_i_6822_ = v___x_6842_;
v_b_6823_ = v___x_6840_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_6859_, lean_object* v_as_6860_, lean_object* v_sz_6861_, lean_object* v_i_6862_, lean_object* v_b_6863_){
_start:
{
uint8_t v_includeDefinition_boxed_6864_; size_t v_sz_boxed_6865_; size_t v_i_boxed_6866_; lean_object* v_res_6867_; 
v_includeDefinition_boxed_6864_ = lean_unbox(v_includeDefinition_6859_);
v_sz_boxed_6865_ = lean_unbox_usize(v_sz_6861_);
lean_dec(v_sz_6861_);
v_i_boxed_6866_ = lean_unbox_usize(v_i_6862_);
lean_dec(v_i_6862_);
v_res_6867_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_6864_, v_as_6860_, v_sz_boxed_6865_, v_i_boxed_6866_, v_b_6863_);
lean_dec_ref(v_as_6860_);
return v_res_6867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_6870_, lean_object* v_ident_6871_, uint8_t v_includeDefinition_6872_){
_start:
{
lean_object* v_result_6873_; lean_object* v___x_6874_; size_t v_sz_6875_; size_t v___x_6876_; lean_object* v___x_6877_; 
v_result_6873_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_6874_ = l_Lean_Server_References_allRefsFor(v_self_6870_, v_ident_6871_);
v_sz_6875_ = lean_array_size(v___x_6874_);
v___x_6876_ = ((size_t)0ULL);
v___x_6877_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_6872_, v___x_6874_, v_sz_6875_, v___x_6876_, v_result_6873_);
lean_dec_ref(v___x_6874_);
return v___x_6877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_6878_, lean_object* v_ident_6879_, lean_object* v_includeDefinition_6880_){
_start:
{
uint8_t v_includeDefinition_boxed_6881_; lean_object* v_res_6882_; 
v_includeDefinition_boxed_6881_ = lean_unbox(v_includeDefinition_6880_);
v_res_6882_ = l_Lean_Server_References_referringTo(v_self_6878_, v_ident_6879_, v_includeDefinition_boxed_6881_);
return v_res_6882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_6886_, size_t v_sz_6887_, size_t v_i_6888_, lean_object* v_b_6889_){
_start:
{
uint8_t v___x_6890_; 
v___x_6890_ = lean_usize_dec_lt(v_i_6888_, v_sz_6887_);
if (v___x_6890_ == 0)
{
lean_inc_ref(v_b_6889_);
return v_b_6889_;
}
else
{
lean_object* v_a_6891_; lean_object* v_snd_6892_; lean_object* v_snd_6893_; lean_object* v_fst_6894_; lean_object* v_fst_6895_; lean_object* v_fst_6896_; lean_object* v_snd_6897_; lean_object* v___x_6899_; uint8_t v_isShared_6900_; uint8_t v_isSharedCheck_6935_; 
v_a_6891_ = lean_array_uget_borrowed(v_as_6886_, v_i_6888_);
v_snd_6892_ = lean_ctor_get(v_a_6891_, 1);
v_snd_6893_ = lean_ctor_get(v_snd_6892_, 1);
lean_inc(v_snd_6893_);
v_fst_6894_ = lean_ctor_get(v_snd_6893_, 0);
lean_inc(v_fst_6894_);
v_fst_6895_ = lean_ctor_get(v_a_6891_, 0);
v_fst_6896_ = lean_ctor_get(v_snd_6892_, 0);
v_snd_6897_ = lean_ctor_get(v_snd_6893_, 1);
v_isSharedCheck_6935_ = !lean_is_exclusive(v_snd_6893_);
if (v_isSharedCheck_6935_ == 0)
{
lean_object* v_unused_6936_; 
v_unused_6936_ = lean_ctor_get(v_snd_6893_, 0);
lean_dec(v_unused_6936_);
v___x_6899_ = v_snd_6893_;
v_isShared_6900_ = v_isSharedCheck_6935_;
goto v_resetjp_6898_;
}
else
{
lean_inc(v_snd_6897_);
lean_dec(v_snd_6893_);
v___x_6899_ = lean_box(0);
v_isShared_6900_ = v_isSharedCheck_6935_;
goto v_resetjp_6898_;
}
v_resetjp_6898_:
{
lean_object* v_definition_x3f_6901_; lean_object* v___x_6903_; uint8_t v_isShared_6904_; uint8_t v_isSharedCheck_6933_; 
v_definition_x3f_6901_ = lean_ctor_get(v_fst_6894_, 0);
v_isSharedCheck_6933_ = !lean_is_exclusive(v_fst_6894_);
if (v_isSharedCheck_6933_ == 0)
{
lean_object* v_unused_6934_; 
v_unused_6934_ = lean_ctor_get(v_fst_6894_, 1);
lean_dec(v_unused_6934_);
v___x_6903_ = v_fst_6894_;
v_isShared_6904_ = v_isSharedCheck_6933_;
goto v_resetjp_6902_;
}
else
{
lean_inc(v_definition_x3f_6901_);
lean_dec(v_fst_6894_);
v___x_6903_ = lean_box(0);
v_isShared_6904_ = v_isSharedCheck_6933_;
goto v_resetjp_6902_;
}
v_resetjp_6902_:
{
lean_object* v___x_6905_; 
v___x_6905_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_6901_) == 1)
{
lean_object* v_val_6906_; lean_object* v___x_6908_; uint8_t v_isShared_6909_; uint8_t v_isSharedCheck_6928_; 
v_val_6906_ = lean_ctor_get(v_definition_x3f_6901_, 0);
v_isSharedCheck_6928_ = !lean_is_exclusive(v_definition_x3f_6901_);
if (v_isSharedCheck_6928_ == 0)
{
v___x_6908_ = v_definition_x3f_6901_;
v_isShared_6909_ = v_isSharedCheck_6928_;
goto v_resetjp_6907_;
}
else
{
lean_inc(v_val_6906_);
lean_dec(v_definition_x3f_6901_);
v___x_6908_ = lean_box(0);
v_isShared_6909_ = v_isSharedCheck_6928_;
goto v_resetjp_6907_;
}
v_resetjp_6907_:
{
lean_object* v___y_6911_; lean_object* v___x_6924_; 
v___x_6924_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6906_);
if (!lean_is_scalar(v___x_6924_))
{
lean_object* v_val_6926_; lean_object* v___x_6927_; 
v_val_6926_ = lean_ctor_get(v___x_6924_, 0);
lean_inc(v_val_6926_);
lean_dec_ref_known(v___x_6924_, 1);
v___x_6927_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6897_, v_val_6926_);
lean_dec(v_snd_6897_);
v___y_6911_ = v___x_6927_;
goto v___jp_6910_;
}
else
{
lean_object* v___x_6925_; 
lean_dec(v_snd_6897_);
v___x_6925_ = lean_box(0);
v___y_6911_ = v___x_6925_;
goto v___jp_6910_;
}
v___jp_6910_:
{
lean_object* v___x_6912_; lean_object* v___x_6914_; 
v___x_6912_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6906_);
lean_dec(v_val_6906_);
lean_inc(v_fst_6895_);
if (v_isShared_6904_ == 0)
{
lean_ctor_set(v___x_6903_, 1, v___x_6912_);
lean_ctor_set(v___x_6903_, 0, v_fst_6895_);
v___x_6914_ = v___x_6903_;
goto v_reusejp_6913_;
}
else
{
lean_object* v_reuseFailAlloc_6923_; 
v_reuseFailAlloc_6923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6923_, 0, v_fst_6895_);
lean_ctor_set(v_reuseFailAlloc_6923_, 1, v___x_6912_);
v___x_6914_ = v_reuseFailAlloc_6923_;
goto v_reusejp_6913_;
}
v_reusejp_6913_:
{
lean_object* v___x_6915_; lean_object* v___x_6917_; 
lean_inc(v_fst_6896_);
v___x_6915_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6915_, 0, v___x_6914_);
lean_ctor_set(v___x_6915_, 1, v_fst_6896_);
lean_ctor_set(v___x_6915_, 2, v___y_6911_);
if (v_isShared_6909_ == 0)
{
lean_ctor_set(v___x_6908_, 0, v___x_6915_);
v___x_6917_ = v___x_6908_;
goto v_reusejp_6916_;
}
else
{
lean_object* v_reuseFailAlloc_6922_; 
v_reuseFailAlloc_6922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6922_, 0, v___x_6915_);
v___x_6917_ = v_reuseFailAlloc_6922_;
goto v_reusejp_6916_;
}
v_reusejp_6916_:
{
lean_object* v___x_6918_; lean_object* v___x_6920_; 
v___x_6918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6918_, 0, v___x_6917_);
if (v_isShared_6900_ == 0)
{
lean_ctor_set(v___x_6899_, 1, v___x_6905_);
lean_ctor_set(v___x_6899_, 0, v___x_6918_);
v___x_6920_ = v___x_6899_;
goto v_reusejp_6919_;
}
else
{
lean_object* v_reuseFailAlloc_6921_; 
v_reuseFailAlloc_6921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6921_, 0, v___x_6918_);
lean_ctor_set(v_reuseFailAlloc_6921_, 1, v___x_6905_);
v___x_6920_ = v_reuseFailAlloc_6921_;
goto v_reusejp_6919_;
}
v_reusejp_6919_:
{
return v___x_6920_;
}
}
}
}
}
}
else
{
lean_object* v___x_6929_; size_t v___x_6930_; size_t v___x_6931_; 
lean_del_object(v___x_6903_);
lean_dec(v_definition_x3f_6901_);
lean_del_object(v___x_6899_);
lean_dec(v_snd_6897_);
v___x_6929_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_6930_ = ((size_t)1ULL);
v___x_6931_ = lean_usize_add(v_i_6888_, v___x_6930_);
v_i_6888_ = v___x_6931_;
v_b_6889_ = v___x_6929_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_6937_, lean_object* v_sz_6938_, lean_object* v_i_6939_, lean_object* v_b_6940_){
_start:
{
size_t v_sz_boxed_6941_; size_t v_i_boxed_6942_; lean_object* v_res_6943_; 
v_sz_boxed_6941_ = lean_unbox_usize(v_sz_6938_);
lean_dec(v_sz_6938_);
v_i_boxed_6942_ = lean_unbox_usize(v_i_6939_);
lean_dec(v_i_6939_);
v_res_6943_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_6937_, v_sz_boxed_6941_, v_i_boxed_6942_, v_b_6940_);
lean_dec_ref(v_b_6940_);
lean_dec_ref(v_as_6937_);
return v_res_6943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_6944_, lean_object* v_ident_6945_){
_start:
{
lean_object* v___x_6946_; lean_object* v___x_6947_; lean_object* v___x_6948_; size_t v_sz_6949_; size_t v___x_6950_; lean_object* v___x_6951_; lean_object* v_fst_6952_; 
v___x_6946_ = l_Lean_Server_References_allRefsFor(v_self_6944_, v_ident_6945_);
v___x_6947_ = lean_box(0);
v___x_6948_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_6949_ = lean_array_size(v___x_6946_);
v___x_6950_ = ((size_t)0ULL);
v___x_6951_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_6946_, v_sz_6949_, v___x_6950_, v___x_6948_);
lean_dec_ref(v___x_6946_);
v_fst_6952_ = lean_ctor_get(v___x_6951_, 0);
lean_inc(v_fst_6952_);
lean_dec_ref(v___x_6951_);
if (!lean_is_scalar(v_fst_6952_))
{
lean_object* v_val_6953_; 
v_val_6953_ = lean_ctor_get(v_fst_6952_, 0);
lean_inc(v_val_6953_);
lean_dec_ref_known(v_fst_6952_, 1);
return v_val_6953_;
}
else
{
return v___x_6947_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_6954_, lean_object* v_a_6955_, lean_object* v_fst_6956_, lean_object* v_init_6957_, lean_object* v_x_6958_){
_start:
{
if (!lean_is_scalar(v_x_6958_))
{
lean_object* v_k_6960_; lean_object* v_v_6961_; lean_object* v_l_6962_; lean_object* v_r_6963_; lean_object* v___x_6964_; 
v_k_6960_ = lean_ctor_get(v_x_6958_, 1);
lean_inc(v_k_6960_);
v_v_6961_ = lean_ctor_get(v_x_6958_, 2);
lean_inc(v_v_6961_);
v_l_6962_ = lean_ctor_get(v_x_6958_, 3);
lean_inc(v_l_6962_);
v_r_6963_ = lean_ctor_get(v_x_6958_, 4);
lean_inc(v_r_6963_);
lean_dec_ref_known(v_x_6958_, 5);
lean_inc_ref(v_fst_6956_);
lean_inc(v_a_6955_);
lean_inc_ref(v_filterMapIdent_6954_);
v___x_6964_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6954_, v_a_6955_, v_fst_6956_, v_init_6957_, v_l_6962_);
if (lean_obj_tag(v_k_6960_) == 0)
{
lean_object* v_definition_x3f_6965_; 
v_definition_x3f_6965_ = lean_ctor_get(v_v_6961_, 0);
lean_inc(v_definition_x3f_6965_);
lean_dec(v_v_6961_);
if (lean_obj_tag(v_definition_x3f_6965_) == 1)
{
lean_object* v_a_6966_; lean_object* v_identName_6967_; lean_object* v_val_6968_; lean_object* v___x_6969_; lean_object* v___x_6970_; 
v_a_6966_ = lean_ctor_get(v___x_6964_, 0);
lean_inc(v_a_6966_);
lean_dec_ref(v___x_6964_);
v_identName_6967_ = lean_ctor_get(v_k_6960_, 1);
lean_inc_ref(v_identName_6967_);
lean_dec_ref_known(v_k_6960_, 2);
v_val_6968_ = lean_ctor_get(v_definition_x3f_6965_, 0);
lean_inc(v_val_6968_);
lean_dec_ref_known(v_definition_x3f_6965_, 1);
v___x_6969_ = l_String_toName(v_identName_6967_);
lean_inc_ref(v_filterMapIdent_6954_);
v___x_6970_ = lean_apply_1(v_filterMapIdent_6954_, v___x_6969_);
if (lean_obj_tag(v___x_6970_) == 1)
{
lean_object* v_val_6971_; lean_object* v___x_6972_; lean_object* v___x_6973_; lean_object* v___x_6974_; 
v_val_6971_ = lean_ctor_get(v___x_6970_, 0);
lean_inc(v_val_6971_);
lean_dec_ref_known(v___x_6970_, 1);
v___x_6972_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6968_);
lean_dec(v_val_6968_);
lean_inc_ref(v_fst_6956_);
lean_inc(v_a_6955_);
v___x_6973_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6973_, 0, v_a_6955_);
lean_ctor_set(v___x_6973_, 1, v_fst_6956_);
lean_ctor_set(v___x_6973_, 2, v_val_6971_);
lean_ctor_set(v___x_6973_, 3, v___x_6972_);
v___x_6974_ = lean_array_push(v_a_6966_, v___x_6973_);
v_init_6957_ = v___x_6974_;
v_x_6958_ = v_r_6963_;
goto _start;
}
else
{
lean_dec(v___x_6970_);
lean_dec(v_val_6968_);
v_init_6957_ = v_a_6966_;
v_x_6958_ = v_r_6963_;
goto _start;
}
}
else
{
lean_object* v_a_6977_; 
lean_dec(v_definition_x3f_6965_);
lean_dec_ref_known(v_k_6960_, 2);
v_a_6977_ = lean_ctor_get(v___x_6964_, 0);
lean_inc(v_a_6977_);
lean_dec_ref(v___x_6964_);
v_init_6957_ = v_a_6977_;
v_x_6958_ = v_r_6963_;
goto _start;
}
}
else
{
lean_object* v_a_6979_; 
lean_dec(v_v_6961_);
lean_dec(v_k_6960_);
v_a_6979_ = lean_ctor_get(v___x_6964_, 0);
lean_inc(v_a_6979_);
lean_dec_ref(v___x_6964_);
v_init_6957_ = v_a_6979_;
v_x_6958_ = v_r_6963_;
goto _start;
}
}
else
{
lean_object* v___x_6981_; 
lean_dec_ref(v_fst_6956_);
lean_dec(v_a_6955_);
lean_dec_ref(v_filterMapIdent_6954_);
v___x_6981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6981_, 0, v_init_6957_);
return v___x_6981_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_6982_, lean_object* v_a_6983_, lean_object* v_fst_6984_, lean_object* v_init_6985_, lean_object* v_x_6986_, lean_object* v___y_6987_){
_start:
{
lean_object* v_res_6988_; 
v_res_6988_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6982_, v_a_6983_, v_fst_6984_, v_init_6985_, v_x_6986_);
return v_res_6988_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_6989_, lean_object* v_cancelTk_x3f_6990_, lean_object* v_init_6991_, lean_object* v_x_6992_){
_start:
{
lean_object* v_d_6995_; 
if (!lean_is_scalar(v_x_6992_))
{
lean_object* v_k_6997_; lean_object* v_v_6998_; lean_object* v_l_6999_; lean_object* v_r_7000_; lean_object* v___x_7001_; lean_object* v_val_7003_; lean_object* v___x_7006_; 
v_k_6997_ = lean_ctor_get(v_x_6992_, 1);
lean_inc(v_k_6997_);
v_v_6998_ = lean_ctor_get(v_x_6992_, 2);
lean_inc(v_v_6998_);
v_l_6999_ = lean_ctor_get(v_x_6992_, 3);
lean_inc(v_l_6999_);
v_r_7000_ = lean_ctor_get(v_x_6992_, 4);
lean_inc(v_r_7000_);
lean_dec_ref_known(v_x_6992_, 5);
v___x_7001_ = lean_box(0);
lean_inc(v_cancelTk_x3f_6990_);
lean_inc_ref(v_filterMapIdent_6989_);
v___x_7006_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6989_, v_cancelTk_x3f_6990_, v_init_6991_, v_l_6999_);
if (lean_ptr_tag(v___x_7006_) == 0)
{
lean_object* v_a_7007_; 
lean_dec(v_r_7000_);
lean_dec(v_v_6998_);
lean_dec(v_k_6997_);
lean_dec(v_cancelTk_x3f_6990_);
lean_dec_ref(v_filterMapIdent_6989_);
v_a_7007_ = lean_ctor_get(v___x_7006_, 0);
lean_inc(v_a_7007_);
lean_dec_ref_known(v___x_7006_, 1);
v_d_6995_ = v_a_7007_;
goto v___jp_6994_;
}
else
{
lean_object* v_snd_7008_; lean_object* v_a_7009_; lean_object* v_fst_7010_; lean_object* v_fst_7011_; lean_object* v_snd_7012_; lean_object* v___x_7014_; uint8_t v_isShared_7015_; uint8_t v_isSharedCheck_7032_; 
v_snd_7008_ = lean_ctor_get(v_v_6998_, 1);
lean_inc(v_snd_7008_);
v_a_7009_ = lean_ctor_get(v___x_7006_, 0);
lean_inc(v_a_7009_);
lean_dec_ref_known(v___x_7006_, 1);
v_fst_7010_ = lean_ctor_get(v_v_6998_, 0);
lean_inc(v_fst_7010_);
lean_dec(v_v_6998_);
v_fst_7011_ = lean_ctor_get(v_snd_7008_, 0);
lean_inc(v_fst_7011_);
lean_dec(v_snd_7008_);
v_snd_7012_ = lean_ctor_get(v_a_7009_, 1);
v_isSharedCheck_7032_ = !lean_is_exclusive(v_a_7009_);
if (v_isSharedCheck_7032_ == 0)
{
lean_object* v_unused_7033_; 
v_unused_7033_ = lean_ctor_get(v_a_7009_, 0);
lean_dec(v_unused_7033_);
v___x_7014_ = v_a_7009_;
v_isShared_7015_ = v_isSharedCheck_7032_;
goto v_resetjp_7013_;
}
else
{
lean_inc(v_snd_7012_);
lean_dec(v_a_7009_);
v___x_7014_ = lean_box(0);
v_isShared_7015_ = v_isSharedCheck_7032_;
goto v_resetjp_7013_;
}
v_resetjp_7013_:
{
if (lean_obj_tag(v_cancelTk_x3f_6990_) == 1)
{
lean_object* v_val_7019_; uint8_t v___x_7020_; 
v_val_7019_ = lean_ctor_get(v_cancelTk_x3f_6990_, 0);
v___x_7020_ = l_IO_CancelToken_isSet(v_val_7019_);
if (v___x_7020_ == 0)
{
lean_del_object(v___x_7014_);
goto v___jp_7016_;
}
else
{
lean_object* v___x_7022_; uint8_t v_isShared_7023_; uint8_t v_isSharedCheck_7030_; 
lean_dec(v_fst_7011_);
lean_dec(v_fst_7010_);
lean_dec(v_r_7000_);
lean_dec(v_k_6997_);
lean_dec_ref(v_filterMapIdent_6989_);
v_isSharedCheck_7030_ = !lean_is_exclusive(v_cancelTk_x3f_6990_);
if (v_isSharedCheck_7030_ == 0)
{
lean_object* v_unused_7031_; 
v_unused_7031_ = lean_ctor_get(v_cancelTk_x3f_6990_, 0);
lean_dec(v_unused_7031_);
v___x_7022_ = v_cancelTk_x3f_6990_;
v_isShared_7023_ = v_isSharedCheck_7030_;
goto v_resetjp_7021_;
}
else
{
lean_dec(v_cancelTk_x3f_6990_);
v___x_7022_ = lean_box(0);
v_isShared_7023_ = v_isSharedCheck_7030_;
goto v_resetjp_7021_;
}
v_resetjp_7021_:
{
lean_object* v___x_7025_; 
lean_inc(v_snd_7012_);
if (v_isShared_7023_ == 0)
{
lean_ctor_set(v___x_7022_, 0, v_snd_7012_);
v___x_7025_ = v___x_7022_;
goto v_reusejp_7024_;
}
else
{
lean_object* v_reuseFailAlloc_7029_; 
v_reuseFailAlloc_7029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7029_, 0, v_snd_7012_);
v___x_7025_ = v_reuseFailAlloc_7029_;
goto v_reusejp_7024_;
}
v_reusejp_7024_:
{
lean_object* v___x_7027_; 
if (v_isShared_7015_ == 0)
{
lean_ctor_set(v___x_7014_, 0, v___x_7025_);
v___x_7027_ = v___x_7014_;
goto v_reusejp_7026_;
}
else
{
lean_object* v_reuseFailAlloc_7028_; 
v_reuseFailAlloc_7028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7028_, 0, v___x_7025_);
lean_ctor_set(v_reuseFailAlloc_7028_, 1, v_snd_7012_);
v___x_7027_ = v_reuseFailAlloc_7028_;
goto v_reusejp_7026_;
}
v_reusejp_7026_:
{
v_d_6995_ = v___x_7027_;
goto v___jp_6994_;
}
}
}
}
}
else
{
lean_del_object(v___x_7014_);
goto v___jp_7016_;
}
v___jp_7016_:
{
lean_object* v___x_7017_; lean_object* v_a_7018_; 
lean_inc_ref(v_filterMapIdent_6989_);
v___x_7017_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6989_, v_k_6997_, v_fst_7010_, v_snd_7012_, v_fst_7011_);
v_a_7018_ = lean_ctor_get(v___x_7017_, 0);
lean_inc(v_a_7018_);
lean_dec_ref(v___x_7017_);
v_val_7003_ = v_a_7018_;
goto v___jp_7002_;
}
}
}
v___jp_7002_:
{
lean_object* v___x_7004_; 
v___x_7004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7004_, 0, v___x_7001_);
lean_ctor_set(v___x_7004_, 1, v_val_7003_);
v_init_6991_ = v___x_7004_;
v_x_6992_ = v_r_7000_;
goto _start;
}
}
else
{
lean_object* v___x_7034_; 
lean_dec(v_cancelTk_x3f_6990_);
lean_dec_ref(v_filterMapIdent_6989_);
v___x_7034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7034_, 0, v_init_6991_);
return v___x_7034_;
}
v___jp_6994_:
{
lean_object* v___x_6996_; 
v___x_6996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6996_, 0, v_d_6995_);
return v___x_6996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_7035_, lean_object* v_cancelTk_x3f_7036_, lean_object* v_init_7037_, lean_object* v_x_7038_, lean_object* v___y_7039_){
_start:
{
lean_object* v_res_7040_; 
v_res_7040_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7035_, v_cancelTk_x3f_7036_, v_init_7037_, v_x_7038_);
return v_res_7040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_7046_, lean_object* v_filterMapIdent_7047_, lean_object* v_cancelTk_x3f_7048_){
_start:
{
lean_object* v_val_7051_; lean_object* v___x_7055_; lean_object* v___x_7056_; lean_object* v___x_7057_; lean_object* v_a_7058_; 
v___x_7055_ = l_Lean_Server_References_allRefs(v_self_7046_);
v___x_7056_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_7057_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7047_, v_cancelTk_x3f_7048_, v___x_7056_, v___x_7055_);
v_a_7058_ = lean_ctor_get(v___x_7057_, 0);
lean_inc(v_a_7058_);
lean_dec_ref(v___x_7057_);
v_val_7051_ = v_a_7058_;
goto v___jp_7050_;
v___jp_7050_:
{
lean_object* v_fst_7052_; 
v_fst_7052_ = lean_ctor_get(v_val_7051_, 0);
if (!lean_is_scalar(v_fst_7052_))
{
lean_object* v_val_7054_; 
lean_inc_ref(v_fst_7052_);
lean_dec_ref(v_val_7051_);
v_val_7054_ = lean_ctor_get(v_fst_7052_, 0);
lean_inc(v_val_7054_);
lean_dec_ref_known(v_fst_7052_, 1);
return v_val_7054_;
}
else
{
lean_object* v_snd_7053_; 
v_snd_7053_ = lean_ctor_get(v_val_7051_, 1);
lean_inc(v_snd_7053_);
lean_dec_ref(v_val_7051_);
return v_snd_7053_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_7059_, lean_object* v_filterMapIdent_7060_, lean_object* v_cancelTk_x3f_7061_, lean_object* v_a_7062_){
_start:
{
lean_object* v_res_7063_; 
v_res_7063_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7059_, v_filterMapIdent_7060_, v_cancelTk_x3f_7061_);
return v_res_7063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_7064_, lean_object* v_self_7065_, lean_object* v_filterMapIdent_7066_, lean_object* v_cancelTk_x3f_7067_){
_start:
{
lean_object* v___x_7069_; 
v___x_7069_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7065_, v_filterMapIdent_7066_, v_cancelTk_x3f_7067_);
return v___x_7069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_7070_, lean_object* v_self_7071_, lean_object* v_filterMapIdent_7072_, lean_object* v_cancelTk_x3f_7073_, lean_object* v_a_7074_){
_start:
{
lean_object* v_res_7075_; 
v_res_7075_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_7070_, v_self_7071_, v_filterMapIdent_7072_, v_cancelTk_x3f_7073_);
return v_res_7075_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_7076_, lean_object* v_filterMapIdent_7077_, lean_object* v_a_7078_, lean_object* v_fst_7079_, lean_object* v_init_7080_, lean_object* v_x_7081_){
_start:
{
lean_object* v___x_7083_; 
v___x_7083_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_7077_, v_a_7078_, v_fst_7079_, v_init_7080_, v_x_7081_);
return v___x_7083_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_7084_, lean_object* v_filterMapIdent_7085_, lean_object* v_a_7086_, lean_object* v_fst_7087_, lean_object* v_init_7088_, lean_object* v_x_7089_, lean_object* v___y_7090_){
_start:
{
lean_object* v_res_7091_; 
v_res_7091_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_7084_, v_filterMapIdent_7085_, v_a_7086_, v_fst_7087_, v_init_7088_, v_x_7089_);
return v_res_7091_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_7092_, lean_object* v_filterMapIdent_7093_, lean_object* v_cancelTk_x3f_7094_, lean_object* v_init_7095_, lean_object* v_x_7096_){
_start:
{
lean_object* v___x_7098_; 
v___x_7098_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7093_, v_cancelTk_x3f_7094_, v_init_7095_, v_x_7096_);
return v___x_7098_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_7099_, lean_object* v_filterMapIdent_7100_, lean_object* v_cancelTk_x3f_7101_, lean_object* v_init_7102_, lean_object* v_x_7103_, lean_object* v___y_7104_){
_start:
{
lean_object* v_res_7105_; 
v_res_7105_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_7099_, v_filterMapIdent_7100_, v_cancelTk_x3f_7101_, v_init_7102_, v_x_7103_);
return v_res_7105_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_7106_){
_start:
{
lean_object* v___x_7107_; lean_object* v___x_7108_; 
v___x_7107_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_7108_ = lean_panic_fn_borrowed(v___x_7107_, v_msg_7106_);
return v___x_7108_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_7112_; lean_object* v___x_7113_; lean_object* v___x_7114_; lean_object* v___x_7115_; lean_object* v___x_7116_; lean_object* v___x_7117_; 
v___x_7112_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_7113_ = lean_unsigned_to_nat(14u);
v___x_7114_ = lean_unsigned_to_nat(22u);
v___x_7115_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_7116_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_7117_ = l_mkPanicMessageWithDecl(v___x_7116_, v___x_7115_, v___x_7114_, v___x_7113_, v___x_7112_);
return v___x_7117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_7118_, lean_object* v_init_7119_, lean_object* v_x_7120_){
_start:
{
if (!lean_is_scalar(v_x_7120_))
{
lean_object* v_k_7121_; lean_object* v_v_7122_; lean_object* v_l_7123_; lean_object* v_r_7124_; lean_object* v___x_7125_; lean_object* v_a_7126_; lean_object* v_fst_7127_; lean_object* v_snd_7128_; lean_object* v___y_7130_; lean_object* v_index_7145_; lean_object* v___x_7146_; 
v_k_7121_ = lean_ctor_get(v_x_7120_, 1);
v_v_7122_ = lean_ctor_get(v_x_7120_, 2);
v_l_7123_ = lean_ctor_get(v_x_7120_, 3);
v_r_7124_ = lean_ctor_get(v_x_7120_, 4);
v___x_7125_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7118_, v_init_7119_, v_l_7123_);
v_a_7126_ = lean_ctor_get(v___x_7125_, 0);
lean_inc(v_a_7126_);
lean_dec_ref(v___x_7125_);
v_fst_7127_ = lean_ctor_get(v_v_7122_, 0);
v_snd_7128_ = lean_ctor_get(v_v_7122_, 1);
v_index_7145_ = lean_ctor_get(v_snd_7128_, 1);
v___x_7146_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_7145_, v_requestedMod_7118_);
if (lean_obj_tag(v___x_7146_) == 1)
{
lean_object* v_val_7147_; lean_object* v___x_7148_; 
v_val_7147_ = lean_ctor_get(v___x_7146_, 0);
lean_inc(v_val_7147_);
lean_dec_ref_known(v___x_7146_, 1);
v___x_7148_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_7147_);
lean_dec(v_val_7147_);
if (!lean_is_scalar(v___x_7148_))
{
lean_object* v_val_7151_; 
v_val_7151_ = lean_ctor_get(v___x_7148_, 0);
lean_inc(v_val_7151_);
lean_dec_ref_known(v___x_7148_, 1);
v___y_7130_ = v_val_7151_;
goto v___jp_7129_;
}
else
{
lean_object* v___x_7149_; lean_object* v___x_7150_; 
v___x_7149_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_7150_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_7149_);
v___y_7130_ = v___x_7150_;
goto v___jp_7129_;
}
}
else
{
lean_dec(v___x_7146_);
v_init_7119_ = v_a_7126_;
v_x_7120_ = v_r_7124_;
goto _start;
}
v___jp_7129_:
{
uint8_t v_isAll_7131_; uint8_t v_isPrivate_7132_; uint8_t v_metaKind_7133_; lean_object* v___x_7135_; uint8_t v_isShared_7136_; uint8_t v_isSharedCheck_7142_; 
v_isAll_7131_ = lean_ctor_get_uint8(v___y_7130_, sizeof(void*)*2);
v_isPrivate_7132_ = lean_ctor_get_uint8(v___y_7130_, sizeof(void*)*2 + 1);
v_metaKind_7133_ = lean_ctor_get_uint8(v___y_7130_, sizeof(void*)*2 + 2);
v_isSharedCheck_7142_ = !lean_is_exclusive(v___y_7130_);
if (v_isSharedCheck_7142_ == 0)
{
lean_object* v_unused_7143_; lean_object* v_unused_7144_; 
v_unused_7143_ = lean_ctor_get(v___y_7130_, 1);
lean_dec(v_unused_7143_);
v_unused_7144_ = lean_ctor_get(v___y_7130_, 0);
lean_dec(v_unused_7144_);
v___x_7135_ = v___y_7130_;
v_isShared_7136_ = v_isSharedCheck_7142_;
goto v_resetjp_7134_;
}
else
{
lean_dec(v___y_7130_);
v___x_7135_ = lean_box(0);
v_isShared_7136_ = v_isSharedCheck_7142_;
goto v_resetjp_7134_;
}
v_resetjp_7134_:
{
lean_object* v___x_7138_; 
lean_inc(v_fst_7127_);
lean_inc(v_k_7121_);
if (v_isShared_7136_ == 0)
{
lean_ctor_set(v___x_7135_, 1, v_fst_7127_);
lean_ctor_set(v___x_7135_, 0, v_k_7121_);
v___x_7138_ = v___x_7135_;
goto v_reusejp_7137_;
}
else
{
lean_object* v_reuseFailAlloc_7141_; 
v_reuseFailAlloc_7141_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_7141_, 0, v_k_7121_);
lean_ctor_set(v_reuseFailAlloc_7141_, 1, v_fst_7127_);
lean_ctor_set_uint8(v_reuseFailAlloc_7141_, sizeof(void*)*2, v_isAll_7131_);
lean_ctor_set_uint8(v_reuseFailAlloc_7141_, sizeof(void*)*2 + 1, v_isPrivate_7132_);
lean_ctor_set_uint8(v_reuseFailAlloc_7141_, sizeof(void*)*2 + 2, v_metaKind_7133_);
v___x_7138_ = v_reuseFailAlloc_7141_;
goto v_reusejp_7137_;
}
v_reusejp_7137_:
{
lean_object* v___x_7139_; 
v___x_7139_ = lean_array_push(v_a_7126_, v___x_7138_);
v_init_7119_ = v___x_7139_;
v_x_7120_ = v_r_7124_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_7153_; 
v___x_7153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7153_, 0, v_init_7119_);
return v___x_7153_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_7154_, lean_object* v_init_7155_, lean_object* v_x_7156_){
_start:
{
lean_object* v_res_7157_; 
v_res_7157_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7154_, v_init_7155_, v_x_7156_);
lean_dec(v_x_7156_);
lean_dec(v_requestedMod_7154_);
return v_res_7157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_7158_, lean_object* v_requestedMod_7159_){
_start:
{
lean_object* v_result_7160_; lean_object* v___x_7161_; lean_object* v___x_7162_; lean_object* v_a_7163_; 
v_result_7160_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_7161_ = l_Lean_Server_References_allDirectImports(v_self_7158_);
v___x_7162_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7159_, v_result_7160_, v___x_7161_);
lean_dec(v___x_7161_);
v_a_7163_ = lean_ctor_get(v___x_7162_, 0);
lean_inc(v_a_7163_);
lean_dec_ref(v___x_7162_);
return v_a_7163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_7164_, lean_object* v_requestedMod_7165_){
_start:
{
lean_object* v_res_7166_; 
v_res_7166_ = l_Lean_Server_References_importedBy(v_self_7164_, v_requestedMod_7165_);
lean_dec(v_requestedMod_7165_);
return v_res_7166_;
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
