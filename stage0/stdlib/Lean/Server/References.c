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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Json_getNat_x3f(lean_object*);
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
lean_dec(v_val_391_);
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
lean_dec(v_val_472_);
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
if (lean_obj_tag(v_x_1108_) == 0)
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
if (lean_obj_tag(v___x_1113_) == 0)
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
if (lean_obj_tag(v___x_1131_) == 0)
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
if (lean_obj_tag(v___x_1143_) == 0)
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
if (lean_obj_tag(v___x_1155_) == 0)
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
if (lean_obj_tag(v___x_1167_) == 0)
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
if (lean_obj_tag(v___x_1179_) == 0)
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
if (lean_obj_tag(v___x_1191_) == 0)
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
if (lean_obj_tag(v___x_1203_) == 0)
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
if (lean_obj_tag(v___x_1215_) == 0)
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
if (lean_obj_tag(v___x_1234_) == 0)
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
if (lean_obj_tag(v___x_1287_) == 0)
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
if (lean_obj_tag(v___x_1348_) == 0)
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
if (lean_obj_tag(v___x_1360_) == 0)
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
if (lean_obj_tag(v___x_1372_) == 0)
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
if (lean_obj_tag(v___x_1384_) == 0)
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
if (lean_obj_tag(v___x_1399_) == 0)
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
if (lean_obj_tag(v___x_1427_) == 0)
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
if (lean_obj_tag(v___x_1463_) == 0)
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
if (lean_obj_tag(v___x_1509_) == 0)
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
if (lean_obj_tag(v_a_1518_) == 0)
{
lean_object* v___x_1522_; 
lean_del_object(v___x_1520_);
v___x_1522_ = lean_box(0);
v_definition_x3f_1477_ = v___x_1522_;
goto v___jp_1476_;
}
else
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
if (lean_obj_tag(v___x_1529_) == 0)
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
if (lean_obj_tag(v___x_1540_) == 0)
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
if (lean_obj_tag(v___x_1551_) == 0)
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
if (lean_obj_tag(v___x_1563_) == 0)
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
if (lean_obj_tag(v___x_1578_) == 0)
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
}
}
v___jp_1476_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
lean_inc(v___x_1475_);
v___x_1479_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v___x_1475_, v___x_1478_);
if (lean_obj_tag(v___x_1479_) == 0)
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
if (lean_obj_tag(v___x_1491_) == 0)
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
if (lean_obj_tag(v___x_1610_) == 0)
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
if (lean_obj_tag(v___x_1650_) == 0)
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
if (lean_obj_tag(v___x_1662_) == 0)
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
if (lean_obj_tag(v___x_1674_) == 0)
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
if (lean_obj_tag(v___x_1686_) == 0)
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
if (lean_obj_tag(v___x_1807_) == 0)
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
if (lean_obj_tag(v___x_1820_) == 0)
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
if (lean_obj_tag(v___x_1833_) == 0)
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
if (lean_obj_tag(v___x_1846_) == 0)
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
if (lean_obj_tag(v___x_1859_) == 0)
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
if (lean_obj_tag(v_a_1934_) == 0)
{
lean_object* v___x_1936_; 
v___x_1936_ = l_List_reverse___redArg(v_a_1935_);
return v___x_1936_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(lean_object* v_init_1993_, lean_object* v_x_1994_){
_start:
{
if (lean_obj_tag(v_x_1994_) == 0)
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
if (lean_obj_tag(v_a_2006_) == 0)
{
lean_object* v___x_2008_; 
v___x_2008_ = l_List_reverse___redArg(v_a_2007_);
return v___x_2008_;
}
else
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
if (lean_obj_tag(v_x_2046_) == 0)
{
lean_object* v___x_2047_; 
v___x_2047_ = lean_box(0);
return v___x_2047_;
}
else
{
lean_object* v_val_2048_; lean_object* v___x_2049_; 
v_val_2048_ = lean_ctor_get(v_x_2046_, 0);
lean_inc(v_val_2048_);
lean_dec_ref_known(v_x_2046_, 1);
v___x_2049_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_val_2048_);
return v___x_2049_;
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
if (lean_obj_tag(v___x_2073_) == 0)
{
lean_object* v___x_2074_; 
v___x_2074_ = l_List_appendTR___redArg(v_range_2072_, v___x_2067_);
v___y_2062_ = v___x_2074_;
goto v___jp_2061_;
}
else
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
if (lean_obj_tag(v_x_2115_) == 0)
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
if (lean_obj_tag(v_definition_x3f_2125_) == 0)
{
lean_object* v___x_2156_; 
lean_del_object(v___x_2123_);
v___x_2156_ = lean_box(0);
v___y_2134_ = v___x_2156_;
goto v___jp_2133_;
}
else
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
if (lean_obj_tag(v___x_2168_) == 0)
{
lean_object* v___x_2169_; 
v___x_2169_ = l_List_appendTR___redArg(v_range_2167_, v___x_2162_);
v___y_2152_ = v___x_2169_;
goto v___jp_2151_;
}
else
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
if (lean_obj_tag(v_a_2183_) == 0)
{
lean_object* v___x_2185_; 
v___x_2185_ = lean_array_to_list(v_a_2184_);
return v___x_2185_;
}
else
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
if (lean_obj_tag(v___x_2277_) == 0)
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
if (lean_obj_tag(v___x_2280_) == 0)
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
if (lean_obj_tag(v___x_2287_) == 0)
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
if (lean_obj_tag(v___x_2336_) == 0)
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
if (lean_obj_tag(v___x_2349_) == 0)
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
if (lean_obj_tag(v___x_2352_) == 0)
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
switch(lean_obj_tag(v_i_2393_))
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
switch(lean_obj_tag(v_expr_2398_))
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
if (lean_obj_tag(v___x_2403_) == 0)
{
lean_object* v___x_2404_; 
lean_dec(v_declName_2401_);
v___x_2404_ = lean_box(0);
return v___x_2404_;
}
else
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
if (lean_obj_tag(v___x_2440_) == 0)
{
lean_object* v___x_2441_; 
lean_dec(v_projName_2439_);
v___x_2441_ = lean_box(0);
return v___x_2441_;
}
else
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
if (lean_obj_tag(v___x_2461_) == 0)
{
lean_object* v___x_2462_; 
lean_dec(v_declName_2460_);
v___x_2462_ = lean_box(0);
return v___x_2462_;
}
else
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
if (lean_obj_tag(v___x_2482_) == 0)
{
lean_object* v___x_2483_; 
lean_dec(v_name_2481_);
v___x_2483_ = lean_box(0);
return v___x_2483_;
}
else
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
uint8_t v___x_3525__boxed_2515_; lean_object* v_res_2516_; 
v___x_3525__boxed_2515_ = lean_unbox(v___x_2510_);
v_res_2516_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_3525__boxed_2515_, v_x_2511_, v_x_2512_, v_x_2513_, v___y_2514_);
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
lean_object* v___f_2568_; lean_object* v___f_2569_; lean_object* v___f_2570_; lean_object* v___f_2571_; lean_object* v___f_2572_; lean_object* v___f_2573_; lean_object* v___f_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___f_2578_; lean_object* v___f_2579_; lean_object* v___f_2580_; lean_object* v___f_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_3116__overap_2590_; lean_object* v___x_2591_; 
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
v___x_3116__overap_2590_ = lean_panic_fn_borrowed(v___x_2589_, v_msg_2566_);
lean_dec(v___x_2589_);
v___x_2591_ = lean_apply_1(v___x_3116__overap_2590_, v___y_2567_);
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
switch(lean_obj_tag(v_x_2604_))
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
if (lean_obj_tag(v_x_2603_) == 0)
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_dec_ref_known(v_x_2604_, 2);
lean_dec_ref(v_postNode_2602_);
lean_dec_ref(v_preNode_2601_);
v___x_2610_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_2611_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v___x_2610_, v___y_2605_);
return v___x_2611_;
}
else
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
if (lean_obj_tag(v_x_2661_) == 0)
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
else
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
if (lean_obj_tag(v_x_2800_) == 0)
{
uint8_t v___x_2801_; 
v___x_2801_ = 0;
return v___x_2801_;
}
else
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
if (lean_obj_tag(v_a_2892_) == 0)
{
lean_object* v___x_2894_; 
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_a_2893_);
return v___x_2894_;
}
else
{
if (lean_obj_tag(v_a_2893_) == 0)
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
if (lean_obj_tag(v___x_2908_) == 0)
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
if (lean_obj_tag(v_x_2923_) == 0)
{
lean_dec(v_b_2922_);
lean_dec_ref(v_a_2921_);
return v_x_2923_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_2939_, lean_object* v_x_2940_){
_start:
{
if (lean_obj_tag(v_x_2940_) == 0)
{
return v_x_2939_;
}
else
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
lean_object* v_es_2972_; lean_object* v___x_2973_; lean_object* v_source_2974_; lean_object* v_target_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
v_es_2972_ = lean_array_fget(v_source_2968_, v_i_2967_);
v___x_2973_ = lean_box(0);
v_source_2974_ = lean_array_fset(v_source_2968_, v_i_2967_, v___x_2973_);
v_target_2975_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_2969_, v_es_2972_);
v___x_2976_ = lean_unsigned_to_nat(1u);
v___x_2977_ = lean_nat_add(v_i_2967_, v___x_2976_);
lean_dec(v_i_2967_);
v_i_2967_ = v___x_2977_;
v_source_2968_ = v_source_2974_;
v_target_2969_ = v_target_2975_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object* v_data_2979_){
_start:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v_nbuckets_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2980_ = lean_array_get_size(v_data_2979_);
v___x_2981_ = lean_unsigned_to_nat(2u);
v_nbuckets_2982_ = lean_nat_mul(v___x_2980_, v___x_2981_);
v___x_2983_ = lean_unsigned_to_nat(0u);
v___x_2984_ = lean_box(0);
v___x_2985_ = lean_mk_array(v_nbuckets_2982_, v___x_2984_);
v___x_2986_ = lean_array_propagate_mark(v_data_2979_, v___x_2985_);
v___x_2987_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v___x_2983_, v_data_2979_, v___x_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object* v_m_2988_, lean_object* v_a_2989_, lean_object* v_b_2990_){
_start:
{
lean_object* v_size_2991_; lean_object* v_buckets_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_3035_; 
v_size_2991_ = lean_ctor_get(v_m_2988_, 0);
v_buckets_2992_ = lean_ctor_get(v_m_2988_, 1);
v_isSharedCheck_3035_ = !lean_is_exclusive(v_m_2988_);
if (v_isSharedCheck_3035_ == 0)
{
v___x_2994_ = v_m_2988_;
v_isShared_2995_ = v_isSharedCheck_3035_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_buckets_2992_);
lean_inc(v_size_2991_);
lean_dec(v_m_2988_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_3035_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2996_; uint64_t v___x_2997_; uint64_t v___x_2998_; uint64_t v___x_2999_; uint64_t v_fold_3000_; uint64_t v___x_3001_; uint64_t v___x_3002_; uint64_t v___x_3003_; size_t v___x_3004_; size_t v___x_3005_; size_t v___x_3006_; size_t v___x_3007_; size_t v___x_3008_; lean_object* v_bkt_3009_; uint8_t v___x_3010_; 
v___x_2996_ = lean_array_get_size(v_buckets_2992_);
v___x_2997_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2989_);
v___x_2998_ = 32ULL;
v___x_2999_ = lean_uint64_shift_right(v___x_2997_, v___x_2998_);
v_fold_3000_ = lean_uint64_xor(v___x_2997_, v___x_2999_);
v___x_3001_ = 16ULL;
v___x_3002_ = lean_uint64_shift_right(v_fold_3000_, v___x_3001_);
v___x_3003_ = lean_uint64_xor(v_fold_3000_, v___x_3002_);
v___x_3004_ = lean_uint64_to_usize(v___x_3003_);
v___x_3005_ = lean_usize_of_nat(v___x_2996_);
v___x_3006_ = ((size_t)1ULL);
v___x_3007_ = lean_usize_sub(v___x_3005_, v___x_3006_);
v___x_3008_ = lean_usize_land(v___x_3004_, v___x_3007_);
v_bkt_3009_ = lean_array_uget_borrowed(v_buckets_2992_, v___x_3008_);
v___x_3010_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2989_, v_bkt_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v_size_x27_3012_; lean_object* v___x_3013_; lean_object* v_buckets_x27_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3011_ = lean_unsigned_to_nat(1u);
v_size_x27_3012_ = lean_nat_add(v_size_2991_, v___x_3011_);
lean_dec(v_size_2991_);
lean_inc(v_bkt_3009_);
v___x_3013_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3013_, 0, v_a_2989_);
lean_ctor_set(v___x_3013_, 1, v_b_2990_);
lean_ctor_set(v___x_3013_, 2, v_bkt_3009_);
v_buckets_x27_3014_ = lean_array_uset(v_buckets_2992_, v___x_3008_, v___x_3013_);
v___x_3015_ = lean_unsigned_to_nat(4u);
v___x_3016_ = lean_nat_mul(v_size_x27_3012_, v___x_3015_);
v___x_3017_ = lean_unsigned_to_nat(3u);
v___x_3018_ = lean_nat_div(v___x_3016_, v___x_3017_);
lean_dec(v___x_3016_);
v___x_3019_ = lean_array_get_size(v_buckets_x27_3014_);
v___x_3020_ = lean_nat_dec_le(v___x_3018_, v___x_3019_);
lean_dec(v___x_3018_);
if (v___x_3020_ == 0)
{
lean_object* v_val_3021_; lean_object* v___x_3023_; 
v_val_3021_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_3014_);
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 1, v_val_3021_);
lean_ctor_set(v___x_2994_, 0, v_size_x27_3012_);
v___x_3023_ = v___x_2994_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_size_x27_3012_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_val_3021_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
else
{
lean_object* v___x_3026_; 
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 1, v_buckets_x27_3014_);
lean_ctor_set(v___x_2994_, 0, v_size_x27_3012_);
v___x_3026_ = v___x_2994_;
goto v_reusejp_3025_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v_size_x27_3012_);
lean_ctor_set(v_reuseFailAlloc_3027_, 1, v_buckets_x27_3014_);
v___x_3026_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3025_;
}
v_reusejp_3025_:
{
return v___x_3026_;
}
}
}
else
{
lean_object* v___x_3028_; lean_object* v_buckets_x27_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3033_; 
lean_inc(v_bkt_3009_);
v___x_3028_ = lean_box(0);
v_buckets_x27_3029_ = lean_array_uset(v_buckets_2992_, v___x_3008_, v___x_3028_);
v___x_3030_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2989_, v_b_2990_, v_bkt_3009_);
v___x_3031_ = lean_array_uset(v_buckets_x27_3029_, v___x_3008_, v___x_3030_);
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 1, v___x_3031_);
v___x_3033_ = v___x_2994_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_size_2991_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v___x_3031_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object* v___x_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_){
_start:
{
if (lean_obj_tag(v_a_3037_) == 0)
{
lean_object* v___x_3039_; 
lean_dec_ref(v___x_3036_);
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_a_3038_);
return v___x_3039_;
}
else
{
lean_object* v_key_3040_; lean_object* v_tail_3041_; uint8_t v___x_3042_; 
v_key_3040_ = lean_ctor_get(v_a_3037_, 0);
lean_inc(v_key_3040_);
v_tail_3041_ = lean_ctor_get(v_a_3037_, 2);
lean_inc(v_tail_3041_);
lean_dec_ref_known(v_a_3037_, 3);
v___x_3042_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3040_, v___x_3036_);
if (v___x_3042_ == 0)
{
lean_object* v___x_3043_; 
lean_inc_ref(v___x_3036_);
v___x_3043_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_3038_, v_key_3040_, v___x_3036_);
v_a_3037_ = v_tail_3041_;
v_a_3038_ = v___x_3043_;
goto _start;
}
else
{
lean_dec(v_key_3040_);
v_a_3037_ = v_tail_3041_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object* v___x_3046_, lean_object* v_as_3047_, size_t v_sz_3048_, size_t v_i_3049_, lean_object* v_b_3050_){
_start:
{
uint8_t v___x_3051_; 
v___x_3051_ = lean_usize_dec_lt(v_i_3049_, v_sz_3048_);
if (v___x_3051_ == 0)
{
lean_dec_ref(v___x_3046_);
return v_b_3050_;
}
else
{
lean_object* v_a_3052_; lean_object* v___x_3053_; 
v_a_3052_ = lean_array_uget_borrowed(v_as_3047_, v_i_3049_);
lean_inc(v_a_3052_);
lean_inc_ref(v___x_3046_);
v___x_3053_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(v___x_3046_, v_a_3052_, v_b_3050_);
if (lean_obj_tag(v___x_3053_) == 0)
{
lean_object* v_a_3054_; 
lean_dec_ref(v___x_3046_);
v_a_3054_ = lean_ctor_get(v___x_3053_, 0);
lean_inc(v_a_3054_);
lean_dec_ref_known(v___x_3053_, 1);
return v_a_3054_;
}
else
{
lean_object* v_a_3055_; size_t v___x_3056_; size_t v___x_3057_; 
v_a_3055_ = lean_ctor_get(v___x_3053_, 0);
lean_inc(v_a_3055_);
lean_dec_ref_known(v___x_3053_, 1);
v___x_3056_ = ((size_t)1ULL);
v___x_3057_ = lean_usize_add(v_i_3049_, v___x_3056_);
v_i_3049_ = v___x_3057_;
v_b_3050_ = v_a_3055_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object* v___x_3059_, lean_object* v_as_3060_, lean_object* v_sz_3061_, lean_object* v_i_3062_, lean_object* v_b_3063_){
_start:
{
size_t v_sz_boxed_3064_; size_t v_i_boxed_3065_; lean_object* v_res_3066_; 
v_sz_boxed_3064_ = lean_unbox_usize(v_sz_3061_);
lean_dec(v_sz_3061_);
v_i_boxed_3065_ = lean_unbox_usize(v_i_3062_);
lean_dec(v_i_3062_);
v_res_3066_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_3059_, v_as_3060_, v_sz_boxed_3064_, v_i_boxed_3065_, v_b_3063_);
lean_dec_ref(v_as_3060_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object* v_a_3067_, lean_object* v_a_3068_){
_start:
{
if (lean_obj_tag(v_a_3067_) == 0)
{
lean_object* v___x_3069_; 
v___x_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3069_, 0, v_a_3068_);
return v___x_3069_;
}
else
{
lean_object* v_value_3070_; lean_object* v_key_3071_; lean_object* v_tail_3072_; lean_object* v_buckets_3073_; size_t v_sz_3074_; size_t v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; 
v_value_3070_ = lean_ctor_get(v_a_3067_, 1);
lean_inc(v_value_3070_);
v_key_3071_ = lean_ctor_get(v_a_3067_, 0);
lean_inc(v_key_3071_);
v_tail_3072_ = lean_ctor_get(v_a_3067_, 2);
lean_inc(v_tail_3072_);
lean_dec_ref_known(v_a_3067_, 3);
v_buckets_3073_ = lean_ctor_get(v_value_3070_, 1);
lean_inc_ref(v_buckets_3073_);
lean_dec(v_value_3070_);
v_sz_3074_ = lean_array_size(v_buckets_3073_);
v___x_3075_ = ((size_t)0ULL);
v___x_3076_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_buckets_3073_, v_sz_3074_, v___x_3075_, v_key_3071_);
v___x_3077_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_3076_, v_buckets_3073_, v_sz_3074_, v___x_3075_, v_a_3068_);
lean_dec_ref(v_buckets_3073_);
v_a_3067_ = v_tail_3072_;
v_a_3068_ = v___x_3077_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object* v_as_3079_, size_t v_sz_3080_, size_t v_i_3081_, lean_object* v_b_3082_){
_start:
{
uint8_t v___x_3083_; 
v___x_3083_ = lean_usize_dec_lt(v_i_3081_, v_sz_3080_);
if (v___x_3083_ == 0)
{
return v_b_3082_;
}
else
{
lean_object* v_a_3084_; lean_object* v___x_3085_; 
v_a_3084_ = lean_array_uget_borrowed(v_as_3079_, v_i_3081_);
lean_inc(v_a_3084_);
v___x_3085_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(v_a_3084_, v_b_3082_);
if (lean_obj_tag(v___x_3085_) == 0)
{
lean_object* v_a_3086_; 
v_a_3086_ = lean_ctor_get(v___x_3085_, 0);
lean_inc(v_a_3086_);
lean_dec_ref_known(v___x_3085_, 1);
return v_a_3086_;
}
else
{
lean_object* v_a_3087_; size_t v___x_3088_; size_t v___x_3089_; 
v_a_3087_ = lean_ctor_get(v___x_3085_, 0);
lean_inc(v_a_3087_);
lean_dec_ref_known(v___x_3085_, 1);
v___x_3088_ = ((size_t)1ULL);
v___x_3089_ = lean_usize_add(v_i_3081_, v___x_3088_);
v_i_3081_ = v___x_3089_;
v_b_3082_ = v_a_3087_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object* v_as_3091_, lean_object* v_sz_3092_, lean_object* v_i_3093_, lean_object* v_b_3094_){
_start:
{
size_t v_sz_boxed_3095_; size_t v_i_boxed_3096_; lean_object* v_res_3097_; 
v_sz_boxed_3095_ = lean_unbox_usize(v_sz_3092_);
lean_dec(v_sz_3092_);
v_i_boxed_3096_ = lean_unbox_usize(v_i_3093_);
lean_dec(v_i_3093_);
v_res_3097_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_as_3091_, v_sz_boxed_3095_, v_i_boxed_3096_, v_b_3094_);
lean_dec_ref(v_as_3091_);
return v_res_3097_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object* v_a_3098_, lean_object* v_x_3099_){
_start:
{
if (lean_obj_tag(v_x_3099_) == 0)
{
return v_x_3099_;
}
else
{
lean_object* v_key_3100_; lean_object* v_value_3101_; lean_object* v_tail_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3111_; 
v_key_3100_ = lean_ctor_get(v_x_3099_, 0);
v_value_3101_ = lean_ctor_get(v_x_3099_, 1);
v_tail_3102_ = lean_ctor_get(v_x_3099_, 2);
v_isSharedCheck_3111_ = !lean_is_exclusive(v_x_3099_);
if (v_isSharedCheck_3111_ == 0)
{
v___x_3104_ = v_x_3099_;
v_isShared_3105_ = v_isSharedCheck_3111_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_tail_3102_);
lean_inc(v_value_3101_);
lean_inc(v_key_3100_);
lean_dec(v_x_3099_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3111_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
uint8_t v___x_3106_; 
v___x_3106_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3100_, v_a_3098_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; lean_object* v___x_3109_; 
v___x_3107_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3098_, v_tail_3102_);
if (v_isShared_3105_ == 0)
{
lean_ctor_set(v___x_3104_, 2, v___x_3107_);
v___x_3109_ = v___x_3104_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3110_; 
v_reuseFailAlloc_3110_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3110_, 0, v_key_3100_);
lean_ctor_set(v_reuseFailAlloc_3110_, 1, v_value_3101_);
lean_ctor_set(v_reuseFailAlloc_3110_, 2, v___x_3107_);
v___x_3109_ = v_reuseFailAlloc_3110_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
return v___x_3109_;
}
}
else
{
lean_del_object(v___x_3104_);
lean_dec(v_value_3101_);
lean_dec(v_key_3100_);
return v_tail_3102_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object* v_a_3112_, lean_object* v_x_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3112_, v_x_3113_);
lean_dec_ref(v_a_3112_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object* v_m_3115_, lean_object* v_a_3116_){
_start:
{
lean_object* v_size_3117_; lean_object* v_buckets_3118_; lean_object* v___x_3119_; uint64_t v___x_3120_; uint64_t v___x_3121_; uint64_t v___x_3122_; uint64_t v_fold_3123_; uint64_t v___x_3124_; uint64_t v___x_3125_; uint64_t v___x_3126_; size_t v___x_3127_; size_t v___x_3128_; size_t v___x_3129_; size_t v___x_3130_; size_t v___x_3131_; lean_object* v_bkt_3132_; uint8_t v___x_3133_; 
v_size_3117_ = lean_ctor_get(v_m_3115_, 0);
v_buckets_3118_ = lean_ctor_get(v_m_3115_, 1);
v___x_3119_ = lean_array_get_size(v_buckets_3118_);
v___x_3120_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3116_);
v___x_3121_ = 32ULL;
v___x_3122_ = lean_uint64_shift_right(v___x_3120_, v___x_3121_);
v_fold_3123_ = lean_uint64_xor(v___x_3120_, v___x_3122_);
v___x_3124_ = 16ULL;
v___x_3125_ = lean_uint64_shift_right(v_fold_3123_, v___x_3124_);
v___x_3126_ = lean_uint64_xor(v_fold_3123_, v___x_3125_);
v___x_3127_ = lean_uint64_to_usize(v___x_3126_);
v___x_3128_ = lean_usize_of_nat(v___x_3119_);
v___x_3129_ = ((size_t)1ULL);
v___x_3130_ = lean_usize_sub(v___x_3128_, v___x_3129_);
v___x_3131_ = lean_usize_land(v___x_3127_, v___x_3130_);
v_bkt_3132_ = lean_array_uget_borrowed(v_buckets_3118_, v___x_3131_);
v___x_3133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_3116_, v_bkt_3132_);
if (v___x_3133_ == 0)
{
return v_m_3115_;
}
else
{
lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3146_; 
lean_inc(v_bkt_3132_);
lean_inc_ref(v_buckets_3118_);
lean_inc(v_size_3117_);
v_isSharedCheck_3146_ = !lean_is_exclusive(v_m_3115_);
if (v_isSharedCheck_3146_ == 0)
{
lean_object* v_unused_3147_; lean_object* v_unused_3148_; 
v_unused_3147_ = lean_ctor_get(v_m_3115_, 1);
lean_dec(v_unused_3147_);
v_unused_3148_ = lean_ctor_get(v_m_3115_, 0);
lean_dec(v_unused_3148_);
v___x_3135_ = v_m_3115_;
v_isShared_3136_ = v_isSharedCheck_3146_;
goto v_resetjp_3134_;
}
else
{
lean_dec(v_m_3115_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3146_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v___x_3137_; lean_object* v_buckets_x27_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3137_ = lean_box(0);
v_buckets_x27_3138_ = lean_array_uset(v_buckets_3118_, v___x_3131_, v___x_3137_);
v___x_3139_ = lean_unsigned_to_nat(1u);
v___x_3140_ = lean_nat_sub(v_size_3117_, v___x_3139_);
lean_dec(v_size_3117_);
v___x_3141_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3116_, v_bkt_3132_);
v___x_3142_ = lean_array_uset(v_buckets_x27_3138_, v___x_3131_, v___x_3141_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 1, v___x_3142_);
lean_ctor_set(v___x_3135_, 0, v___x_3140_);
v___x_3144_ = v___x_3135_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3140_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v___x_3142_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object* v_m_3149_, lean_object* v_a_3150_){
_start:
{
lean_object* v_res_3151_; 
v_res_3151_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_3149_, v_a_3150_);
lean_dec_ref(v_a_3150_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object* v_m_3152_, lean_object* v_a_3153_, lean_object* v_b_3154_){
_start:
{
lean_object* v_size_3155_; lean_object* v_buckets_3156_; lean_object* v___x_3157_; uint64_t v___x_3158_; uint64_t v___x_3159_; uint64_t v___x_3160_; uint64_t v_fold_3161_; uint64_t v___x_3162_; uint64_t v___x_3163_; uint64_t v___x_3164_; size_t v___x_3165_; size_t v___x_3166_; size_t v___x_3167_; size_t v___x_3168_; size_t v___x_3169_; lean_object* v_bkt_3170_; uint8_t v___x_3171_; 
v_size_3155_ = lean_ctor_get(v_m_3152_, 0);
v_buckets_3156_ = lean_ctor_get(v_m_3152_, 1);
v___x_3157_ = lean_array_get_size(v_buckets_3156_);
v___x_3158_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3153_);
v___x_3159_ = 32ULL;
v___x_3160_ = lean_uint64_shift_right(v___x_3158_, v___x_3159_);
v_fold_3161_ = lean_uint64_xor(v___x_3158_, v___x_3160_);
v___x_3162_ = 16ULL;
v___x_3163_ = lean_uint64_shift_right(v_fold_3161_, v___x_3162_);
v___x_3164_ = lean_uint64_xor(v_fold_3161_, v___x_3163_);
v___x_3165_ = lean_uint64_to_usize(v___x_3164_);
v___x_3166_ = lean_usize_of_nat(v___x_3157_);
v___x_3167_ = ((size_t)1ULL);
v___x_3168_ = lean_usize_sub(v___x_3166_, v___x_3167_);
v___x_3169_ = lean_usize_land(v___x_3165_, v___x_3168_);
v_bkt_3170_ = lean_array_uget_borrowed(v_buckets_3156_, v___x_3169_);
v___x_3171_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_3153_, v_bkt_3170_);
if (v___x_3171_ == 0)
{
lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3192_; 
lean_inc_ref(v_buckets_3156_);
lean_inc(v_size_3155_);
v_isSharedCheck_3192_ = !lean_is_exclusive(v_m_3152_);
if (v_isSharedCheck_3192_ == 0)
{
lean_object* v_unused_3193_; lean_object* v_unused_3194_; 
v_unused_3193_ = lean_ctor_get(v_m_3152_, 1);
lean_dec(v_unused_3193_);
v_unused_3194_ = lean_ctor_get(v_m_3152_, 0);
lean_dec(v_unused_3194_);
v___x_3173_ = v_m_3152_;
v_isShared_3174_ = v_isSharedCheck_3192_;
goto v_resetjp_3172_;
}
else
{
lean_dec(v_m_3152_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3192_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
lean_object* v___x_3175_; lean_object* v_size_x27_3176_; lean_object* v___x_3177_; lean_object* v_buckets_x27_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; uint8_t v___x_3184_; 
v___x_3175_ = lean_unsigned_to_nat(1u);
v_size_x27_3176_ = lean_nat_add(v_size_3155_, v___x_3175_);
lean_dec(v_size_3155_);
lean_inc(v_bkt_3170_);
v___x_3177_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3177_, 0, v_a_3153_);
lean_ctor_set(v___x_3177_, 1, v_b_3154_);
lean_ctor_set(v___x_3177_, 2, v_bkt_3170_);
v_buckets_x27_3178_ = lean_array_uset(v_buckets_3156_, v___x_3169_, v___x_3177_);
v___x_3179_ = lean_unsigned_to_nat(4u);
v___x_3180_ = lean_nat_mul(v_size_x27_3176_, v___x_3179_);
v___x_3181_ = lean_unsigned_to_nat(3u);
v___x_3182_ = lean_nat_div(v___x_3180_, v___x_3181_);
lean_dec(v___x_3180_);
v___x_3183_ = lean_array_get_size(v_buckets_x27_3178_);
v___x_3184_ = lean_nat_dec_le(v___x_3182_, v___x_3183_);
lean_dec(v___x_3182_);
if (v___x_3184_ == 0)
{
lean_object* v_val_3185_; lean_object* v___x_3187_; 
v_val_3185_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_3178_);
if (v_isShared_3174_ == 0)
{
lean_ctor_set(v___x_3173_, 1, v_val_3185_);
lean_ctor_set(v___x_3173_, 0, v_size_x27_3176_);
v___x_3187_ = v___x_3173_;
goto v_reusejp_3186_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v_size_x27_3176_);
lean_ctor_set(v_reuseFailAlloc_3188_, 1, v_val_3185_);
v___x_3187_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3186_;
}
v_reusejp_3186_:
{
return v___x_3187_;
}
}
else
{
lean_object* v___x_3190_; 
if (v_isShared_3174_ == 0)
{
lean_ctor_set(v___x_3173_, 1, v_buckets_x27_3178_);
lean_ctor_set(v___x_3173_, 0, v_size_x27_3176_);
v___x_3190_ = v___x_3173_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v_size_x27_3176_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v_buckets_x27_3178_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
return v___x_3190_;
}
}
}
}
else
{
lean_dec(v_b_3154_);
lean_dec_ref(v_a_3153_);
return v_m_3152_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object* v_a_3195_, lean_object* v_fallback_3196_, lean_object* v_x_3197_){
_start:
{
if (lean_obj_tag(v_x_3197_) == 0)
{
lean_inc(v_fallback_3196_);
return v_fallback_3196_;
}
else
{
lean_object* v_key_3198_; lean_object* v_value_3199_; lean_object* v_tail_3200_; uint8_t v___x_3201_; 
v_key_3198_ = lean_ctor_get(v_x_3197_, 0);
v_value_3199_ = lean_ctor_get(v_x_3197_, 1);
v_tail_3200_ = lean_ctor_get(v_x_3197_, 2);
v___x_3201_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_3198_, v_a_3195_);
if (v___x_3201_ == 0)
{
v_x_3197_ = v_tail_3200_;
goto _start;
}
else
{
lean_inc(v_value_3199_);
return v_value_3199_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object* v_a_3203_, lean_object* v_fallback_3204_, lean_object* v_x_3205_){
_start:
{
lean_object* v_res_3206_; 
v_res_3206_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3203_, v_fallback_3204_, v_x_3205_);
lean_dec(v_x_3205_);
lean_dec(v_fallback_3204_);
lean_dec_ref(v_a_3203_);
return v_res_3206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object* v_m_3207_, lean_object* v_a_3208_, lean_object* v_fallback_3209_){
_start:
{
lean_object* v_buckets_3210_; lean_object* v___x_3211_; uint64_t v___x_3212_; uint64_t v___x_3213_; uint64_t v___x_3214_; uint64_t v_fold_3215_; uint64_t v___x_3216_; uint64_t v___x_3217_; uint64_t v___x_3218_; size_t v___x_3219_; size_t v___x_3220_; size_t v___x_3221_; size_t v___x_3222_; size_t v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v_buckets_3210_ = lean_ctor_get(v_m_3207_, 1);
v___x_3211_ = lean_array_get_size(v_buckets_3210_);
v___x_3212_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_3208_);
v___x_3213_ = 32ULL;
v___x_3214_ = lean_uint64_shift_right(v___x_3212_, v___x_3213_);
v_fold_3215_ = lean_uint64_xor(v___x_3212_, v___x_3214_);
v___x_3216_ = 16ULL;
v___x_3217_ = lean_uint64_shift_right(v_fold_3215_, v___x_3216_);
v___x_3218_ = lean_uint64_xor(v_fold_3215_, v___x_3217_);
v___x_3219_ = lean_uint64_to_usize(v___x_3218_);
v___x_3220_ = lean_usize_of_nat(v___x_3211_);
v___x_3221_ = ((size_t)1ULL);
v___x_3222_ = lean_usize_sub(v___x_3220_, v___x_3221_);
v___x_3223_ = lean_usize_land(v___x_3219_, v___x_3222_);
v___x_3224_ = lean_array_uget_borrowed(v_buckets_3210_, v___x_3223_);
v___x_3225_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3208_, v_fallback_3209_, v___x_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object* v_m_3226_, lean_object* v_a_3227_, lean_object* v_fallback_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3226_, v_a_3227_, v_fallback_3228_);
lean_dec(v_fallback_3228_);
lean_dec_ref(v_a_3227_);
lean_dec_ref(v_m_3226_);
return v_res_3229_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3230_ = lean_box(0);
v___x_3231_ = lean_unsigned_to_nat(16u);
v___x_3232_ = lean_mk_array(v___x_3231_, v___x_3230_);
return v___x_3232_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3233_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0);
v___x_3234_ = lean_unsigned_to_nat(0u);
v___x_3235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3235_, 0, v___x_3234_);
lean_ctor_set(v___x_3235_, 1, v___x_3233_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object* v_idMap_3236_, lean_object* v_classesById_3237_, lean_object* v_id_3238_){
_start:
{
lean_object* v_representative_3239_; lean_object* v___x_3240_; lean_object* v_class_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v_class_3244_; lean_object* v___x_3245_; 
lean_inc_ref(v_id_3238_);
v_representative_3239_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_3236_, v_id_3238_);
v___x_3240_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_class_3241_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_classesById_3237_, v_representative_3239_, v___x_3240_);
v___x_3242_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_classesById_3237_, v_representative_3239_);
v___x_3243_ = lean_box(0);
v_class_3244_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_class_3241_, v_id_3238_, v___x_3243_);
v___x_3245_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v___x_3242_, v_representative_3239_, v_class_3244_);
return v___x_3245_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object* v_idMap_3246_, lean_object* v_classesById_3247_, lean_object* v_id_3248_){
_start:
{
lean_object* v_res_3249_; 
v_res_3249_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3246_, v_classesById_3247_, v_id_3248_);
lean_dec_ref(v_idMap_3246_);
return v_res_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object* v_idMap_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_){
_start:
{
if (lean_obj_tag(v_a_3251_) == 0)
{
lean_object* v___x_3253_; 
v___x_3253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3253_, 0, v_a_3252_);
return v___x_3253_;
}
else
{
lean_object* v_key_3254_; lean_object* v_value_3255_; lean_object* v_tail_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
v_key_3254_ = lean_ctor_get(v_a_3251_, 0);
lean_inc(v_key_3254_);
v_value_3255_ = lean_ctor_get(v_a_3251_, 1);
lean_inc(v_value_3255_);
v_tail_3256_ = lean_ctor_get(v_a_3251_, 2);
lean_inc(v_tail_3256_);
lean_dec_ref_known(v_a_3251_, 3);
v___x_3257_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3250_, v_a_3252_, v_key_3254_);
v___x_3258_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_3250_, v___x_3257_, v_value_3255_);
v_a_3251_ = v_tail_3256_;
v_a_3252_ = v___x_3258_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object* v_idMap_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_){
_start:
{
lean_object* v_res_3263_; 
v_res_3263_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3260_, v_a_3261_, v_a_3262_);
lean_dec_ref(v_idMap_3260_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object* v_idMap_3264_, lean_object* v_as_3265_, size_t v_sz_3266_, size_t v_i_3267_, lean_object* v_b_3268_){
_start:
{
uint8_t v___x_3269_; 
v___x_3269_ = lean_usize_dec_lt(v_i_3267_, v_sz_3266_);
if (v___x_3269_ == 0)
{
return v_b_3268_;
}
else
{
lean_object* v_a_3270_; lean_object* v___x_3271_; 
v_a_3270_ = lean_array_uget_borrowed(v_as_3265_, v_i_3267_);
lean_inc(v_a_3270_);
v___x_3271_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_3264_, v_a_3270_, v_b_3268_);
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3271_, 1);
return v_a_3272_;
}
else
{
lean_object* v_a_3273_; size_t v___x_3274_; size_t v___x_3275_; 
v_a_3273_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3273_);
lean_dec_ref_known(v___x_3271_, 1);
v___x_3274_ = ((size_t)1ULL);
v___x_3275_ = lean_usize_add(v_i_3267_, v___x_3274_);
v_i_3267_ = v___x_3275_;
v_b_3268_ = v_a_3273_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object* v_idMap_3277_, lean_object* v_as_3278_, lean_object* v_sz_3279_, lean_object* v_i_3280_, lean_object* v_b_3281_){
_start:
{
size_t v_sz_boxed_3282_; size_t v_i_boxed_3283_; lean_object* v_res_3284_; 
v_sz_boxed_3282_ = lean_unbox_usize(v_sz_3279_);
lean_dec(v_sz_3279_);
v_i_boxed_3283_ = lean_unbox_usize(v_i_3280_);
lean_dec(v_i_3280_);
v_res_3284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3277_, v_as_3278_, v_sz_boxed_3282_, v_i_boxed_3283_, v_b_3281_);
lean_dec_ref(v_as_3278_);
lean_dec_ref(v_idMap_3277_);
return v_res_3284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object* v_idMap_3285_){
_start:
{
lean_object* v_buckets_3286_; lean_object* v_classesById_3287_; size_t v_sz_3288_; size_t v___x_3289_; lean_object* v___x_3290_; lean_object* v_buckets_3291_; size_t v_sz_3292_; lean_object* v___x_3293_; 
v_buckets_3286_ = lean_ctor_get(v_idMap_3285_, 1);
v_classesById_3287_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_sz_3288_ = lean_array_size(v_buckets_3286_);
v___x_3289_ = ((size_t)0ULL);
v___x_3290_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_3285_, v_buckets_3286_, v_sz_3288_, v___x_3289_, v_classesById_3287_);
v_buckets_3291_ = lean_ctor_get(v___x_3290_, 1);
lean_inc_ref(v_buckets_3291_);
lean_dec_ref(v___x_3290_);
v_sz_3292_ = lean_array_size(v_buckets_3291_);
v___x_3293_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_buckets_3291_, v_sz_3292_, v___x_3289_, v_classesById_3287_);
lean_dec_ref(v_buckets_3291_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object* v_idMap_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v_idMap_3294_);
lean_dec_ref(v_idMap_3294_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object* v_00_u03b2_3296_, lean_object* v_m_3297_, lean_object* v_a_3298_, lean_object* v_fallback_3299_){
_start:
{
lean_object* v___x_3300_; 
v___x_3300_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_3297_, v_a_3298_, v_fallback_3299_);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object* v_00_u03b2_3301_, lean_object* v_m_3302_, lean_object* v_a_3303_, lean_object* v_fallback_3304_){
_start:
{
lean_object* v_res_3305_; 
v_res_3305_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(v_00_u03b2_3301_, v_m_3302_, v_a_3303_, v_fallback_3304_);
lean_dec(v_fallback_3304_);
lean_dec_ref(v_a_3303_);
lean_dec_ref(v_m_3302_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object* v_00_u03b2_3306_, lean_object* v_m_3307_, lean_object* v_a_3308_){
_start:
{
lean_object* v___x_3309_; 
v___x_3309_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_3307_, v_a_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object* v_00_u03b2_3310_, lean_object* v_m_3311_, lean_object* v_a_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(v_00_u03b2_3310_, v_m_3311_, v_a_3312_);
lean_dec_ref(v_a_3312_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object* v_00_u03b2_3314_, lean_object* v_m_3315_, lean_object* v_a_3316_, lean_object* v_b_3317_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_m_3315_, v_a_3316_, v_b_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object* v_00_u03b2_3319_, lean_object* v_m_3320_, lean_object* v_a_3321_, lean_object* v_b_3322_){
_start:
{
lean_object* v___x_3323_; 
v___x_3323_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_m_3320_, v_a_3321_, v_b_3322_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object* v_00_u03b2_3324_, lean_object* v_a_3325_, lean_object* v_fallback_3326_, lean_object* v_x_3327_){
_start:
{
lean_object* v___x_3328_; 
v___x_3328_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_3325_, v_fallback_3326_, v_x_3327_);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3329_, lean_object* v_a_3330_, lean_object* v_fallback_3331_, lean_object* v_x_3332_){
_start:
{
lean_object* v_res_3333_; 
v_res_3333_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(v_00_u03b2_3329_, v_a_3330_, v_fallback_3331_, v_x_3332_);
lean_dec(v_x_3332_);
lean_dec(v_fallback_3331_);
lean_dec_ref(v_a_3330_);
return v_res_3333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object* v_00_u03b2_3334_, lean_object* v_a_3335_, lean_object* v_x_3336_){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_3335_, v_x_3336_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3338_, lean_object* v_a_3339_, lean_object* v_x_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(v_00_u03b2_3338_, v_a_3339_, v_x_3340_);
lean_dec_ref(v_a_3339_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object* v_00_u03b2_3342_, lean_object* v_data_3343_){
_start:
{
lean_object* v___x_3344_; 
v___x_3344_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_data_3343_);
return v___x_3344_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object* v_00_u03b2_3345_, lean_object* v_a_3346_, lean_object* v_b_3347_, lean_object* v_x_3348_){
_start:
{
lean_object* v___x_3349_; 
v___x_3349_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_3346_, v_b_3347_, v_x_3348_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_3350_, lean_object* v_i_3351_, lean_object* v_source_3352_, lean_object* v_target_3353_){
_start:
{
lean_object* v___x_3354_; 
v___x_3354_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v_i_3351_, v_source_3352_, v_target_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object* v_00_u03b2_3355_, lean_object* v_x_3356_, lean_object* v_x_3357_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_x_3356_, v_x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object* v_id_3359_, lean_object* v_baseId_3360_, lean_object* v_a_3361_){
_start:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; uint8_t v___x_3364_; 
v___x_3362_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3361_, v_id_3359_);
v___x_3363_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_3361_, v_baseId_3360_);
v___x_3364_ = l_Lean_Lsp_instBEqRefIdent_beq(v___x_3363_, v___x_3362_);
if (v___x_3364_ == 0)
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3365_ = lean_box(0);
v___x_3366_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_3361_, v___x_3362_, v___x_3363_);
v___x_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3367_, 0, v___x_3365_);
lean_ctor_set(v___x_3367_, 1, v___x_3366_);
return v___x_3367_;
}
else
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
lean_dec_ref(v___x_3363_);
lean_dec_ref(v___x_3362_);
v___x_3368_ = lean_box(0);
v___x_3369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
lean_ctor_set(v___x_3369_, 1, v_a_3361_);
return v___x_3369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object* v_ci_3370_, lean_object* v_info_3371_, lean_object* v_x_3372_, lean_object* v___y_3373_){
_start:
{
if (lean_obj_tag(v_info_3371_) == 11)
{
lean_object* v_toCommandContextInfo_3374_; lean_object* v_i_3375_; lean_object* v_env_3376_; lean_object* v___x_3377_; lean_object* v_mainModule_3378_; lean_object* v_id_3379_; lean_object* v_baseId_3380_; uint8_t v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_toCommandContextInfo_3374_ = lean_ctor_get(v_ci_3370_, 0);
v_i_3375_ = lean_ctor_get(v_info_3371_, 0);
lean_inc_ref(v_i_3375_);
lean_dec_ref_known(v_info_3371_, 1);
v_env_3376_ = lean_ctor_get(v_toCommandContextInfo_3374_, 0);
v___x_3377_ = l_Lean_Environment_header(v_env_3376_);
v_mainModule_3378_ = lean_ctor_get(v___x_3377_, 0);
lean_inc(v_mainModule_3378_);
lean_dec_ref(v___x_3377_);
v_id_3379_ = lean_ctor_get(v_i_3375_, 1);
lean_inc(v_id_3379_);
v_baseId_3380_ = lean_ctor_get(v_i_3375_, 2);
lean_inc(v_baseId_3380_);
lean_dec_ref(v_i_3375_);
v___x_3381_ = 1;
v___x_3382_ = l_Lean_Name_toString(v_mainModule_3378_, v___x_3381_);
v___x_3383_ = l_Lean_Name_toString(v_id_3379_, v___x_3381_);
lean_inc_ref(v___x_3382_);
v___x_3384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3382_);
lean_ctor_set(v___x_3384_, 1, v___x_3383_);
v___x_3385_ = l_Lean_Name_toString(v_baseId_3380_, v___x_3381_);
v___x_3386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3382_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v___x_3387_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v___x_3384_, v___x_3386_, v___y_3373_);
return v___x_3387_;
}
else
{
lean_object* v___x_3388_; lean_object* v___x_3389_; 
lean_dec_ref(v_info_3371_);
v___x_3388_ = lean_box(0);
v___x_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
lean_ctor_set(v___x_3389_, 1, v___y_3373_);
return v___x_3389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object* v_ci_3390_, lean_object* v_info_3391_, lean_object* v_x_3392_, lean_object* v___y_3393_){
_start:
{
lean_object* v_res_3394_; 
v_res_3394_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(v_ci_3390_, v_info_3391_, v_x_3392_, v___y_3393_);
lean_dec_ref(v_x_3392_);
lean_dec_ref(v_ci_3390_);
return v_res_3394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object* v_x_3395_, lean_object* v_x_3396_, lean_object* v_x_3397_, lean_object* v___y_3398_){
_start:
{
uint8_t v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
v___x_3399_ = 1;
v___x_3400_ = lean_box(v___x_3399_);
v___x_3401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
lean_ctor_set(v___x_3401_, 1, v___y_3398_);
return v___x_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object* v_x_3402_, lean_object* v_x_3403_, lean_object* v_x_3404_, lean_object* v___y_3405_){
_start:
{
lean_object* v_res_3406_; 
v_res_3406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(v_x_3402_, v_x_3403_, v_x_3404_, v___y_3405_);
lean_dec_ref(v_x_3404_);
lean_dec_ref(v_x_3403_);
lean_dec_ref(v_x_3402_);
return v_res_3406_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_3407_, lean_object* v___y_3408_){
_start:
{
lean_object* v___f_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___f_3412_; lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___f_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___f_3419_; lean_object* v___f_3420_; lean_object* v___f_3421_; lean_object* v___f_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3750__overap_3431_; lean_object* v___x_3432_; 
v___f_3409_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_3410_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_3411_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_3412_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_3413_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_3414_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_3415_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_3416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___f_3409_);
lean_ctor_set(v___x_3416_, 1, v___f_3410_);
v___x_3417_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3416_);
lean_ctor_set(v___x_3417_, 1, v___f_3411_);
lean_ctor_set(v___x_3417_, 2, v___f_3412_);
lean_ctor_set(v___x_3417_, 3, v___f_3413_);
lean_ctor_set(v___x_3417_, 4, v___f_3414_);
v___x_3418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
lean_ctor_set(v___x_3418_, 1, v___f_3415_);
lean_inc_ref_n(v___x_3418_, 6);
v___f_3419_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3419_, 0, v___x_3418_);
v___f_3420_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3420_, 0, v___x_3418_);
v___f_3421_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_3421_, 0, v___x_3418_);
v___f_3422_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_3422_, 0, v___x_3418_);
v___x_3423_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_3423_, 0, lean_box(0));
lean_closure_set(v___x_3423_, 1, lean_box(0));
lean_closure_set(v___x_3423_, 2, v___x_3418_);
v___x_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3423_);
lean_ctor_set(v___x_3424_, 1, v___f_3419_);
v___x_3425_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_3425_, 0, lean_box(0));
lean_closure_set(v___x_3425_, 1, lean_box(0));
lean_closure_set(v___x_3425_, 2, v___x_3418_);
v___x_3426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3424_);
lean_ctor_set(v___x_3426_, 1, v___x_3425_);
lean_ctor_set(v___x_3426_, 2, v___f_3420_);
lean_ctor_set(v___x_3426_, 3, v___f_3421_);
lean_ctor_set(v___x_3426_, 4, v___f_3422_);
v___x_3427_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_3427_, 0, lean_box(0));
lean_closure_set(v___x_3427_, 1, lean_box(0));
lean_closure_set(v___x_3427_, 2, v___x_3418_);
v___x_3428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3426_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v___x_3429_ = lean_box(0);
v___x_3430_ = l_instInhabitedOfMonad___redArg(v___x_3428_, v___x_3429_);
v___x_3750__overap_3431_ = lean_panic_fn_borrowed(v___x_3430_, v_msg_3407_);
lean_dec(v___x_3430_);
v___x_3432_ = lean_apply_1(v___x_3750__overap_3431_, v___y_3408_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object* v_preNode_3433_, lean_object* v_postNode_3434_, lean_object* v_x_3435_, lean_object* v_x_3436_, lean_object* v___y_3437_){
_start:
{
switch(lean_obj_tag(v_x_3436_))
{
case 0:
{
lean_object* v_i_3438_; lean_object* v_t_3439_; lean_object* v___x_3440_; 
v_i_3438_ = lean_ctor_get(v_x_3436_, 0);
lean_inc_ref(v_i_3438_);
v_t_3439_ = lean_ctor_get(v_x_3436_, 1);
lean_inc_ref(v_t_3439_);
lean_dec_ref_known(v_x_3436_, 2);
v___x_3440_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_3438_, v_x_3435_);
v_x_3435_ = v___x_3440_;
v_x_3436_ = v_t_3439_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_3435_) == 0)
{
lean_object* v___x_3442_; lean_object* v___x_3443_; 
lean_dec_ref_known(v_x_3436_, 2);
lean_dec_ref(v_postNode_3434_);
lean_dec_ref(v_preNode_3433_);
v___x_3442_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_3443_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v___x_3442_, v___y_3437_);
return v___x_3443_;
}
else
{
lean_object* v_i_3444_; lean_object* v_children_3445_; lean_object* v_val_3446_; lean_object* v___x_3447_; lean_object* v_fst_3448_; uint8_t v___x_3449_; 
v_i_3444_ = lean_ctor_get(v_x_3436_, 0);
lean_inc_ref_n(v_i_3444_, 2);
v_children_3445_ = lean_ctor_get(v_x_3436_, 1);
lean_inc_ref_n(v_children_3445_, 2);
lean_dec_ref_known(v_x_3436_, 2);
v_val_3446_ = lean_ctor_get(v_x_3435_, 0);
lean_inc_n(v_val_3446_, 2);
lean_inc_ref(v_preNode_3433_);
v___x_3447_ = lean_apply_4(v_preNode_3433_, v_val_3446_, v_i_3444_, v_children_3445_, v___y_3437_);
v_fst_3448_ = lean_ctor_get(v___x_3447_, 0);
lean_inc(v_fst_3448_);
v___x_3449_ = lean_unbox(v_fst_3448_);
lean_dec(v_fst_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3468_; 
lean_dec_ref(v_preNode_3433_);
v_isSharedCheck_3468_ = !lean_is_exclusive(v_x_3435_);
if (v_isSharedCheck_3468_ == 0)
{
lean_object* v_unused_3469_; 
v_unused_3469_ = lean_ctor_get(v_x_3435_, 0);
lean_dec(v_unused_3469_);
v___x_3451_ = v_x_3435_;
v_isShared_3452_ = v_isSharedCheck_3468_;
goto v_resetjp_3450_;
}
else
{
lean_dec(v_x_3435_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3468_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v_snd_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v_fst_3456_; lean_object* v_snd_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3467_; 
v_snd_3453_ = lean_ctor_get(v___x_3447_, 1);
lean_inc(v_snd_3453_);
lean_dec_ref(v___x_3447_);
v___x_3454_ = lean_box(0);
v___x_3455_ = lean_apply_5(v_postNode_3434_, v_val_3446_, v_i_3444_, v_children_3445_, v___x_3454_, v_snd_3453_);
v_fst_3456_ = lean_ctor_get(v___x_3455_, 0);
v_snd_3457_ = lean_ctor_get(v___x_3455_, 1);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3455_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3459_ = v___x_3455_;
v_isShared_3460_ = v_isSharedCheck_3467_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_snd_3457_);
lean_inc(v_fst_3456_);
lean_dec(v___x_3455_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3467_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
lean_object* v___x_3462_; 
if (v_isShared_3452_ == 0)
{
lean_ctor_set(v___x_3451_, 0, v_fst_3456_);
v___x_3462_ = v___x_3451_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_fst_3456_);
v___x_3462_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
lean_object* v___x_3464_; 
if (v_isShared_3460_ == 0)
{
lean_ctor_set(v___x_3459_, 0, v___x_3462_);
v___x_3464_ = v___x_3459_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3465_; 
v_reuseFailAlloc_3465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3465_, 0, v___x_3462_);
lean_ctor_set(v_reuseFailAlloc_3465_, 1, v_snd_3457_);
v___x_3464_ = v_reuseFailAlloc_3465_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
return v___x_3464_;
}
}
}
}
}
else
{
lean_object* v_snd_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v_fst_3475_; lean_object* v_snd_3476_; lean_object* v___x_3477_; lean_object* v_fst_3478_; lean_object* v_snd_3479_; lean_object* v___x_3481_; uint8_t v_isShared_3482_; uint8_t v_isSharedCheck_3487_; 
v_snd_3470_ = lean_ctor_get(v___x_3447_, 1);
lean_inc(v_snd_3470_);
lean_dec_ref(v___x_3447_);
v___x_3471_ = l_Lean_Elab_Info_updateContext_x3f(v_x_3435_, v_i_3444_);
v___x_3472_ = l_Lean_PersistentArray_toList___redArg(v_children_3445_);
v___x_3473_ = lean_box(0);
lean_inc_ref(v_postNode_3434_);
v___x_3474_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_3433_, v_postNode_3434_, v___x_3471_, v___x_3472_, v___x_3473_, v_snd_3470_);
v_fst_3475_ = lean_ctor_get(v___x_3474_, 0);
lean_inc(v_fst_3475_);
v_snd_3476_ = lean_ctor_get(v___x_3474_, 1);
lean_inc(v_snd_3476_);
lean_dec_ref(v___x_3474_);
v___x_3477_ = lean_apply_5(v_postNode_3434_, v_val_3446_, v_i_3444_, v_children_3445_, v_fst_3475_, v_snd_3476_);
v_fst_3478_ = lean_ctor_get(v___x_3477_, 0);
v_snd_3479_ = lean_ctor_get(v___x_3477_, 1);
v_isSharedCheck_3487_ = !lean_is_exclusive(v___x_3477_);
if (v_isSharedCheck_3487_ == 0)
{
v___x_3481_ = v___x_3477_;
v_isShared_3482_ = v_isSharedCheck_3487_;
goto v_resetjp_3480_;
}
else
{
lean_inc(v_snd_3479_);
lean_inc(v_fst_3478_);
lean_dec(v___x_3477_);
v___x_3481_ = lean_box(0);
v_isShared_3482_ = v_isSharedCheck_3487_;
goto v_resetjp_3480_;
}
v_resetjp_3480_:
{
lean_object* v___x_3483_; lean_object* v___x_3485_; 
v___x_3483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3483_, 0, v_fst_3478_);
if (v_isShared_3482_ == 0)
{
lean_ctor_set(v___x_3481_, 0, v___x_3483_);
v___x_3485_ = v___x_3481_;
goto v_reusejp_3484_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v___x_3483_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_snd_3479_);
v___x_3485_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3484_;
}
v_reusejp_3484_:
{
return v___x_3485_;
}
}
}
}
}
default: 
{
lean_object* v___x_3488_; lean_object* v___x_3489_; 
lean_dec_ref_known(v_x_3436_, 1);
lean_dec(v_x_3435_);
lean_dec_ref(v_postNode_3434_);
lean_dec_ref(v_preNode_3433_);
v___x_3488_ = lean_box(0);
v___x_3489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3489_, 0, v___x_3488_);
lean_ctor_set(v___x_3489_, 1, v___y_3437_);
return v___x_3489_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_3490_, lean_object* v_postNode_3491_, lean_object* v___x_3492_, lean_object* v_x_3493_, lean_object* v_x_3494_, lean_object* v___y_3495_){
_start:
{
if (lean_obj_tag(v_x_3493_) == 0)
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
lean_dec(v___x_3492_);
lean_dec_ref(v_postNode_3491_);
lean_dec_ref(v_preNode_3490_);
v___x_3496_ = l_List_reverse___redArg(v_x_3494_);
v___x_3497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3497_, 0, v___x_3496_);
lean_ctor_set(v___x_3497_, 1, v___y_3495_);
return v___x_3497_;
}
else
{
lean_object* v_head_3498_; lean_object* v_tail_3499_; lean_object* v___x_3501_; uint8_t v_isShared_3502_; uint8_t v_isSharedCheck_3510_; 
v_head_3498_ = lean_ctor_get(v_x_3493_, 0);
v_tail_3499_ = lean_ctor_get(v_x_3493_, 1);
v_isSharedCheck_3510_ = !lean_is_exclusive(v_x_3493_);
if (v_isSharedCheck_3510_ == 0)
{
v___x_3501_ = v_x_3493_;
v_isShared_3502_ = v_isSharedCheck_3510_;
goto v_resetjp_3500_;
}
else
{
lean_inc(v_tail_3499_);
lean_inc(v_head_3498_);
lean_dec(v_x_3493_);
v___x_3501_ = lean_box(0);
v_isShared_3502_ = v_isSharedCheck_3510_;
goto v_resetjp_3500_;
}
v_resetjp_3500_:
{
lean_object* v___x_3503_; lean_object* v_fst_3504_; lean_object* v_snd_3505_; lean_object* v___x_3507_; 
lean_inc(v___x_3492_);
lean_inc_ref(v_postNode_3491_);
lean_inc_ref(v_preNode_3490_);
v___x_3503_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3490_, v_postNode_3491_, v___x_3492_, v_head_3498_, v___y_3495_);
v_fst_3504_ = lean_ctor_get(v___x_3503_, 0);
lean_inc(v_fst_3504_);
v_snd_3505_ = lean_ctor_get(v___x_3503_, 1);
lean_inc(v_snd_3505_);
lean_dec_ref(v___x_3503_);
if (v_isShared_3502_ == 0)
{
lean_ctor_set(v___x_3501_, 1, v_x_3494_);
lean_ctor_set(v___x_3501_, 0, v_fst_3504_);
v___x_3507_ = v___x_3501_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v_fst_3504_);
lean_ctor_set(v_reuseFailAlloc_3509_, 1, v_x_3494_);
v___x_3507_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
v_x_3493_ = v_tail_3499_;
v_x_3494_ = v___x_3507_;
v___y_3495_ = v_snd_3505_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object* v_postNode_3511_, lean_object* v_ci_3512_, lean_object* v_i_3513_, lean_object* v_cs_3514_, lean_object* v_x_3515_, lean_object* v___y_3516_){
_start:
{
lean_object* v___x_3517_; 
v___x_3517_ = lean_apply_4(v_postNode_3511_, v_ci_3512_, v_i_3513_, v_cs_3514_, v___y_3516_);
return v___x_3517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object* v_postNode_3518_, lean_object* v_ci_3519_, lean_object* v_i_3520_, lean_object* v_cs_3521_, lean_object* v_x_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(v_postNode_3518_, v_ci_3519_, v_i_3520_, v_cs_3521_, v_x_3522_, v___y_3523_);
lean_dec(v_x_3522_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object* v_preNode_3525_, lean_object* v_postNode_3526_, lean_object* v_ctx_x3f_3527_, lean_object* v_t_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v___f_3530_; lean_object* v___x_3531_; lean_object* v_snd_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3540_; 
v___f_3530_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3530_, 0, v_postNode_3526_);
v___x_3531_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3525_, v___f_3530_, v_ctx_x3f_3527_, v_t_3528_, v___y_3529_);
v_snd_3532_ = lean_ctor_get(v___x_3531_, 1);
v_isSharedCheck_3540_ = !lean_is_exclusive(v___x_3531_);
if (v_isSharedCheck_3540_ == 0)
{
lean_object* v_unused_3541_; 
v_unused_3541_ = lean_ctor_get(v___x_3531_, 0);
lean_dec(v_unused_3541_);
v___x_3534_ = v___x_3531_;
v_isShared_3535_ = v_isSharedCheck_3540_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_snd_3532_);
lean_dec(v___x_3531_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3540_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v___x_3536_; lean_object* v___x_3538_; 
v___x_3536_ = lean_box(0);
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 0, v___x_3536_);
v___x_3538_ = v___x_3534_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v___x_3536_);
lean_ctor_set(v_reuseFailAlloc_3539_, 1, v_snd_3532_);
v___x_3538_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
return v___x_3538_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object* v_as_3544_, size_t v_i_3545_, size_t v_stop_3546_, lean_object* v_b_3547_, lean_object* v___y_3548_){
_start:
{
uint8_t v___x_3549_; 
v___x_3549_ = lean_usize_dec_eq(v_i_3545_, v_stop_3546_);
if (v___x_3549_ == 0)
{
lean_object* v___f_3550_; lean_object* v___f_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v_fst_3555_; lean_object* v_snd_3556_; size_t v___x_3557_; size_t v___x_3558_; 
v___f_3550_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0));
v___f_3551_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1));
v___x_3552_ = lean_array_uget_borrowed(v_as_3544_, v_i_3545_);
v___x_3553_ = lean_box(0);
lean_inc(v___x_3552_);
v___x_3554_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v___f_3550_, v___f_3551_, v___x_3553_, v___x_3552_, v___y_3548_);
v_fst_3555_ = lean_ctor_get(v___x_3554_, 0);
lean_inc(v_fst_3555_);
v_snd_3556_ = lean_ctor_get(v___x_3554_, 1);
lean_inc(v_snd_3556_);
lean_dec_ref(v___x_3554_);
v___x_3557_ = ((size_t)1ULL);
v___x_3558_ = lean_usize_add(v_i_3545_, v___x_3557_);
v_i_3545_ = v___x_3558_;
v_b_3547_ = v_fst_3555_;
v___y_3548_ = v_snd_3556_;
goto _start;
}
else
{
lean_object* v___x_3560_; 
v___x_3560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3560_, 0, v_b_3547_);
lean_ctor_set(v___x_3560_, 1, v___y_3548_);
return v___x_3560_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object* v_as_3561_, lean_object* v_i_3562_, lean_object* v_stop_3563_, lean_object* v_b_3564_, lean_object* v___y_3565_){
_start:
{
size_t v_i_boxed_3566_; size_t v_stop_boxed_3567_; lean_object* v_res_3568_; 
v_i_boxed_3566_ = lean_unbox_usize(v_i_3562_);
lean_dec(v_i_3562_);
v_stop_boxed_3567_ = lean_unbox_usize(v_stop_3563_);
lean_dec(v_stop_3563_);
v_res_3568_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_as_3561_, v_i_boxed_3566_, v_stop_boxed_3567_, v_b_3564_, v___y_3565_);
lean_dec_ref(v_as_3561_);
return v_res_3568_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object* v_a_3569_, lean_object* v_x_3570_){
_start:
{
if (lean_obj_tag(v_x_3570_) == 0)
{
lean_object* v___x_3571_; 
v___x_3571_ = lean_box(0);
return v___x_3571_;
}
else
{
lean_object* v_key_3572_; lean_object* v_value_3573_; lean_object* v_tail_3574_; uint8_t v___x_3575_; 
v_key_3572_ = lean_ctor_get(v_x_3570_, 0);
v_value_3573_ = lean_ctor_get(v_x_3570_, 1);
v_tail_3574_ = lean_ctor_get(v_x_3570_, 2);
v___x_3575_ = l_Lean_Lsp_instBEqRange_beq(v_key_3572_, v_a_3569_);
if (v___x_3575_ == 0)
{
v_x_3570_ = v_tail_3574_;
goto _start;
}
else
{
lean_object* v___x_3577_; 
lean_inc(v_value_3573_);
v___x_3577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3577_, 0, v_value_3573_);
return v___x_3577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object* v_a_3578_, lean_object* v_x_3579_){
_start:
{
lean_object* v_res_3580_; 
v_res_3580_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3578_, v_x_3579_);
lean_dec(v_x_3579_);
lean_dec_ref(v_a_3578_);
return v_res_3580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object* v_m_3581_, lean_object* v_a_3582_){
_start:
{
lean_object* v_buckets_3583_; lean_object* v___x_3584_; uint64_t v___x_3585_; uint64_t v___x_3586_; uint64_t v___x_3587_; uint64_t v_fold_3588_; uint64_t v___x_3589_; uint64_t v___x_3590_; uint64_t v___x_3591_; size_t v___x_3592_; size_t v___x_3593_; size_t v___x_3594_; size_t v___x_3595_; size_t v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; 
v_buckets_3583_ = lean_ctor_get(v_m_3581_, 1);
v___x_3584_ = lean_array_get_size(v_buckets_3583_);
v___x_3585_ = l_Lean_Lsp_instHashableRange_hash(v_a_3582_);
v___x_3586_ = 32ULL;
v___x_3587_ = lean_uint64_shift_right(v___x_3585_, v___x_3586_);
v_fold_3588_ = lean_uint64_xor(v___x_3585_, v___x_3587_);
v___x_3589_ = 16ULL;
v___x_3590_ = lean_uint64_shift_right(v_fold_3588_, v___x_3589_);
v___x_3591_ = lean_uint64_xor(v_fold_3588_, v___x_3590_);
v___x_3592_ = lean_uint64_to_usize(v___x_3591_);
v___x_3593_ = lean_usize_of_nat(v___x_3584_);
v___x_3594_ = ((size_t)1ULL);
v___x_3595_ = lean_usize_sub(v___x_3593_, v___x_3594_);
v___x_3596_ = lean_usize_land(v___x_3592_, v___x_3595_);
v___x_3597_ = lean_array_uget_borrowed(v_buckets_3583_, v___x_3596_);
v___x_3598_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3582_, v___x_3597_);
return v___x_3598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object* v_m_3599_, lean_object* v_a_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3599_, v_a_3600_);
lean_dec_ref(v_a_3600_);
lean_dec_ref(v_m_3599_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object* v_posMap_3602_, lean_object* v_as_3603_, size_t v_sz_3604_, size_t v_i_3605_, lean_object* v_b_3606_, lean_object* v___y_3607_){
_start:
{
lean_object* v_a_3609_; lean_object* v_snd_3610_; uint8_t v___x_3614_; 
v___x_3614_ = lean_usize_dec_lt(v_i_3605_, v_sz_3604_);
if (v___x_3614_ == 0)
{
lean_object* v___x_3615_; 
v___x_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3615_, 0, v_b_3606_);
lean_ctor_set(v___x_3615_, 1, v___y_3607_);
return v___x_3615_;
}
else
{
lean_object* v_a_3616_; lean_object* v_ident_3617_; lean_object* v_range_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; 
v_a_3616_ = lean_array_uget_borrowed(v_as_3603_, v_i_3605_);
v_ident_3617_ = lean_ctor_get(v_a_3616_, 0);
v_range_3618_ = lean_ctor_get(v_a_3616_, 2);
v___x_3619_ = lean_box(0);
v___x_3620_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_posMap_3602_, v_range_3618_);
if (lean_obj_tag(v___x_3620_) == 1)
{
lean_object* v_val_3621_; lean_object* v___x_3622_; lean_object* v_snd_3623_; 
v_val_3621_ = lean_ctor_get(v___x_3620_, 0);
lean_inc(v_val_3621_);
lean_dec_ref_known(v___x_3620_, 1);
lean_inc_ref(v_ident_3617_);
v___x_3622_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v_val_3621_, v_ident_3617_, v___y_3607_);
v_snd_3623_ = lean_ctor_get(v___x_3622_, 1);
lean_inc(v_snd_3623_);
lean_dec_ref(v___x_3622_);
v_a_3609_ = v___x_3619_;
v_snd_3610_ = v_snd_3623_;
goto v___jp_3608_;
}
else
{
lean_dec(v___x_3620_);
v_a_3609_ = v___x_3619_;
v_snd_3610_ = v___y_3607_;
goto v___jp_3608_;
}
}
v___jp_3608_:
{
size_t v___x_3611_; size_t v___x_3612_; 
v___x_3611_ = ((size_t)1ULL);
v___x_3612_ = lean_usize_add(v_i_3605_, v___x_3611_);
v_i_3605_ = v___x_3612_;
v_b_3606_ = v_a_3609_;
v___y_3607_ = v_snd_3610_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object* v_posMap_3624_, lean_object* v_as_3625_, lean_object* v_sz_3626_, lean_object* v_i_3627_, lean_object* v_b_3628_, lean_object* v___y_3629_){
_start:
{
size_t v_sz_boxed_3630_; size_t v_i_boxed_3631_; lean_object* v_res_3632_; 
v_sz_boxed_3630_ = lean_unbox_usize(v_sz_3626_);
lean_dec(v_sz_3626_);
v_i_boxed_3631_ = lean_unbox_usize(v_i_3627_);
lean_dec(v_i_3627_);
v_res_3632_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3624_, v_as_3625_, v_sz_boxed_3630_, v_i_boxed_3631_, v_b_3628_, v___y_3629_);
lean_dec_ref(v_as_3625_);
lean_dec_ref(v_posMap_3624_);
return v_res_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object* v_trees_3633_, lean_object* v_refs_3634_, lean_object* v_posMap_3635_){
_start:
{
lean_object* v___x_3636_; size_t v_sz_3637_; size_t v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v_snd_3642_; lean_object* v___x_3643_; uint8_t v___x_3644_; 
v___x_3636_ = lean_box(0);
v_sz_3637_ = lean_array_size(v_refs_3634_);
v___x_3638_ = ((size_t)0ULL);
v___x_3639_ = lean_unsigned_to_nat(0u);
v___x_3640_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v___x_3641_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_3635_, v_refs_3634_, v_sz_3637_, v___x_3638_, v___x_3636_, v___x_3640_);
v_snd_3642_ = lean_ctor_get(v___x_3641_, 1);
lean_inc(v_snd_3642_);
lean_dec_ref(v___x_3641_);
v___x_3643_ = lean_array_get_size(v_trees_3633_);
v___x_3644_ = lean_nat_dec_lt(v___x_3639_, v___x_3643_);
if (v___x_3644_ == 0)
{
return v_snd_3642_;
}
else
{
size_t v___x_3645_; lean_object* v___x_3646_; lean_object* v_snd_3647_; 
v___x_3645_ = lean_usize_of_nat(v___x_3643_);
v___x_3646_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_trees_3633_, v___x_3638_, v___x_3645_, v___x_3636_, v_snd_3642_);
v_snd_3647_ = lean_ctor_get(v___x_3646_, 1);
lean_inc(v_snd_3647_);
lean_dec_ref(v___x_3646_);
return v_snd_3647_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object* v_trees_3648_, lean_object* v_refs_3649_, lean_object* v_posMap_3650_){
_start:
{
lean_object* v_res_3651_; 
v_res_3651_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3648_, v_refs_3649_, v_posMap_3650_);
lean_dec_ref(v_posMap_3650_);
lean_dec_ref(v_refs_3649_);
lean_dec_ref(v_trees_3648_);
return v_res_3651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object* v_00_u03b2_3652_, lean_object* v_m_3653_, lean_object* v_a_3654_){
_start:
{
lean_object* v___x_3655_; 
v___x_3655_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_3653_, v_a_3654_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object* v_00_u03b2_3656_, lean_object* v_m_3657_, lean_object* v_a_3658_){
_start:
{
lean_object* v_res_3659_; 
v_res_3659_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(v_00_u03b2_3656_, v_m_3657_, v_a_3658_);
lean_dec_ref(v_a_3658_);
lean_dec_ref(v_m_3657_);
return v_res_3659_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3660_, lean_object* v_msg_3661_, lean_object* v___y_3662_){
_start:
{
lean_object* v___x_3663_; 
v___x_3663_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v_msg_3661_, v___y_3662_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object* v_00_u03b1_3664_, lean_object* v_preNode_3665_, lean_object* v_postNode_3666_, lean_object* v_x_3667_, lean_object* v_x_3668_, lean_object* v___y_3669_){
_start:
{
lean_object* v___x_3670_; 
v___x_3670_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_3665_, v_postNode_3666_, v_x_3667_, v_x_3668_, v___y_3669_);
return v___x_3670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object* v_00_u03b2_3671_, lean_object* v_a_3672_, lean_object* v_x_3673_){
_start:
{
lean_object* v___x_3674_; 
v___x_3674_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_3672_, v_x_3673_);
return v___x_3674_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3675_, lean_object* v_a_3676_, lean_object* v_x_3677_){
_start:
{
lean_object* v_res_3678_; 
v_res_3678_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(v_00_u03b2_3675_, v_a_3676_, v_x_3677_);
lean_dec(v_x_3677_);
lean_dec_ref(v_a_3676_);
return v_res_3678_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3679_, lean_object* v_preNode_3680_, lean_object* v_postNode_3681_, lean_object* v___x_3682_, lean_object* v_x_3683_, lean_object* v_x_3684_, lean_object* v___y_3685_){
_start:
{
lean_object* v___x_3686_; 
v___x_3686_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_3680_, v_postNode_3681_, v___x_3682_, v_x_3683_, v_x_3684_, v___y_3685_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object* v_a_3687_, lean_object* v_b_3688_, lean_object* v_x_3689_){
_start:
{
if (lean_obj_tag(v_x_3689_) == 0)
{
lean_dec(v_b_3688_);
lean_dec_ref(v_a_3687_);
return v_x_3689_;
}
else
{
lean_object* v_key_3690_; lean_object* v_value_3691_; lean_object* v_tail_3692_; lean_object* v___x_3694_; uint8_t v_isShared_3695_; uint8_t v_isSharedCheck_3704_; 
v_key_3690_ = lean_ctor_get(v_x_3689_, 0);
v_value_3691_ = lean_ctor_get(v_x_3689_, 1);
v_tail_3692_ = lean_ctor_get(v_x_3689_, 2);
v_isSharedCheck_3704_ = !lean_is_exclusive(v_x_3689_);
if (v_isSharedCheck_3704_ == 0)
{
v___x_3694_ = v_x_3689_;
v_isShared_3695_ = v_isSharedCheck_3704_;
goto v_resetjp_3693_;
}
else
{
lean_inc(v_tail_3692_);
lean_inc(v_value_3691_);
lean_inc(v_key_3690_);
lean_dec(v_x_3689_);
v___x_3694_ = lean_box(0);
v_isShared_3695_ = v_isSharedCheck_3704_;
goto v_resetjp_3693_;
}
v_resetjp_3693_:
{
uint8_t v___x_3696_; 
v___x_3696_ = l_Lean_Lsp_instBEqRange_beq(v_key_3690_, v_a_3687_);
if (v___x_3696_ == 0)
{
lean_object* v___x_3697_; lean_object* v___x_3699_; 
v___x_3697_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3687_, v_b_3688_, v_tail_3692_);
if (v_isShared_3695_ == 0)
{
lean_ctor_set(v___x_3694_, 2, v___x_3697_);
v___x_3699_ = v___x_3694_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_key_3690_);
lean_ctor_set(v_reuseFailAlloc_3700_, 1, v_value_3691_);
lean_ctor_set(v_reuseFailAlloc_3700_, 2, v___x_3697_);
v___x_3699_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
return v___x_3699_;
}
}
else
{
lean_object* v___x_3702_; 
lean_dec(v_value_3691_);
lean_dec(v_key_3690_);
if (v_isShared_3695_ == 0)
{
lean_ctor_set(v___x_3694_, 1, v_b_3688_);
lean_ctor_set(v___x_3694_, 0, v_a_3687_);
v___x_3702_ = v___x_3694_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3703_; 
v_reuseFailAlloc_3703_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3703_, 0, v_a_3687_);
lean_ctor_set(v_reuseFailAlloc_3703_, 1, v_b_3688_);
lean_ctor_set(v_reuseFailAlloc_3703_, 2, v_tail_3692_);
v___x_3702_ = v_reuseFailAlloc_3703_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
return v___x_3702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_3705_, lean_object* v_x_3706_){
_start:
{
if (lean_obj_tag(v_x_3706_) == 0)
{
return v_x_3705_;
}
else
{
lean_object* v_key_3707_; lean_object* v_value_3708_; lean_object* v_tail_3709_; lean_object* v___x_3711_; uint8_t v_isShared_3712_; uint8_t v_isSharedCheck_3732_; 
v_key_3707_ = lean_ctor_get(v_x_3706_, 0);
v_value_3708_ = lean_ctor_get(v_x_3706_, 1);
v_tail_3709_ = lean_ctor_get(v_x_3706_, 2);
v_isSharedCheck_3732_ = !lean_is_exclusive(v_x_3706_);
if (v_isSharedCheck_3732_ == 0)
{
v___x_3711_ = v_x_3706_;
v_isShared_3712_ = v_isSharedCheck_3732_;
goto v_resetjp_3710_;
}
else
{
lean_inc(v_tail_3709_);
lean_inc(v_value_3708_);
lean_inc(v_key_3707_);
lean_dec(v_x_3706_);
v___x_3711_ = lean_box(0);
v_isShared_3712_ = v_isSharedCheck_3732_;
goto v_resetjp_3710_;
}
v_resetjp_3710_:
{
lean_object* v___x_3713_; uint64_t v___x_3714_; uint64_t v___x_3715_; uint64_t v___x_3716_; uint64_t v_fold_3717_; uint64_t v___x_3718_; uint64_t v___x_3719_; uint64_t v___x_3720_; size_t v___x_3721_; size_t v___x_3722_; size_t v___x_3723_; size_t v___x_3724_; size_t v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3728_; 
v___x_3713_ = lean_array_get_size(v_x_3705_);
v___x_3714_ = l_Lean_Lsp_instHashableRange_hash(v_key_3707_);
v___x_3715_ = 32ULL;
v___x_3716_ = lean_uint64_shift_right(v___x_3714_, v___x_3715_);
v_fold_3717_ = lean_uint64_xor(v___x_3714_, v___x_3716_);
v___x_3718_ = 16ULL;
v___x_3719_ = lean_uint64_shift_right(v_fold_3717_, v___x_3718_);
v___x_3720_ = lean_uint64_xor(v_fold_3717_, v___x_3719_);
v___x_3721_ = lean_uint64_to_usize(v___x_3720_);
v___x_3722_ = lean_usize_of_nat(v___x_3713_);
v___x_3723_ = ((size_t)1ULL);
v___x_3724_ = lean_usize_sub(v___x_3722_, v___x_3723_);
v___x_3725_ = lean_usize_land(v___x_3721_, v___x_3724_);
v___x_3726_ = lean_array_uget_borrowed(v_x_3705_, v___x_3725_);
lean_inc(v___x_3726_);
if (v_isShared_3712_ == 0)
{
lean_ctor_set(v___x_3711_, 2, v___x_3726_);
v___x_3728_ = v___x_3711_;
goto v_reusejp_3727_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v_key_3707_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v_value_3708_);
lean_ctor_set(v_reuseFailAlloc_3731_, 2, v___x_3726_);
v___x_3728_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3727_;
}
v_reusejp_3727_:
{
lean_object* v___x_3729_; 
v___x_3729_ = lean_array_uset(v_x_3705_, v___x_3725_, v___x_3728_);
v_x_3705_ = v___x_3729_;
v_x_3706_ = v_tail_3709_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object* v_i_3733_, lean_object* v_source_3734_, lean_object* v_target_3735_){
_start:
{
lean_object* v___x_3736_; uint8_t v___x_3737_; 
v___x_3736_ = lean_array_get_size(v_source_3734_);
v___x_3737_ = lean_nat_dec_lt(v_i_3733_, v___x_3736_);
if (v___x_3737_ == 0)
{
lean_dec_ref(v_source_3734_);
lean_dec(v_i_3733_);
return v_target_3735_;
}
else
{
lean_object* v_es_3738_; lean_object* v___x_3739_; lean_object* v_source_3740_; lean_object* v_target_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v_es_3738_ = lean_array_fget(v_source_3734_, v_i_3733_);
v___x_3739_ = lean_box(0);
v_source_3740_ = lean_array_fset(v_source_3734_, v_i_3733_, v___x_3739_);
v_target_3741_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_3735_, v_es_3738_);
v___x_3742_ = lean_unsigned_to_nat(1u);
v___x_3743_ = lean_nat_add(v_i_3733_, v___x_3742_);
lean_dec(v_i_3733_);
v_i_3733_ = v___x_3743_;
v_source_3734_ = v_source_3740_;
v_target_3735_ = v_target_3741_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_3745_){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v_nbuckets_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3746_ = lean_array_get_size(v_data_3745_);
v___x_3747_ = lean_unsigned_to_nat(2u);
v_nbuckets_3748_ = lean_nat_mul(v___x_3746_, v___x_3747_);
v___x_3749_ = lean_unsigned_to_nat(0u);
v___x_3750_ = lean_box(0);
v___x_3751_ = lean_mk_array(v_nbuckets_3748_, v___x_3750_);
v___x_3752_ = lean_array_propagate_mark(v_data_3745_, v___x_3751_);
v___x_3753_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_3749_, v_data_3745_, v___x_3752_);
return v___x_3753_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_3754_, lean_object* v_x_3755_){
_start:
{
if (lean_obj_tag(v_x_3755_) == 0)
{
uint8_t v___x_3756_; 
v___x_3756_ = 0;
return v___x_3756_;
}
else
{
lean_object* v_key_3757_; lean_object* v_tail_3758_; uint8_t v___x_3759_; 
v_key_3757_ = lean_ctor_get(v_x_3755_, 0);
v_tail_3758_ = lean_ctor_get(v_x_3755_, 2);
v___x_3759_ = l_Lean_Lsp_instBEqRange_beq(v_key_3757_, v_a_3754_);
if (v___x_3759_ == 0)
{
v_x_3755_ = v_tail_3758_;
goto _start;
}
else
{
return v___x_3759_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_3761_, lean_object* v_x_3762_){
_start:
{
uint8_t v_res_3763_; lean_object* v_r_3764_; 
v_res_3763_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3761_, v_x_3762_);
lean_dec(v_x_3762_);
lean_dec_ref(v_a_3761_);
v_r_3764_ = lean_box(v_res_3763_);
return v_r_3764_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_3765_, lean_object* v_a_3766_, lean_object* v_b_3767_){
_start:
{
lean_object* v_size_3768_; lean_object* v_buckets_3769_; lean_object* v___x_3771_; uint8_t v_isShared_3772_; uint8_t v_isSharedCheck_3812_; 
v_size_3768_ = lean_ctor_get(v_m_3765_, 0);
v_buckets_3769_ = lean_ctor_get(v_m_3765_, 1);
v_isSharedCheck_3812_ = !lean_is_exclusive(v_m_3765_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3771_ = v_m_3765_;
v_isShared_3772_ = v_isSharedCheck_3812_;
goto v_resetjp_3770_;
}
else
{
lean_inc(v_buckets_3769_);
lean_inc(v_size_3768_);
lean_dec(v_m_3765_);
v___x_3771_ = lean_box(0);
v_isShared_3772_ = v_isSharedCheck_3812_;
goto v_resetjp_3770_;
}
v_resetjp_3770_:
{
lean_object* v___x_3773_; uint64_t v___x_3774_; uint64_t v___x_3775_; uint64_t v___x_3776_; uint64_t v_fold_3777_; uint64_t v___x_3778_; uint64_t v___x_3779_; uint64_t v___x_3780_; size_t v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; lean_object* v_bkt_3786_; uint8_t v___x_3787_; 
v___x_3773_ = lean_array_get_size(v_buckets_3769_);
v___x_3774_ = l_Lean_Lsp_instHashableRange_hash(v_a_3766_);
v___x_3775_ = 32ULL;
v___x_3776_ = lean_uint64_shift_right(v___x_3774_, v___x_3775_);
v_fold_3777_ = lean_uint64_xor(v___x_3774_, v___x_3776_);
v___x_3778_ = 16ULL;
v___x_3779_ = lean_uint64_shift_right(v_fold_3777_, v___x_3778_);
v___x_3780_ = lean_uint64_xor(v_fold_3777_, v___x_3779_);
v___x_3781_ = lean_uint64_to_usize(v___x_3780_);
v___x_3782_ = lean_usize_of_nat(v___x_3773_);
v___x_3783_ = ((size_t)1ULL);
v___x_3784_ = lean_usize_sub(v___x_3782_, v___x_3783_);
v___x_3785_ = lean_usize_land(v___x_3781_, v___x_3784_);
v_bkt_3786_ = lean_array_uget_borrowed(v_buckets_3769_, v___x_3785_);
v___x_3787_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3766_, v_bkt_3786_);
if (v___x_3787_ == 0)
{
lean_object* v___x_3788_; lean_object* v_size_x27_3789_; lean_object* v___x_3790_; lean_object* v_buckets_x27_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; uint8_t v___x_3797_; 
v___x_3788_ = lean_unsigned_to_nat(1u);
v_size_x27_3789_ = lean_nat_add(v_size_3768_, v___x_3788_);
lean_dec(v_size_3768_);
lean_inc(v_bkt_3786_);
v___x_3790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3790_, 0, v_a_3766_);
lean_ctor_set(v___x_3790_, 1, v_b_3767_);
lean_ctor_set(v___x_3790_, 2, v_bkt_3786_);
v_buckets_x27_3791_ = lean_array_uset(v_buckets_3769_, v___x_3785_, v___x_3790_);
v___x_3792_ = lean_unsigned_to_nat(4u);
v___x_3793_ = lean_nat_mul(v_size_x27_3789_, v___x_3792_);
v___x_3794_ = lean_unsigned_to_nat(3u);
v___x_3795_ = lean_nat_div(v___x_3793_, v___x_3794_);
lean_dec(v___x_3793_);
v___x_3796_ = lean_array_get_size(v_buckets_x27_3791_);
v___x_3797_ = lean_nat_dec_le(v___x_3795_, v___x_3796_);
lean_dec(v___x_3795_);
if (v___x_3797_ == 0)
{
lean_object* v_val_3798_; lean_object* v___x_3800_; 
v_val_3798_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_3791_);
if (v_isShared_3772_ == 0)
{
lean_ctor_set(v___x_3771_, 1, v_val_3798_);
lean_ctor_set(v___x_3771_, 0, v_size_x27_3789_);
v___x_3800_ = v___x_3771_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_size_x27_3789_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v_val_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
else
{
lean_object* v___x_3803_; 
if (v_isShared_3772_ == 0)
{
lean_ctor_set(v___x_3771_, 1, v_buckets_x27_3791_);
lean_ctor_set(v___x_3771_, 0, v_size_x27_3789_);
v___x_3803_ = v___x_3771_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v_size_x27_3789_);
lean_ctor_set(v_reuseFailAlloc_3804_, 1, v_buckets_x27_3791_);
v___x_3803_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
return v___x_3803_;
}
}
}
else
{
lean_object* v___x_3805_; lean_object* v_buckets_x27_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3810_; 
lean_inc(v_bkt_3786_);
v___x_3805_ = lean_box(0);
v_buckets_x27_3806_ = lean_array_uset(v_buckets_3769_, v___x_3785_, v___x_3805_);
v___x_3807_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3766_, v_b_3767_, v_bkt_3786_);
v___x_3808_ = lean_array_uset(v_buckets_x27_3806_, v___x_3785_, v___x_3807_);
if (v_isShared_3772_ == 0)
{
lean_ctor_set(v___x_3771_, 1, v___x_3808_);
v___x_3810_ = v___x_3771_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v_size_3768_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v___x_3808_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_3813_, size_t v_sz_3814_, size_t v_i_3815_, lean_object* v_b_3816_){
_start:
{
lean_object* v_a_3818_; uint8_t v___x_3822_; 
v___x_3822_ = lean_usize_dec_lt(v_i_3815_, v_sz_3814_);
if (v___x_3822_ == 0)
{
return v_b_3816_;
}
else
{
lean_object* v_a_3823_; uint8_t v_isBinder_3824_; 
v_a_3823_ = lean_array_uget_borrowed(v_as_3813_, v_i_3815_);
v_isBinder_3824_ = lean_ctor_get_uint8(v_a_3823_, sizeof(void*)*6);
if (v_isBinder_3824_ == 1)
{
lean_object* v_ident_3825_; lean_object* v_range_3826_; lean_object* v___x_3827_; 
v_ident_3825_ = lean_ctor_get(v_a_3823_, 0);
v_range_3826_ = lean_ctor_get(v_a_3823_, 2);
lean_inc_ref(v_ident_3825_);
lean_inc_ref(v_range_3826_);
v___x_3827_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_3816_, v_range_3826_, v_ident_3825_);
v_a_3818_ = v___x_3827_;
goto v___jp_3817_;
}
else
{
v_a_3818_ = v_b_3816_;
goto v___jp_3817_;
}
}
v___jp_3817_:
{
size_t v___x_3819_; size_t v___x_3820_; 
v___x_3819_ = ((size_t)1ULL);
v___x_3820_ = lean_usize_add(v_i_3815_, v___x_3819_);
v_i_3815_ = v___x_3820_;
v_b_3816_ = v_a_3818_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_3828_, lean_object* v_sz_3829_, lean_object* v_i_3830_, lean_object* v_b_3831_){
_start:
{
size_t v_sz_boxed_3832_; size_t v_i_boxed_3833_; lean_object* v_res_3834_; 
v_sz_boxed_3832_ = lean_unbox_usize(v_sz_3829_);
lean_dec(v_sz_3829_);
v_i_boxed_3833_ = lean_unbox_usize(v_i_3830_);
lean_dec(v_i_3830_);
v_res_3834_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_3828_, v_sz_boxed_3832_, v_i_boxed_3833_, v_b_3831_);
lean_dec_ref(v_as_3828_);
return v_res_3834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_3835_, lean_object* v_as_3836_, size_t v_sz_3837_, size_t v_i_3838_, lean_object* v_b_3839_){
_start:
{
lean_object* v_a_3841_; uint8_t v___x_3845_; 
v___x_3845_ = lean_usize_dec_lt(v_i_3838_, v_sz_3837_);
if (v___x_3845_ == 0)
{
return v_b_3839_;
}
else
{
lean_object* v_a_3846_; lean_object* v_ident_3847_; lean_object* v_range_3848_; lean_object* v_stx_3849_; lean_object* v_ci_3850_; lean_object* v_info_3851_; uint8_t v_isBinder_3852_; uint8_t v___x_3853_; 
v_a_3846_ = lean_array_uget(v_as_3836_, v_i_3838_);
v_ident_3847_ = lean_ctor_get(v_a_3846_, 0);
v_range_3848_ = lean_ctor_get(v_a_3846_, 2);
v_stx_3849_ = lean_ctor_get(v_a_3846_, 3);
v_ci_3850_ = lean_ctor_get(v_a_3846_, 4);
v_info_3851_ = lean_ctor_get(v_a_3846_, 5);
v_isBinder_3852_ = lean_ctor_get_uint8(v_a_3846_, sizeof(void*)*6);
v___x_3853_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_3835_, v_ident_3847_);
if (v___x_3853_ == 0)
{
lean_object* v___x_3854_; 
v___x_3854_ = lean_array_push(v_b_3839_, v_a_3846_);
v_a_3841_ = v___x_3854_;
goto v___jp_3840_;
}
else
{
lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3866_; 
lean_inc_ref(v_info_3851_);
lean_inc_ref(v_ci_3850_);
lean_inc(v_stx_3849_);
lean_inc_ref(v_range_3848_);
lean_inc_ref(v_ident_3847_);
v_isSharedCheck_3866_ = !lean_is_exclusive(v_a_3846_);
if (v_isSharedCheck_3866_ == 0)
{
lean_object* v_unused_3867_; lean_object* v_unused_3868_; lean_object* v_unused_3869_; lean_object* v_unused_3870_; lean_object* v_unused_3871_; lean_object* v_unused_3872_; 
v_unused_3867_ = lean_ctor_get(v_a_3846_, 5);
lean_dec(v_unused_3867_);
v_unused_3868_ = lean_ctor_get(v_a_3846_, 4);
lean_dec(v_unused_3868_);
v_unused_3869_ = lean_ctor_get(v_a_3846_, 3);
lean_dec(v_unused_3869_);
v_unused_3870_ = lean_ctor_get(v_a_3846_, 2);
lean_dec(v_unused_3870_);
v_unused_3871_ = lean_ctor_get(v_a_3846_, 1);
lean_dec(v_unused_3871_);
v_unused_3872_ = lean_ctor_get(v_a_3846_, 0);
lean_dec(v_unused_3872_);
v___x_3856_ = v_a_3846_;
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
else
{
lean_dec(v_a_3846_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3863_; 
lean_inc_ref(v_ident_3847_);
v___x_3858_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_3835_, v_ident_3847_);
v___x_3859_ = lean_unsigned_to_nat(1u);
v___x_3860_ = lean_mk_empty_array_with_capacity(v___x_3859_);
v___x_3861_ = lean_array_push(v___x_3860_, v_ident_3847_);
if (v_isShared_3857_ == 0)
{
lean_ctor_set(v___x_3856_, 1, v___x_3861_);
lean_ctor_set(v___x_3856_, 0, v___x_3858_);
v___x_3863_ = v___x_3856_;
goto v_reusejp_3862_;
}
else
{
lean_object* v_reuseFailAlloc_3865_; 
v_reuseFailAlloc_3865_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3865_, 0, v___x_3858_);
lean_ctor_set(v_reuseFailAlloc_3865_, 1, v___x_3861_);
lean_ctor_set(v_reuseFailAlloc_3865_, 2, v_range_3848_);
lean_ctor_set(v_reuseFailAlloc_3865_, 3, v_stx_3849_);
lean_ctor_set(v_reuseFailAlloc_3865_, 4, v_ci_3850_);
lean_ctor_set(v_reuseFailAlloc_3865_, 5, v_info_3851_);
lean_ctor_set_uint8(v_reuseFailAlloc_3865_, sizeof(void*)*6, v_isBinder_3852_);
v___x_3863_ = v_reuseFailAlloc_3865_;
goto v_reusejp_3862_;
}
v_reusejp_3862_:
{
lean_object* v___x_3864_; 
v___x_3864_ = lean_array_push(v_b_3839_, v___x_3863_);
v_a_3841_ = v___x_3864_;
goto v___jp_3840_;
}
}
}
}
v___jp_3840_:
{
size_t v___x_3842_; size_t v___x_3843_; 
v___x_3842_ = ((size_t)1ULL);
v___x_3843_ = lean_usize_add(v_i_3838_, v___x_3842_);
v_i_3838_ = v___x_3843_;
v_b_3839_ = v_a_3841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_3873_, lean_object* v_as_3874_, lean_object* v_sz_3875_, lean_object* v_i_3876_, lean_object* v_b_3877_){
_start:
{
size_t v_sz_boxed_3878_; size_t v_i_boxed_3879_; lean_object* v_res_3880_; 
v_sz_boxed_3878_ = lean_unbox_usize(v_sz_3875_);
lean_dec(v_sz_3875_);
v_i_boxed_3879_ = lean_unbox_usize(v_i_3876_);
lean_dec(v_i_3876_);
v_res_3880_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3873_, v_as_3874_, v_sz_boxed_3878_, v_i_boxed_3879_, v_b_3877_);
lean_dec_ref(v_as_3874_);
lean_dec_ref(v___x_3873_);
return v_res_3880_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; 
v___x_3881_ = lean_box(0);
v___x_3882_ = lean_unsigned_to_nat(16u);
v___x_3883_ = lean_mk_array(v___x_3882_, v___x_3881_);
return v___x_3883_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v_posMap_3886_; 
v___x_3884_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_3885_ = lean_unsigned_to_nat(0u);
v_posMap_3886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_3886_, 0, v___x_3885_);
lean_ctor_set(v_posMap_3886_, 1, v___x_3884_);
return v_posMap_3886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_3887_, lean_object* v_refs_3888_){
_start:
{
lean_object* v_posMap_3889_; size_t v_sz_3890_; size_t v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; 
v_posMap_3889_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_3890_ = lean_array_size(v_refs_3888_);
v___x_3891_ = ((size_t)0ULL);
v___x_3892_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_3888_, v_sz_3890_, v___x_3891_, v_posMap_3889_);
v___x_3893_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3887_, v_refs_3888_, v___x_3892_);
lean_dec_ref(v___x_3892_);
v___x_3894_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_3893_);
lean_dec_ref(v___x_3893_);
v___x_3895_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3896_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3894_, v_refs_3888_, v_sz_3890_, v___x_3891_, v___x_3895_);
lean_dec_ref(v___x_3894_);
return v___x_3896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_3897_, lean_object* v_refs_3898_){
_start:
{
lean_object* v_res_3899_; 
v_res_3899_ = l_Lean_Server_combineIdents(v_trees_3897_, v_refs_3898_);
lean_dec_ref(v_refs_3898_);
lean_dec_ref(v_trees_3897_);
return v_res_3899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_3900_, lean_object* v_m_3901_, lean_object* v_a_3902_, lean_object* v_b_3903_){
_start:
{
lean_object* v___x_3904_; 
v___x_3904_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_3901_, v_a_3902_, v_b_3903_);
return v___x_3904_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_3905_, lean_object* v_a_3906_, lean_object* v_x_3907_){
_start:
{
uint8_t v___x_3908_; 
v___x_3908_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3906_, v_x_3907_);
return v___x_3908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3909_, lean_object* v_a_3910_, lean_object* v_x_3911_){
_start:
{
uint8_t v_res_3912_; lean_object* v_r_3913_; 
v_res_3912_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_3909_, v_a_3910_, v_x_3911_);
lean_dec(v_x_3911_);
lean_dec_ref(v_a_3910_);
v_r_3913_ = lean_box(v_res_3912_);
return v_r_3913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_3914_, lean_object* v_data_3915_){
_start:
{
lean_object* v___x_3916_; 
v___x_3916_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_3915_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_3917_, lean_object* v_a_3918_, lean_object* v_b_3919_, lean_object* v_x_3920_){
_start:
{
lean_object* v___x_3921_; 
v___x_3921_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3918_, v_b_3919_, v_x_3920_);
return v___x_3921_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3922_, lean_object* v_i_3923_, lean_object* v_source_3924_, lean_object* v_target_3925_){
_start:
{
lean_object* v___x_3926_; 
v___x_3926_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_3923_, v_source_3924_, v_target_3925_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_3927_, lean_object* v_x_3928_, lean_object* v_x_3929_){
_start:
{
lean_object* v___x_3930_; 
v___x_3930_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_3928_, v_x_3929_);
return v___x_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object* v_hi_3931_, lean_object* v_pivot_3932_, lean_object* v_as_3933_, lean_object* v_i_3934_, lean_object* v_k_3935_){
_start:
{
uint8_t v___x_3940_; 
v___x_3940_ = lean_nat_dec_lt(v_k_3935_, v_hi_3931_);
if (v___x_3940_ == 0)
{
lean_object* v___x_3941_; lean_object* v___x_3942_; 
lean_dec(v_k_3935_);
v___x_3941_ = lean_array_fswap(v_as_3933_, v_i_3934_, v_hi_3931_);
v___x_3942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3942_, 0, v_i_3934_);
lean_ctor_set(v___x_3942_, 1, v___x_3941_);
return v___x_3942_;
}
else
{
lean_object* v___x_3943_; lean_object* v_range_3944_; lean_object* v_range_3945_; uint8_t v___x_3946_; 
v___x_3943_ = lean_array_fget_borrowed(v_as_3933_, v_k_3935_);
v_range_3944_ = lean_ctor_get(v___x_3943_, 2);
v_range_3945_ = lean_ctor_get(v_pivot_3932_, 2);
v___x_3946_ = l_Lean_Lsp_instOrdRange_ord(v_range_3944_, v_range_3945_);
if (v___x_3946_ == 0)
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; 
v___x_3947_ = lean_array_fswap(v_as_3933_, v_i_3934_, v_k_3935_);
v___x_3948_ = lean_unsigned_to_nat(1u);
v___x_3949_ = lean_nat_add(v_i_3934_, v___x_3948_);
lean_dec(v_i_3934_);
v___x_3950_ = lean_nat_add(v_k_3935_, v___x_3948_);
lean_dec(v_k_3935_);
v_as_3933_ = v___x_3947_;
v_i_3934_ = v___x_3949_;
v_k_3935_ = v___x_3950_;
goto _start;
}
else
{
goto v___jp_3936_;
}
}
v___jp_3936_:
{
lean_object* v___x_3937_; lean_object* v___x_3938_; 
v___x_3937_ = lean_unsigned_to_nat(1u);
v___x_3938_ = lean_nat_add(v_k_3935_, v___x_3937_);
lean_dec(v_k_3935_);
v_k_3935_ = v___x_3938_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object* v_hi_3952_, lean_object* v_pivot_3953_, lean_object* v_as_3954_, lean_object* v_i_3955_, lean_object* v_k_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3952_, v_pivot_3953_, v_as_3954_, v_i_3955_, v_k_3956_);
lean_dec_ref(v_pivot_3953_);
lean_dec(v_hi_3952_);
return v_res_3957_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_3958_, lean_object* v_x1_3959_, lean_object* v_x2_3960_){
_start:
{
lean_object* v_range_3961_; lean_object* v_range_3962_; uint8_t v___x_3963_; 
v_range_3961_ = lean_ctor_get(v_x1_3959_, 2);
v_range_3962_ = lean_ctor_get(v_x2_3960_, 2);
v___x_3963_ = l_Lean_Lsp_instOrdRange_ord(v_range_3961_, v_range_3962_);
if (v___x_3963_ == 0)
{
return v___x_3958_;
}
else
{
uint8_t v___x_3964_; 
v___x_3964_ = 0;
return v___x_3964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_3965_, lean_object* v_x1_3966_, lean_object* v_x2_3967_){
_start:
{
uint8_t v___x_2172__boxed_3968_; uint8_t v_res_3969_; lean_object* v_r_3970_; 
v___x_2172__boxed_3968_ = lean_unbox(v___x_3965_);
v_res_3969_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2172__boxed_3968_, v_x1_3966_, v_x2_3967_);
lean_dec_ref(v_x2_3967_);
lean_dec_ref(v_x1_3966_);
v_r_3970_ = lean_box(v_res_3969_);
return v_r_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_n_3971_, lean_object* v_as_3972_, lean_object* v_lo_3973_, lean_object* v_hi_3974_){
_start:
{
lean_object* v___y_3976_; uint8_t v___x_3986_; 
v___x_3986_ = lean_nat_dec_lt(v_lo_3973_, v_hi_3974_);
if (v___x_3986_ == 0)
{
lean_dec(v_lo_3973_);
return v_as_3972_;
}
else
{
lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v_mid_3989_; lean_object* v___y_3991_; lean_object* v___y_3997_; lean_object* v___x_4002_; lean_object* v___x_4003_; uint8_t v___x_4004_; 
v___x_3987_ = lean_nat_add(v_lo_3973_, v_hi_3974_);
v___x_3988_ = lean_unsigned_to_nat(1u);
v_mid_3989_ = lean_nat_shiftr(v___x_3987_, v___x_3988_);
lean_dec(v___x_3987_);
v___x_4002_ = lean_array_fget_borrowed(v_as_3972_, v_mid_3989_);
v___x_4003_ = lean_array_fget_borrowed(v_as_3972_, v_lo_3973_);
v___x_4004_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3986_, v___x_4002_, v___x_4003_);
if (v___x_4004_ == 0)
{
v___y_3997_ = v_as_3972_;
goto v___jp_3996_;
}
else
{
lean_object* v___x_4005_; 
v___x_4005_ = lean_array_fswap(v_as_3972_, v_lo_3973_, v_mid_3989_);
v___y_3997_ = v___x_4005_;
goto v___jp_3996_;
}
v___jp_3990_:
{
lean_object* v___x_3992_; lean_object* v___x_3993_; uint8_t v___x_3994_; 
v___x_3992_ = lean_array_fget_borrowed(v___y_3991_, v_mid_3989_);
v___x_3993_ = lean_array_fget_borrowed(v___y_3991_, v_hi_3974_);
v___x_3994_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3986_, v___x_3992_, v___x_3993_);
if (v___x_3994_ == 0)
{
lean_dec(v_mid_3989_);
v___y_3976_ = v___y_3991_;
goto v___jp_3975_;
}
else
{
lean_object* v___x_3995_; 
v___x_3995_ = lean_array_fswap(v___y_3991_, v_mid_3989_, v_hi_3974_);
lean_dec(v_mid_3989_);
v___y_3976_ = v___x_3995_;
goto v___jp_3975_;
}
}
v___jp_3996_:
{
lean_object* v___x_3998_; lean_object* v___x_3999_; uint8_t v___x_4000_; 
v___x_3998_ = lean_array_fget_borrowed(v___y_3997_, v_hi_3974_);
v___x_3999_ = lean_array_fget_borrowed(v___y_3997_, v_lo_3973_);
v___x_4000_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3986_, v___x_3998_, v___x_3999_);
if (v___x_4000_ == 0)
{
v___y_3991_ = v___y_3997_;
goto v___jp_3990_;
}
else
{
lean_object* v___x_4001_; 
v___x_4001_ = lean_array_fswap(v___y_3997_, v_lo_3973_, v_hi_3974_);
v___y_3991_ = v___x_4001_;
goto v___jp_3990_;
}
}
}
v___jp_3975_:
{
lean_object* v_pivot_3977_; lean_object* v___x_3978_; lean_object* v_fst_3979_; lean_object* v_snd_3980_; uint8_t v___x_3981_; 
v_pivot_3977_ = lean_array_fget(v___y_3976_, v_hi_3974_);
lean_inc_n(v_lo_3973_, 2);
v___x_3978_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3974_, v_pivot_3977_, v___y_3976_, v_lo_3973_, v_lo_3973_);
lean_dec(v_pivot_3977_);
v_fst_3979_ = lean_ctor_get(v___x_3978_, 0);
lean_inc(v_fst_3979_);
v_snd_3980_ = lean_ctor_get(v___x_3978_, 1);
lean_inc(v_snd_3980_);
lean_dec_ref(v___x_3978_);
v___x_3981_ = lean_nat_dec_le(v_hi_3974_, v_fst_3979_);
if (v___x_3981_ == 0)
{
lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; 
v___x_3982_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_3971_, v_snd_3980_, v_lo_3973_, v_fst_3979_);
v___x_3983_ = lean_unsigned_to_nat(1u);
v___x_3984_ = lean_nat_add(v_fst_3979_, v___x_3983_);
lean_dec(v_fst_3979_);
v_as_3972_ = v___x_3982_;
v_lo_3973_ = v___x_3984_;
goto _start;
}
else
{
lean_dec(v_fst_3979_);
lean_dec(v_lo_3973_);
return v_snd_3980_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_n_4006_, lean_object* v_as_4007_, lean_object* v_lo_4008_, lean_object* v_hi_4009_){
_start:
{
lean_object* v_res_4010_; 
v_res_4010_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4006_, v_as_4007_, v_lo_4008_, v_hi_4009_);
lean_dec(v_hi_4009_);
lean_dec(v_n_4006_);
return v_res_4010_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object* v_x_4011_, lean_object* v_x_4012_){
_start:
{
if (lean_obj_tag(v_x_4012_) == 0)
{
return v_x_4011_;
}
else
{
lean_object* v_key_4013_; lean_object* v_snd_4014_; lean_object* v_value_4015_; lean_object* v_tail_4016_; lean_object* v___x_4018_; uint8_t v_isShared_4019_; uint8_t v_isSharedCheck_4056_; 
v_key_4013_ = lean_ctor_get(v_x_4012_, 0);
lean_inc(v_key_4013_);
v_snd_4014_ = lean_ctor_get(v_key_4013_, 1);
v_value_4015_ = lean_ctor_get(v_x_4012_, 1);
v_tail_4016_ = lean_ctor_get(v_x_4012_, 2);
v_isSharedCheck_4056_ = !lean_is_exclusive(v_x_4012_);
if (v_isSharedCheck_4056_ == 0)
{
lean_object* v_unused_4057_; 
v_unused_4057_ = lean_ctor_get(v_x_4012_, 0);
lean_dec(v_unused_4057_);
v___x_4018_ = v_x_4012_;
v_isShared_4019_ = v_isSharedCheck_4056_;
goto v_resetjp_4017_;
}
else
{
lean_inc(v_tail_4016_);
lean_inc(v_value_4015_);
lean_dec(v_x_4012_);
v___x_4018_ = lean_box(0);
v_isShared_4019_ = v_isSharedCheck_4056_;
goto v_resetjp_4017_;
}
v_resetjp_4017_:
{
lean_object* v_fst_4020_; lean_object* v_fst_4021_; lean_object* v_snd_4022_; lean_object* v___x_4023_; uint64_t v___x_4024_; uint64_t v___y_4026_; uint64_t v___y_4048_; 
v_fst_4020_ = lean_ctor_get(v_key_4013_, 0);
v_fst_4021_ = lean_ctor_get(v_snd_4014_, 0);
v_snd_4022_ = lean_ctor_get(v_snd_4014_, 1);
v___x_4023_ = lean_array_get_size(v_x_4011_);
v___x_4024_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4020_);
if (lean_obj_tag(v_fst_4021_) == 0)
{
uint64_t v___x_4051_; 
v___x_4051_ = 11ULL;
v___y_4026_ = v___x_4051_;
goto v___jp_4025_;
}
else
{
lean_object* v_val_4052_; uint8_t v___x_4053_; 
v_val_4052_ = lean_ctor_get(v_fst_4021_, 0);
v___x_4053_ = lean_unbox(v_val_4052_);
if (v___x_4053_ == 0)
{
uint64_t v___x_4054_; 
v___x_4054_ = 13ULL;
v___y_4048_ = v___x_4054_;
goto v___jp_4047_;
}
else
{
uint64_t v___x_4055_; 
v___x_4055_ = 11ULL;
v___y_4048_ = v___x_4055_;
goto v___jp_4047_;
}
}
v___jp_4025_:
{
uint64_t v___x_4027_; uint64_t v___x_4028_; uint64_t v___x_4029_; uint64_t v___x_4030_; uint64_t v___x_4031_; uint64_t v_fold_4032_; uint64_t v___x_4033_; uint64_t v___x_4034_; uint64_t v___x_4035_; size_t v___x_4036_; size_t v___x_4037_; size_t v___x_4038_; size_t v___x_4039_; size_t v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4043_; 
v___x_4027_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4022_);
v___x_4028_ = lean_uint64_mix_hash(v___y_4026_, v___x_4027_);
v___x_4029_ = lean_uint64_mix_hash(v___x_4024_, v___x_4028_);
v___x_4030_ = 32ULL;
v___x_4031_ = lean_uint64_shift_right(v___x_4029_, v___x_4030_);
v_fold_4032_ = lean_uint64_xor(v___x_4029_, v___x_4031_);
v___x_4033_ = 16ULL;
v___x_4034_ = lean_uint64_shift_right(v_fold_4032_, v___x_4033_);
v___x_4035_ = lean_uint64_xor(v_fold_4032_, v___x_4034_);
v___x_4036_ = lean_uint64_to_usize(v___x_4035_);
v___x_4037_ = lean_usize_of_nat(v___x_4023_);
v___x_4038_ = ((size_t)1ULL);
v___x_4039_ = lean_usize_sub(v___x_4037_, v___x_4038_);
v___x_4040_ = lean_usize_land(v___x_4036_, v___x_4039_);
v___x_4041_ = lean_array_uget_borrowed(v_x_4011_, v___x_4040_);
lean_inc(v___x_4041_);
if (v_isShared_4019_ == 0)
{
lean_ctor_set(v___x_4018_, 2, v___x_4041_);
v___x_4043_ = v___x_4018_;
goto v_reusejp_4042_;
}
else
{
lean_object* v_reuseFailAlloc_4046_; 
v_reuseFailAlloc_4046_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4046_, 0, v_key_4013_);
lean_ctor_set(v_reuseFailAlloc_4046_, 1, v_value_4015_);
lean_ctor_set(v_reuseFailAlloc_4046_, 2, v___x_4041_);
v___x_4043_ = v_reuseFailAlloc_4046_;
goto v_reusejp_4042_;
}
v_reusejp_4042_:
{
lean_object* v___x_4044_; 
v___x_4044_ = lean_array_uset(v_x_4011_, v___x_4040_, v___x_4043_);
v_x_4011_ = v___x_4044_;
v_x_4012_ = v_tail_4016_;
goto _start;
}
}
v___jp_4047_:
{
uint64_t v___x_4049_; uint64_t v___x_4050_; 
v___x_4049_ = 13ULL;
v___x_4050_ = lean_uint64_mix_hash(v___y_4048_, v___x_4049_);
v___y_4026_ = v___x_4050_;
goto v___jp_4025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object* v_i_4058_, lean_object* v_source_4059_, lean_object* v_target_4060_){
_start:
{
lean_object* v___x_4061_; uint8_t v___x_4062_; 
v___x_4061_ = lean_array_get_size(v_source_4059_);
v___x_4062_ = lean_nat_dec_lt(v_i_4058_, v___x_4061_);
if (v___x_4062_ == 0)
{
lean_dec_ref(v_source_4059_);
lean_dec(v_i_4058_);
return v_target_4060_;
}
else
{
lean_object* v_es_4063_; lean_object* v___x_4064_; lean_object* v_source_4065_; lean_object* v_target_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; 
v_es_4063_ = lean_array_fget(v_source_4059_, v_i_4058_);
v___x_4064_ = lean_box(0);
v_source_4065_ = lean_array_fset(v_source_4059_, v_i_4058_, v___x_4064_);
v_target_4066_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_target_4060_, v_es_4063_);
v___x_4067_ = lean_unsigned_to_nat(1u);
v___x_4068_ = lean_nat_add(v_i_4058_, v___x_4067_);
lean_dec(v_i_4058_);
v_i_4058_ = v___x_4068_;
v_source_4059_ = v_source_4065_;
v_target_4060_ = v_target_4066_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object* v_data_4070_){
_start:
{
lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v_nbuckets_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; 
v___x_4071_ = lean_array_get_size(v_data_4070_);
v___x_4072_ = lean_unsigned_to_nat(2u);
v_nbuckets_4073_ = lean_nat_mul(v___x_4071_, v___x_4072_);
v___x_4074_ = lean_unsigned_to_nat(0u);
v___x_4075_ = lean_box(0);
v___x_4076_ = lean_mk_array(v_nbuckets_4073_, v___x_4075_);
v___x_4077_ = lean_array_propagate_mark(v_data_4070_, v___x_4076_);
v___x_4078_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v___x_4074_, v_data_4070_, v___x_4077_);
return v___x_4078_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object* v_x_4079_, lean_object* v_x_4080_){
_start:
{
if (lean_obj_tag(v_x_4079_) == 0)
{
if (lean_obj_tag(v_x_4080_) == 0)
{
uint8_t v___x_4081_; 
v___x_4081_ = 1;
return v___x_4081_;
}
else
{
uint8_t v___x_4082_; 
v___x_4082_ = 0;
return v___x_4082_;
}
}
else
{
if (lean_obj_tag(v_x_4080_) == 0)
{
uint8_t v___x_4083_; 
v___x_4083_ = 0;
return v___x_4083_;
}
else
{
lean_object* v_val_4084_; uint8_t v___x_4085_; 
v_val_4084_ = lean_ctor_get(v_x_4080_, 0);
v___x_4085_ = lean_unbox(v_val_4084_);
if (v___x_4085_ == 0)
{
lean_object* v_val_4086_; uint8_t v___x_4087_; 
v_val_4086_ = lean_ctor_get(v_x_4079_, 0);
v___x_4087_ = lean_unbox(v_val_4086_);
if (v___x_4087_ == 0)
{
uint8_t v___x_4088_; 
v___x_4088_ = 1;
return v___x_4088_;
}
else
{
uint8_t v___x_4089_; 
v___x_4089_ = lean_unbox(v_val_4084_);
return v___x_4089_;
}
}
else
{
lean_object* v_val_4090_; uint8_t v___x_4091_; 
v_val_4090_ = lean_ctor_get(v_x_4079_, 0);
v___x_4091_ = lean_unbox(v_val_4090_);
return v___x_4091_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object* v_x_4092_, lean_object* v_x_4093_){
_start:
{
uint8_t v_res_4094_; lean_object* v_r_4095_; 
v_res_4094_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_x_4092_, v_x_4093_);
lean_dec(v_x_4093_);
lean_dec(v_x_4092_);
v_r_4095_ = lean_box(v_res_4094_);
return v_r_4095_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object* v_a_4096_, lean_object* v_x_4097_){
_start:
{
if (lean_obj_tag(v_x_4097_) == 0)
{
lean_object* v___x_4098_; 
v___x_4098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4098_, 0, v_a_4096_);
return v___x_4098_;
}
else
{
lean_object* v_val_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4127_; 
v_val_4099_ = lean_ctor_get(v_x_4097_, 0);
v_isSharedCheck_4127_ = !lean_is_exclusive(v_x_4097_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4101_ = v_x_4097_;
v_isShared_4102_ = v_isSharedCheck_4127_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_val_4099_);
lean_dec(v_x_4097_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4127_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v_ident_4103_; lean_object* v_aliases_4104_; lean_object* v_range_4105_; lean_object* v_stx_4106_; lean_object* v_ci_4107_; lean_object* v_info_4108_; uint8_t v_isBinder_4109_; lean_object* v_aliases_4110_; lean_object* v___x_4112_; uint8_t v_isShared_4113_; uint8_t v_isSharedCheck_4121_; 
v_ident_4103_ = lean_ctor_get(v_val_4099_, 0);
lean_inc_ref(v_ident_4103_);
v_aliases_4104_ = lean_ctor_get(v_val_4099_, 1);
lean_inc_ref(v_aliases_4104_);
v_range_4105_ = lean_ctor_get(v_val_4099_, 2);
lean_inc_ref(v_range_4105_);
v_stx_4106_ = lean_ctor_get(v_val_4099_, 3);
lean_inc(v_stx_4106_);
v_ci_4107_ = lean_ctor_get(v_val_4099_, 4);
lean_inc_ref(v_ci_4107_);
v_info_4108_ = lean_ctor_get(v_val_4099_, 5);
lean_inc_ref(v_info_4108_);
v_isBinder_4109_ = lean_ctor_get_uint8(v_val_4099_, sizeof(void*)*6);
lean_dec(v_val_4099_);
v_aliases_4110_ = lean_ctor_get(v_a_4096_, 1);
v_isSharedCheck_4121_ = !lean_is_exclusive(v_a_4096_);
if (v_isSharedCheck_4121_ == 0)
{
lean_object* v_unused_4122_; lean_object* v_unused_4123_; lean_object* v_unused_4124_; lean_object* v_unused_4125_; lean_object* v_unused_4126_; 
v_unused_4122_ = lean_ctor_get(v_a_4096_, 5);
lean_dec(v_unused_4122_);
v_unused_4123_ = lean_ctor_get(v_a_4096_, 4);
lean_dec(v_unused_4123_);
v_unused_4124_ = lean_ctor_get(v_a_4096_, 3);
lean_dec(v_unused_4124_);
v_unused_4125_ = lean_ctor_get(v_a_4096_, 2);
lean_dec(v_unused_4125_);
v_unused_4126_ = lean_ctor_get(v_a_4096_, 0);
lean_dec(v_unused_4126_);
v___x_4112_ = v_a_4096_;
v_isShared_4113_ = v_isSharedCheck_4121_;
goto v_resetjp_4111_;
}
else
{
lean_inc(v_aliases_4110_);
lean_dec(v_a_4096_);
v___x_4112_ = lean_box(0);
v_isShared_4113_ = v_isSharedCheck_4121_;
goto v_resetjp_4111_;
}
v_resetjp_4111_:
{
lean_object* v___x_4114_; lean_object* v___x_4116_; 
v___x_4114_ = l_Array_append___redArg(v_aliases_4104_, v_aliases_4110_);
lean_dec_ref(v_aliases_4110_);
if (v_isShared_4113_ == 0)
{
lean_ctor_set(v___x_4112_, 5, v_info_4108_);
lean_ctor_set(v___x_4112_, 4, v_ci_4107_);
lean_ctor_set(v___x_4112_, 3, v_stx_4106_);
lean_ctor_set(v___x_4112_, 2, v_range_4105_);
lean_ctor_set(v___x_4112_, 1, v___x_4114_);
lean_ctor_set(v___x_4112_, 0, v_ident_4103_);
v___x_4116_ = v___x_4112_;
goto v_reusejp_4115_;
}
else
{
lean_object* v_reuseFailAlloc_4120_; 
v_reuseFailAlloc_4120_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_4120_, 0, v_ident_4103_);
lean_ctor_set(v_reuseFailAlloc_4120_, 1, v___x_4114_);
lean_ctor_set(v_reuseFailAlloc_4120_, 2, v_range_4105_);
lean_ctor_set(v_reuseFailAlloc_4120_, 3, v_stx_4106_);
lean_ctor_set(v_reuseFailAlloc_4120_, 4, v_ci_4107_);
lean_ctor_set(v_reuseFailAlloc_4120_, 5, v_info_4108_);
v___x_4116_ = v_reuseFailAlloc_4120_;
goto v_reusejp_4115_;
}
v_reusejp_4115_:
{
lean_object* v___x_4118_; 
lean_ctor_set_uint8(v___x_4116_, sizeof(void*)*6, v_isBinder_4109_);
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 0, v___x_4116_);
v___x_4118_ = v___x_4101_;
goto v_reusejp_4117_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v___x_4116_);
v___x_4118_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4117_;
}
v_reusejp_4117_:
{
return v___x_4118_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object* v_a_4128_, lean_object* v_a_4129_, lean_object* v_x_4130_){
_start:
{
if (lean_obj_tag(v_x_4130_) == 0)
{
lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v_val_4133_; lean_object* v___x_4134_; 
v___x_4131_ = lean_box(0);
v___x_4132_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4128_, v___x_4131_);
v_val_4133_ = lean_ctor_get(v___x_4132_, 0);
lean_inc(v_val_4133_);
lean_dec(v___x_4132_);
v___x_4134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4134_, 0, v_a_4129_);
lean_ctor_set(v___x_4134_, 1, v_val_4133_);
lean_ctor_set(v___x_4134_, 2, v_x_4130_);
return v___x_4134_;
}
else
{
lean_object* v_key_4135_; lean_object* v_value_4136_; lean_object* v_tail_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4161_; 
v_key_4135_ = lean_ctor_get(v_x_4130_, 0);
v_value_4136_ = lean_ctor_get(v_x_4130_, 1);
v_tail_4137_ = lean_ctor_get(v_x_4130_, 2);
v_isSharedCheck_4161_ = !lean_is_exclusive(v_x_4130_);
if (v_isSharedCheck_4161_ == 0)
{
v___x_4139_ = v_x_4130_;
v_isShared_4140_ = v_isSharedCheck_4161_;
goto v_resetjp_4138_;
}
else
{
lean_inc(v_tail_4137_);
lean_inc(v_value_4136_);
lean_inc(v_key_4135_);
lean_dec(v_x_4130_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4161_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v_fst_4146_; lean_object* v_snd_4147_; lean_object* v_fst_4148_; lean_object* v_snd_4149_; uint8_t v___x_4150_; 
v_fst_4146_ = lean_ctor_get(v_key_4135_, 0);
v_snd_4147_ = lean_ctor_get(v_key_4135_, 1);
v_fst_4148_ = lean_ctor_get(v_a_4129_, 0);
v_snd_4149_ = lean_ctor_get(v_a_4129_, 1);
v___x_4150_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4146_, v_fst_4148_);
if (v___x_4150_ == 0)
{
goto v___jp_4141_;
}
else
{
lean_object* v_fst_4151_; lean_object* v_snd_4152_; lean_object* v_fst_4153_; lean_object* v_snd_4154_; uint8_t v___x_4155_; 
v_fst_4151_ = lean_ctor_get(v_snd_4147_, 0);
v_snd_4152_ = lean_ctor_get(v_snd_4147_, 1);
v_fst_4153_ = lean_ctor_get(v_snd_4149_, 0);
v_snd_4154_ = lean_ctor_get(v_snd_4149_, 1);
v___x_4155_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4151_, v_fst_4153_);
if (v___x_4155_ == 0)
{
goto v___jp_4141_;
}
else
{
uint8_t v___x_4156_; 
v___x_4156_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4152_, v_snd_4154_);
if (v___x_4156_ == 0)
{
goto v___jp_4141_;
}
else
{
lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v_val_4159_; lean_object* v___x_4160_; 
lean_del_object(v___x_4139_);
lean_dec(v_key_4135_);
v___x_4157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4157_, 0, v_value_4136_);
v___x_4158_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4128_, v___x_4157_);
v_val_4159_ = lean_ctor_get(v___x_4158_, 0);
lean_inc(v_val_4159_);
lean_dec(v___x_4158_);
v___x_4160_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4160_, 0, v_a_4129_);
lean_ctor_set(v___x_4160_, 1, v_val_4159_);
lean_ctor_set(v___x_4160_, 2, v_tail_4137_);
return v___x_4160_;
}
}
}
v___jp_4141_:
{
lean_object* v_tail_4142_; lean_object* v___x_4144_; 
v_tail_4142_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4128_, v_a_4129_, v_tail_4137_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 2, v_tail_4142_);
v___x_4144_ = v___x_4139_;
goto v_reusejp_4143_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v_key_4135_);
lean_ctor_set(v_reuseFailAlloc_4145_, 1, v_value_4136_);
lean_ctor_set(v_reuseFailAlloc_4145_, 2, v_tail_4142_);
v___x_4144_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4143_;
}
v_reusejp_4143_:
{
return v___x_4144_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_a_4162_, lean_object* v_x_4163_){
_start:
{
if (lean_obj_tag(v_x_4163_) == 0)
{
uint8_t v___x_4164_; 
v___x_4164_ = 0;
return v___x_4164_;
}
else
{
lean_object* v_key_4165_; lean_object* v_tail_4166_; lean_object* v_fst_4167_; lean_object* v_snd_4168_; lean_object* v_fst_4169_; lean_object* v_snd_4170_; uint8_t v___x_4171_; 
v_key_4165_ = lean_ctor_get(v_x_4163_, 0);
v_tail_4166_ = lean_ctor_get(v_x_4163_, 2);
v_fst_4167_ = lean_ctor_get(v_key_4165_, 0);
v_snd_4168_ = lean_ctor_get(v_key_4165_, 1);
v_fst_4169_ = lean_ctor_get(v_a_4162_, 0);
v_snd_4170_ = lean_ctor_get(v_a_4162_, 1);
v___x_4171_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4167_, v_fst_4169_);
if (v___x_4171_ == 0)
{
v_x_4163_ = v_tail_4166_;
goto _start;
}
else
{
lean_object* v_fst_4173_; lean_object* v_snd_4174_; lean_object* v_fst_4175_; lean_object* v_snd_4176_; uint8_t v___x_4177_; 
v_fst_4173_ = lean_ctor_get(v_snd_4168_, 0);
v_snd_4174_ = lean_ctor_get(v_snd_4168_, 1);
v_fst_4175_ = lean_ctor_get(v_snd_4170_, 0);
v_snd_4176_ = lean_ctor_get(v_snd_4170_, 1);
v___x_4177_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4173_, v_fst_4175_);
if (v___x_4177_ == 0)
{
v_x_4163_ = v_tail_4166_;
goto _start;
}
else
{
uint8_t v___x_4179_; 
v___x_4179_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4174_, v_snd_4176_);
if (v___x_4179_ == 0)
{
v_x_4163_ = v_tail_4166_;
goto _start;
}
else
{
return v___x_4179_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object* v_a_4181_, lean_object* v_x_4182_){
_start:
{
uint8_t v_res_4183_; lean_object* v_r_4184_; 
v_res_4183_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4181_, v_x_4182_);
lean_dec(v_x_4182_);
lean_dec_ref(v_a_4181_);
v_r_4184_ = lean_box(v_res_4183_);
return v_r_4184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_4185_, lean_object* v_m_4186_, lean_object* v_a_4187_){
_start:
{
lean_object* v___y_4189_; size_t v___y_4190_; lean_object* v___y_4191_; lean_object* v___y_4192_; lean_object* v_snd_4195_; lean_object* v_size_4196_; lean_object* v_buckets_4197_; lean_object* v___x_4199_; uint8_t v_isShared_4200_; uint8_t v_isSharedCheck_4256_; 
v_snd_4195_ = lean_ctor_get(v_a_4187_, 1);
v_size_4196_ = lean_ctor_get(v_m_4186_, 0);
v_buckets_4197_ = lean_ctor_get(v_m_4186_, 1);
v_isSharedCheck_4256_ = !lean_is_exclusive(v_m_4186_);
if (v_isSharedCheck_4256_ == 0)
{
v___x_4199_ = v_m_4186_;
v_isShared_4200_ = v_isSharedCheck_4256_;
goto v_resetjp_4198_;
}
else
{
lean_inc(v_buckets_4197_);
lean_inc(v_size_4196_);
lean_dec(v_m_4186_);
v___x_4199_ = lean_box(0);
v_isShared_4200_ = v_isSharedCheck_4256_;
goto v_resetjp_4198_;
}
v___jp_4188_:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; 
v___x_4193_ = lean_array_uset(v___y_4191_, v___y_4190_, v___y_4189_);
v___x_4194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4194_, 0, v___y_4192_);
lean_ctor_set(v___x_4194_, 1, v___x_4193_);
return v___x_4194_;
}
v_resetjp_4198_:
{
lean_object* v_fst_4201_; lean_object* v_fst_4202_; lean_object* v_snd_4203_; lean_object* v___x_4204_; uint64_t v___x_4205_; uint64_t v___y_4207_; uint64_t v___y_4248_; 
v_fst_4201_ = lean_ctor_get(v_a_4187_, 0);
v_fst_4202_ = lean_ctor_get(v_snd_4195_, 0);
v_snd_4203_ = lean_ctor_get(v_snd_4195_, 1);
v___x_4204_ = lean_array_get_size(v_buckets_4197_);
v___x_4205_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4201_);
if (lean_obj_tag(v_fst_4202_) == 0)
{
uint64_t v___x_4251_; 
v___x_4251_ = 11ULL;
v___y_4207_ = v___x_4251_;
goto v___jp_4206_;
}
else
{
lean_object* v_val_4252_; uint8_t v___x_4253_; 
v_val_4252_ = lean_ctor_get(v_fst_4202_, 0);
v___x_4253_ = lean_unbox(v_val_4252_);
if (v___x_4253_ == 0)
{
uint64_t v___x_4254_; 
v___x_4254_ = 13ULL;
v___y_4248_ = v___x_4254_;
goto v___jp_4247_;
}
else
{
uint64_t v___x_4255_; 
v___x_4255_ = 11ULL;
v___y_4248_ = v___x_4255_;
goto v___jp_4247_;
}
}
v___jp_4206_:
{
uint64_t v___x_4208_; uint64_t v___x_4209_; uint64_t v___x_4210_; uint64_t v___x_4211_; uint64_t v___x_4212_; uint64_t v_fold_4213_; uint64_t v___x_4214_; uint64_t v___x_4215_; uint64_t v___x_4216_; size_t v___x_4217_; size_t v___x_4218_; size_t v___x_4219_; size_t v___x_4220_; size_t v___x_4221_; lean_object* v_bkt_4222_; uint8_t v___x_4223_; 
v___x_4208_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4203_);
v___x_4209_ = lean_uint64_mix_hash(v___y_4207_, v___x_4208_);
v___x_4210_ = lean_uint64_mix_hash(v___x_4205_, v___x_4209_);
v___x_4211_ = 32ULL;
v___x_4212_ = lean_uint64_shift_right(v___x_4210_, v___x_4211_);
v_fold_4213_ = lean_uint64_xor(v___x_4210_, v___x_4212_);
v___x_4214_ = 16ULL;
v___x_4215_ = lean_uint64_shift_right(v_fold_4213_, v___x_4214_);
v___x_4216_ = lean_uint64_xor(v_fold_4213_, v___x_4215_);
v___x_4217_ = lean_uint64_to_usize(v___x_4216_);
v___x_4218_ = lean_usize_of_nat(v___x_4204_);
v___x_4219_ = ((size_t)1ULL);
v___x_4220_ = lean_usize_sub(v___x_4218_, v___x_4219_);
v___x_4221_ = lean_usize_land(v___x_4217_, v___x_4220_);
v_bkt_4222_ = lean_array_uget_borrowed(v_buckets_4197_, v___x_4221_);
v___x_4223_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4187_, v_bkt_4222_);
if (v___x_4223_ == 0)
{
lean_object* v___x_4224_; lean_object* v_size_x27_4225_; lean_object* v___x_4226_; lean_object* v_buckets_x27_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; uint8_t v___x_4233_; 
v___x_4224_ = lean_unsigned_to_nat(1u);
v_size_x27_4225_ = lean_nat_add(v_size_4196_, v___x_4224_);
lean_dec(v_size_4196_);
lean_inc(v_bkt_4222_);
v___x_4226_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4226_, 0, v_a_4187_);
lean_ctor_set(v___x_4226_, 1, v_a_4185_);
lean_ctor_set(v___x_4226_, 2, v_bkt_4222_);
v_buckets_x27_4227_ = lean_array_uset(v_buckets_4197_, v___x_4221_, v___x_4226_);
v___x_4228_ = lean_unsigned_to_nat(4u);
v___x_4229_ = lean_nat_mul(v_size_x27_4225_, v___x_4228_);
v___x_4230_ = lean_unsigned_to_nat(3u);
v___x_4231_ = lean_nat_div(v___x_4229_, v___x_4230_);
lean_dec(v___x_4229_);
v___x_4232_ = lean_array_get_size(v_buckets_x27_4227_);
v___x_4233_ = lean_nat_dec_le(v___x_4231_, v___x_4232_);
lean_dec(v___x_4231_);
if (v___x_4233_ == 0)
{
lean_object* v_val_4234_; lean_object* v___x_4236_; 
v_val_4234_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_buckets_x27_4227_);
if (v_isShared_4200_ == 0)
{
lean_ctor_set(v___x_4199_, 1, v_val_4234_);
lean_ctor_set(v___x_4199_, 0, v_size_x27_4225_);
v___x_4236_ = v___x_4199_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v_size_x27_4225_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_val_4234_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
return v___x_4236_;
}
}
else
{
lean_object* v___x_4239_; 
if (v_isShared_4200_ == 0)
{
lean_ctor_set(v___x_4199_, 1, v_buckets_x27_4227_);
lean_ctor_set(v___x_4199_, 0, v_size_x27_4225_);
v___x_4239_ = v___x_4199_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v_size_x27_4225_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v_buckets_x27_4227_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
return v___x_4239_;
}
}
}
else
{
lean_object* v___x_4241_; lean_object* v_buckets_x27_4242_; lean_object* v_bkt_x27_4243_; uint8_t v___x_4244_; 
lean_inc(v_bkt_4222_);
lean_del_object(v___x_4199_);
v___x_4241_ = lean_box(0);
v_buckets_x27_4242_ = lean_array_uset(v_buckets_4197_, v___x_4221_, v___x_4241_);
lean_inc_ref(v_a_4187_);
v_bkt_x27_4243_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4185_, v_a_4187_, v_bkt_4222_);
v___x_4244_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4187_, v_bkt_x27_4243_);
lean_dec_ref(v_a_4187_);
if (v___x_4244_ == 0)
{
lean_object* v___x_4245_; lean_object* v___x_4246_; 
v___x_4245_ = lean_unsigned_to_nat(1u);
v___x_4246_ = lean_nat_sub(v_size_4196_, v___x_4245_);
lean_dec(v_size_4196_);
v___y_4189_ = v_bkt_x27_4243_;
v___y_4190_ = v___x_4221_;
v___y_4191_ = v_buckets_x27_4242_;
v___y_4192_ = v___x_4246_;
goto v___jp_4188_;
}
else
{
v___y_4189_ = v_bkt_x27_4243_;
v___y_4190_ = v___x_4221_;
v___y_4191_ = v_buckets_x27_4242_;
v___y_4192_ = v_size_4196_;
goto v___jp_4188_;
}
}
}
v___jp_4247_:
{
uint64_t v___x_4249_; uint64_t v___x_4250_; 
v___x_4249_ = 13ULL;
v___x_4250_ = lean_uint64_mix_hash(v___y_4248_, v___x_4249_);
v___y_4207_ = v___x_4250_;
goto v___jp_4206_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_4257_, lean_object* v_as_4258_, size_t v_sz_4259_, size_t v_i_4260_, lean_object* v_b_4261_){
_start:
{
uint8_t v___x_4262_; 
v___x_4262_ = lean_usize_dec_lt(v_i_4260_, v_sz_4259_);
if (v___x_4262_ == 0)
{
return v_b_4261_;
}
else
{
lean_object* v_a_4263_; lean_object* v___y_4265_; 
v_a_4263_ = lean_array_uget_borrowed(v_as_4258_, v_i_4260_);
if (v_allowSimultaneousBinderUse_4257_ == 0)
{
lean_object* v___x_4274_; 
v___x_4274_ = lean_box(0);
v___y_4265_ = v___x_4274_;
goto v___jp_4264_;
}
else
{
uint8_t v_isBinder_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; 
v_isBinder_4275_ = lean_ctor_get_uint8(v_a_4263_, sizeof(void*)*6);
v___x_4276_ = lean_box(v_isBinder_4275_);
v___x_4277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4277_, 0, v___x_4276_);
v___y_4265_ = v___x_4277_;
goto v___jp_4264_;
}
v___jp_4264_:
{
lean_object* v_ident_4266_; lean_object* v_range_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; size_t v___x_4271_; size_t v___x_4272_; 
v_ident_4266_ = lean_ctor_get(v_a_4263_, 0);
v_range_4267_ = lean_ctor_get(v_a_4263_, 2);
lean_inc_ref(v_range_4267_);
v___x_4268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4268_, 0, v___y_4265_);
lean_ctor_set(v___x_4268_, 1, v_range_4267_);
lean_inc_ref(v_ident_4266_);
v___x_4269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4269_, 0, v_ident_4266_);
lean_ctor_set(v___x_4269_, 1, v___x_4268_);
lean_inc(v_a_4263_);
v___x_4270_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_4263_, v_b_4261_, v___x_4269_);
v___x_4271_ = ((size_t)1ULL);
v___x_4272_ = lean_usize_add(v_i_4260_, v___x_4271_);
v_i_4260_ = v___x_4272_;
v_b_4261_ = v___x_4270_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_4278_, lean_object* v_as_4279_, lean_object* v_sz_4280_, lean_object* v_i_4281_, lean_object* v_b_4282_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4283_; size_t v_sz_boxed_4284_; size_t v_i_boxed_4285_; lean_object* v_res_4286_; 
v_allowSimultaneousBinderUse_boxed_4283_ = lean_unbox(v_allowSimultaneousBinderUse_4278_);
v_sz_boxed_4284_ = lean_unbox_usize(v_sz_4280_);
lean_dec(v_sz_4280_);
v_i_boxed_4285_ = lean_unbox_usize(v_i_4281_);
lean_dec(v_i_4281_);
v_res_4286_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_4283_, v_as_4279_, v_sz_boxed_4284_, v_i_boxed_4285_, v_b_4282_);
lean_dec_ref(v_as_4279_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_4287_, lean_object* v_x_4288_){
_start:
{
if (lean_obj_tag(v_x_4288_) == 0)
{
return v_x_4287_;
}
else
{
lean_object* v_value_4289_; lean_object* v_tail_4290_; lean_object* v___x_4291_; 
v_value_4289_ = lean_ctor_get(v_x_4288_, 1);
lean_inc(v_value_4289_);
v_tail_4290_ = lean_ctor_get(v_x_4288_, 2);
lean_inc(v_tail_4290_);
lean_dec_ref_known(v_x_4288_, 3);
v___x_4291_ = lean_array_push(v_x_4287_, v_value_4289_);
v_x_4287_ = v___x_4291_;
v_x_4288_ = v_tail_4290_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_4293_, size_t v_i_4294_, size_t v_stop_4295_, lean_object* v_b_4296_){
_start:
{
uint8_t v___x_4297_; 
v___x_4297_ = lean_usize_dec_eq(v_i_4294_, v_stop_4295_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4298_; lean_object* v___x_4299_; size_t v___x_4300_; size_t v___x_4301_; 
v___x_4298_ = lean_array_uget_borrowed(v_as_4293_, v_i_4294_);
lean_inc(v___x_4298_);
v___x_4299_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_4296_, v___x_4298_);
v___x_4300_ = ((size_t)1ULL);
v___x_4301_ = lean_usize_add(v_i_4294_, v___x_4300_);
v_i_4294_ = v___x_4301_;
v_b_4296_ = v___x_4299_;
goto _start;
}
else
{
return v_b_4296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_4303_, lean_object* v_i_4304_, lean_object* v_stop_4305_, lean_object* v_b_4306_){
_start:
{
size_t v_i_boxed_4307_; size_t v_stop_boxed_4308_; lean_object* v_res_4309_; 
v_i_boxed_4307_ = lean_unbox_usize(v_i_4304_);
lean_dec(v_i_4304_);
v_stop_boxed_4308_ = lean_unbox_usize(v_stop_4305_);
lean_dec(v_stop_4305_);
v_res_4309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_4303_, v_i_boxed_4307_, v_stop_boxed_4308_, v_b_4306_);
lean_dec_ref(v_as_4303_);
return v_res_4309_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; 
v___x_4310_ = lean_box(0);
v___x_4311_ = lean_unsigned_to_nat(16u);
v___x_4312_ = lean_mk_array(v___x_4311_, v___x_4310_);
return v___x_4312_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v_refsByIdAndRange_4315_; 
v___x_4313_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_4314_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_4315_, 0, v___x_4314_);
lean_ctor_set(v_refsByIdAndRange_4315_, 1, v___x_4313_);
return v_refsByIdAndRange_4315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_4316_, uint8_t v_allowSimultaneousBinderUse_4317_){
_start:
{
lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v___y_4321_; lean_object* v___y_4322_; lean_object* v___y_4327_; lean_object* v___x_4334_; lean_object* v_refsByIdAndRange_4335_; size_t v_sz_4336_; size_t v___x_4337_; lean_object* v___x_4338_; lean_object* v_buckets_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; uint8_t v___x_4342_; 
v___x_4334_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4335_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_4336_ = lean_array_size(v_refs_4316_);
v___x_4337_ = ((size_t)0ULL);
v___x_4338_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_4317_, v_refs_4316_, v_sz_4336_, v___x_4337_, v_refsByIdAndRange_4335_);
v_buckets_4339_ = lean_ctor_get(v___x_4338_, 1);
lean_inc_ref(v_buckets_4339_);
lean_dec_ref(v___x_4338_);
v___x_4340_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4341_ = lean_array_get_size(v_buckets_4339_);
v___x_4342_ = lean_nat_dec_lt(v___x_4334_, v___x_4341_);
if (v___x_4342_ == 0)
{
lean_dec_ref(v_buckets_4339_);
v___y_4327_ = v___x_4340_;
goto v___jp_4326_;
}
else
{
size_t v___x_4343_; lean_object* v___x_4344_; 
v___x_4343_ = lean_usize_of_nat(v___x_4341_);
v___x_4344_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_4339_, v___x_4337_, v___x_4343_, v___x_4340_);
lean_dec_ref(v_buckets_4339_);
v___y_4327_ = v___x_4344_;
goto v___jp_4326_;
}
v___jp_4318_:
{
uint8_t v___x_4323_; 
v___x_4323_ = lean_nat_dec_le(v___y_4322_, v___y_4320_);
if (v___x_4323_ == 0)
{
lean_object* v___x_4324_; 
lean_dec(v___y_4320_);
lean_inc(v___y_4322_);
v___x_4324_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4321_, v___y_4319_, v___y_4322_, v___y_4322_);
lean_dec(v___y_4322_);
lean_dec(v___y_4321_);
return v___x_4324_;
}
else
{
lean_object* v___x_4325_; 
v___x_4325_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4321_, v___y_4319_, v___y_4322_, v___y_4320_);
lean_dec(v___y_4320_);
lean_dec(v___y_4321_);
return v___x_4325_;
}
}
v___jp_4326_:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; uint8_t v___x_4330_; 
v___x_4328_ = lean_array_get_size(v___y_4327_);
v___x_4329_ = lean_unsigned_to_nat(0u);
v___x_4330_ = lean_nat_dec_eq(v___x_4328_, v___x_4329_);
if (v___x_4330_ == 0)
{
lean_object* v___x_4331_; lean_object* v___x_4332_; uint8_t v___x_4333_; 
v___x_4331_ = lean_unsigned_to_nat(1u);
v___x_4332_ = lean_nat_sub(v___x_4328_, v___x_4331_);
v___x_4333_ = lean_nat_dec_le(v___x_4329_, v___x_4332_);
if (v___x_4333_ == 0)
{
lean_inc(v___x_4332_);
v___y_4319_ = v___y_4327_;
v___y_4320_ = v___x_4332_;
v___y_4321_ = v___x_4328_;
v___y_4322_ = v___x_4332_;
goto v___jp_4318_;
}
else
{
v___y_4319_ = v___y_4327_;
v___y_4320_ = v___x_4332_;
v___y_4321_ = v___x_4328_;
v___y_4322_ = v___x_4329_;
goto v___jp_4318_;
}
}
else
{
return v___y_4327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_4345_, lean_object* v_allowSimultaneousBinderUse_4346_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4347_; lean_object* v_res_4348_; 
v_allowSimultaneousBinderUse_boxed_4347_ = lean_unbox(v_allowSimultaneousBinderUse_4346_);
v_res_4348_ = l_Lean_Server_dedupReferences(v_refs_4345_, v_allowSimultaneousBinderUse_boxed_4347_);
lean_dec_ref(v_refs_4345_);
return v_res_4348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_4349_, lean_object* v_as_4350_, lean_object* v_lo_4351_, lean_object* v_hi_4352_, lean_object* v_w_4353_, lean_object* v_hlo_4354_, lean_object* v_hhi_4355_){
_start:
{
lean_object* v___x_4356_; 
v___x_4356_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4349_, v_as_4350_, v_lo_4351_, v_hi_4352_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_4357_, lean_object* v_as_4358_, lean_object* v_lo_4359_, lean_object* v_hi_4360_, lean_object* v_w_4361_, lean_object* v_hlo_4362_, lean_object* v_hhi_4363_){
_start:
{
lean_object* v_res_4364_; 
v_res_4364_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_4357_, v_as_4358_, v_lo_4359_, v_hi_4360_, v_w_4361_, v_hlo_4362_, v_hhi_4363_);
lean_dec(v_hi_4360_);
lean_dec(v_n_4357_);
return v_res_4364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object* v_n_4365_, lean_object* v_lo_4366_, lean_object* v_hi_4367_, lean_object* v_hhi_4368_, lean_object* v_pivot_4369_, lean_object* v_as_4370_, lean_object* v_i_4371_, lean_object* v_k_4372_, lean_object* v_ilo_4373_, lean_object* v_ik_4374_, lean_object* v_w_4375_){
_start:
{
lean_object* v___x_4376_; 
v___x_4376_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_4367_, v_pivot_4369_, v_as_4370_, v_i_4371_, v_k_4372_);
return v___x_4376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object* v_n_4377_, lean_object* v_lo_4378_, lean_object* v_hi_4379_, lean_object* v_hhi_4380_, lean_object* v_pivot_4381_, lean_object* v_as_4382_, lean_object* v_i_4383_, lean_object* v_k_4384_, lean_object* v_ilo_4385_, lean_object* v_ik_4386_, lean_object* v_w_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(v_n_4377_, v_lo_4378_, v_hi_4379_, v_hhi_4380_, v_pivot_4381_, v_as_4382_, v_i_4383_, v_k_4384_, v_ilo_4385_, v_ik_4386_, v_w_4387_);
lean_dec_ref(v_pivot_4381_);
lean_dec(v_hi_4379_);
lean_dec(v_lo_4378_);
lean_dec(v_n_4377_);
return v_res_4388_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_4389_, lean_object* v_a_4390_, lean_object* v_x_4391_){
_start:
{
uint8_t v___x_4392_; 
v___x_4392_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4390_, v_x_4391_);
return v___x_4392_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4393_, lean_object* v_a_4394_, lean_object* v_x_4395_){
_start:
{
uint8_t v_res_4396_; lean_object* v_r_4397_; 
v_res_4396_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(v_00_u03b2_4393_, v_a_4394_, v_x_4395_);
lean_dec(v_x_4395_);
lean_dec_ref(v_a_4394_);
v_r_4397_ = lean_box(v_res_4396_);
return v_r_4397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_00_u03b2_4398_, lean_object* v_data_4399_){
_start:
{
lean_object* v___x_4400_; 
v___x_4400_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_data_4399_);
return v___x_4400_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4401_, lean_object* v_i_4402_, lean_object* v_source_4403_, lean_object* v_target_4404_){
_start:
{
lean_object* v___x_4405_; 
v___x_4405_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v_i_4402_, v_source_4403_, v_target_4404_);
return v___x_4405_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_4406_, lean_object* v_x_4407_, lean_object* v_x_4408_){
_start:
{
lean_object* v___x_4409_; 
v___x_4409_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_x_4407_, v_x_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_4410_, size_t v_i_4411_, size_t v_stop_4412_, lean_object* v_b_4413_){
_start:
{
uint8_t v___x_4414_; 
v___x_4414_ = lean_usize_dec_eq(v_i_4411_, v_stop_4412_);
if (v___x_4414_ == 0)
{
lean_object* v___x_4415_; lean_object* v___x_4416_; size_t v___x_4417_; size_t v___x_4418_; 
v___x_4415_ = lean_array_uget_borrowed(v_as_4410_, v_i_4411_);
lean_inc(v___x_4415_);
v___x_4416_ = l_Lean_Server_ModuleRefs_addRef(v_b_4413_, v___x_4415_);
v___x_4417_ = ((size_t)1ULL);
v___x_4418_ = lean_usize_add(v_i_4411_, v___x_4417_);
v_i_4411_ = v___x_4418_;
v_b_4413_ = v___x_4416_;
goto _start;
}
else
{
return v_b_4413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_4420_, lean_object* v_i_4421_, lean_object* v_stop_4422_, lean_object* v_b_4423_){
_start:
{
size_t v_i_boxed_4424_; size_t v_stop_boxed_4425_; lean_object* v_res_4426_; 
v_i_boxed_4424_ = lean_unbox_usize(v_i_4421_);
lean_dec(v_i_4421_);
v_stop_boxed_4425_ = lean_unbox_usize(v_stop_4422_);
lean_dec(v_stop_4422_);
v_res_4426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_4420_, v_i_boxed_4424_, v_stop_boxed_4425_, v_b_4423_);
lean_dec_ref(v_as_4420_);
return v_res_4426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_4427_, size_t v_i_4428_, size_t v_stop_4429_, lean_object* v_b_4430_){
_start:
{
lean_object* v___y_4432_; uint8_t v___x_4436_; 
v___x_4436_ = lean_usize_dec_eq(v_i_4428_, v_stop_4429_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4437_; lean_object* v_ident_4438_; 
v___x_4437_ = lean_array_uget_borrowed(v_as_4427_, v_i_4428_);
v_ident_4438_ = lean_ctor_get(v___x_4437_, 0);
if (lean_obj_tag(v_ident_4438_) == 1)
{
v___y_4432_ = v_b_4430_;
goto v___jp_4431_;
}
else
{
lean_object* v___x_4439_; 
lean_inc(v___x_4437_);
v___x_4439_ = lean_array_push(v_b_4430_, v___x_4437_);
v___y_4432_ = v___x_4439_;
goto v___jp_4431_;
}
}
else
{
return v_b_4430_;
}
v___jp_4431_:
{
size_t v___x_4433_; size_t v___x_4434_; 
v___x_4433_ = ((size_t)1ULL);
v___x_4434_ = lean_usize_add(v_i_4428_, v___x_4433_);
v_i_4428_ = v___x_4434_;
v_b_4430_ = v___y_4432_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_4440_, lean_object* v_i_4441_, lean_object* v_stop_4442_, lean_object* v_b_4443_){
_start:
{
size_t v_i_boxed_4444_; size_t v_stop_boxed_4445_; lean_object* v_res_4446_; 
v_i_boxed_4444_ = lean_unbox_usize(v_i_4441_);
lean_dec(v_i_4441_);
v_stop_boxed_4445_ = lean_unbox_usize(v_stop_4442_);
lean_dec(v_stop_4442_);
v_res_4446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_4440_, v_i_boxed_4444_, v_stop_boxed_4445_, v_b_4443_);
lean_dec_ref(v_as_4440_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_4447_, lean_object* v_trees_4448_, uint8_t v_localVars_4449_, uint8_t v_allowSimultaneousBinderUse_4450_){
_start:
{
lean_object* v_refs_4452_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v_refs_4462_; 
v___x_4460_ = l_Lean_Server_findReferences(v_text_4447_, v_trees_4448_);
v___x_4461_ = l_Lean_Server_combineIdents(v_trees_4448_, v___x_4460_);
lean_dec_ref(v___x_4460_);
v_refs_4462_ = l_Lean_Server_dedupReferences(v___x_4461_, v_allowSimultaneousBinderUse_4450_);
lean_dec_ref(v___x_4461_);
if (v_localVars_4449_ == 0)
{
lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; uint8_t v___x_4466_; 
v___x_4463_ = lean_unsigned_to_nat(0u);
v___x_4464_ = lean_array_get_size(v_refs_4462_);
v___x_4465_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4466_ = lean_nat_dec_lt(v___x_4463_, v___x_4464_);
if (v___x_4466_ == 0)
{
lean_dec_ref(v_refs_4462_);
v_refs_4452_ = v___x_4465_;
goto v___jp_4451_;
}
else
{
size_t v___x_4467_; size_t v___x_4468_; lean_object* v___x_4469_; 
v___x_4467_ = ((size_t)0ULL);
v___x_4468_ = lean_usize_of_nat(v___x_4464_);
v___x_4469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_4462_, v___x_4467_, v___x_4468_, v___x_4465_);
lean_dec_ref(v_refs_4462_);
v_refs_4452_ = v___x_4469_;
goto v___jp_4451_;
}
}
else
{
v_refs_4452_ = v_refs_4462_;
goto v___jp_4451_;
}
v___jp_4451_:
{
lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; uint8_t v___x_4456_; 
v___x_4453_ = lean_box(1);
v___x_4454_ = lean_unsigned_to_nat(0u);
v___x_4455_ = lean_array_get_size(v_refs_4452_);
v___x_4456_ = lean_nat_dec_lt(v___x_4454_, v___x_4455_);
if (v___x_4456_ == 0)
{
lean_dec_ref(v_refs_4452_);
return v___x_4453_;
}
else
{
size_t v___x_4457_; size_t v___x_4458_; lean_object* v___x_4459_; 
v___x_4457_ = ((size_t)0ULL);
v___x_4458_ = lean_usize_of_nat(v___x_4455_);
v___x_4459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_4452_, v___x_4457_, v___x_4458_, v___x_4453_);
lean_dec_ref(v_refs_4452_);
return v___x_4459_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_4470_, lean_object* v_trees_4471_, lean_object* v_localVars_4472_, lean_object* v_allowSimultaneousBinderUse_4473_){
_start:
{
uint8_t v_localVars_boxed_4474_; uint8_t v_allowSimultaneousBinderUse_boxed_4475_; lean_object* v_res_4476_; 
v_localVars_boxed_4474_ = lean_unbox(v_localVars_4472_);
v_allowSimultaneousBinderUse_boxed_4475_ = lean_unbox(v_allowSimultaneousBinderUse_4473_);
v_res_4476_ = l_Lean_Server_findModuleRefs(v_text_4470_, v_trees_4471_, v_localVars_boxed_4474_, v_allowSimultaneousBinderUse_boxed_4475_);
lean_dec_ref(v_trees_4471_);
return v_res_4476_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_4484_, uint8_t v_a_4485_){
_start:
{
switch(v_a_4484_)
{
case 0:
{
if (v_a_4485_ == 1)
{
uint8_t v___x_4486_; 
v___x_4486_ = 2;
return v___x_4486_;
}
else
{
return v_a_4485_;
}
}
case 1:
{
if (v_a_4485_ == 0)
{
uint8_t v___x_4487_; 
v___x_4487_ = 2;
return v___x_4487_;
}
else
{
return v_a_4485_;
}
}
default: 
{
return v_a_4484_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_4488_, lean_object* v_a_4489_){
_start:
{
uint8_t v_a_46__boxed_4490_; uint8_t v_a_47__boxed_4491_; uint8_t v_res_4492_; lean_object* v_r_4493_; 
v_a_46__boxed_4490_ = lean_unbox(v_a_4488_);
v_a_47__boxed_4491_ = lean_unbox(v_a_4489_);
v_res_4492_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_4490_, v_a_47__boxed_4491_);
v_r_4493_ = lean_box(v_res_4492_);
return v_r_4493_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_4494_, lean_object* v_identicalImports_4495_, lean_object* v_a_4496_, lean_object* v_b_4497_){
_start:
{
uint8_t v___x_4498_; 
v___x_4498_ = lean_nat_dec_lt(v_a_4496_, v_upperBound_4494_);
if (v___x_4498_ == 0)
{
lean_object* v___x_4499_; 
lean_dec(v_a_4496_);
v___x_4499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4499_, 0, v_b_4497_);
return v___x_4499_;
}
else
{
lean_object* v_module_4500_; lean_object* v_uri_4501_; uint8_t v_isAll_4502_; uint8_t v_isPrivate_4503_; uint8_t v_metaKind_4504_; lean_object* v___x_4505_; lean_object* v_module_4506_; lean_object* v_uri_4507_; uint8_t v_isAll_4508_; uint8_t v_isPrivate_4509_; uint8_t v_metaKind_4510_; lean_object* v___x_4512_; uint8_t v_isShared_4513_; uint8_t v_isSharedCheck_4530_; 
v_module_4500_ = lean_ctor_get(v_b_4497_, 0);
lean_inc(v_module_4500_);
v_uri_4501_ = lean_ctor_get(v_b_4497_, 1);
lean_inc_ref(v_uri_4501_);
v_isAll_4502_ = lean_ctor_get_uint8(v_b_4497_, sizeof(void*)*2);
v_isPrivate_4503_ = lean_ctor_get_uint8(v_b_4497_, sizeof(void*)*2 + 1);
v_metaKind_4504_ = lean_ctor_get_uint8(v_b_4497_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_4497_);
v___x_4505_ = lean_array_fget(v_identicalImports_4495_, v_a_4496_);
v_module_4506_ = lean_ctor_get(v___x_4505_, 0);
v_uri_4507_ = lean_ctor_get(v___x_4505_, 1);
v_isAll_4508_ = lean_ctor_get_uint8(v___x_4505_, sizeof(void*)*2);
v_isPrivate_4509_ = lean_ctor_get_uint8(v___x_4505_, sizeof(void*)*2 + 1);
v_metaKind_4510_ = lean_ctor_get_uint8(v___x_4505_, sizeof(void*)*2 + 2);
v_isSharedCheck_4530_ = !lean_is_exclusive(v___x_4505_);
if (v_isSharedCheck_4530_ == 0)
{
v___x_4512_ = v___x_4505_;
v_isShared_4513_ = v_isSharedCheck_4530_;
goto v_resetjp_4511_;
}
else
{
lean_inc(v_uri_4507_);
lean_inc(v_module_4506_);
lean_dec(v___x_4505_);
v___x_4512_ = lean_box(0);
v_isShared_4513_ = v_isSharedCheck_4530_;
goto v_resetjp_4511_;
}
v_resetjp_4511_:
{
uint8_t v___y_4515_; uint8_t v___y_4516_; uint8_t v___y_4525_; uint8_t v___x_4526_; 
v___x_4526_ = lean_name_eq(v_module_4500_, v_module_4506_);
lean_dec(v_module_4506_);
if (v___x_4526_ == 0)
{
lean_object* v___x_4527_; 
lean_del_object(v___x_4512_);
lean_dec_ref(v_uri_4507_);
lean_dec_ref(v_uri_4501_);
lean_dec(v_module_4500_);
lean_dec(v_a_4496_);
v___x_4527_ = lean_box(0);
return v___x_4527_;
}
else
{
uint8_t v___x_4528_; 
v___x_4528_ = lean_string_dec_eq(v_uri_4501_, v_uri_4507_);
lean_dec_ref(v_uri_4507_);
if (v___x_4528_ == 0)
{
lean_object* v___x_4529_; 
lean_del_object(v___x_4512_);
lean_dec_ref(v_uri_4501_);
lean_dec(v_module_4500_);
lean_dec(v_a_4496_);
v___x_4529_ = lean_box(0);
return v___x_4529_;
}
else
{
if (v_isAll_4502_ == 0)
{
v___y_4525_ = v_isAll_4508_;
goto v___jp_4524_;
}
else
{
v___y_4525_ = v___x_4498_;
goto v___jp_4524_;
}
}
}
v___jp_4514_:
{
uint8_t v___x_4517_; lean_object* v___x_4519_; 
v___x_4517_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_4504_, v_metaKind_4510_);
if (v_isShared_4513_ == 0)
{
lean_ctor_set(v___x_4512_, 1, v_uri_4501_);
lean_ctor_set(v___x_4512_, 0, v_module_4500_);
v___x_4519_ = v___x_4512_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4523_; 
v_reuseFailAlloc_4523_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4523_, 0, v_module_4500_);
lean_ctor_set(v_reuseFailAlloc_4523_, 1, v_uri_4501_);
v___x_4519_ = v_reuseFailAlloc_4523_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
lean_object* v___x_4520_; lean_object* v___x_4521_; 
lean_ctor_set_uint8(v___x_4519_, sizeof(void*)*2, v___y_4515_);
lean_ctor_set_uint8(v___x_4519_, sizeof(void*)*2 + 1, v___y_4516_);
lean_ctor_set_uint8(v___x_4519_, sizeof(void*)*2 + 2, v___x_4517_);
v___x_4520_ = lean_unsigned_to_nat(1u);
v___x_4521_ = lean_nat_add(v_a_4496_, v___x_4520_);
lean_dec(v_a_4496_);
v_a_4496_ = v___x_4521_;
v_b_4497_ = v___x_4519_;
goto _start;
}
}
v___jp_4524_:
{
if (v_isPrivate_4503_ == 0)
{
v___y_4515_ = v___y_4525_;
v___y_4516_ = v_isPrivate_4503_;
goto v___jp_4514_;
}
else
{
v___y_4515_ = v___y_4525_;
v___y_4516_ = v_isPrivate_4509_;
goto v___jp_4514_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_4531_, lean_object* v_identicalImports_4532_, lean_object* v_a_4533_, lean_object* v_b_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4531_, v_identicalImports_4532_, v_a_4533_, v_b_4534_);
lean_dec_ref(v_identicalImports_4532_);
lean_dec(v_upperBound_4531_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_4536_){
_start:
{
lean_object* v___x_4537_; lean_object* v___x_4538_; uint8_t v___x_4539_; 
v___x_4537_ = lean_unsigned_to_nat(0u);
v___x_4538_ = lean_array_get_size(v_identicalImports_4536_);
v___x_4539_ = lean_nat_dec_lt(v___x_4537_, v___x_4538_);
if (v___x_4539_ == 0)
{
lean_object* v___x_4540_; 
v___x_4540_ = lean_box(0);
return v___x_4540_;
}
else
{
lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4541_ = lean_unsigned_to_nat(1u);
v___x_4542_ = lean_array_fget_borrowed(v_identicalImports_4536_, v___x_4537_);
lean_inc(v___x_4542_);
v___x_4543_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_4538_, v_identicalImports_4536_, v___x_4541_, v___x_4542_);
return v___x_4543_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_4544_){
_start:
{
lean_object* v_res_4545_; 
v_res_4545_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_4544_);
lean_dec_ref(v_identicalImports_4544_);
return v_res_4545_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_4546_, lean_object* v_identicalImports_4547_, lean_object* v_inst_4548_, lean_object* v_R_4549_, lean_object* v_a_4550_, lean_object* v_b_4551_, lean_object* v_c_4552_){
_start:
{
lean_object* v___x_4553_; 
v___x_4553_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4546_, v_identicalImports_4547_, v_a_4550_, v_b_4551_);
return v___x_4553_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_4554_, lean_object* v_identicalImports_4555_, lean_object* v_inst_4556_, lean_object* v_R_4557_, lean_object* v_a_4558_, lean_object* v_b_4559_, lean_object* v_c_4560_){
_start:
{
lean_object* v_res_4561_; 
v_res_4561_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_4554_, v_identicalImports_4555_, v_inst_4556_, v_R_4557_, v_a_4558_, v_b_4559_, v_c_4560_);
lean_dec_ref(v_identicalImports_4555_);
lean_dec(v_upperBound_4554_);
return v_res_4561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_4568_){
_start:
{
lean_object* v_module_4569_; 
v_module_4569_ = lean_ctor_get(v_x_4568_, 0);
lean_inc(v_module_4569_);
return v_module_4569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_4570_){
_start:
{
lean_object* v_res_4571_; 
v_res_4571_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_4570_);
lean_dec_ref(v_x_4570_);
return v_res_4571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_4572_, lean_object* v_x_4573_){
_start:
{
if (lean_obj_tag(v_x_4573_) == 0)
{
return v_x_4572_;
}
else
{
lean_object* v_key_4574_; lean_object* v_value_4575_; lean_object* v_tail_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; 
v_key_4574_ = lean_ctor_get(v_x_4573_, 0);
v_value_4575_ = lean_ctor_get(v_x_4573_, 1);
v_tail_4576_ = lean_ctor_get(v_x_4573_, 2);
lean_inc(v_value_4575_);
lean_inc(v_key_4574_);
v___x_4577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4577_, 0, v_key_4574_);
lean_ctor_set(v___x_4577_, 1, v_value_4575_);
v___x_4578_ = lean_array_push(v_x_4572_, v___x_4577_);
v_x_4572_ = v___x_4578_;
v_x_4573_ = v_tail_4576_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_4580_, lean_object* v_x_4581_){
_start:
{
lean_object* v_res_4582_; 
v_res_4582_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_4580_, v_x_4581_);
lean_dec(v_x_4581_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_4583_, size_t v_i_4584_, size_t v_stop_4585_, lean_object* v_b_4586_){
_start:
{
uint8_t v___x_4587_; 
v___x_4587_ = lean_usize_dec_eq(v_i_4584_, v_stop_4585_);
if (v___x_4587_ == 0)
{
lean_object* v___x_4588_; lean_object* v___x_4589_; size_t v___x_4590_; size_t v___x_4591_; 
v___x_4588_ = lean_array_uget_borrowed(v_as_4583_, v_i_4584_);
v___x_4589_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_4586_, v___x_4588_);
v___x_4590_ = ((size_t)1ULL);
v___x_4591_ = lean_usize_add(v_i_4584_, v___x_4590_);
v_i_4584_ = v___x_4591_;
v_b_4586_ = v___x_4589_;
goto _start;
}
else
{
return v_b_4586_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_4593_, lean_object* v_i_4594_, lean_object* v_stop_4595_, lean_object* v_b_4596_){
_start:
{
size_t v_i_boxed_4597_; size_t v_stop_boxed_4598_; lean_object* v_res_4599_; 
v_i_boxed_4597_ = lean_unbox_usize(v_i_4594_);
lean_dec(v_i_4594_);
v_stop_boxed_4598_ = lean_unbox_usize(v_stop_4595_);
lean_dec(v_stop_4595_);
v_res_4599_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_4593_, v_i_boxed_4597_, v_stop_boxed_4598_, v_b_4596_);
lean_dec_ref(v_as_4593_);
return v_res_4599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_4600_, size_t v_i_4601_, size_t v_stop_4602_, lean_object* v_b_4603_){
_start:
{
lean_object* v_a_4606_; uint8_t v___x_4610_; 
v___x_4610_ = lean_usize_dec_eq(v_i_4601_, v_stop_4602_);
if (v___x_4610_ == 0)
{
lean_object* v___x_4611_; lean_object* v_module_4612_; uint8_t v_isPrivate_4613_; uint8_t v_isAll_4614_; uint8_t v_isMeta_4615_; lean_object* v_module_4616_; lean_object* v___x_4617_; 
v___x_4611_ = lean_array_uget_borrowed(v_as_4600_, v_i_4601_);
v_module_4612_ = lean_ctor_get(v___x_4611_, 0);
v_isPrivate_4613_ = lean_ctor_get_uint8(v___x_4611_, sizeof(void*)*1);
v_isAll_4614_ = lean_ctor_get_uint8(v___x_4611_, sizeof(void*)*1 + 1);
v_isMeta_4615_ = lean_ctor_get_uint8(v___x_4611_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_4612_);
v_module_4616_ = l_String_toName(v_module_4612_);
lean_inc(v_module_4616_);
v___x_4617_ = l_Lean_Server_documentUriFromModule_x3f(v_module_4616_);
if (lean_obj_tag(v___x_4617_) == 0)
{
lean_object* v_a_4618_; 
v_a_4618_ = lean_ctor_get(v___x_4617_, 0);
lean_inc(v_a_4618_);
lean_dec_ref_known(v___x_4617_, 1);
if (lean_obj_tag(v_a_4618_) == 1)
{
lean_object* v_val_4619_; uint8_t v___y_4621_; 
v_val_4619_ = lean_ctor_get(v_a_4618_, 0);
lean_inc(v_val_4619_);
lean_dec_ref_known(v_a_4618_, 1);
if (v_isMeta_4615_ == 0)
{
uint8_t v___x_4624_; 
v___x_4624_ = 0;
v___y_4621_ = v___x_4624_;
goto v___jp_4620_;
}
else
{
uint8_t v___x_4625_; 
v___x_4625_ = 1;
v___y_4621_ = v___x_4625_;
goto v___jp_4620_;
}
v___jp_4620_:
{
lean_object* v___x_4622_; lean_object* v___x_4623_; 
v___x_4622_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4622_, 0, v_module_4616_);
lean_ctor_set(v___x_4622_, 1, v_val_4619_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*2, v_isAll_4614_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*2 + 1, v_isPrivate_4613_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*2 + 2, v___y_4621_);
v___x_4623_ = lean_array_push(v_b_4603_, v___x_4622_);
v_a_4606_ = v___x_4623_;
goto v___jp_4605_;
}
}
else
{
lean_dec(v_a_4618_);
lean_dec(v_module_4616_);
v_a_4606_ = v_b_4603_;
goto v___jp_4605_;
}
}
else
{
lean_object* v_a_4626_; lean_object* v___x_4628_; uint8_t v_isShared_4629_; uint8_t v_isSharedCheck_4633_; 
lean_dec(v_module_4616_);
lean_dec_ref(v_b_4603_);
v_a_4626_ = lean_ctor_get(v___x_4617_, 0);
v_isSharedCheck_4633_ = !lean_is_exclusive(v___x_4617_);
if (v_isSharedCheck_4633_ == 0)
{
v___x_4628_ = v___x_4617_;
v_isShared_4629_ = v_isSharedCheck_4633_;
goto v_resetjp_4627_;
}
else
{
lean_inc(v_a_4626_);
lean_dec(v___x_4617_);
v___x_4628_ = lean_box(0);
v_isShared_4629_ = v_isSharedCheck_4633_;
goto v_resetjp_4627_;
}
v_resetjp_4627_:
{
lean_object* v___x_4631_; 
if (v_isShared_4629_ == 0)
{
v___x_4631_ = v___x_4628_;
goto v_reusejp_4630_;
}
else
{
lean_object* v_reuseFailAlloc_4632_; 
v_reuseFailAlloc_4632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4632_, 0, v_a_4626_);
v___x_4631_ = v_reuseFailAlloc_4632_;
goto v_reusejp_4630_;
}
v_reusejp_4630_:
{
return v___x_4631_;
}
}
}
}
else
{
lean_object* v___x_4634_; 
v___x_4634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4634_, 0, v_b_4603_);
return v___x_4634_;
}
v___jp_4605_:
{
size_t v___x_4607_; size_t v___x_4608_; 
v___x_4607_ = ((size_t)1ULL);
v___x_4608_ = lean_usize_add(v_i_4601_, v___x_4607_);
v_i_4601_ = v___x_4608_;
v_b_4603_ = v_a_4606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_4635_, lean_object* v_i_4636_, lean_object* v_stop_4637_, lean_object* v_b_4638_, lean_object* v___y_4639_){
_start:
{
size_t v_i_boxed_4640_; size_t v_stop_boxed_4641_; lean_object* v_res_4642_; 
v_i_boxed_4640_ = lean_unbox_usize(v_i_4636_);
lean_dec(v_i_4636_);
v_stop_boxed_4641_ = lean_unbox_usize(v_stop_4637_);
lean_dec(v_stop_4637_);
v_res_4642_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4635_, v_i_boxed_4640_, v_stop_boxed_4641_, v_b_4638_);
lean_dec_ref(v_as_4635_);
return v_res_4642_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_4643_, lean_object* v_start_4644_, lean_object* v_stop_4645_){
_start:
{
lean_object* v___x_4647_; uint8_t v___x_4648_; 
v___x_4647_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_4648_ = lean_nat_dec_lt(v_start_4644_, v_stop_4645_);
if (v___x_4648_ == 0)
{
lean_object* v___x_4649_; 
v___x_4649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4649_, 0, v___x_4647_);
return v___x_4649_;
}
else
{
lean_object* v___x_4650_; uint8_t v___x_4651_; 
v___x_4650_ = lean_array_get_size(v_as_4643_);
v___x_4651_ = lean_nat_dec_le(v_stop_4645_, v___x_4650_);
if (v___x_4651_ == 0)
{
uint8_t v___x_4652_; 
v___x_4652_ = lean_nat_dec_lt(v_start_4644_, v___x_4650_);
if (v___x_4652_ == 0)
{
lean_object* v___x_4653_; 
v___x_4653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4653_, 0, v___x_4647_);
return v___x_4653_;
}
else
{
size_t v___x_4654_; size_t v___x_4655_; lean_object* v___x_4656_; 
v___x_4654_ = lean_usize_of_nat(v_start_4644_);
v___x_4655_ = lean_usize_of_nat(v___x_4650_);
v___x_4656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4643_, v___x_4654_, v___x_4655_, v___x_4647_);
return v___x_4656_;
}
}
else
{
size_t v___x_4657_; size_t v___x_4658_; lean_object* v___x_4659_; 
v___x_4657_ = lean_usize_of_nat(v_start_4644_);
v___x_4658_ = lean_usize_of_nat(v_stop_4645_);
v___x_4659_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4643_, v___x_4657_, v___x_4658_, v___x_4647_);
return v___x_4659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_4660_, lean_object* v_start_4661_, lean_object* v_stop_4662_, lean_object* v___y_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_4660_, v_start_4661_, v_stop_4662_);
lean_dec(v_stop_4662_);
lean_dec(v_start_4661_);
lean_dec_ref(v_as_4660_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_4665_, lean_object* v_v_4666_, lean_object* v_t_4667_){
_start:
{
if (lean_obj_tag(v_t_4667_) == 0)
{
lean_object* v_size_4668_; lean_object* v_k_4669_; lean_object* v_v_4670_; lean_object* v_l_4671_; lean_object* v_r_4672_; lean_object* v___x_4674_; uint8_t v_isShared_4675_; uint8_t v_isSharedCheck_4952_; 
v_size_4668_ = lean_ctor_get(v_t_4667_, 0);
v_k_4669_ = lean_ctor_get(v_t_4667_, 1);
v_v_4670_ = lean_ctor_get(v_t_4667_, 2);
v_l_4671_ = lean_ctor_get(v_t_4667_, 3);
v_r_4672_ = lean_ctor_get(v_t_4667_, 4);
v_isSharedCheck_4952_ = !lean_is_exclusive(v_t_4667_);
if (v_isSharedCheck_4952_ == 0)
{
v___x_4674_ = v_t_4667_;
v_isShared_4675_ = v_isSharedCheck_4952_;
goto v_resetjp_4673_;
}
else
{
lean_inc(v_r_4672_);
lean_inc(v_l_4671_);
lean_inc(v_v_4670_);
lean_inc(v_k_4669_);
lean_inc(v_size_4668_);
lean_dec(v_t_4667_);
v___x_4674_ = lean_box(0);
v_isShared_4675_ = v_isSharedCheck_4952_;
goto v_resetjp_4673_;
}
v_resetjp_4673_:
{
uint8_t v___x_4676_; 
v___x_4676_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4665_, v_k_4669_);
switch(v___x_4676_)
{
case 0:
{
lean_object* v_impl_4677_; lean_object* v___x_4678_; 
lean_dec(v_size_4668_);
v_impl_4677_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4665_, v_v_4666_, v_l_4671_);
v___x_4678_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4672_) == 0)
{
lean_object* v_size_4679_; lean_object* v_size_4680_; lean_object* v_k_4681_; lean_object* v_v_4682_; lean_object* v_l_4683_; lean_object* v_r_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; uint8_t v___x_4687_; 
v_size_4679_ = lean_ctor_get(v_r_4672_, 0);
v_size_4680_ = lean_ctor_get(v_impl_4677_, 0);
v_k_4681_ = lean_ctor_get(v_impl_4677_, 1);
v_v_4682_ = lean_ctor_get(v_impl_4677_, 2);
v_l_4683_ = lean_ctor_get(v_impl_4677_, 3);
v_r_4684_ = lean_ctor_get(v_impl_4677_, 4);
lean_inc(v_r_4684_);
v___x_4685_ = lean_unsigned_to_nat(3u);
v___x_4686_ = lean_nat_mul(v___x_4685_, v_size_4679_);
v___x_4687_ = lean_nat_dec_lt(v___x_4686_, v_size_4680_);
lean_dec(v___x_4686_);
if (v___x_4687_ == 0)
{
lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4691_; 
lean_dec(v_r_4684_);
v___x_4688_ = lean_nat_add(v___x_4678_, v_size_4680_);
v___x_4689_ = lean_nat_add(v___x_4688_, v_size_4679_);
lean_dec(v___x_4688_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 3, v_impl_4677_);
lean_ctor_set(v___x_4674_, 0, v___x_4689_);
v___x_4691_ = v___x_4674_;
goto v_reusejp_4690_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v___x_4689_);
lean_ctor_set(v_reuseFailAlloc_4692_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4692_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4692_, 3, v_impl_4677_);
lean_ctor_set(v_reuseFailAlloc_4692_, 4, v_r_4672_);
v___x_4691_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4690_;
}
v_reusejp_4690_:
{
return v___x_4691_;
}
}
else
{
lean_object* v___x_4694_; uint8_t v_isShared_4695_; uint8_t v_isSharedCheck_4758_; 
lean_inc(v_l_4683_);
lean_inc(v_v_4682_);
lean_inc(v_k_4681_);
lean_inc(v_size_4680_);
v_isSharedCheck_4758_ = !lean_is_exclusive(v_impl_4677_);
if (v_isSharedCheck_4758_ == 0)
{
lean_object* v_unused_4759_; lean_object* v_unused_4760_; lean_object* v_unused_4761_; lean_object* v_unused_4762_; lean_object* v_unused_4763_; 
v_unused_4759_ = lean_ctor_get(v_impl_4677_, 4);
lean_dec(v_unused_4759_);
v_unused_4760_ = lean_ctor_get(v_impl_4677_, 3);
lean_dec(v_unused_4760_);
v_unused_4761_ = lean_ctor_get(v_impl_4677_, 2);
lean_dec(v_unused_4761_);
v_unused_4762_ = lean_ctor_get(v_impl_4677_, 1);
lean_dec(v_unused_4762_);
v_unused_4763_ = lean_ctor_get(v_impl_4677_, 0);
lean_dec(v_unused_4763_);
v___x_4694_ = v_impl_4677_;
v_isShared_4695_ = v_isSharedCheck_4758_;
goto v_resetjp_4693_;
}
else
{
lean_dec(v_impl_4677_);
v___x_4694_ = lean_box(0);
v_isShared_4695_ = v_isSharedCheck_4758_;
goto v_resetjp_4693_;
}
v_resetjp_4693_:
{
lean_object* v_size_4696_; lean_object* v_size_4697_; lean_object* v_k_4698_; lean_object* v_v_4699_; lean_object* v_l_4700_; lean_object* v_r_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; uint8_t v___x_4704_; 
v_size_4696_ = lean_ctor_get(v_l_4683_, 0);
v_size_4697_ = lean_ctor_get(v_r_4684_, 0);
v_k_4698_ = lean_ctor_get(v_r_4684_, 1);
v_v_4699_ = lean_ctor_get(v_r_4684_, 2);
v_l_4700_ = lean_ctor_get(v_r_4684_, 3);
v_r_4701_ = lean_ctor_get(v_r_4684_, 4);
v___x_4702_ = lean_unsigned_to_nat(2u);
v___x_4703_ = lean_nat_mul(v___x_4702_, v_size_4696_);
v___x_4704_ = lean_nat_dec_lt(v_size_4697_, v___x_4703_);
lean_dec(v___x_4703_);
if (v___x_4704_ == 0)
{
lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4733_; 
lean_inc(v_r_4701_);
lean_inc(v_l_4700_);
lean_inc(v_v_4699_);
lean_inc(v_k_4698_);
v_isSharedCheck_4733_ = !lean_is_exclusive(v_r_4684_);
if (v_isSharedCheck_4733_ == 0)
{
lean_object* v_unused_4734_; lean_object* v_unused_4735_; lean_object* v_unused_4736_; lean_object* v_unused_4737_; lean_object* v_unused_4738_; 
v_unused_4734_ = lean_ctor_get(v_r_4684_, 4);
lean_dec(v_unused_4734_);
v_unused_4735_ = lean_ctor_get(v_r_4684_, 3);
lean_dec(v_unused_4735_);
v_unused_4736_ = lean_ctor_get(v_r_4684_, 2);
lean_dec(v_unused_4736_);
v_unused_4737_ = lean_ctor_get(v_r_4684_, 1);
lean_dec(v_unused_4737_);
v_unused_4738_ = lean_ctor_get(v_r_4684_, 0);
lean_dec(v_unused_4738_);
v___x_4706_ = v_r_4684_;
v_isShared_4707_ = v_isSharedCheck_4733_;
goto v_resetjp_4705_;
}
else
{
lean_dec(v_r_4684_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4733_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___y_4711_; lean_object* v___y_4712_; lean_object* v___y_4713_; lean_object* v___x_4721_; lean_object* v___y_4723_; 
v___x_4708_ = lean_nat_add(v___x_4678_, v_size_4680_);
lean_dec(v_size_4680_);
v___x_4709_ = lean_nat_add(v___x_4708_, v_size_4679_);
lean_dec(v___x_4708_);
v___x_4721_ = lean_nat_add(v___x_4678_, v_size_4696_);
if (lean_obj_tag(v_l_4700_) == 0)
{
lean_object* v_size_4731_; 
v_size_4731_ = lean_ctor_get(v_l_4700_, 0);
lean_inc(v_size_4731_);
v___y_4723_ = v_size_4731_;
goto v___jp_4722_;
}
else
{
lean_object* v___x_4732_; 
v___x_4732_ = lean_unsigned_to_nat(0u);
v___y_4723_ = v___x_4732_;
goto v___jp_4722_;
}
v___jp_4710_:
{
lean_object* v___x_4714_; lean_object* v___x_4716_; 
v___x_4714_ = lean_nat_add(v___y_4712_, v___y_4713_);
lean_dec(v___y_4713_);
lean_dec(v___y_4712_);
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 4, v_r_4672_);
lean_ctor_set(v___x_4706_, 3, v_r_4701_);
lean_ctor_set(v___x_4706_, 2, v_v_4670_);
lean_ctor_set(v___x_4706_, 1, v_k_4669_);
lean_ctor_set(v___x_4706_, 0, v___x_4714_);
v___x_4716_ = v___x_4706_;
goto v_reusejp_4715_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4714_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v_r_4701_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v_r_4672_);
v___x_4716_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4715_;
}
v_reusejp_4715_:
{
lean_object* v___x_4718_; 
if (v_isShared_4695_ == 0)
{
lean_ctor_set(v___x_4694_, 4, v___x_4716_);
lean_ctor_set(v___x_4694_, 3, v___y_4711_);
lean_ctor_set(v___x_4694_, 2, v_v_4699_);
lean_ctor_set(v___x_4694_, 1, v_k_4698_);
lean_ctor_set(v___x_4694_, 0, v___x_4709_);
v___x_4718_ = v___x_4694_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v___x_4709_);
lean_ctor_set(v_reuseFailAlloc_4719_, 1, v_k_4698_);
lean_ctor_set(v_reuseFailAlloc_4719_, 2, v_v_4699_);
lean_ctor_set(v_reuseFailAlloc_4719_, 3, v___y_4711_);
lean_ctor_set(v_reuseFailAlloc_4719_, 4, v___x_4716_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
}
v___jp_4722_:
{
lean_object* v___x_4724_; lean_object* v___x_4726_; 
v___x_4724_ = lean_nat_add(v___x_4721_, v___y_4723_);
lean_dec(v___y_4723_);
lean_dec(v___x_4721_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_l_4700_);
lean_ctor_set(v___x_4674_, 3, v_l_4683_);
lean_ctor_set(v___x_4674_, 2, v_v_4682_);
lean_ctor_set(v___x_4674_, 1, v_k_4681_);
lean_ctor_set(v___x_4674_, 0, v___x_4724_);
v___x_4726_ = v___x_4674_;
goto v_reusejp_4725_;
}
else
{
lean_object* v_reuseFailAlloc_4730_; 
v_reuseFailAlloc_4730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4730_, 0, v___x_4724_);
lean_ctor_set(v_reuseFailAlloc_4730_, 1, v_k_4681_);
lean_ctor_set(v_reuseFailAlloc_4730_, 2, v_v_4682_);
lean_ctor_set(v_reuseFailAlloc_4730_, 3, v_l_4683_);
lean_ctor_set(v_reuseFailAlloc_4730_, 4, v_l_4700_);
v___x_4726_ = v_reuseFailAlloc_4730_;
goto v_reusejp_4725_;
}
v_reusejp_4725_:
{
lean_object* v___x_4727_; 
v___x_4727_ = lean_nat_add(v___x_4678_, v_size_4679_);
if (lean_obj_tag(v_r_4701_) == 0)
{
lean_object* v_size_4728_; 
v_size_4728_ = lean_ctor_get(v_r_4701_, 0);
lean_inc(v_size_4728_);
v___y_4711_ = v___x_4726_;
v___y_4712_ = v___x_4727_;
v___y_4713_ = v_size_4728_;
goto v___jp_4710_;
}
else
{
lean_object* v___x_4729_; 
v___x_4729_ = lean_unsigned_to_nat(0u);
v___y_4711_ = v___x_4726_;
v___y_4712_ = v___x_4727_;
v___y_4713_ = v___x_4729_;
goto v___jp_4710_;
}
}
}
}
}
else
{
lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4744_; 
lean_del_object(v___x_4674_);
v___x_4739_ = lean_nat_add(v___x_4678_, v_size_4680_);
lean_dec(v_size_4680_);
v___x_4740_ = lean_nat_add(v___x_4739_, v_size_4679_);
lean_dec(v___x_4739_);
v___x_4741_ = lean_nat_add(v___x_4678_, v_size_4679_);
v___x_4742_ = lean_nat_add(v___x_4741_, v_size_4697_);
lean_dec(v___x_4741_);
lean_inc_ref(v_r_4672_);
if (v_isShared_4695_ == 0)
{
lean_ctor_set(v___x_4694_, 4, v_r_4672_);
lean_ctor_set(v___x_4694_, 3, v_r_4684_);
lean_ctor_set(v___x_4694_, 2, v_v_4670_);
lean_ctor_set(v___x_4694_, 1, v_k_4669_);
lean_ctor_set(v___x_4694_, 0, v___x_4742_);
v___x_4744_ = v___x_4694_;
goto v_reusejp_4743_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v___x_4742_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4757_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4757_, 3, v_r_4684_);
lean_ctor_set(v_reuseFailAlloc_4757_, 4, v_r_4672_);
v___x_4744_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4743_;
}
v_reusejp_4743_:
{
lean_object* v___x_4746_; uint8_t v_isShared_4747_; uint8_t v_isSharedCheck_4751_; 
v_isSharedCheck_4751_ = !lean_is_exclusive(v_r_4672_);
if (v_isSharedCheck_4751_ == 0)
{
lean_object* v_unused_4752_; lean_object* v_unused_4753_; lean_object* v_unused_4754_; lean_object* v_unused_4755_; lean_object* v_unused_4756_; 
v_unused_4752_ = lean_ctor_get(v_r_4672_, 4);
lean_dec(v_unused_4752_);
v_unused_4753_ = lean_ctor_get(v_r_4672_, 3);
lean_dec(v_unused_4753_);
v_unused_4754_ = lean_ctor_get(v_r_4672_, 2);
lean_dec(v_unused_4754_);
v_unused_4755_ = lean_ctor_get(v_r_4672_, 1);
lean_dec(v_unused_4755_);
v_unused_4756_ = lean_ctor_get(v_r_4672_, 0);
lean_dec(v_unused_4756_);
v___x_4746_ = v_r_4672_;
v_isShared_4747_ = v_isSharedCheck_4751_;
goto v_resetjp_4745_;
}
else
{
lean_dec(v_r_4672_);
v___x_4746_ = lean_box(0);
v_isShared_4747_ = v_isSharedCheck_4751_;
goto v_resetjp_4745_;
}
v_resetjp_4745_:
{
lean_object* v___x_4749_; 
if (v_isShared_4747_ == 0)
{
lean_ctor_set(v___x_4746_, 4, v___x_4744_);
lean_ctor_set(v___x_4746_, 3, v_l_4683_);
lean_ctor_set(v___x_4746_, 2, v_v_4682_);
lean_ctor_set(v___x_4746_, 1, v_k_4681_);
lean_ctor_set(v___x_4746_, 0, v___x_4740_);
v___x_4749_ = v___x_4746_;
goto v_reusejp_4748_;
}
else
{
lean_object* v_reuseFailAlloc_4750_; 
v_reuseFailAlloc_4750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4750_, 0, v___x_4740_);
lean_ctor_set(v_reuseFailAlloc_4750_, 1, v_k_4681_);
lean_ctor_set(v_reuseFailAlloc_4750_, 2, v_v_4682_);
lean_ctor_set(v_reuseFailAlloc_4750_, 3, v_l_4683_);
lean_ctor_set(v_reuseFailAlloc_4750_, 4, v___x_4744_);
v___x_4749_ = v_reuseFailAlloc_4750_;
goto v_reusejp_4748_;
}
v_reusejp_4748_:
{
return v___x_4749_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4764_; 
v_l_4764_ = lean_ctor_get(v_impl_4677_, 3);
if (lean_obj_tag(v_l_4764_) == 0)
{
lean_object* v_r_4765_; lean_object* v_k_4766_; lean_object* v_v_4767_; lean_object* v___x_4769_; uint8_t v_isShared_4770_; uint8_t v_isSharedCheck_4778_; 
lean_inc_ref(v_l_4764_);
v_r_4765_ = lean_ctor_get(v_impl_4677_, 4);
v_k_4766_ = lean_ctor_get(v_impl_4677_, 1);
v_v_4767_ = lean_ctor_get(v_impl_4677_, 2);
v_isSharedCheck_4778_ = !lean_is_exclusive(v_impl_4677_);
if (v_isSharedCheck_4778_ == 0)
{
lean_object* v_unused_4779_; lean_object* v_unused_4780_; 
v_unused_4779_ = lean_ctor_get(v_impl_4677_, 3);
lean_dec(v_unused_4779_);
v_unused_4780_ = lean_ctor_get(v_impl_4677_, 0);
lean_dec(v_unused_4780_);
v___x_4769_ = v_impl_4677_;
v_isShared_4770_ = v_isSharedCheck_4778_;
goto v_resetjp_4768_;
}
else
{
lean_inc(v_r_4765_);
lean_inc(v_v_4767_);
lean_inc(v_k_4766_);
lean_dec(v_impl_4677_);
v___x_4769_ = lean_box(0);
v_isShared_4770_ = v_isSharedCheck_4778_;
goto v_resetjp_4768_;
}
v_resetjp_4768_:
{
lean_object* v___x_4771_; lean_object* v___x_4773_; 
v___x_4771_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4765_);
if (v_isShared_4770_ == 0)
{
lean_ctor_set(v___x_4769_, 3, v_r_4765_);
lean_ctor_set(v___x_4769_, 2, v_v_4670_);
lean_ctor_set(v___x_4769_, 1, v_k_4669_);
lean_ctor_set(v___x_4769_, 0, v___x_4678_);
v___x_4773_ = v___x_4769_;
goto v_reusejp_4772_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4678_);
lean_ctor_set(v_reuseFailAlloc_4777_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4777_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4777_, 3, v_r_4765_);
lean_ctor_set(v_reuseFailAlloc_4777_, 4, v_r_4765_);
v___x_4773_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4772_;
}
v_reusejp_4772_:
{
lean_object* v___x_4775_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v___x_4773_);
lean_ctor_set(v___x_4674_, 3, v_l_4764_);
lean_ctor_set(v___x_4674_, 2, v_v_4767_);
lean_ctor_set(v___x_4674_, 1, v_k_4766_);
lean_ctor_set(v___x_4674_, 0, v___x_4771_);
v___x_4775_ = v___x_4674_;
goto v_reusejp_4774_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v___x_4771_);
lean_ctor_set(v_reuseFailAlloc_4776_, 1, v_k_4766_);
lean_ctor_set(v_reuseFailAlloc_4776_, 2, v_v_4767_);
lean_ctor_set(v_reuseFailAlloc_4776_, 3, v_l_4764_);
lean_ctor_set(v_reuseFailAlloc_4776_, 4, v___x_4773_);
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
lean_object* v_r_4781_; 
v_r_4781_ = lean_ctor_get(v_impl_4677_, 4);
lean_inc(v_r_4781_);
if (lean_obj_tag(v_r_4781_) == 0)
{
lean_object* v_k_4782_; lean_object* v_v_4783_; lean_object* v___x_4785_; uint8_t v_isShared_4786_; uint8_t v_isSharedCheck_4806_; 
lean_inc(v_l_4764_);
v_k_4782_ = lean_ctor_get(v_impl_4677_, 1);
v_v_4783_ = lean_ctor_get(v_impl_4677_, 2);
v_isSharedCheck_4806_ = !lean_is_exclusive(v_impl_4677_);
if (v_isSharedCheck_4806_ == 0)
{
lean_object* v_unused_4807_; lean_object* v_unused_4808_; lean_object* v_unused_4809_; 
v_unused_4807_ = lean_ctor_get(v_impl_4677_, 4);
lean_dec(v_unused_4807_);
v_unused_4808_ = lean_ctor_get(v_impl_4677_, 3);
lean_dec(v_unused_4808_);
v_unused_4809_ = lean_ctor_get(v_impl_4677_, 0);
lean_dec(v_unused_4809_);
v___x_4785_ = v_impl_4677_;
v_isShared_4786_ = v_isSharedCheck_4806_;
goto v_resetjp_4784_;
}
else
{
lean_inc(v_v_4783_);
lean_inc(v_k_4782_);
lean_dec(v_impl_4677_);
v___x_4785_ = lean_box(0);
v_isShared_4786_ = v_isSharedCheck_4806_;
goto v_resetjp_4784_;
}
v_resetjp_4784_:
{
lean_object* v_k_4787_; lean_object* v_v_4788_; lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4802_; 
v_k_4787_ = lean_ctor_get(v_r_4781_, 1);
v_v_4788_ = lean_ctor_get(v_r_4781_, 2);
v_isSharedCheck_4802_ = !lean_is_exclusive(v_r_4781_);
if (v_isSharedCheck_4802_ == 0)
{
lean_object* v_unused_4803_; lean_object* v_unused_4804_; lean_object* v_unused_4805_; 
v_unused_4803_ = lean_ctor_get(v_r_4781_, 4);
lean_dec(v_unused_4803_);
v_unused_4804_ = lean_ctor_get(v_r_4781_, 3);
lean_dec(v_unused_4804_);
v_unused_4805_ = lean_ctor_get(v_r_4781_, 0);
lean_dec(v_unused_4805_);
v___x_4790_ = v_r_4781_;
v_isShared_4791_ = v_isSharedCheck_4802_;
goto v_resetjp_4789_;
}
else
{
lean_inc(v_v_4788_);
lean_inc(v_k_4787_);
lean_dec(v_r_4781_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4802_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
lean_object* v___x_4792_; lean_object* v___x_4794_; 
v___x_4792_ = lean_unsigned_to_nat(3u);
if (v_isShared_4791_ == 0)
{
lean_ctor_set(v___x_4790_, 4, v_l_4764_);
lean_ctor_set(v___x_4790_, 3, v_l_4764_);
lean_ctor_set(v___x_4790_, 2, v_v_4783_);
lean_ctor_set(v___x_4790_, 1, v_k_4782_);
lean_ctor_set(v___x_4790_, 0, v___x_4678_);
v___x_4794_ = v___x_4790_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v___x_4678_);
lean_ctor_set(v_reuseFailAlloc_4801_, 1, v_k_4782_);
lean_ctor_set(v_reuseFailAlloc_4801_, 2, v_v_4783_);
lean_ctor_set(v_reuseFailAlloc_4801_, 3, v_l_4764_);
lean_ctor_set(v_reuseFailAlloc_4801_, 4, v_l_4764_);
v___x_4794_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
lean_object* v___x_4796_; 
if (v_isShared_4786_ == 0)
{
lean_ctor_set(v___x_4785_, 4, v_l_4764_);
lean_ctor_set(v___x_4785_, 2, v_v_4670_);
lean_ctor_set(v___x_4785_, 1, v_k_4669_);
lean_ctor_set(v___x_4785_, 0, v___x_4678_);
v___x_4796_ = v___x_4785_;
goto v_reusejp_4795_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v___x_4678_);
lean_ctor_set(v_reuseFailAlloc_4800_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4800_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4800_, 3, v_l_4764_);
lean_ctor_set(v_reuseFailAlloc_4800_, 4, v_l_4764_);
v___x_4796_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4795_;
}
v_reusejp_4795_:
{
lean_object* v___x_4798_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v___x_4796_);
lean_ctor_set(v___x_4674_, 3, v___x_4794_);
lean_ctor_set(v___x_4674_, 2, v_v_4788_);
lean_ctor_set(v___x_4674_, 1, v_k_4787_);
lean_ctor_set(v___x_4674_, 0, v___x_4792_);
v___x_4798_ = v___x_4674_;
goto v_reusejp_4797_;
}
else
{
lean_object* v_reuseFailAlloc_4799_; 
v_reuseFailAlloc_4799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4799_, 0, v___x_4792_);
lean_ctor_set(v_reuseFailAlloc_4799_, 1, v_k_4787_);
lean_ctor_set(v_reuseFailAlloc_4799_, 2, v_v_4788_);
lean_ctor_set(v_reuseFailAlloc_4799_, 3, v___x_4794_);
lean_ctor_set(v_reuseFailAlloc_4799_, 4, v___x_4796_);
v___x_4798_ = v_reuseFailAlloc_4799_;
goto v_reusejp_4797_;
}
v_reusejp_4797_:
{
return v___x_4798_;
}
}
}
}
}
}
else
{
lean_object* v___x_4810_; lean_object* v___x_4812_; 
v___x_4810_ = lean_unsigned_to_nat(2u);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_r_4781_);
lean_ctor_set(v___x_4674_, 3, v_impl_4677_);
lean_ctor_set(v___x_4674_, 0, v___x_4810_);
v___x_4812_ = v___x_4674_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4813_; 
v_reuseFailAlloc_4813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4813_, 0, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4813_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4813_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4813_, 3, v_impl_4677_);
lean_ctor_set(v_reuseFailAlloc_4813_, 4, v_r_4781_);
v___x_4812_ = v_reuseFailAlloc_4813_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
return v___x_4812_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4815_; 
lean_dec(v_v_4670_);
lean_dec(v_k_4669_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 2, v_v_4666_);
lean_ctor_set(v___x_4674_, 1, v_k_4665_);
v___x_4815_ = v___x_4674_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v_size_4668_);
lean_ctor_set(v_reuseFailAlloc_4816_, 1, v_k_4665_);
lean_ctor_set(v_reuseFailAlloc_4816_, 2, v_v_4666_);
lean_ctor_set(v_reuseFailAlloc_4816_, 3, v_l_4671_);
lean_ctor_set(v_reuseFailAlloc_4816_, 4, v_r_4672_);
v___x_4815_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
return v___x_4815_;
}
}
default: 
{
lean_object* v_impl_4817_; lean_object* v___x_4818_; 
lean_dec(v_size_4668_);
v_impl_4817_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4665_, v_v_4666_, v_r_4672_);
v___x_4818_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4671_) == 0)
{
lean_object* v_size_4819_; lean_object* v_size_4820_; lean_object* v_k_4821_; lean_object* v_v_4822_; lean_object* v_l_4823_; lean_object* v_r_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; uint8_t v___x_4827_; 
v_size_4819_ = lean_ctor_get(v_l_4671_, 0);
v_size_4820_ = lean_ctor_get(v_impl_4817_, 0);
v_k_4821_ = lean_ctor_get(v_impl_4817_, 1);
v_v_4822_ = lean_ctor_get(v_impl_4817_, 2);
v_l_4823_ = lean_ctor_get(v_impl_4817_, 3);
lean_inc(v_l_4823_);
v_r_4824_ = lean_ctor_get(v_impl_4817_, 4);
v___x_4825_ = lean_unsigned_to_nat(3u);
v___x_4826_ = lean_nat_mul(v___x_4825_, v_size_4819_);
v___x_4827_ = lean_nat_dec_lt(v___x_4826_, v_size_4820_);
lean_dec(v___x_4826_);
if (v___x_4827_ == 0)
{
lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4831_; 
lean_dec(v_l_4823_);
v___x_4828_ = lean_nat_add(v___x_4818_, v_size_4819_);
v___x_4829_ = lean_nat_add(v___x_4828_, v_size_4820_);
lean_dec(v___x_4828_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_impl_4817_);
lean_ctor_set(v___x_4674_, 0, v___x_4829_);
v___x_4831_ = v___x_4674_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4832_; 
v_reuseFailAlloc_4832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4832_, 0, v___x_4829_);
lean_ctor_set(v_reuseFailAlloc_4832_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4832_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4832_, 3, v_l_4671_);
lean_ctor_set(v_reuseFailAlloc_4832_, 4, v_impl_4817_);
v___x_4831_ = v_reuseFailAlloc_4832_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
return v___x_4831_;
}
}
else
{
lean_object* v___x_4834_; uint8_t v_isShared_4835_; uint8_t v_isSharedCheck_4896_; 
lean_inc(v_r_4824_);
lean_inc(v_v_4822_);
lean_inc(v_k_4821_);
lean_inc(v_size_4820_);
v_isSharedCheck_4896_ = !lean_is_exclusive(v_impl_4817_);
if (v_isSharedCheck_4896_ == 0)
{
lean_object* v_unused_4897_; lean_object* v_unused_4898_; lean_object* v_unused_4899_; lean_object* v_unused_4900_; lean_object* v_unused_4901_; 
v_unused_4897_ = lean_ctor_get(v_impl_4817_, 4);
lean_dec(v_unused_4897_);
v_unused_4898_ = lean_ctor_get(v_impl_4817_, 3);
lean_dec(v_unused_4898_);
v_unused_4899_ = lean_ctor_get(v_impl_4817_, 2);
lean_dec(v_unused_4899_);
v_unused_4900_ = lean_ctor_get(v_impl_4817_, 1);
lean_dec(v_unused_4900_);
v_unused_4901_ = lean_ctor_get(v_impl_4817_, 0);
lean_dec(v_unused_4901_);
v___x_4834_ = v_impl_4817_;
v_isShared_4835_ = v_isSharedCheck_4896_;
goto v_resetjp_4833_;
}
else
{
lean_dec(v_impl_4817_);
v___x_4834_ = lean_box(0);
v_isShared_4835_ = v_isSharedCheck_4896_;
goto v_resetjp_4833_;
}
v_resetjp_4833_:
{
lean_object* v_size_4836_; lean_object* v_k_4837_; lean_object* v_v_4838_; lean_object* v_l_4839_; lean_object* v_r_4840_; lean_object* v_size_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; uint8_t v___x_4844_; 
v_size_4836_ = lean_ctor_get(v_l_4823_, 0);
v_k_4837_ = lean_ctor_get(v_l_4823_, 1);
v_v_4838_ = lean_ctor_get(v_l_4823_, 2);
v_l_4839_ = lean_ctor_get(v_l_4823_, 3);
v_r_4840_ = lean_ctor_get(v_l_4823_, 4);
v_size_4841_ = lean_ctor_get(v_r_4824_, 0);
v___x_4842_ = lean_unsigned_to_nat(2u);
v___x_4843_ = lean_nat_mul(v___x_4842_, v_size_4841_);
v___x_4844_ = lean_nat_dec_lt(v_size_4836_, v___x_4843_);
lean_dec(v___x_4843_);
if (v___x_4844_ == 0)
{
lean_object* v___x_4846_; uint8_t v_isShared_4847_; uint8_t v_isSharedCheck_4872_; 
lean_inc(v_r_4840_);
lean_inc(v_l_4839_);
lean_inc(v_v_4838_);
lean_inc(v_k_4837_);
v_isSharedCheck_4872_ = !lean_is_exclusive(v_l_4823_);
if (v_isSharedCheck_4872_ == 0)
{
lean_object* v_unused_4873_; lean_object* v_unused_4874_; lean_object* v_unused_4875_; lean_object* v_unused_4876_; lean_object* v_unused_4877_; 
v_unused_4873_ = lean_ctor_get(v_l_4823_, 4);
lean_dec(v_unused_4873_);
v_unused_4874_ = lean_ctor_get(v_l_4823_, 3);
lean_dec(v_unused_4874_);
v_unused_4875_ = lean_ctor_get(v_l_4823_, 2);
lean_dec(v_unused_4875_);
v_unused_4876_ = lean_ctor_get(v_l_4823_, 1);
lean_dec(v_unused_4876_);
v_unused_4877_ = lean_ctor_get(v_l_4823_, 0);
lean_dec(v_unused_4877_);
v___x_4846_ = v_l_4823_;
v_isShared_4847_ = v_isSharedCheck_4872_;
goto v_resetjp_4845_;
}
else
{
lean_dec(v_l_4823_);
v___x_4846_ = lean_box(0);
v_isShared_4847_ = v_isSharedCheck_4872_;
goto v_resetjp_4845_;
}
v_resetjp_4845_:
{
lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; lean_object* v___y_4862_; 
v___x_4848_ = lean_nat_add(v___x_4818_, v_size_4819_);
v___x_4849_ = lean_nat_add(v___x_4848_, v_size_4820_);
lean_dec(v_size_4820_);
if (lean_obj_tag(v_l_4839_) == 0)
{
lean_object* v_size_4870_; 
v_size_4870_ = lean_ctor_get(v_l_4839_, 0);
lean_inc(v_size_4870_);
v___y_4862_ = v_size_4870_;
goto v___jp_4861_;
}
else
{
lean_object* v___x_4871_; 
v___x_4871_ = lean_unsigned_to_nat(0u);
v___y_4862_ = v___x_4871_;
goto v___jp_4861_;
}
v___jp_4850_:
{
lean_object* v___x_4854_; lean_object* v___x_4856_; 
v___x_4854_ = lean_nat_add(v___y_4851_, v___y_4853_);
lean_dec(v___y_4853_);
lean_dec(v___y_4851_);
if (v_isShared_4847_ == 0)
{
lean_ctor_set(v___x_4846_, 4, v_r_4824_);
lean_ctor_set(v___x_4846_, 3, v_r_4840_);
lean_ctor_set(v___x_4846_, 2, v_v_4822_);
lean_ctor_set(v___x_4846_, 1, v_k_4821_);
lean_ctor_set(v___x_4846_, 0, v___x_4854_);
v___x_4856_ = v___x_4846_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4860_; 
v_reuseFailAlloc_4860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4860_, 0, v___x_4854_);
lean_ctor_set(v_reuseFailAlloc_4860_, 1, v_k_4821_);
lean_ctor_set(v_reuseFailAlloc_4860_, 2, v_v_4822_);
lean_ctor_set(v_reuseFailAlloc_4860_, 3, v_r_4840_);
lean_ctor_set(v_reuseFailAlloc_4860_, 4, v_r_4824_);
v___x_4856_ = v_reuseFailAlloc_4860_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
lean_object* v___x_4858_; 
if (v_isShared_4835_ == 0)
{
lean_ctor_set(v___x_4834_, 4, v___x_4856_);
lean_ctor_set(v___x_4834_, 3, v___y_4852_);
lean_ctor_set(v___x_4834_, 2, v_v_4838_);
lean_ctor_set(v___x_4834_, 1, v_k_4837_);
lean_ctor_set(v___x_4834_, 0, v___x_4849_);
v___x_4858_ = v___x_4834_;
goto v_reusejp_4857_;
}
else
{
lean_object* v_reuseFailAlloc_4859_; 
v_reuseFailAlloc_4859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4859_, 0, v___x_4849_);
lean_ctor_set(v_reuseFailAlloc_4859_, 1, v_k_4837_);
lean_ctor_set(v_reuseFailAlloc_4859_, 2, v_v_4838_);
lean_ctor_set(v_reuseFailAlloc_4859_, 3, v___y_4852_);
lean_ctor_set(v_reuseFailAlloc_4859_, 4, v___x_4856_);
v___x_4858_ = v_reuseFailAlloc_4859_;
goto v_reusejp_4857_;
}
v_reusejp_4857_:
{
return v___x_4858_;
}
}
}
v___jp_4861_:
{
lean_object* v___x_4863_; lean_object* v___x_4865_; 
v___x_4863_ = lean_nat_add(v___x_4848_, v___y_4862_);
lean_dec(v___y_4862_);
lean_dec(v___x_4848_);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_l_4839_);
lean_ctor_set(v___x_4674_, 0, v___x_4863_);
v___x_4865_ = v___x_4674_;
goto v_reusejp_4864_;
}
else
{
lean_object* v_reuseFailAlloc_4869_; 
v_reuseFailAlloc_4869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4869_, 0, v___x_4863_);
lean_ctor_set(v_reuseFailAlloc_4869_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4869_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4869_, 3, v_l_4671_);
lean_ctor_set(v_reuseFailAlloc_4869_, 4, v_l_4839_);
v___x_4865_ = v_reuseFailAlloc_4869_;
goto v_reusejp_4864_;
}
v_reusejp_4864_:
{
lean_object* v___x_4866_; 
v___x_4866_ = lean_nat_add(v___x_4818_, v_size_4841_);
if (lean_obj_tag(v_r_4840_) == 0)
{
lean_object* v_size_4867_; 
v_size_4867_ = lean_ctor_get(v_r_4840_, 0);
lean_inc(v_size_4867_);
v___y_4851_ = v___x_4866_;
v___y_4852_ = v___x_4865_;
v___y_4853_ = v_size_4867_;
goto v___jp_4850_;
}
else
{
lean_object* v___x_4868_; 
v___x_4868_ = lean_unsigned_to_nat(0u);
v___y_4851_ = v___x_4866_;
v___y_4852_ = v___x_4865_;
v___y_4853_ = v___x_4868_;
goto v___jp_4850_;
}
}
}
}
}
else
{
lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4882_; 
lean_del_object(v___x_4674_);
v___x_4878_ = lean_nat_add(v___x_4818_, v_size_4819_);
v___x_4879_ = lean_nat_add(v___x_4878_, v_size_4820_);
lean_dec(v_size_4820_);
v___x_4880_ = lean_nat_add(v___x_4878_, v_size_4836_);
lean_dec(v___x_4878_);
lean_inc_ref(v_l_4671_);
if (v_isShared_4835_ == 0)
{
lean_ctor_set(v___x_4834_, 4, v_l_4823_);
lean_ctor_set(v___x_4834_, 3, v_l_4671_);
lean_ctor_set(v___x_4834_, 2, v_v_4670_);
lean_ctor_set(v___x_4834_, 1, v_k_4669_);
lean_ctor_set(v___x_4834_, 0, v___x_4880_);
v___x_4882_ = v___x_4834_;
goto v_reusejp_4881_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v___x_4880_);
lean_ctor_set(v_reuseFailAlloc_4895_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4895_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4895_, 3, v_l_4671_);
lean_ctor_set(v_reuseFailAlloc_4895_, 4, v_l_4823_);
v___x_4882_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4881_;
}
v_reusejp_4881_:
{
lean_object* v___x_4884_; uint8_t v_isShared_4885_; uint8_t v_isSharedCheck_4889_; 
v_isSharedCheck_4889_ = !lean_is_exclusive(v_l_4671_);
if (v_isSharedCheck_4889_ == 0)
{
lean_object* v_unused_4890_; lean_object* v_unused_4891_; lean_object* v_unused_4892_; lean_object* v_unused_4893_; lean_object* v_unused_4894_; 
v_unused_4890_ = lean_ctor_get(v_l_4671_, 4);
lean_dec(v_unused_4890_);
v_unused_4891_ = lean_ctor_get(v_l_4671_, 3);
lean_dec(v_unused_4891_);
v_unused_4892_ = lean_ctor_get(v_l_4671_, 2);
lean_dec(v_unused_4892_);
v_unused_4893_ = lean_ctor_get(v_l_4671_, 1);
lean_dec(v_unused_4893_);
v_unused_4894_ = lean_ctor_get(v_l_4671_, 0);
lean_dec(v_unused_4894_);
v___x_4884_ = v_l_4671_;
v_isShared_4885_ = v_isSharedCheck_4889_;
goto v_resetjp_4883_;
}
else
{
lean_dec(v_l_4671_);
v___x_4884_ = lean_box(0);
v_isShared_4885_ = v_isSharedCheck_4889_;
goto v_resetjp_4883_;
}
v_resetjp_4883_:
{
lean_object* v___x_4887_; 
if (v_isShared_4885_ == 0)
{
lean_ctor_set(v___x_4884_, 4, v_r_4824_);
lean_ctor_set(v___x_4884_, 3, v___x_4882_);
lean_ctor_set(v___x_4884_, 2, v_v_4822_);
lean_ctor_set(v___x_4884_, 1, v_k_4821_);
lean_ctor_set(v___x_4884_, 0, v___x_4879_);
v___x_4887_ = v___x_4884_;
goto v_reusejp_4886_;
}
else
{
lean_object* v_reuseFailAlloc_4888_; 
v_reuseFailAlloc_4888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4888_, 0, v___x_4879_);
lean_ctor_set(v_reuseFailAlloc_4888_, 1, v_k_4821_);
lean_ctor_set(v_reuseFailAlloc_4888_, 2, v_v_4822_);
lean_ctor_set(v_reuseFailAlloc_4888_, 3, v___x_4882_);
lean_ctor_set(v_reuseFailAlloc_4888_, 4, v_r_4824_);
v___x_4887_ = v_reuseFailAlloc_4888_;
goto v_reusejp_4886_;
}
v_reusejp_4886_:
{
return v___x_4887_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4902_; 
v_l_4902_ = lean_ctor_get(v_impl_4817_, 3);
lean_inc(v_l_4902_);
if (lean_obj_tag(v_l_4902_) == 0)
{
lean_object* v_r_4903_; lean_object* v_k_4904_; lean_object* v_v_4905_; lean_object* v___x_4907_; uint8_t v_isShared_4908_; uint8_t v_isSharedCheck_4928_; 
v_r_4903_ = lean_ctor_get(v_impl_4817_, 4);
v_k_4904_ = lean_ctor_get(v_impl_4817_, 1);
v_v_4905_ = lean_ctor_get(v_impl_4817_, 2);
v_isSharedCheck_4928_ = !lean_is_exclusive(v_impl_4817_);
if (v_isSharedCheck_4928_ == 0)
{
lean_object* v_unused_4929_; lean_object* v_unused_4930_; 
v_unused_4929_ = lean_ctor_get(v_impl_4817_, 3);
lean_dec(v_unused_4929_);
v_unused_4930_ = lean_ctor_get(v_impl_4817_, 0);
lean_dec(v_unused_4930_);
v___x_4907_ = v_impl_4817_;
v_isShared_4908_ = v_isSharedCheck_4928_;
goto v_resetjp_4906_;
}
else
{
lean_inc(v_r_4903_);
lean_inc(v_v_4905_);
lean_inc(v_k_4904_);
lean_dec(v_impl_4817_);
v___x_4907_ = lean_box(0);
v_isShared_4908_ = v_isSharedCheck_4928_;
goto v_resetjp_4906_;
}
v_resetjp_4906_:
{
lean_object* v_k_4909_; lean_object* v_v_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4924_; 
v_k_4909_ = lean_ctor_get(v_l_4902_, 1);
v_v_4910_ = lean_ctor_get(v_l_4902_, 2);
v_isSharedCheck_4924_ = !lean_is_exclusive(v_l_4902_);
if (v_isSharedCheck_4924_ == 0)
{
lean_object* v_unused_4925_; lean_object* v_unused_4926_; lean_object* v_unused_4927_; 
v_unused_4925_ = lean_ctor_get(v_l_4902_, 4);
lean_dec(v_unused_4925_);
v_unused_4926_ = lean_ctor_get(v_l_4902_, 3);
lean_dec(v_unused_4926_);
v_unused_4927_ = lean_ctor_get(v_l_4902_, 0);
lean_dec(v_unused_4927_);
v___x_4912_ = v_l_4902_;
v_isShared_4913_ = v_isSharedCheck_4924_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_v_4910_);
lean_inc(v_k_4909_);
lean_dec(v_l_4902_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4924_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
lean_object* v___x_4914_; lean_object* v___x_4916_; 
v___x_4914_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4903_, 2);
if (v_isShared_4913_ == 0)
{
lean_ctor_set(v___x_4912_, 4, v_r_4903_);
lean_ctor_set(v___x_4912_, 3, v_r_4903_);
lean_ctor_set(v___x_4912_, 2, v_v_4670_);
lean_ctor_set(v___x_4912_, 1, v_k_4669_);
lean_ctor_set(v___x_4912_, 0, v___x_4818_);
v___x_4916_ = v___x_4912_;
goto v_reusejp_4915_;
}
else
{
lean_object* v_reuseFailAlloc_4923_; 
v_reuseFailAlloc_4923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4923_, 0, v___x_4818_);
lean_ctor_set(v_reuseFailAlloc_4923_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4923_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4923_, 3, v_r_4903_);
lean_ctor_set(v_reuseFailAlloc_4923_, 4, v_r_4903_);
v___x_4916_ = v_reuseFailAlloc_4923_;
goto v_reusejp_4915_;
}
v_reusejp_4915_:
{
lean_object* v___x_4918_; 
lean_inc(v_r_4903_);
if (v_isShared_4908_ == 0)
{
lean_ctor_set(v___x_4907_, 3, v_r_4903_);
lean_ctor_set(v___x_4907_, 0, v___x_4818_);
v___x_4918_ = v___x_4907_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v___x_4818_);
lean_ctor_set(v_reuseFailAlloc_4922_, 1, v_k_4904_);
lean_ctor_set(v_reuseFailAlloc_4922_, 2, v_v_4905_);
lean_ctor_set(v_reuseFailAlloc_4922_, 3, v_r_4903_);
lean_ctor_set(v_reuseFailAlloc_4922_, 4, v_r_4903_);
v___x_4918_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
lean_object* v___x_4920_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v___x_4918_);
lean_ctor_set(v___x_4674_, 3, v___x_4916_);
lean_ctor_set(v___x_4674_, 2, v_v_4910_);
lean_ctor_set(v___x_4674_, 1, v_k_4909_);
lean_ctor_set(v___x_4674_, 0, v___x_4914_);
v___x_4920_ = v___x_4674_;
goto v_reusejp_4919_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v___x_4914_);
lean_ctor_set(v_reuseFailAlloc_4921_, 1, v_k_4909_);
lean_ctor_set(v_reuseFailAlloc_4921_, 2, v_v_4910_);
lean_ctor_set(v_reuseFailAlloc_4921_, 3, v___x_4916_);
lean_ctor_set(v_reuseFailAlloc_4921_, 4, v___x_4918_);
v___x_4920_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4919_;
}
v_reusejp_4919_:
{
return v___x_4920_;
}
}
}
}
}
}
else
{
lean_object* v_r_4931_; 
v_r_4931_ = lean_ctor_get(v_impl_4817_, 4);
lean_inc(v_r_4931_);
if (lean_obj_tag(v_r_4931_) == 0)
{
lean_object* v_k_4932_; lean_object* v_v_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4944_; 
v_k_4932_ = lean_ctor_get(v_impl_4817_, 1);
v_v_4933_ = lean_ctor_get(v_impl_4817_, 2);
v_isSharedCheck_4944_ = !lean_is_exclusive(v_impl_4817_);
if (v_isSharedCheck_4944_ == 0)
{
lean_object* v_unused_4945_; lean_object* v_unused_4946_; lean_object* v_unused_4947_; 
v_unused_4945_ = lean_ctor_get(v_impl_4817_, 4);
lean_dec(v_unused_4945_);
v_unused_4946_ = lean_ctor_get(v_impl_4817_, 3);
lean_dec(v_unused_4946_);
v_unused_4947_ = lean_ctor_get(v_impl_4817_, 0);
lean_dec(v_unused_4947_);
v___x_4935_ = v_impl_4817_;
v_isShared_4936_ = v_isSharedCheck_4944_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_v_4933_);
lean_inc(v_k_4932_);
lean_dec(v_impl_4817_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4944_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v___x_4937_; lean_object* v___x_4939_; 
v___x_4937_ = lean_unsigned_to_nat(3u);
if (v_isShared_4936_ == 0)
{
lean_ctor_set(v___x_4935_, 4, v_l_4902_);
lean_ctor_set(v___x_4935_, 2, v_v_4670_);
lean_ctor_set(v___x_4935_, 1, v_k_4669_);
lean_ctor_set(v___x_4935_, 0, v___x_4818_);
v___x_4939_ = v___x_4935_;
goto v_reusejp_4938_;
}
else
{
lean_object* v_reuseFailAlloc_4943_; 
v_reuseFailAlloc_4943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4943_, 0, v___x_4818_);
lean_ctor_set(v_reuseFailAlloc_4943_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4943_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4943_, 3, v_l_4902_);
lean_ctor_set(v_reuseFailAlloc_4943_, 4, v_l_4902_);
v___x_4939_ = v_reuseFailAlloc_4943_;
goto v_reusejp_4938_;
}
v_reusejp_4938_:
{
lean_object* v___x_4941_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_r_4931_);
lean_ctor_set(v___x_4674_, 3, v___x_4939_);
lean_ctor_set(v___x_4674_, 2, v_v_4933_);
lean_ctor_set(v___x_4674_, 1, v_k_4932_);
lean_ctor_set(v___x_4674_, 0, v___x_4937_);
v___x_4941_ = v___x_4674_;
goto v_reusejp_4940_;
}
else
{
lean_object* v_reuseFailAlloc_4942_; 
v_reuseFailAlloc_4942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4942_, 0, v___x_4937_);
lean_ctor_set(v_reuseFailAlloc_4942_, 1, v_k_4932_);
lean_ctor_set(v_reuseFailAlloc_4942_, 2, v_v_4933_);
lean_ctor_set(v_reuseFailAlloc_4942_, 3, v___x_4939_);
lean_ctor_set(v_reuseFailAlloc_4942_, 4, v_r_4931_);
v___x_4941_ = v_reuseFailAlloc_4942_;
goto v_reusejp_4940_;
}
v_reusejp_4940_:
{
return v___x_4941_;
}
}
}
}
else
{
lean_object* v___x_4948_; lean_object* v___x_4950_; 
v___x_4948_ = lean_unsigned_to_nat(2u);
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v_impl_4817_);
lean_ctor_set(v___x_4674_, 3, v_r_4931_);
lean_ctor_set(v___x_4674_, 0, v___x_4948_);
v___x_4950_ = v___x_4674_;
goto v_reusejp_4949_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v___x_4948_);
lean_ctor_set(v_reuseFailAlloc_4951_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4951_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4951_, 3, v_r_4931_);
lean_ctor_set(v_reuseFailAlloc_4951_, 4, v_impl_4817_);
v___x_4950_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4949_;
}
v_reusejp_4949_:
{
return v___x_4950_;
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
lean_object* v___x_4953_; lean_object* v___x_4954_; 
v___x_4953_ = lean_unsigned_to_nat(1u);
v___x_4954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
lean_ctor_set(v___x_4954_, 1, v_k_4665_);
lean_ctor_set(v___x_4954_, 2, v_v_4666_);
lean_ctor_set(v___x_4954_, 3, v_t_4667_);
lean_ctor_set(v___x_4954_, 4, v_t_4667_);
return v___x_4954_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_4955_, size_t v_sz_4956_, size_t v_i_4957_, lean_object* v_b_4958_){
_start:
{
uint8_t v___x_4959_; 
v___x_4959_ = lean_usize_dec_lt(v_i_4957_, v_sz_4956_);
if (v___x_4959_ == 0)
{
return v_b_4958_;
}
else
{
lean_object* v_a_4960_; lean_object* v_fst_4961_; lean_object* v_snd_4962_; lean_object* v_r_4963_; size_t v___x_4964_; size_t v___x_4965_; 
v_a_4960_ = lean_array_uget_borrowed(v_as_4955_, v_i_4957_);
v_fst_4961_ = lean_ctor_get(v_a_4960_, 0);
v_snd_4962_ = lean_ctor_get(v_a_4960_, 1);
lean_inc(v_snd_4962_);
lean_inc(v_fst_4961_);
v_r_4963_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_4961_, v_snd_4962_, v_b_4958_);
v___x_4964_ = ((size_t)1ULL);
v___x_4965_ = lean_usize_add(v_i_4957_, v___x_4964_);
v_i_4957_ = v___x_4965_;
v_b_4958_ = v_r_4963_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_4967_, lean_object* v_sz_4968_, lean_object* v_i_4969_, lean_object* v_b_4970_){
_start:
{
size_t v_sz_boxed_4971_; size_t v_i_boxed_4972_; lean_object* v_res_4973_; 
v_sz_boxed_4971_ = lean_unbox_usize(v_sz_4968_);
lean_dec(v_sz_4968_);
v_i_boxed_4972_ = lean_unbox_usize(v_i_4969_);
lean_dec(v_i_4969_);
v_res_4973_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_4967_, v_sz_boxed_4971_, v_i_boxed_4972_, v_b_4970_);
lean_dec_ref(v_as_4967_);
return v_res_4973_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_4976_, lean_object* v_x_4977_){
_start:
{
lean_object* v___y_4979_; 
if (lean_obj_tag(v_x_4977_) == 0)
{
lean_object* v___x_4982_; 
v___x_4982_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_4979_ = v___x_4982_;
goto v___jp_4978_;
}
else
{
lean_object* v_val_4983_; 
v_val_4983_ = lean_ctor_get(v_x_4977_, 0);
lean_inc(v_val_4983_);
lean_dec_ref_known(v_x_4977_, 1);
v___y_4979_ = v_val_4983_;
goto v___jp_4978_;
}
v___jp_4978_:
{
lean_object* v___x_4980_; lean_object* v___x_4981_; 
v___x_4980_ = lean_array_push(v___y_4979_, v_a_4976_);
v___x_4981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4981_, 0, v___x_4980_);
return v___x_4981_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_4984_, lean_object* v_a_4985_, lean_object* v_x_4986_){
_start:
{
if (lean_obj_tag(v_x_4986_) == 0)
{
lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v_val_4989_; lean_object* v___x_4990_; 
v___x_4987_ = lean_box(0);
v___x_4988_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4984_, v___x_4987_);
v_val_4989_ = lean_ctor_get(v___x_4988_, 0);
lean_inc(v_val_4989_);
lean_dec(v___x_4988_);
v___x_4990_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4990_, 0, v_a_4985_);
lean_ctor_set(v___x_4990_, 1, v_val_4989_);
lean_ctor_set(v___x_4990_, 2, v_x_4986_);
return v___x_4990_;
}
else
{
lean_object* v_key_4991_; lean_object* v_value_4992_; lean_object* v_tail_4993_; lean_object* v___x_4995_; uint8_t v_isShared_4996_; uint8_t v_isSharedCheck_5008_; 
v_key_4991_ = lean_ctor_get(v_x_4986_, 0);
v_value_4992_ = lean_ctor_get(v_x_4986_, 1);
v_tail_4993_ = lean_ctor_get(v_x_4986_, 2);
v_isSharedCheck_5008_ = !lean_is_exclusive(v_x_4986_);
if (v_isSharedCheck_5008_ == 0)
{
v___x_4995_ = v_x_4986_;
v_isShared_4996_ = v_isSharedCheck_5008_;
goto v_resetjp_4994_;
}
else
{
lean_inc(v_tail_4993_);
lean_inc(v_value_4992_);
lean_inc(v_key_4991_);
lean_dec(v_x_4986_);
v___x_4995_ = lean_box(0);
v_isShared_4996_ = v_isSharedCheck_5008_;
goto v_resetjp_4994_;
}
v_resetjp_4994_:
{
uint8_t v___x_4997_; 
v___x_4997_ = lean_name_eq(v_key_4991_, v_a_4985_);
if (v___x_4997_ == 0)
{
lean_object* v_tail_4998_; lean_object* v___x_5000_; 
v_tail_4998_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4984_, v_a_4985_, v_tail_4993_);
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 2, v_tail_4998_);
v___x_5000_ = v___x_4995_;
goto v_reusejp_4999_;
}
else
{
lean_object* v_reuseFailAlloc_5001_; 
v_reuseFailAlloc_5001_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5001_, 0, v_key_4991_);
lean_ctor_set(v_reuseFailAlloc_5001_, 1, v_value_4992_);
lean_ctor_set(v_reuseFailAlloc_5001_, 2, v_tail_4998_);
v___x_5000_ = v_reuseFailAlloc_5001_;
goto v_reusejp_4999_;
}
v_reusejp_4999_:
{
return v___x_5000_;
}
}
else
{
lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v_val_5004_; lean_object* v___x_5006_; 
lean_dec(v_key_4991_);
v___x_5002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5002_, 0, v_value_4992_);
v___x_5003_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4984_, v___x_5002_);
v_val_5004_ = lean_ctor_get(v___x_5003_, 0);
lean_inc(v_val_5004_);
lean_dec(v___x_5003_);
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 1, v_val_5004_);
lean_ctor_set(v___x_4995_, 0, v_a_4985_);
v___x_5006_ = v___x_4995_;
goto v_reusejp_5005_;
}
else
{
lean_object* v_reuseFailAlloc_5007_; 
v_reuseFailAlloc_5007_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5007_, 0, v_a_4985_);
lean_ctor_set(v_reuseFailAlloc_5007_, 1, v_val_5004_);
lean_ctor_set(v_reuseFailAlloc_5007_, 2, v_tail_4993_);
v___x_5006_ = v_reuseFailAlloc_5007_;
goto v_reusejp_5005_;
}
v_reusejp_5005_:
{
return v___x_5006_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_5009_, lean_object* v_x_5010_){
_start:
{
if (lean_obj_tag(v_x_5010_) == 0)
{
return v_x_5009_;
}
else
{
lean_object* v_key_5011_; lean_object* v_value_5012_; lean_object* v_tail_5013_; lean_object* v___x_5015_; uint8_t v_isShared_5016_; uint8_t v_isSharedCheck_5039_; 
v_key_5011_ = lean_ctor_get(v_x_5010_, 0);
v_value_5012_ = lean_ctor_get(v_x_5010_, 1);
v_tail_5013_ = lean_ctor_get(v_x_5010_, 2);
v_isSharedCheck_5039_ = !lean_is_exclusive(v_x_5010_);
if (v_isSharedCheck_5039_ == 0)
{
v___x_5015_ = v_x_5010_;
v_isShared_5016_ = v_isSharedCheck_5039_;
goto v_resetjp_5014_;
}
else
{
lean_inc(v_tail_5013_);
lean_inc(v_value_5012_);
lean_inc(v_key_5011_);
lean_dec(v_x_5010_);
v___x_5015_ = lean_box(0);
v_isShared_5016_ = v_isSharedCheck_5039_;
goto v_resetjp_5014_;
}
v_resetjp_5014_:
{
lean_object* v___x_5017_; uint64_t v___y_5019_; 
v___x_5017_ = lean_array_get_size(v_x_5009_);
if (lean_obj_tag(v_key_5011_) == 0)
{
uint64_t v___x_5037_; 
v___x_5037_ = 1723ULL;
v___y_5019_ = v___x_5037_;
goto v___jp_5018_;
}
else
{
uint64_t v_hash_5038_; 
v_hash_5038_ = lean_ctor_get_uint64(v_key_5011_, sizeof(void*)*2);
v___y_5019_ = v_hash_5038_;
goto v___jp_5018_;
}
v___jp_5018_:
{
uint64_t v___x_5020_; uint64_t v___x_5021_; uint64_t v_fold_5022_; uint64_t v___x_5023_; uint64_t v___x_5024_; uint64_t v___x_5025_; size_t v___x_5026_; size_t v___x_5027_; size_t v___x_5028_; size_t v___x_5029_; size_t v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5033_; 
v___x_5020_ = 32ULL;
v___x_5021_ = lean_uint64_shift_right(v___y_5019_, v___x_5020_);
v_fold_5022_ = lean_uint64_xor(v___y_5019_, v___x_5021_);
v___x_5023_ = 16ULL;
v___x_5024_ = lean_uint64_shift_right(v_fold_5022_, v___x_5023_);
v___x_5025_ = lean_uint64_xor(v_fold_5022_, v___x_5024_);
v___x_5026_ = lean_uint64_to_usize(v___x_5025_);
v___x_5027_ = lean_usize_of_nat(v___x_5017_);
v___x_5028_ = ((size_t)1ULL);
v___x_5029_ = lean_usize_sub(v___x_5027_, v___x_5028_);
v___x_5030_ = lean_usize_land(v___x_5026_, v___x_5029_);
v___x_5031_ = lean_array_uget_borrowed(v_x_5009_, v___x_5030_);
lean_inc(v___x_5031_);
if (v_isShared_5016_ == 0)
{
lean_ctor_set(v___x_5015_, 2, v___x_5031_);
v___x_5033_ = v___x_5015_;
goto v_reusejp_5032_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v_key_5011_);
lean_ctor_set(v_reuseFailAlloc_5036_, 1, v_value_5012_);
lean_ctor_set(v_reuseFailAlloc_5036_, 2, v___x_5031_);
v___x_5033_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5032_;
}
v_reusejp_5032_:
{
lean_object* v___x_5034_; 
v___x_5034_ = lean_array_uset(v_x_5009_, v___x_5030_, v___x_5033_);
v_x_5009_ = v___x_5034_;
v_x_5010_ = v_tail_5013_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_5040_, lean_object* v_source_5041_, lean_object* v_target_5042_){
_start:
{
lean_object* v___x_5043_; uint8_t v___x_5044_; 
v___x_5043_ = lean_array_get_size(v_source_5041_);
v___x_5044_ = lean_nat_dec_lt(v_i_5040_, v___x_5043_);
if (v___x_5044_ == 0)
{
lean_dec_ref(v_source_5041_);
lean_dec(v_i_5040_);
return v_target_5042_;
}
else
{
lean_object* v_es_5045_; lean_object* v___x_5046_; lean_object* v_source_5047_; lean_object* v_target_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
v_es_5045_ = lean_array_fget(v_source_5041_, v_i_5040_);
v___x_5046_ = lean_box(0);
v_source_5047_ = lean_array_fset(v_source_5041_, v_i_5040_, v___x_5046_);
v_target_5048_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_5042_, v_es_5045_);
v___x_5049_ = lean_unsigned_to_nat(1u);
v___x_5050_ = lean_nat_add(v_i_5040_, v___x_5049_);
lean_dec(v_i_5040_);
v_i_5040_ = v___x_5050_;
v_source_5041_ = v_source_5047_;
v_target_5042_ = v_target_5048_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_5052_){
_start:
{
lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v_nbuckets_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; 
v___x_5053_ = lean_array_get_size(v_data_5052_);
v___x_5054_ = lean_unsigned_to_nat(2u);
v_nbuckets_5055_ = lean_nat_mul(v___x_5053_, v___x_5054_);
v___x_5056_ = lean_unsigned_to_nat(0u);
v___x_5057_ = lean_box(0);
v___x_5058_ = lean_mk_array(v_nbuckets_5055_, v___x_5057_);
v___x_5059_ = lean_array_propagate_mark(v_data_5052_, v___x_5058_);
v___x_5060_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_5056_, v_data_5052_, v___x_5059_);
return v___x_5060_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_5061_, lean_object* v_x_5062_){
_start:
{
if (lean_obj_tag(v_x_5062_) == 0)
{
uint8_t v___x_5063_; 
v___x_5063_ = 0;
return v___x_5063_;
}
else
{
lean_object* v_key_5064_; lean_object* v_tail_5065_; uint8_t v___x_5066_; 
v_key_5064_ = lean_ctor_get(v_x_5062_, 0);
v_tail_5065_ = lean_ctor_get(v_x_5062_, 2);
v___x_5066_ = lean_name_eq(v_key_5064_, v_a_5061_);
if (v___x_5066_ == 0)
{
v_x_5062_ = v_tail_5065_;
goto _start;
}
else
{
return v___x_5066_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_5068_, lean_object* v_x_5069_){
_start:
{
uint8_t v_res_5070_; lean_object* v_r_5071_; 
v_res_5070_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5068_, v_x_5069_);
lean_dec(v_x_5069_);
lean_dec(v_a_5068_);
v_r_5071_ = lean_box(v_res_5070_);
return v_r_5071_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_5072_, lean_object* v_m_5073_, lean_object* v_a_5074_){
_start:
{
size_t v___y_5076_; lean_object* v___y_5077_; lean_object* v___y_5078_; lean_object* v___y_5079_; lean_object* v_size_5082_; lean_object* v_buckets_5083_; lean_object* v___x_5085_; uint8_t v_isShared_5086_; uint8_t v_isSharedCheck_5130_; 
v_size_5082_ = lean_ctor_get(v_m_5073_, 0);
v_buckets_5083_ = lean_ctor_get(v_m_5073_, 1);
v_isSharedCheck_5130_ = !lean_is_exclusive(v_m_5073_);
if (v_isSharedCheck_5130_ == 0)
{
v___x_5085_ = v_m_5073_;
v_isShared_5086_ = v_isSharedCheck_5130_;
goto v_resetjp_5084_;
}
else
{
lean_inc(v_buckets_5083_);
lean_inc(v_size_5082_);
lean_dec(v_m_5073_);
v___x_5085_ = lean_box(0);
v_isShared_5086_ = v_isSharedCheck_5130_;
goto v_resetjp_5084_;
}
v___jp_5075_:
{
lean_object* v___x_5080_; lean_object* v___x_5081_; 
v___x_5080_ = lean_array_uset(v___y_5078_, v___y_5076_, v___y_5077_);
v___x_5081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5081_, 0, v___y_5079_);
lean_ctor_set(v___x_5081_, 1, v___x_5080_);
return v___x_5081_;
}
v_resetjp_5084_:
{
lean_object* v___x_5087_; uint64_t v___y_5089_; 
v___x_5087_ = lean_array_get_size(v_buckets_5083_);
if (lean_obj_tag(v_a_5074_) == 0)
{
uint64_t v___x_5128_; 
v___x_5128_ = 1723ULL;
v___y_5089_ = v___x_5128_;
goto v___jp_5088_;
}
else
{
uint64_t v_hash_5129_; 
v_hash_5129_ = lean_ctor_get_uint64(v_a_5074_, sizeof(void*)*2);
v___y_5089_ = v_hash_5129_;
goto v___jp_5088_;
}
v___jp_5088_:
{
uint64_t v___x_5090_; uint64_t v___x_5091_; uint64_t v_fold_5092_; uint64_t v___x_5093_; uint64_t v___x_5094_; uint64_t v___x_5095_; size_t v___x_5096_; size_t v___x_5097_; size_t v___x_5098_; size_t v___x_5099_; size_t v___x_5100_; lean_object* v_bkt_5101_; uint8_t v___x_5102_; 
v___x_5090_ = 32ULL;
v___x_5091_ = lean_uint64_shift_right(v___y_5089_, v___x_5090_);
v_fold_5092_ = lean_uint64_xor(v___y_5089_, v___x_5091_);
v___x_5093_ = 16ULL;
v___x_5094_ = lean_uint64_shift_right(v_fold_5092_, v___x_5093_);
v___x_5095_ = lean_uint64_xor(v_fold_5092_, v___x_5094_);
v___x_5096_ = lean_uint64_to_usize(v___x_5095_);
v___x_5097_ = lean_usize_of_nat(v___x_5087_);
v___x_5098_ = ((size_t)1ULL);
v___x_5099_ = lean_usize_sub(v___x_5097_, v___x_5098_);
v___x_5100_ = lean_usize_land(v___x_5096_, v___x_5099_);
v_bkt_5101_ = lean_array_uget_borrowed(v_buckets_5083_, v___x_5100_);
v___x_5102_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5074_, v_bkt_5101_);
if (v___x_5102_ == 0)
{
lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v_size_x27_5106_; lean_object* v___x_5107_; lean_object* v_buckets_x27_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; uint8_t v___x_5114_; 
v___x_5103_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_5104_ = lean_array_push(v___x_5103_, v_a_5072_);
v___x_5105_ = lean_unsigned_to_nat(1u);
v_size_x27_5106_ = lean_nat_add(v_size_5082_, v___x_5105_);
lean_dec(v_size_5082_);
lean_inc(v_bkt_5101_);
v___x_5107_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5107_, 0, v_a_5074_);
lean_ctor_set(v___x_5107_, 1, v___x_5104_);
lean_ctor_set(v___x_5107_, 2, v_bkt_5101_);
v_buckets_x27_5108_ = lean_array_uset(v_buckets_5083_, v___x_5100_, v___x_5107_);
v___x_5109_ = lean_unsigned_to_nat(4u);
v___x_5110_ = lean_nat_mul(v_size_x27_5106_, v___x_5109_);
v___x_5111_ = lean_unsigned_to_nat(3u);
v___x_5112_ = lean_nat_div(v___x_5110_, v___x_5111_);
lean_dec(v___x_5110_);
v___x_5113_ = lean_array_get_size(v_buckets_x27_5108_);
v___x_5114_ = lean_nat_dec_le(v___x_5112_, v___x_5113_);
lean_dec(v___x_5112_);
if (v___x_5114_ == 0)
{
lean_object* v_val_5115_; lean_object* v___x_5117_; 
v_val_5115_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_5108_);
if (v_isShared_5086_ == 0)
{
lean_ctor_set(v___x_5085_, 1, v_val_5115_);
lean_ctor_set(v___x_5085_, 0, v_size_x27_5106_);
v___x_5117_ = v___x_5085_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_size_x27_5106_);
lean_ctor_set(v_reuseFailAlloc_5118_, 1, v_val_5115_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
return v___x_5117_;
}
}
else
{
lean_object* v___x_5120_; 
if (v_isShared_5086_ == 0)
{
lean_ctor_set(v___x_5085_, 1, v_buckets_x27_5108_);
lean_ctor_set(v___x_5085_, 0, v_size_x27_5106_);
v___x_5120_ = v___x_5085_;
goto v_reusejp_5119_;
}
else
{
lean_object* v_reuseFailAlloc_5121_; 
v_reuseFailAlloc_5121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5121_, 0, v_size_x27_5106_);
lean_ctor_set(v_reuseFailAlloc_5121_, 1, v_buckets_x27_5108_);
v___x_5120_ = v_reuseFailAlloc_5121_;
goto v_reusejp_5119_;
}
v_reusejp_5119_:
{
return v___x_5120_;
}
}
}
else
{
lean_object* v___x_5122_; lean_object* v_buckets_x27_5123_; lean_object* v_bkt_x27_5124_; uint8_t v___x_5125_; 
lean_inc(v_bkt_5101_);
lean_del_object(v___x_5085_);
v___x_5122_ = lean_box(0);
v_buckets_x27_5123_ = lean_array_uset(v_buckets_5083_, v___x_5100_, v___x_5122_);
lean_inc(v_a_5074_);
v_bkt_x27_5124_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5072_, v_a_5074_, v_bkt_5101_);
v___x_5125_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5074_, v_bkt_x27_5124_);
lean_dec(v_a_5074_);
if (v___x_5125_ == 0)
{
lean_object* v___x_5126_; lean_object* v___x_5127_; 
v___x_5126_ = lean_unsigned_to_nat(1u);
v___x_5127_ = lean_nat_sub(v_size_5082_, v___x_5126_);
lean_dec(v_size_5082_);
v___y_5076_ = v___x_5100_;
v___y_5077_ = v_bkt_x27_5124_;
v___y_5078_ = v_buckets_x27_5123_;
v___y_5079_ = v___x_5127_;
goto v___jp_5075_;
}
else
{
v___y_5076_ = v___x_5100_;
v___y_5077_ = v_bkt_x27_5124_;
v___y_5078_ = v_buckets_x27_5123_;
v___y_5079_ = v_size_5082_;
goto v___jp_5075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_5131_, lean_object* v_as_5132_, size_t v_sz_5133_, size_t v_i_5134_, lean_object* v_b_5135_){
_start:
{
uint8_t v___x_5136_; 
v___x_5136_ = lean_usize_dec_lt(v_i_5134_, v_sz_5133_);
if (v___x_5136_ == 0)
{
lean_dec_ref(v_key_5131_);
return v_b_5135_;
}
else
{
lean_object* v_a_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; size_t v___x_5140_; size_t v___x_5141_; 
v_a_5137_ = lean_array_uget_borrowed(v_as_5132_, v_i_5134_);
lean_inc_ref(v_key_5131_);
lean_inc_n(v_a_5137_, 2);
v___x_5138_ = lean_apply_1(v_key_5131_, v_a_5137_);
v___x_5139_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5137_, v_b_5135_, v___x_5138_);
v___x_5140_ = ((size_t)1ULL);
v___x_5141_ = lean_usize_add(v_i_5134_, v___x_5140_);
v_i_5134_ = v___x_5141_;
v_b_5135_ = v___x_5139_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_5143_, lean_object* v_as_5144_, lean_object* v_sz_5145_, lean_object* v_i_5146_, lean_object* v_b_5147_){
_start:
{
size_t v_sz_boxed_5148_; size_t v_i_boxed_5149_; lean_object* v_res_5150_; 
v_sz_boxed_5148_ = lean_unbox_usize(v_sz_5145_);
lean_dec(v_sz_5145_);
v_i_boxed_5149_ = lean_unbox_usize(v_i_5146_);
lean_dec(v_i_5146_);
v_res_5150_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5143_, v_as_5144_, v_sz_boxed_5148_, v_i_boxed_5149_, v_b_5147_);
lean_dec_ref(v_as_5144_);
return v_res_5150_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; 
v___x_5151_ = lean_box(0);
v___x_5152_ = lean_unsigned_to_nat(16u);
v___x_5153_ = lean_mk_array(v___x_5152_, v___x_5151_);
return v___x_5153_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_5154_; lean_object* v___x_5155_; lean_object* v_groups_5156_; 
v___x_5154_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_5155_ = lean_unsigned_to_nat(0u);
v_groups_5156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5156_, 0, v___x_5155_);
lean_ctor_set(v_groups_5156_, 1, v___x_5154_);
return v_groups_5156_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_5157_, lean_object* v_xs_5158_){
_start:
{
lean_object* v_groups_5159_; size_t v_sz_5160_; size_t v___x_5161_; lean_object* v___x_5162_; 
v_groups_5159_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_5160_ = lean_array_size(v_xs_5158_);
v___x_5161_ = ((size_t)0ULL);
v___x_5162_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5157_, v_xs_5158_, v_sz_5160_, v___x_5161_, v_groups_5159_);
return v___x_5162_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_5163_, lean_object* v_xs_5164_){
_start:
{
lean_object* v_res_5165_; 
v_res_5165_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5163_, v_xs_5164_);
lean_dec_ref(v_xs_5164_);
return v_res_5165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_5167_){
_start:
{
lean_object* v___f_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; 
v___f_5169_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_5170_ = lean_unsigned_to_nat(0u);
v___x_5171_ = lean_array_get_size(v_infos_5167_);
v___x_5172_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_5167_, v___x_5170_, v___x_5171_);
if (lean_obj_tag(v___x_5172_) == 0)
{
lean_object* v_a_5173_; lean_object* v___x_5175_; uint8_t v_isShared_5176_; uint8_t v_isSharedCheck_5196_; 
v_a_5173_ = lean_ctor_get(v___x_5172_, 0);
v_isSharedCheck_5196_ = !lean_is_exclusive(v___x_5172_);
if (v_isSharedCheck_5196_ == 0)
{
v___x_5175_ = v___x_5172_;
v_isShared_5176_ = v_isSharedCheck_5196_;
goto v_resetjp_5174_;
}
else
{
lean_inc(v_a_5173_);
lean_dec(v___x_5172_);
v___x_5175_ = lean_box(0);
v_isShared_5176_ = v_isSharedCheck_5196_;
goto v_resetjp_5174_;
}
v_resetjp_5174_:
{
lean_object* v___y_5178_; lean_object* v___x_5187_; lean_object* v_size_5188_; lean_object* v_buckets_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; uint8_t v___x_5192_; 
v___x_5187_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_5169_, v_a_5173_);
v_size_5188_ = lean_ctor_get(v___x_5187_, 0);
lean_inc(v_size_5188_);
v_buckets_5189_ = lean_ctor_get(v___x_5187_, 1);
lean_inc_ref(v_buckets_5189_);
lean_dec_ref(v___x_5187_);
v___x_5190_ = lean_mk_empty_array_with_capacity(v_size_5188_);
lean_dec(v_size_5188_);
v___x_5191_ = lean_array_get_size(v_buckets_5189_);
v___x_5192_ = lean_nat_dec_lt(v___x_5170_, v___x_5191_);
if (v___x_5192_ == 0)
{
lean_dec_ref(v_buckets_5189_);
v___y_5178_ = v___x_5190_;
goto v___jp_5177_;
}
else
{
size_t v___x_5193_; size_t v___x_5194_; lean_object* v___x_5195_; 
v___x_5193_ = ((size_t)0ULL);
v___x_5194_ = lean_usize_of_nat(v___x_5191_);
v___x_5195_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_5189_, v___x_5193_, v___x_5194_, v___x_5190_);
lean_dec_ref(v_buckets_5189_);
v___y_5178_ = v___x_5195_;
goto v___jp_5177_;
}
v___jp_5177_:
{
lean_object* v_r_5179_; size_t v_sz_5180_; size_t v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5185_; 
v_r_5179_ = lean_box(1);
v_sz_5180_ = lean_array_size(v___y_5178_);
v___x_5181_ = ((size_t)0ULL);
v___x_5182_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_5178_, v_sz_5180_, v___x_5181_, v_r_5179_);
lean_dec_ref(v___y_5178_);
v___x_5183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5183_, 0, v_a_5173_);
lean_ctor_set(v___x_5183_, 1, v___x_5182_);
if (v_isShared_5176_ == 0)
{
lean_ctor_set(v___x_5175_, 0, v___x_5183_);
v___x_5185_ = v___x_5175_;
goto v_reusejp_5184_;
}
else
{
lean_object* v_reuseFailAlloc_5186_; 
v_reuseFailAlloc_5186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5186_, 0, v___x_5183_);
v___x_5185_ = v_reuseFailAlloc_5186_;
goto v_reusejp_5184_;
}
v_reusejp_5184_:
{
return v___x_5185_;
}
}
}
}
else
{
lean_object* v_a_5197_; lean_object* v___x_5199_; uint8_t v_isShared_5200_; uint8_t v_isSharedCheck_5204_; 
v_a_5197_ = lean_ctor_get(v___x_5172_, 0);
v_isSharedCheck_5204_ = !lean_is_exclusive(v___x_5172_);
if (v_isSharedCheck_5204_ == 0)
{
v___x_5199_ = v___x_5172_;
v_isShared_5200_ = v_isSharedCheck_5204_;
goto v_resetjp_5198_;
}
else
{
lean_inc(v_a_5197_);
lean_dec(v___x_5172_);
v___x_5199_ = lean_box(0);
v_isShared_5200_ = v_isSharedCheck_5204_;
goto v_resetjp_5198_;
}
v_resetjp_5198_:
{
lean_object* v___x_5202_; 
if (v_isShared_5200_ == 0)
{
v___x_5202_ = v___x_5199_;
goto v_reusejp_5201_;
}
else
{
lean_object* v_reuseFailAlloc_5203_; 
v_reuseFailAlloc_5203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5203_, 0, v_a_5197_);
v___x_5202_ = v_reuseFailAlloc_5203_;
goto v_reusejp_5201_;
}
v_reusejp_5201_:
{
return v___x_5202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_5205_, lean_object* v_a_5206_){
_start:
{
lean_object* v_res_5207_; 
v_res_5207_ = l_Lean_Server_DirectImports_convertImportInfos(v_infos_5205_);
lean_dec_ref(v_infos_5205_);
return v_res_5207_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_5208_, lean_object* v_k_5209_, lean_object* v_v_5210_, lean_object* v_t_5211_, lean_object* v_hl_5212_){
_start:
{
lean_object* v___x_5213_; 
v___x_5213_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5209_, v_v_5210_, v_t_5211_);
return v___x_5213_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_5214_, lean_object* v_key_5215_, lean_object* v_xs_5216_){
_start:
{
lean_object* v___x_5217_; 
v___x_5217_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5215_, v_xs_5216_);
return v___x_5217_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_5218_, lean_object* v_key_5219_, lean_object* v_xs_5220_){
_start:
{
lean_object* v_res_5221_; 
v_res_5221_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_5218_, v_key_5219_, v_xs_5220_);
lean_dec_ref(v_xs_5220_);
return v_res_5221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_5222_, lean_object* v_a_5223_, lean_object* v_m_5224_, lean_object* v_a_5225_){
_start:
{
lean_object* v___x_5226_; 
v___x_5226_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5223_, v_m_5224_, v_a_5225_);
return v___x_5226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_5227_, lean_object* v_key_5228_, lean_object* v_as_5229_, size_t v_sz_5230_, size_t v_i_5231_, lean_object* v_b_5232_){
_start:
{
lean_object* v___x_5233_; 
v___x_5233_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5228_, v_as_5229_, v_sz_5230_, v_i_5231_, v_b_5232_);
return v___x_5233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_5234_, lean_object* v_key_5235_, lean_object* v_as_5236_, lean_object* v_sz_5237_, lean_object* v_i_5238_, lean_object* v_b_5239_){
_start:
{
size_t v_sz_boxed_5240_; size_t v_i_boxed_5241_; lean_object* v_res_5242_; 
v_sz_boxed_5240_ = lean_unbox_usize(v_sz_5237_);
lean_dec(v_sz_5237_);
v_i_boxed_5241_ = lean_unbox_usize(v_i_5238_);
lean_dec(v_i_5238_);
v_res_5242_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_5234_, v_key_5235_, v_as_5236_, v_sz_boxed_5240_, v_i_boxed_5241_, v_b_5239_);
lean_dec_ref(v_as_5236_);
return v_res_5242_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_5243_, lean_object* v_a_5244_, lean_object* v_x_5245_){
_start:
{
uint8_t v___x_5246_; 
v___x_5246_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5244_, v_x_5245_);
return v___x_5246_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_5247_, lean_object* v_a_5248_, lean_object* v_x_5249_){
_start:
{
uint8_t v_res_5250_; lean_object* v_r_5251_; 
v_res_5250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_5247_, v_a_5248_, v_x_5249_);
lean_dec(v_x_5249_);
lean_dec(v_a_5248_);
v_r_5251_ = lean_box(v_res_5250_);
return v_r_5251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_5252_, lean_object* v_data_5253_){
_start:
{
lean_object* v___x_5254_; 
v___x_5254_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_5253_);
return v___x_5254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_5255_, lean_object* v_a_5256_, lean_object* v_a_5257_, lean_object* v_x_5258_){
_start:
{
lean_object* v___x_5259_; 
v___x_5259_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5256_, v_a_5257_, v_x_5258_);
return v___x_5259_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_5260_, lean_object* v_i_5261_, lean_object* v_source_5262_, lean_object* v_target_5263_){
_start:
{
lean_object* v___x_5264_; 
v___x_5264_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_5261_, v_source_5262_, v_target_5263_);
return v___x_5264_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_5265_, lean_object* v_x_5266_, lean_object* v_x_5267_){
_start:
{
lean_object* v___x_5268_; 
v___x_5268_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_5266_, v_x_5267_);
return v___x_5268_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_5269_){
_start:
{
lean_object* v_isSetupFailure_x3f_5270_; 
v_isSetupFailure_x3f_5270_ = lean_ctor_get(v_i_5269_, 3);
if (lean_obj_tag(v_isSetupFailure_x3f_5270_) == 0)
{
uint8_t v___x_5271_; 
v___x_5271_ = 0;
return v___x_5271_;
}
else
{
lean_object* v_val_5272_; uint8_t v___x_5273_; 
v_val_5272_ = lean_ctor_get(v_isSetupFailure_x3f_5270_, 0);
v___x_5273_ = lean_unbox(v_val_5272_);
if (v___x_5273_ == 0)
{
uint8_t v___x_5274_; 
v___x_5274_ = 1;
return v___x_5274_;
}
else
{
uint8_t v___x_5275_; 
v___x_5275_ = 0;
return v___x_5275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_5276_){
_start:
{
uint8_t v_res_5277_; lean_object* v_r_5278_; 
v_res_5277_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_5276_);
lean_dec_ref(v_i_5276_);
v_r_5278_ = lean_box(v_res_5277_);
return v_r_5278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object* v_self_5284_, lean_object* v_path_5285_, lean_object* v_ilean_5286_){
_start:
{
lean_object* v_module_5288_; lean_object* v_directImports_5289_; lean_object* v_references_5290_; lean_object* v_decls_5291_; lean_object* v___x_5293_; uint8_t v_isShared_5294_; uint8_t v_isSharedCheck_5343_; 
v_module_5288_ = lean_ctor_get(v_ilean_5286_, 1);
v_directImports_5289_ = lean_ctor_get(v_ilean_5286_, 2);
v_references_5290_ = lean_ctor_get(v_ilean_5286_, 3);
v_decls_5291_ = lean_ctor_get(v_ilean_5286_, 4);
v_isSharedCheck_5343_ = !lean_is_exclusive(v_ilean_5286_);
if (v_isSharedCheck_5343_ == 0)
{
lean_object* v_unused_5344_; 
v_unused_5344_ = lean_ctor_get(v_ilean_5286_, 0);
lean_dec(v_unused_5344_);
v___x_5293_ = v_ilean_5286_;
v_isShared_5294_ = v_isSharedCheck_5343_;
goto v_resetjp_5292_;
}
else
{
lean_inc(v_decls_5291_);
lean_inc(v_references_5290_);
lean_inc(v_directImports_5289_);
lean_inc(v_module_5288_);
lean_dec(v_ilean_5286_);
v___x_5293_ = lean_box(0);
v_isShared_5294_ = v_isSharedCheck_5343_;
goto v_resetjp_5292_;
}
v_resetjp_5292_:
{
lean_object* v___x_5295_; 
lean_inc(v_module_5288_);
v___x_5295_ = l_Lean_Server_documentUriFromModule_x3f(v_module_5288_);
if (lean_obj_tag(v___x_5295_) == 0)
{
lean_object* v_a_5296_; lean_object* v___x_5298_; uint8_t v_isShared_5299_; uint8_t v_isSharedCheck_5334_; 
v_a_5296_ = lean_ctor_get(v___x_5295_, 0);
v_isSharedCheck_5334_ = !lean_is_exclusive(v___x_5295_);
if (v_isSharedCheck_5334_ == 0)
{
v___x_5298_ = v___x_5295_;
v_isShared_5299_ = v_isSharedCheck_5334_;
goto v_resetjp_5297_;
}
else
{
lean_inc(v_a_5296_);
lean_dec(v___x_5295_);
v___x_5298_ = lean_box(0);
v_isShared_5299_ = v_isSharedCheck_5334_;
goto v_resetjp_5297_;
}
v_resetjp_5297_:
{
if (lean_obj_tag(v_a_5296_) == 1)
{
lean_object* v_val_5300_; lean_object* v___x_5301_; 
lean_del_object(v___x_5298_);
v_val_5300_ = lean_ctor_get(v_a_5296_, 0);
lean_inc(v_val_5300_);
lean_dec_ref_known(v_a_5296_, 1);
v___x_5301_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_5289_);
lean_dec_ref(v_directImports_5289_);
if (lean_obj_tag(v___x_5301_) == 0)
{
lean_object* v_a_5302_; lean_object* v___x_5304_; uint8_t v_isShared_5305_; uint8_t v_isSharedCheck_5322_; 
v_a_5302_ = lean_ctor_get(v___x_5301_, 0);
v_isSharedCheck_5322_ = !lean_is_exclusive(v___x_5301_);
if (v_isSharedCheck_5322_ == 0)
{
v___x_5304_ = v___x_5301_;
v_isShared_5305_ = v_isSharedCheck_5322_;
goto v_resetjp_5303_;
}
else
{
lean_inc(v_a_5302_);
lean_dec(v___x_5301_);
v___x_5304_ = lean_box(0);
v_isShared_5305_ = v_isSharedCheck_5322_;
goto v_resetjp_5303_;
}
v_resetjp_5303_:
{
lean_object* v_ileans_5306_; lean_object* v_workers_5307_; lean_object* v___x_5309_; uint8_t v_isShared_5310_; uint8_t v_isSharedCheck_5321_; 
v_ileans_5306_ = lean_ctor_get(v_self_5284_, 0);
v_workers_5307_ = lean_ctor_get(v_self_5284_, 1);
v_isSharedCheck_5321_ = !lean_is_exclusive(v_self_5284_);
if (v_isSharedCheck_5321_ == 0)
{
v___x_5309_ = v_self_5284_;
v_isShared_5310_ = v_isSharedCheck_5321_;
goto v_resetjp_5308_;
}
else
{
lean_inc(v_workers_5307_);
lean_inc(v_ileans_5306_);
lean_dec(v_self_5284_);
v___x_5309_ = lean_box(0);
v_isShared_5310_ = v_isSharedCheck_5321_;
goto v_resetjp_5308_;
}
v_resetjp_5308_:
{
lean_object* v___x_5312_; 
if (v_isShared_5294_ == 0)
{
lean_ctor_set(v___x_5293_, 2, v_a_5302_);
lean_ctor_set(v___x_5293_, 1, v_path_5285_);
lean_ctor_set(v___x_5293_, 0, v_val_5300_);
v___x_5312_ = v___x_5293_;
goto v_reusejp_5311_;
}
else
{
lean_object* v_reuseFailAlloc_5320_; 
v_reuseFailAlloc_5320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5320_, 0, v_val_5300_);
lean_ctor_set(v_reuseFailAlloc_5320_, 1, v_path_5285_);
lean_ctor_set(v_reuseFailAlloc_5320_, 2, v_a_5302_);
lean_ctor_set(v_reuseFailAlloc_5320_, 3, v_references_5290_);
lean_ctor_set(v_reuseFailAlloc_5320_, 4, v_decls_5291_);
v___x_5312_ = v_reuseFailAlloc_5320_;
goto v_reusejp_5311_;
}
v_reusejp_5311_:
{
lean_object* v___x_5313_; lean_object* v___x_5315_; 
v___x_5313_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_5288_, v___x_5312_, v_ileans_5306_);
if (v_isShared_5310_ == 0)
{
lean_ctor_set(v___x_5309_, 0, v___x_5313_);
v___x_5315_ = v___x_5309_;
goto v_reusejp_5314_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v___x_5313_);
lean_ctor_set(v_reuseFailAlloc_5319_, 1, v_workers_5307_);
v___x_5315_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5314_;
}
v_reusejp_5314_:
{
lean_object* v___x_5317_; 
if (v_isShared_5305_ == 0)
{
lean_ctor_set(v___x_5304_, 0, v___x_5315_);
v___x_5317_ = v___x_5304_;
goto v_reusejp_5316_;
}
else
{
lean_object* v_reuseFailAlloc_5318_; 
v_reuseFailAlloc_5318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5318_, 0, v___x_5315_);
v___x_5317_ = v_reuseFailAlloc_5318_;
goto v_reusejp_5316_;
}
v_reusejp_5316_:
{
return v___x_5317_;
}
}
}
}
}
}
else
{
lean_object* v_a_5323_; lean_object* v___x_5325_; uint8_t v_isShared_5326_; uint8_t v_isSharedCheck_5330_; 
lean_dec(v_val_5300_);
lean_del_object(v___x_5293_);
lean_dec(v_decls_5291_);
lean_dec(v_references_5290_);
lean_dec(v_module_5288_);
lean_dec_ref(v_path_5285_);
lean_dec_ref(v_self_5284_);
v_a_5323_ = lean_ctor_get(v___x_5301_, 0);
v_isSharedCheck_5330_ = !lean_is_exclusive(v___x_5301_);
if (v_isSharedCheck_5330_ == 0)
{
v___x_5325_ = v___x_5301_;
v_isShared_5326_ = v_isSharedCheck_5330_;
goto v_resetjp_5324_;
}
else
{
lean_inc(v_a_5323_);
lean_dec(v___x_5301_);
v___x_5325_ = lean_box(0);
v_isShared_5326_ = v_isSharedCheck_5330_;
goto v_resetjp_5324_;
}
v_resetjp_5324_:
{
lean_object* v___x_5328_; 
if (v_isShared_5326_ == 0)
{
v___x_5328_ = v___x_5325_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5329_; 
v_reuseFailAlloc_5329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5329_, 0, v_a_5323_);
v___x_5328_ = v_reuseFailAlloc_5329_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
return v___x_5328_;
}
}
}
}
else
{
lean_object* v___x_5332_; 
lean_dec(v_a_5296_);
lean_del_object(v___x_5293_);
lean_dec(v_decls_5291_);
lean_dec(v_references_5290_);
lean_dec_ref(v_directImports_5289_);
lean_dec(v_module_5288_);
lean_dec_ref(v_path_5285_);
if (v_isShared_5299_ == 0)
{
lean_ctor_set(v___x_5298_, 0, v_self_5284_);
v___x_5332_ = v___x_5298_;
goto v_reusejp_5331_;
}
else
{
lean_object* v_reuseFailAlloc_5333_; 
v_reuseFailAlloc_5333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5333_, 0, v_self_5284_);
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
lean_object* v_a_5335_; lean_object* v___x_5337_; uint8_t v_isShared_5338_; uint8_t v_isSharedCheck_5342_; 
lean_del_object(v___x_5293_);
lean_dec(v_decls_5291_);
lean_dec(v_references_5290_);
lean_dec_ref(v_directImports_5289_);
lean_dec(v_module_5288_);
lean_dec_ref(v_path_5285_);
lean_dec_ref(v_self_5284_);
v_a_5335_ = lean_ctor_get(v___x_5295_, 0);
v_isSharedCheck_5342_ = !lean_is_exclusive(v___x_5295_);
if (v_isSharedCheck_5342_ == 0)
{
v___x_5337_ = v___x_5295_;
v_isShared_5338_ = v_isSharedCheck_5342_;
goto v_resetjp_5336_;
}
else
{
lean_inc(v_a_5335_);
lean_dec(v___x_5295_);
v___x_5337_ = lean_box(0);
v_isShared_5338_ = v_isSharedCheck_5342_;
goto v_resetjp_5336_;
}
v_resetjp_5336_:
{
lean_object* v___x_5340_; 
if (v_isShared_5338_ == 0)
{
v___x_5340_ = v___x_5337_;
goto v_reusejp_5339_;
}
else
{
lean_object* v_reuseFailAlloc_5341_; 
v_reuseFailAlloc_5341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5341_, 0, v_a_5335_);
v___x_5340_ = v_reuseFailAlloc_5341_;
goto v_reusejp_5339_;
}
v_reusejp_5339_:
{
return v___x_5340_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_5345_, lean_object* v_path_5346_, lean_object* v_ilean_5347_, lean_object* v_a_5348_){
_start:
{
lean_object* v_res_5349_; 
v_res_5349_ = l_Lean_Server_References_addIlean(v_self_5345_, v_path_5346_, v_ilean_5347_);
return v_res_5349_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_5350_, lean_object* v_t_5351_){
_start:
{
if (lean_obj_tag(v_t_5351_) == 0)
{
lean_object* v_v_5352_; lean_object* v_k_5353_; lean_object* v_l_5354_; lean_object* v_r_5355_; lean_object* v_ileanPath_5356_; uint8_t v___x_5357_; 
v_v_5352_ = lean_ctor_get(v_t_5351_, 2);
lean_inc(v_v_5352_);
v_k_5353_ = lean_ctor_get(v_t_5351_, 1);
lean_inc(v_k_5353_);
v_l_5354_ = lean_ctor_get(v_t_5351_, 3);
lean_inc(v_l_5354_);
v_r_5355_ = lean_ctor_get(v_t_5351_, 4);
lean_inc(v_r_5355_);
lean_dec_ref_known(v_t_5351_, 5);
v_ileanPath_5356_ = lean_ctor_get(v_v_5352_, 1);
v___x_5357_ = lean_string_dec_eq(v_ileanPath_5356_, v_path_5350_);
if (v___x_5357_ == 0)
{
lean_object* v_impl_5358_; lean_object* v_impl_5359_; lean_object* v___x_5360_; 
lean_dec(v_k_5353_);
lean_dec(v_v_5352_);
v_impl_5358_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5350_, v_l_5354_);
v_impl_5359_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5350_, v_r_5355_);
v___x_5360_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_5358_, v_impl_5359_);
return v___x_5360_;
}
else
{
lean_object* v_impl_5361_; lean_object* v_impl_5362_; lean_object* v___x_5363_; 
v_impl_5361_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5350_, v_l_5354_);
v_impl_5362_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5350_, v_r_5355_);
v___x_5363_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_5353_, v_v_5352_, v_impl_5361_, v_impl_5362_);
return v___x_5363_;
}
}
else
{
return v_t_5351_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_5364_, lean_object* v_t_5365_){
_start:
{
lean_object* v_res_5366_; 
v_res_5366_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5364_, v_t_5365_);
lean_dec_ref(v_path_5364_);
return v_res_5366_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_5367_, lean_object* v_t_5368_){
_start:
{
if (lean_obj_tag(v_t_5368_) == 0)
{
lean_object* v_k_5369_; lean_object* v_v_5370_; lean_object* v_l_5371_; lean_object* v_r_5372_; lean_object* v___x_5374_; uint8_t v_isShared_5375_; uint8_t v_isSharedCheck_6026_; 
v_k_5369_ = lean_ctor_get(v_t_5368_, 1);
v_v_5370_ = lean_ctor_get(v_t_5368_, 2);
v_l_5371_ = lean_ctor_get(v_t_5368_, 3);
v_r_5372_ = lean_ctor_get(v_t_5368_, 4);
v_isSharedCheck_6026_ = !lean_is_exclusive(v_t_5368_);
if (v_isSharedCheck_6026_ == 0)
{
lean_object* v_unused_6027_; 
v_unused_6027_ = lean_ctor_get(v_t_5368_, 0);
lean_dec(v_unused_6027_);
v___x_5374_ = v_t_5368_;
v_isShared_5375_ = v_isSharedCheck_6026_;
goto v_resetjp_5373_;
}
else
{
lean_inc(v_r_5372_);
lean_inc(v_l_5371_);
lean_inc(v_v_5370_);
lean_inc(v_k_5369_);
lean_dec(v_t_5368_);
v___x_5374_ = lean_box(0);
v_isShared_5375_ = v_isSharedCheck_6026_;
goto v_resetjp_5373_;
}
v_resetjp_5373_:
{
uint8_t v___x_5376_; 
v___x_5376_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5367_, v_k_5369_);
switch(v___x_5376_)
{
case 0:
{
lean_object* v_impl_5377_; lean_object* v___x_5378_; 
v_impl_5377_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5367_, v_l_5371_);
v___x_5378_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_5377_) == 0)
{
if (lean_obj_tag(v_r_5372_) == 0)
{
lean_object* v_size_5379_; lean_object* v_size_5380_; lean_object* v_k_5381_; lean_object* v_v_5382_; lean_object* v_l_5383_; lean_object* v_r_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; uint8_t v___x_5387_; 
v_size_5379_ = lean_ctor_get(v_impl_5377_, 0);
v_size_5380_ = lean_ctor_get(v_r_5372_, 0);
v_k_5381_ = lean_ctor_get(v_r_5372_, 1);
v_v_5382_ = lean_ctor_get(v_r_5372_, 2);
v_l_5383_ = lean_ctor_get(v_r_5372_, 3);
lean_inc(v_l_5383_);
v_r_5384_ = lean_ctor_get(v_r_5372_, 4);
v___x_5385_ = lean_unsigned_to_nat(3u);
v___x_5386_ = lean_nat_mul(v___x_5385_, v_size_5379_);
v___x_5387_ = lean_nat_dec_lt(v___x_5386_, v_size_5380_);
lean_dec(v___x_5386_);
if (v___x_5387_ == 0)
{
lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5391_; 
lean_dec(v_l_5383_);
v___x_5388_ = lean_nat_add(v___x_5378_, v_size_5379_);
v___x_5389_ = lean_nat_add(v___x_5388_, v_size_5380_);
lean_dec(v___x_5388_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 3, v_impl_5377_);
lean_ctor_set(v___x_5374_, 0, v___x_5389_);
v___x_5391_ = v___x_5374_;
goto v_reusejp_5390_;
}
else
{
lean_object* v_reuseFailAlloc_5392_; 
v_reuseFailAlloc_5392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5392_, 0, v___x_5389_);
lean_ctor_set(v_reuseFailAlloc_5392_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5392_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5392_, 3, v_impl_5377_);
lean_ctor_set(v_reuseFailAlloc_5392_, 4, v_r_5372_);
v___x_5391_ = v_reuseFailAlloc_5392_;
goto v_reusejp_5390_;
}
v_reusejp_5390_:
{
return v___x_5391_;
}
}
else
{
lean_object* v___x_5394_; uint8_t v_isShared_5395_; uint8_t v_isSharedCheck_5456_; 
lean_inc(v_r_5384_);
lean_inc(v_v_5382_);
lean_inc(v_k_5381_);
lean_inc(v_size_5380_);
v_isSharedCheck_5456_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5456_ == 0)
{
lean_object* v_unused_5457_; lean_object* v_unused_5458_; lean_object* v_unused_5459_; lean_object* v_unused_5460_; lean_object* v_unused_5461_; 
v_unused_5457_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5457_);
v_unused_5458_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5458_);
v_unused_5459_ = lean_ctor_get(v_r_5372_, 2);
lean_dec(v_unused_5459_);
v_unused_5460_ = lean_ctor_get(v_r_5372_, 1);
lean_dec(v_unused_5460_);
v_unused_5461_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5461_);
v___x_5394_ = v_r_5372_;
v_isShared_5395_ = v_isSharedCheck_5456_;
goto v_resetjp_5393_;
}
else
{
lean_dec(v_r_5372_);
v___x_5394_ = lean_box(0);
v_isShared_5395_ = v_isSharedCheck_5456_;
goto v_resetjp_5393_;
}
v_resetjp_5393_:
{
lean_object* v_size_5396_; lean_object* v_k_5397_; lean_object* v_v_5398_; lean_object* v_l_5399_; lean_object* v_r_5400_; lean_object* v_size_5401_; lean_object* v___x_5402_; lean_object* v___x_5403_; uint8_t v___x_5404_; 
v_size_5396_ = lean_ctor_get(v_l_5383_, 0);
v_k_5397_ = lean_ctor_get(v_l_5383_, 1);
v_v_5398_ = lean_ctor_get(v_l_5383_, 2);
v_l_5399_ = lean_ctor_get(v_l_5383_, 3);
v_r_5400_ = lean_ctor_get(v_l_5383_, 4);
v_size_5401_ = lean_ctor_get(v_r_5384_, 0);
v___x_5402_ = lean_unsigned_to_nat(2u);
v___x_5403_ = lean_nat_mul(v___x_5402_, v_size_5401_);
v___x_5404_ = lean_nat_dec_lt(v_size_5396_, v___x_5403_);
lean_dec(v___x_5403_);
if (v___x_5404_ == 0)
{
lean_object* v___x_5406_; uint8_t v_isShared_5407_; uint8_t v_isSharedCheck_5432_; 
lean_inc(v_r_5400_);
lean_inc(v_l_5399_);
lean_inc(v_v_5398_);
lean_inc(v_k_5397_);
v_isSharedCheck_5432_ = !lean_is_exclusive(v_l_5383_);
if (v_isSharedCheck_5432_ == 0)
{
lean_object* v_unused_5433_; lean_object* v_unused_5434_; lean_object* v_unused_5435_; lean_object* v_unused_5436_; lean_object* v_unused_5437_; 
v_unused_5433_ = lean_ctor_get(v_l_5383_, 4);
lean_dec(v_unused_5433_);
v_unused_5434_ = lean_ctor_get(v_l_5383_, 3);
lean_dec(v_unused_5434_);
v_unused_5435_ = lean_ctor_get(v_l_5383_, 2);
lean_dec(v_unused_5435_);
v_unused_5436_ = lean_ctor_get(v_l_5383_, 1);
lean_dec(v_unused_5436_);
v_unused_5437_ = lean_ctor_get(v_l_5383_, 0);
lean_dec(v_unused_5437_);
v___x_5406_ = v_l_5383_;
v_isShared_5407_ = v_isSharedCheck_5432_;
goto v_resetjp_5405_;
}
else
{
lean_dec(v_l_5383_);
v___x_5406_ = lean_box(0);
v_isShared_5407_ = v_isSharedCheck_5432_;
goto v_resetjp_5405_;
}
v_resetjp_5405_:
{
lean_object* v___x_5408_; lean_object* v___x_5409_; lean_object* v___y_5411_; lean_object* v___y_5412_; lean_object* v___y_5413_; lean_object* v___y_5422_; 
v___x_5408_ = lean_nat_add(v___x_5378_, v_size_5379_);
v___x_5409_ = lean_nat_add(v___x_5408_, v_size_5380_);
lean_dec(v_size_5380_);
if (lean_obj_tag(v_l_5399_) == 0)
{
lean_object* v_size_5430_; 
v_size_5430_ = lean_ctor_get(v_l_5399_, 0);
lean_inc(v_size_5430_);
v___y_5422_ = v_size_5430_;
goto v___jp_5421_;
}
else
{
lean_object* v___x_5431_; 
v___x_5431_ = lean_unsigned_to_nat(0u);
v___y_5422_ = v___x_5431_;
goto v___jp_5421_;
}
v___jp_5410_:
{
lean_object* v___x_5414_; lean_object* v___x_5416_; 
v___x_5414_ = lean_nat_add(v___y_5412_, v___y_5413_);
lean_dec(v___y_5413_);
lean_dec(v___y_5412_);
if (v_isShared_5407_ == 0)
{
lean_ctor_set(v___x_5406_, 4, v_r_5384_);
lean_ctor_set(v___x_5406_, 3, v_r_5400_);
lean_ctor_set(v___x_5406_, 2, v_v_5382_);
lean_ctor_set(v___x_5406_, 1, v_k_5381_);
lean_ctor_set(v___x_5406_, 0, v___x_5414_);
v___x_5416_ = v___x_5406_;
goto v_reusejp_5415_;
}
else
{
lean_object* v_reuseFailAlloc_5420_; 
v_reuseFailAlloc_5420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5420_, 0, v___x_5414_);
lean_ctor_set(v_reuseFailAlloc_5420_, 1, v_k_5381_);
lean_ctor_set(v_reuseFailAlloc_5420_, 2, v_v_5382_);
lean_ctor_set(v_reuseFailAlloc_5420_, 3, v_r_5400_);
lean_ctor_set(v_reuseFailAlloc_5420_, 4, v_r_5384_);
v___x_5416_ = v_reuseFailAlloc_5420_;
goto v_reusejp_5415_;
}
v_reusejp_5415_:
{
lean_object* v___x_5418_; 
if (v_isShared_5395_ == 0)
{
lean_ctor_set(v___x_5394_, 4, v___x_5416_);
lean_ctor_set(v___x_5394_, 3, v___y_5411_);
lean_ctor_set(v___x_5394_, 2, v_v_5398_);
lean_ctor_set(v___x_5394_, 1, v_k_5397_);
lean_ctor_set(v___x_5394_, 0, v___x_5409_);
v___x_5418_ = v___x_5394_;
goto v_reusejp_5417_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v___x_5409_);
lean_ctor_set(v_reuseFailAlloc_5419_, 1, v_k_5397_);
lean_ctor_set(v_reuseFailAlloc_5419_, 2, v_v_5398_);
lean_ctor_set(v_reuseFailAlloc_5419_, 3, v___y_5411_);
lean_ctor_set(v_reuseFailAlloc_5419_, 4, v___x_5416_);
v___x_5418_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5417_;
}
v_reusejp_5417_:
{
return v___x_5418_;
}
}
}
v___jp_5421_:
{
lean_object* v___x_5423_; lean_object* v___x_5425_; 
v___x_5423_ = lean_nat_add(v___x_5408_, v___y_5422_);
lean_dec(v___y_5422_);
lean_dec(v___x_5408_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_l_5399_);
lean_ctor_set(v___x_5374_, 3, v_impl_5377_);
lean_ctor_set(v___x_5374_, 0, v___x_5423_);
v___x_5425_ = v___x_5374_;
goto v_reusejp_5424_;
}
else
{
lean_object* v_reuseFailAlloc_5429_; 
v_reuseFailAlloc_5429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5429_, 0, v___x_5423_);
lean_ctor_set(v_reuseFailAlloc_5429_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5429_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5429_, 3, v_impl_5377_);
lean_ctor_set(v_reuseFailAlloc_5429_, 4, v_l_5399_);
v___x_5425_ = v_reuseFailAlloc_5429_;
goto v_reusejp_5424_;
}
v_reusejp_5424_:
{
lean_object* v___x_5426_; 
v___x_5426_ = lean_nat_add(v___x_5378_, v_size_5401_);
if (lean_obj_tag(v_r_5400_) == 0)
{
lean_object* v_size_5427_; 
v_size_5427_ = lean_ctor_get(v_r_5400_, 0);
lean_inc(v_size_5427_);
v___y_5411_ = v___x_5425_;
v___y_5412_ = v___x_5426_;
v___y_5413_ = v_size_5427_;
goto v___jp_5410_;
}
else
{
lean_object* v___x_5428_; 
v___x_5428_ = lean_unsigned_to_nat(0u);
v___y_5411_ = v___x_5425_;
v___y_5412_ = v___x_5426_;
v___y_5413_ = v___x_5428_;
goto v___jp_5410_;
}
}
}
}
}
else
{
lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5442_; 
lean_del_object(v___x_5374_);
v___x_5438_ = lean_nat_add(v___x_5378_, v_size_5379_);
v___x_5439_ = lean_nat_add(v___x_5438_, v_size_5380_);
lean_dec(v_size_5380_);
v___x_5440_ = lean_nat_add(v___x_5438_, v_size_5396_);
lean_dec(v___x_5438_);
lean_inc_ref(v_impl_5377_);
if (v_isShared_5395_ == 0)
{
lean_ctor_set(v___x_5394_, 4, v_l_5383_);
lean_ctor_set(v___x_5394_, 3, v_impl_5377_);
lean_ctor_set(v___x_5394_, 2, v_v_5370_);
lean_ctor_set(v___x_5394_, 1, v_k_5369_);
lean_ctor_set(v___x_5394_, 0, v___x_5440_);
v___x_5442_ = v___x_5394_;
goto v_reusejp_5441_;
}
else
{
lean_object* v_reuseFailAlloc_5455_; 
v_reuseFailAlloc_5455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5455_, 0, v___x_5440_);
lean_ctor_set(v_reuseFailAlloc_5455_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5455_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5455_, 3, v_impl_5377_);
lean_ctor_set(v_reuseFailAlloc_5455_, 4, v_l_5383_);
v___x_5442_ = v_reuseFailAlloc_5455_;
goto v_reusejp_5441_;
}
v_reusejp_5441_:
{
lean_object* v___x_5444_; uint8_t v_isShared_5445_; uint8_t v_isSharedCheck_5449_; 
v_isSharedCheck_5449_ = !lean_is_exclusive(v_impl_5377_);
if (v_isSharedCheck_5449_ == 0)
{
lean_object* v_unused_5450_; lean_object* v_unused_5451_; lean_object* v_unused_5452_; lean_object* v_unused_5453_; lean_object* v_unused_5454_; 
v_unused_5450_ = lean_ctor_get(v_impl_5377_, 4);
lean_dec(v_unused_5450_);
v_unused_5451_ = lean_ctor_get(v_impl_5377_, 3);
lean_dec(v_unused_5451_);
v_unused_5452_ = lean_ctor_get(v_impl_5377_, 2);
lean_dec(v_unused_5452_);
v_unused_5453_ = lean_ctor_get(v_impl_5377_, 1);
lean_dec(v_unused_5453_);
v_unused_5454_ = lean_ctor_get(v_impl_5377_, 0);
lean_dec(v_unused_5454_);
v___x_5444_ = v_impl_5377_;
v_isShared_5445_ = v_isSharedCheck_5449_;
goto v_resetjp_5443_;
}
else
{
lean_dec(v_impl_5377_);
v___x_5444_ = lean_box(0);
v_isShared_5445_ = v_isSharedCheck_5449_;
goto v_resetjp_5443_;
}
v_resetjp_5443_:
{
lean_object* v___x_5447_; 
if (v_isShared_5445_ == 0)
{
lean_ctor_set(v___x_5444_, 4, v_r_5384_);
lean_ctor_set(v___x_5444_, 3, v___x_5442_);
lean_ctor_set(v___x_5444_, 2, v_v_5382_);
lean_ctor_set(v___x_5444_, 1, v_k_5381_);
lean_ctor_set(v___x_5444_, 0, v___x_5439_);
v___x_5447_ = v___x_5444_;
goto v_reusejp_5446_;
}
else
{
lean_object* v_reuseFailAlloc_5448_; 
v_reuseFailAlloc_5448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5448_, 0, v___x_5439_);
lean_ctor_set(v_reuseFailAlloc_5448_, 1, v_k_5381_);
lean_ctor_set(v_reuseFailAlloc_5448_, 2, v_v_5382_);
lean_ctor_set(v_reuseFailAlloc_5448_, 3, v___x_5442_);
lean_ctor_set(v_reuseFailAlloc_5448_, 4, v_r_5384_);
v___x_5447_ = v_reuseFailAlloc_5448_;
goto v_reusejp_5446_;
}
v_reusejp_5446_:
{
return v___x_5447_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5462_; lean_object* v___x_5463_; lean_object* v___x_5465_; 
v_size_5462_ = lean_ctor_get(v_impl_5377_, 0);
v___x_5463_ = lean_nat_add(v___x_5378_, v_size_5462_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 3, v_impl_5377_);
lean_ctor_set(v___x_5374_, 0, v___x_5463_);
v___x_5465_ = v___x_5374_;
goto v_reusejp_5464_;
}
else
{
lean_object* v_reuseFailAlloc_5466_; 
v_reuseFailAlloc_5466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5466_, 0, v___x_5463_);
lean_ctor_set(v_reuseFailAlloc_5466_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5466_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5466_, 3, v_impl_5377_);
lean_ctor_set(v_reuseFailAlloc_5466_, 4, v_r_5372_);
v___x_5465_ = v_reuseFailAlloc_5466_;
goto v_reusejp_5464_;
}
v_reusejp_5464_:
{
return v___x_5465_;
}
}
}
else
{
if (lean_obj_tag(v_r_5372_) == 0)
{
lean_object* v_l_5467_; 
v_l_5467_ = lean_ctor_get(v_r_5372_, 3);
lean_inc(v_l_5467_);
if (lean_obj_tag(v_l_5467_) == 0)
{
lean_object* v_r_5468_; 
v_r_5468_ = lean_ctor_get(v_r_5372_, 4);
lean_inc(v_r_5468_);
if (lean_obj_tag(v_r_5468_) == 0)
{
lean_object* v_size_5469_; lean_object* v_k_5470_; lean_object* v_v_5471_; lean_object* v___x_5473_; uint8_t v_isShared_5474_; uint8_t v_isSharedCheck_5484_; 
v_size_5469_ = lean_ctor_get(v_r_5372_, 0);
v_k_5470_ = lean_ctor_get(v_r_5372_, 1);
v_v_5471_ = lean_ctor_get(v_r_5372_, 2);
v_isSharedCheck_5484_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5484_ == 0)
{
lean_object* v_unused_5485_; lean_object* v_unused_5486_; 
v_unused_5485_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5485_);
v_unused_5486_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5486_);
v___x_5473_ = v_r_5372_;
v_isShared_5474_ = v_isSharedCheck_5484_;
goto v_resetjp_5472_;
}
else
{
lean_inc(v_v_5471_);
lean_inc(v_k_5470_);
lean_inc(v_size_5469_);
lean_dec(v_r_5372_);
v___x_5473_ = lean_box(0);
v_isShared_5474_ = v_isSharedCheck_5484_;
goto v_resetjp_5472_;
}
v_resetjp_5472_:
{
lean_object* v_size_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; lean_object* v___x_5479_; 
v_size_5475_ = lean_ctor_get(v_l_5467_, 0);
v___x_5476_ = lean_nat_add(v___x_5378_, v_size_5469_);
lean_dec(v_size_5469_);
v___x_5477_ = lean_nat_add(v___x_5378_, v_size_5475_);
if (v_isShared_5474_ == 0)
{
lean_ctor_set(v___x_5473_, 4, v_l_5467_);
lean_ctor_set(v___x_5473_, 3, v_impl_5377_);
lean_ctor_set(v___x_5473_, 2, v_v_5370_);
lean_ctor_set(v___x_5473_, 1, v_k_5369_);
lean_ctor_set(v___x_5473_, 0, v___x_5477_);
v___x_5479_ = v___x_5473_;
goto v_reusejp_5478_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v___x_5477_);
lean_ctor_set(v_reuseFailAlloc_5483_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5483_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5483_, 3, v_impl_5377_);
lean_ctor_set(v_reuseFailAlloc_5483_, 4, v_l_5467_);
v___x_5479_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5478_;
}
v_reusejp_5478_:
{
lean_object* v___x_5481_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_r_5468_);
lean_ctor_set(v___x_5374_, 3, v___x_5479_);
lean_ctor_set(v___x_5374_, 2, v_v_5471_);
lean_ctor_set(v___x_5374_, 1, v_k_5470_);
lean_ctor_set(v___x_5374_, 0, v___x_5476_);
v___x_5481_ = v___x_5374_;
goto v_reusejp_5480_;
}
else
{
lean_object* v_reuseFailAlloc_5482_; 
v_reuseFailAlloc_5482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5482_, 0, v___x_5476_);
lean_ctor_set(v_reuseFailAlloc_5482_, 1, v_k_5470_);
lean_ctor_set(v_reuseFailAlloc_5482_, 2, v_v_5471_);
lean_ctor_set(v_reuseFailAlloc_5482_, 3, v___x_5479_);
lean_ctor_set(v_reuseFailAlloc_5482_, 4, v_r_5468_);
v___x_5481_ = v_reuseFailAlloc_5482_;
goto v_reusejp_5480_;
}
v_reusejp_5480_:
{
return v___x_5481_;
}
}
}
}
else
{
lean_object* v_k_5487_; lean_object* v_v_5488_; lean_object* v___x_5490_; uint8_t v_isShared_5491_; uint8_t v_isSharedCheck_5511_; 
v_k_5487_ = lean_ctor_get(v_r_5372_, 1);
v_v_5488_ = lean_ctor_get(v_r_5372_, 2);
v_isSharedCheck_5511_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5511_ == 0)
{
lean_object* v_unused_5512_; lean_object* v_unused_5513_; lean_object* v_unused_5514_; 
v_unused_5512_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5512_);
v_unused_5513_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5513_);
v_unused_5514_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5514_);
v___x_5490_ = v_r_5372_;
v_isShared_5491_ = v_isSharedCheck_5511_;
goto v_resetjp_5489_;
}
else
{
lean_inc(v_v_5488_);
lean_inc(v_k_5487_);
lean_dec(v_r_5372_);
v___x_5490_ = lean_box(0);
v_isShared_5491_ = v_isSharedCheck_5511_;
goto v_resetjp_5489_;
}
v_resetjp_5489_:
{
lean_object* v_k_5492_; lean_object* v_v_5493_; lean_object* v___x_5495_; uint8_t v_isShared_5496_; uint8_t v_isSharedCheck_5507_; 
v_k_5492_ = lean_ctor_get(v_l_5467_, 1);
v_v_5493_ = lean_ctor_get(v_l_5467_, 2);
v_isSharedCheck_5507_ = !lean_is_exclusive(v_l_5467_);
if (v_isSharedCheck_5507_ == 0)
{
lean_object* v_unused_5508_; lean_object* v_unused_5509_; lean_object* v_unused_5510_; 
v_unused_5508_ = lean_ctor_get(v_l_5467_, 4);
lean_dec(v_unused_5508_);
v_unused_5509_ = lean_ctor_get(v_l_5467_, 3);
lean_dec(v_unused_5509_);
v_unused_5510_ = lean_ctor_get(v_l_5467_, 0);
lean_dec(v_unused_5510_);
v___x_5495_ = v_l_5467_;
v_isShared_5496_ = v_isSharedCheck_5507_;
goto v_resetjp_5494_;
}
else
{
lean_inc(v_v_5493_);
lean_inc(v_k_5492_);
lean_dec(v_l_5467_);
v___x_5495_ = lean_box(0);
v_isShared_5496_ = v_isSharedCheck_5507_;
goto v_resetjp_5494_;
}
v_resetjp_5494_:
{
lean_object* v___x_5497_; lean_object* v___x_5499_; 
v___x_5497_ = lean_unsigned_to_nat(3u);
if (v_isShared_5496_ == 0)
{
lean_ctor_set(v___x_5495_, 4, v_r_5468_);
lean_ctor_set(v___x_5495_, 3, v_r_5468_);
lean_ctor_set(v___x_5495_, 2, v_v_5370_);
lean_ctor_set(v___x_5495_, 1, v_k_5369_);
lean_ctor_set(v___x_5495_, 0, v___x_5378_);
v___x_5499_ = v___x_5495_;
goto v_reusejp_5498_;
}
else
{
lean_object* v_reuseFailAlloc_5506_; 
v_reuseFailAlloc_5506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5506_, 0, v___x_5378_);
lean_ctor_set(v_reuseFailAlloc_5506_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5506_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5506_, 3, v_r_5468_);
lean_ctor_set(v_reuseFailAlloc_5506_, 4, v_r_5468_);
v___x_5499_ = v_reuseFailAlloc_5506_;
goto v_reusejp_5498_;
}
v_reusejp_5498_:
{
lean_object* v___x_5501_; 
if (v_isShared_5491_ == 0)
{
lean_ctor_set(v___x_5490_, 3, v_r_5468_);
lean_ctor_set(v___x_5490_, 0, v___x_5378_);
v___x_5501_ = v___x_5490_;
goto v_reusejp_5500_;
}
else
{
lean_object* v_reuseFailAlloc_5505_; 
v_reuseFailAlloc_5505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5505_, 0, v___x_5378_);
lean_ctor_set(v_reuseFailAlloc_5505_, 1, v_k_5487_);
lean_ctor_set(v_reuseFailAlloc_5505_, 2, v_v_5488_);
lean_ctor_set(v_reuseFailAlloc_5505_, 3, v_r_5468_);
lean_ctor_set(v_reuseFailAlloc_5505_, 4, v_r_5468_);
v___x_5501_ = v_reuseFailAlloc_5505_;
goto v_reusejp_5500_;
}
v_reusejp_5500_:
{
lean_object* v___x_5503_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v___x_5501_);
lean_ctor_set(v___x_5374_, 3, v___x_5499_);
lean_ctor_set(v___x_5374_, 2, v_v_5493_);
lean_ctor_set(v___x_5374_, 1, v_k_5492_);
lean_ctor_set(v___x_5374_, 0, v___x_5497_);
v___x_5503_ = v___x_5374_;
goto v_reusejp_5502_;
}
else
{
lean_object* v_reuseFailAlloc_5504_; 
v_reuseFailAlloc_5504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5504_, 0, v___x_5497_);
lean_ctor_set(v_reuseFailAlloc_5504_, 1, v_k_5492_);
lean_ctor_set(v_reuseFailAlloc_5504_, 2, v_v_5493_);
lean_ctor_set(v_reuseFailAlloc_5504_, 3, v___x_5499_);
lean_ctor_set(v_reuseFailAlloc_5504_, 4, v___x_5501_);
v___x_5503_ = v_reuseFailAlloc_5504_;
goto v_reusejp_5502_;
}
v_reusejp_5502_:
{
return v___x_5503_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_5515_; 
v_r_5515_ = lean_ctor_get(v_r_5372_, 4);
lean_inc(v_r_5515_);
if (lean_obj_tag(v_r_5515_) == 0)
{
lean_object* v_k_5516_; lean_object* v_v_5517_; lean_object* v___x_5519_; uint8_t v_isShared_5520_; uint8_t v_isSharedCheck_5528_; 
v_k_5516_ = lean_ctor_get(v_r_5372_, 1);
v_v_5517_ = lean_ctor_get(v_r_5372_, 2);
v_isSharedCheck_5528_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5528_ == 0)
{
lean_object* v_unused_5529_; lean_object* v_unused_5530_; lean_object* v_unused_5531_; 
v_unused_5529_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5529_);
v_unused_5530_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5530_);
v_unused_5531_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5531_);
v___x_5519_ = v_r_5372_;
v_isShared_5520_ = v_isSharedCheck_5528_;
goto v_resetjp_5518_;
}
else
{
lean_inc(v_v_5517_);
lean_inc(v_k_5516_);
lean_dec(v_r_5372_);
v___x_5519_ = lean_box(0);
v_isShared_5520_ = v_isSharedCheck_5528_;
goto v_resetjp_5518_;
}
v_resetjp_5518_:
{
lean_object* v___x_5521_; lean_object* v___x_5523_; 
v___x_5521_ = lean_unsigned_to_nat(3u);
if (v_isShared_5520_ == 0)
{
lean_ctor_set(v___x_5519_, 4, v_l_5467_);
lean_ctor_set(v___x_5519_, 2, v_v_5370_);
lean_ctor_set(v___x_5519_, 1, v_k_5369_);
lean_ctor_set(v___x_5519_, 0, v___x_5378_);
v___x_5523_ = v___x_5519_;
goto v_reusejp_5522_;
}
else
{
lean_object* v_reuseFailAlloc_5527_; 
v_reuseFailAlloc_5527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5527_, 0, v___x_5378_);
lean_ctor_set(v_reuseFailAlloc_5527_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5527_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5527_, 3, v_l_5467_);
lean_ctor_set(v_reuseFailAlloc_5527_, 4, v_l_5467_);
v___x_5523_ = v_reuseFailAlloc_5527_;
goto v_reusejp_5522_;
}
v_reusejp_5522_:
{
lean_object* v___x_5525_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_r_5515_);
lean_ctor_set(v___x_5374_, 3, v___x_5523_);
lean_ctor_set(v___x_5374_, 2, v_v_5517_);
lean_ctor_set(v___x_5374_, 1, v_k_5516_);
lean_ctor_set(v___x_5374_, 0, v___x_5521_);
v___x_5525_ = v___x_5374_;
goto v_reusejp_5524_;
}
else
{
lean_object* v_reuseFailAlloc_5526_; 
v_reuseFailAlloc_5526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5526_, 0, v___x_5521_);
lean_ctor_set(v_reuseFailAlloc_5526_, 1, v_k_5516_);
lean_ctor_set(v_reuseFailAlloc_5526_, 2, v_v_5517_);
lean_ctor_set(v_reuseFailAlloc_5526_, 3, v___x_5523_);
lean_ctor_set(v_reuseFailAlloc_5526_, 4, v_r_5515_);
v___x_5525_ = v_reuseFailAlloc_5526_;
goto v_reusejp_5524_;
}
v_reusejp_5524_:
{
return v___x_5525_;
}
}
}
}
else
{
lean_object* v_size_5532_; lean_object* v_k_5533_; lean_object* v_v_5534_; lean_object* v___x_5536_; uint8_t v_isShared_5537_; uint8_t v_isSharedCheck_5545_; 
v_size_5532_ = lean_ctor_get(v_r_5372_, 0);
v_k_5533_ = lean_ctor_get(v_r_5372_, 1);
v_v_5534_ = lean_ctor_get(v_r_5372_, 2);
v_isSharedCheck_5545_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5545_ == 0)
{
lean_object* v_unused_5546_; lean_object* v_unused_5547_; 
v_unused_5546_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5546_);
v_unused_5547_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5547_);
v___x_5536_ = v_r_5372_;
v_isShared_5537_ = v_isSharedCheck_5545_;
goto v_resetjp_5535_;
}
else
{
lean_inc(v_v_5534_);
lean_inc(v_k_5533_);
lean_inc(v_size_5532_);
lean_dec(v_r_5372_);
v___x_5536_ = lean_box(0);
v_isShared_5537_ = v_isSharedCheck_5545_;
goto v_resetjp_5535_;
}
v_resetjp_5535_:
{
lean_object* v___x_5539_; 
if (v_isShared_5537_ == 0)
{
lean_ctor_set(v___x_5536_, 3, v_r_5515_);
v___x_5539_ = v___x_5536_;
goto v_reusejp_5538_;
}
else
{
lean_object* v_reuseFailAlloc_5544_; 
v_reuseFailAlloc_5544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5544_, 0, v_size_5532_);
lean_ctor_set(v_reuseFailAlloc_5544_, 1, v_k_5533_);
lean_ctor_set(v_reuseFailAlloc_5544_, 2, v_v_5534_);
lean_ctor_set(v_reuseFailAlloc_5544_, 3, v_r_5515_);
lean_ctor_set(v_reuseFailAlloc_5544_, 4, v_r_5515_);
v___x_5539_ = v_reuseFailAlloc_5544_;
goto v_reusejp_5538_;
}
v_reusejp_5538_:
{
lean_object* v___x_5540_; lean_object* v___x_5542_; 
v___x_5540_ = lean_unsigned_to_nat(2u);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v___x_5539_);
lean_ctor_set(v___x_5374_, 3, v_r_5515_);
lean_ctor_set(v___x_5374_, 0, v___x_5540_);
v___x_5542_ = v___x_5374_;
goto v_reusejp_5541_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v___x_5540_);
lean_ctor_set(v_reuseFailAlloc_5543_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5543_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5543_, 3, v_r_5515_);
lean_ctor_set(v_reuseFailAlloc_5543_, 4, v___x_5539_);
v___x_5542_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5541_;
}
v_reusejp_5541_:
{
return v___x_5542_;
}
}
}
}
}
}
else
{
lean_object* v___x_5549_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 3, v_r_5372_);
lean_ctor_set(v___x_5374_, 0, v___x_5378_);
v___x_5549_ = v___x_5374_;
goto v_reusejp_5548_;
}
else
{
lean_object* v_reuseFailAlloc_5550_; 
v_reuseFailAlloc_5550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5550_, 0, v___x_5378_);
lean_ctor_set(v_reuseFailAlloc_5550_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5550_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5550_, 3, v_r_5372_);
lean_ctor_set(v_reuseFailAlloc_5550_, 4, v_r_5372_);
v___x_5549_ = v_reuseFailAlloc_5550_;
goto v_reusejp_5548_;
}
v_reusejp_5548_:
{
return v___x_5549_;
}
}
}
}
case 1:
{
lean_del_object(v___x_5374_);
lean_dec(v_v_5370_);
lean_dec(v_k_5369_);
if (lean_obj_tag(v_l_5371_) == 0)
{
if (lean_obj_tag(v_r_5372_) == 0)
{
lean_object* v_size_5551_; lean_object* v_k_5552_; lean_object* v_v_5553_; lean_object* v_l_5554_; lean_object* v_r_5555_; lean_object* v_size_5556_; lean_object* v_k_5557_; lean_object* v_v_5558_; lean_object* v_l_5559_; lean_object* v_r_5560_; lean_object* v___x_5561_; uint8_t v___x_5562_; 
v_size_5551_ = lean_ctor_get(v_l_5371_, 0);
v_k_5552_ = lean_ctor_get(v_l_5371_, 1);
v_v_5553_ = lean_ctor_get(v_l_5371_, 2);
v_l_5554_ = lean_ctor_get(v_l_5371_, 3);
v_r_5555_ = lean_ctor_get(v_l_5371_, 4);
lean_inc(v_r_5555_);
v_size_5556_ = lean_ctor_get(v_r_5372_, 0);
v_k_5557_ = lean_ctor_get(v_r_5372_, 1);
v_v_5558_ = lean_ctor_get(v_r_5372_, 2);
v_l_5559_ = lean_ctor_get(v_r_5372_, 3);
lean_inc(v_l_5559_);
v_r_5560_ = lean_ctor_get(v_r_5372_, 4);
v___x_5561_ = lean_unsigned_to_nat(1u);
v___x_5562_ = lean_nat_dec_lt(v_size_5551_, v_size_5556_);
if (v___x_5562_ == 0)
{
lean_object* v___x_5564_; uint8_t v_isShared_5565_; uint8_t v_isSharedCheck_5698_; 
lean_inc(v_l_5554_);
lean_inc(v_v_5553_);
lean_inc(v_k_5552_);
v_isSharedCheck_5698_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5698_ == 0)
{
lean_object* v_unused_5699_; lean_object* v_unused_5700_; lean_object* v_unused_5701_; lean_object* v_unused_5702_; lean_object* v_unused_5703_; 
v_unused_5699_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5699_);
v_unused_5700_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5700_);
v_unused_5701_ = lean_ctor_get(v_l_5371_, 2);
lean_dec(v_unused_5701_);
v_unused_5702_ = lean_ctor_get(v_l_5371_, 1);
lean_dec(v_unused_5702_);
v_unused_5703_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5703_);
v___x_5564_ = v_l_5371_;
v_isShared_5565_ = v_isSharedCheck_5698_;
goto v_resetjp_5563_;
}
else
{
lean_dec(v_l_5371_);
v___x_5564_ = lean_box(0);
v_isShared_5565_ = v_isSharedCheck_5698_;
goto v_resetjp_5563_;
}
v_resetjp_5563_:
{
lean_object* v___x_5566_; lean_object* v_tree_5567_; 
v___x_5566_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_5552_, v_v_5553_, v_l_5554_, v_r_5555_);
v_tree_5567_ = lean_ctor_get(v___x_5566_, 2);
if (lean_obj_tag(v_tree_5567_) == 0)
{
lean_object* v_k_5568_; lean_object* v_v_5569_; lean_object* v_size_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; uint8_t v___x_5573_; 
lean_inc_ref(v_tree_5567_);
v_k_5568_ = lean_ctor_get(v___x_5566_, 0);
lean_inc(v_k_5568_);
v_v_5569_ = lean_ctor_get(v___x_5566_, 1);
lean_inc(v_v_5569_);
lean_dec_ref(v___x_5566_);
v_size_5570_ = lean_ctor_get(v_tree_5567_, 0);
v___x_5571_ = lean_unsigned_to_nat(3u);
v___x_5572_ = lean_nat_mul(v___x_5571_, v_size_5570_);
v___x_5573_ = lean_nat_dec_lt(v___x_5572_, v_size_5556_);
lean_dec(v___x_5572_);
if (v___x_5573_ == 0)
{
lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5577_; 
lean_dec(v_l_5559_);
v___x_5574_ = lean_nat_add(v___x_5561_, v_size_5570_);
v___x_5575_ = lean_nat_add(v___x_5574_, v_size_5556_);
lean_dec(v___x_5574_);
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v_r_5372_);
lean_ctor_set(v___x_5564_, 3, v_tree_5567_);
lean_ctor_set(v___x_5564_, 2, v_v_5569_);
lean_ctor_set(v___x_5564_, 1, v_k_5568_);
lean_ctor_set(v___x_5564_, 0, v___x_5575_);
v___x_5577_ = v___x_5564_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5578_; 
v_reuseFailAlloc_5578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5578_, 0, v___x_5575_);
lean_ctor_set(v_reuseFailAlloc_5578_, 1, v_k_5568_);
lean_ctor_set(v_reuseFailAlloc_5578_, 2, v_v_5569_);
lean_ctor_set(v_reuseFailAlloc_5578_, 3, v_tree_5567_);
lean_ctor_set(v_reuseFailAlloc_5578_, 4, v_r_5372_);
v___x_5577_ = v_reuseFailAlloc_5578_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
return v___x_5577_;
}
}
else
{
lean_object* v___x_5580_; uint8_t v_isShared_5581_; uint8_t v_isSharedCheck_5633_; 
lean_inc(v_r_5560_);
lean_inc(v_v_5558_);
lean_inc(v_k_5557_);
lean_inc(v_size_5556_);
v_isSharedCheck_5633_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5633_ == 0)
{
lean_object* v_unused_5634_; lean_object* v_unused_5635_; lean_object* v_unused_5636_; lean_object* v_unused_5637_; lean_object* v_unused_5638_; 
v_unused_5634_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5634_);
v_unused_5635_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5635_);
v_unused_5636_ = lean_ctor_get(v_r_5372_, 2);
lean_dec(v_unused_5636_);
v_unused_5637_ = lean_ctor_get(v_r_5372_, 1);
lean_dec(v_unused_5637_);
v_unused_5638_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5638_);
v___x_5580_ = v_r_5372_;
v_isShared_5581_ = v_isSharedCheck_5633_;
goto v_resetjp_5579_;
}
else
{
lean_dec(v_r_5372_);
v___x_5580_ = lean_box(0);
v_isShared_5581_ = v_isSharedCheck_5633_;
goto v_resetjp_5579_;
}
v_resetjp_5579_:
{
lean_object* v_size_5582_; lean_object* v_k_5583_; lean_object* v_v_5584_; lean_object* v_l_5585_; lean_object* v_r_5586_; lean_object* v_size_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; uint8_t v___x_5590_; 
v_size_5582_ = lean_ctor_get(v_l_5559_, 0);
v_k_5583_ = lean_ctor_get(v_l_5559_, 1);
v_v_5584_ = lean_ctor_get(v_l_5559_, 2);
v_l_5585_ = lean_ctor_get(v_l_5559_, 3);
v_r_5586_ = lean_ctor_get(v_l_5559_, 4);
v_size_5587_ = lean_ctor_get(v_r_5560_, 0);
v___x_5588_ = lean_unsigned_to_nat(2u);
v___x_5589_ = lean_nat_mul(v___x_5588_, v_size_5587_);
v___x_5590_ = lean_nat_dec_lt(v_size_5582_, v___x_5589_);
lean_dec(v___x_5589_);
if (v___x_5590_ == 0)
{
lean_object* v___x_5592_; uint8_t v_isShared_5593_; uint8_t v_isSharedCheck_5618_; 
lean_inc(v_r_5586_);
lean_inc(v_l_5585_);
lean_inc(v_v_5584_);
lean_inc(v_k_5583_);
v_isSharedCheck_5618_ = !lean_is_exclusive(v_l_5559_);
if (v_isSharedCheck_5618_ == 0)
{
lean_object* v_unused_5619_; lean_object* v_unused_5620_; lean_object* v_unused_5621_; lean_object* v_unused_5622_; lean_object* v_unused_5623_; 
v_unused_5619_ = lean_ctor_get(v_l_5559_, 4);
lean_dec(v_unused_5619_);
v_unused_5620_ = lean_ctor_get(v_l_5559_, 3);
lean_dec(v_unused_5620_);
v_unused_5621_ = lean_ctor_get(v_l_5559_, 2);
lean_dec(v_unused_5621_);
v_unused_5622_ = lean_ctor_get(v_l_5559_, 1);
lean_dec(v_unused_5622_);
v_unused_5623_ = lean_ctor_get(v_l_5559_, 0);
lean_dec(v_unused_5623_);
v___x_5592_ = v_l_5559_;
v_isShared_5593_ = v_isSharedCheck_5618_;
goto v_resetjp_5591_;
}
else
{
lean_dec(v_l_5559_);
v___x_5592_ = lean_box(0);
v_isShared_5593_ = v_isSharedCheck_5618_;
goto v_resetjp_5591_;
}
v_resetjp_5591_:
{
lean_object* v___x_5594_; lean_object* v___x_5595_; lean_object* v___y_5597_; lean_object* v___y_5598_; lean_object* v___y_5599_; lean_object* v___y_5608_; 
v___x_5594_ = lean_nat_add(v___x_5561_, v_size_5570_);
v___x_5595_ = lean_nat_add(v___x_5594_, v_size_5556_);
lean_dec(v_size_5556_);
if (lean_obj_tag(v_l_5585_) == 0)
{
lean_object* v_size_5616_; 
v_size_5616_ = lean_ctor_get(v_l_5585_, 0);
lean_inc(v_size_5616_);
v___y_5608_ = v_size_5616_;
goto v___jp_5607_;
}
else
{
lean_object* v___x_5617_; 
v___x_5617_ = lean_unsigned_to_nat(0u);
v___y_5608_ = v___x_5617_;
goto v___jp_5607_;
}
v___jp_5596_:
{
lean_object* v___x_5600_; lean_object* v___x_5602_; 
v___x_5600_ = lean_nat_add(v___y_5598_, v___y_5599_);
lean_dec(v___y_5599_);
lean_dec(v___y_5598_);
if (v_isShared_5593_ == 0)
{
lean_ctor_set(v___x_5592_, 4, v_r_5560_);
lean_ctor_set(v___x_5592_, 3, v_r_5586_);
lean_ctor_set(v___x_5592_, 2, v_v_5558_);
lean_ctor_set(v___x_5592_, 1, v_k_5557_);
lean_ctor_set(v___x_5592_, 0, v___x_5600_);
v___x_5602_ = v___x_5592_;
goto v_reusejp_5601_;
}
else
{
lean_object* v_reuseFailAlloc_5606_; 
v_reuseFailAlloc_5606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5606_, 0, v___x_5600_);
lean_ctor_set(v_reuseFailAlloc_5606_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5606_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5606_, 3, v_r_5586_);
lean_ctor_set(v_reuseFailAlloc_5606_, 4, v_r_5560_);
v___x_5602_ = v_reuseFailAlloc_5606_;
goto v_reusejp_5601_;
}
v_reusejp_5601_:
{
lean_object* v___x_5604_; 
if (v_isShared_5581_ == 0)
{
lean_ctor_set(v___x_5580_, 4, v___x_5602_);
lean_ctor_set(v___x_5580_, 3, v___y_5597_);
lean_ctor_set(v___x_5580_, 2, v_v_5584_);
lean_ctor_set(v___x_5580_, 1, v_k_5583_);
lean_ctor_set(v___x_5580_, 0, v___x_5595_);
v___x_5604_ = v___x_5580_;
goto v_reusejp_5603_;
}
else
{
lean_object* v_reuseFailAlloc_5605_; 
v_reuseFailAlloc_5605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5605_, 0, v___x_5595_);
lean_ctor_set(v_reuseFailAlloc_5605_, 1, v_k_5583_);
lean_ctor_set(v_reuseFailAlloc_5605_, 2, v_v_5584_);
lean_ctor_set(v_reuseFailAlloc_5605_, 3, v___y_5597_);
lean_ctor_set(v_reuseFailAlloc_5605_, 4, v___x_5602_);
v___x_5604_ = v_reuseFailAlloc_5605_;
goto v_reusejp_5603_;
}
v_reusejp_5603_:
{
return v___x_5604_;
}
}
}
v___jp_5607_:
{
lean_object* v___x_5609_; lean_object* v___x_5611_; 
v___x_5609_ = lean_nat_add(v___x_5594_, v___y_5608_);
lean_dec(v___y_5608_);
lean_dec(v___x_5594_);
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v_l_5585_);
lean_ctor_set(v___x_5564_, 3, v_tree_5567_);
lean_ctor_set(v___x_5564_, 2, v_v_5569_);
lean_ctor_set(v___x_5564_, 1, v_k_5568_);
lean_ctor_set(v___x_5564_, 0, v___x_5609_);
v___x_5611_ = v___x_5564_;
goto v_reusejp_5610_;
}
else
{
lean_object* v_reuseFailAlloc_5615_; 
v_reuseFailAlloc_5615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5615_, 0, v___x_5609_);
lean_ctor_set(v_reuseFailAlloc_5615_, 1, v_k_5568_);
lean_ctor_set(v_reuseFailAlloc_5615_, 2, v_v_5569_);
lean_ctor_set(v_reuseFailAlloc_5615_, 3, v_tree_5567_);
lean_ctor_set(v_reuseFailAlloc_5615_, 4, v_l_5585_);
v___x_5611_ = v_reuseFailAlloc_5615_;
goto v_reusejp_5610_;
}
v_reusejp_5610_:
{
lean_object* v___x_5612_; 
v___x_5612_ = lean_nat_add(v___x_5561_, v_size_5587_);
if (lean_obj_tag(v_r_5586_) == 0)
{
lean_object* v_size_5613_; 
v_size_5613_ = lean_ctor_get(v_r_5586_, 0);
lean_inc(v_size_5613_);
v___y_5597_ = v___x_5611_;
v___y_5598_ = v___x_5612_;
v___y_5599_ = v_size_5613_;
goto v___jp_5596_;
}
else
{
lean_object* v___x_5614_; 
v___x_5614_ = lean_unsigned_to_nat(0u);
v___y_5597_ = v___x_5611_;
v___y_5598_ = v___x_5612_;
v___y_5599_ = v___x_5614_;
goto v___jp_5596_;
}
}
}
}
}
else
{
lean_object* v___x_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5628_; 
v___x_5624_ = lean_nat_add(v___x_5561_, v_size_5570_);
v___x_5625_ = lean_nat_add(v___x_5624_, v_size_5556_);
lean_dec(v_size_5556_);
v___x_5626_ = lean_nat_add(v___x_5624_, v_size_5582_);
lean_dec(v___x_5624_);
if (v_isShared_5581_ == 0)
{
lean_ctor_set(v___x_5580_, 4, v_l_5559_);
lean_ctor_set(v___x_5580_, 3, v_tree_5567_);
lean_ctor_set(v___x_5580_, 2, v_v_5569_);
lean_ctor_set(v___x_5580_, 1, v_k_5568_);
lean_ctor_set(v___x_5580_, 0, v___x_5626_);
v___x_5628_ = v___x_5580_;
goto v_reusejp_5627_;
}
else
{
lean_object* v_reuseFailAlloc_5632_; 
v_reuseFailAlloc_5632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5632_, 0, v___x_5626_);
lean_ctor_set(v_reuseFailAlloc_5632_, 1, v_k_5568_);
lean_ctor_set(v_reuseFailAlloc_5632_, 2, v_v_5569_);
lean_ctor_set(v_reuseFailAlloc_5632_, 3, v_tree_5567_);
lean_ctor_set(v_reuseFailAlloc_5632_, 4, v_l_5559_);
v___x_5628_ = v_reuseFailAlloc_5632_;
goto v_reusejp_5627_;
}
v_reusejp_5627_:
{
lean_object* v___x_5630_; 
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v_r_5560_);
lean_ctor_set(v___x_5564_, 3, v___x_5628_);
lean_ctor_set(v___x_5564_, 2, v_v_5558_);
lean_ctor_set(v___x_5564_, 1, v_k_5557_);
lean_ctor_set(v___x_5564_, 0, v___x_5625_);
v___x_5630_ = v___x_5564_;
goto v_reusejp_5629_;
}
else
{
lean_object* v_reuseFailAlloc_5631_; 
v_reuseFailAlloc_5631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5631_, 0, v___x_5625_);
lean_ctor_set(v_reuseFailAlloc_5631_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5631_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5631_, 3, v___x_5628_);
lean_ctor_set(v_reuseFailAlloc_5631_, 4, v_r_5560_);
v___x_5630_ = v_reuseFailAlloc_5631_;
goto v_reusejp_5629_;
}
v_reusejp_5629_:
{
return v___x_5630_;
}
}
}
}
}
}
else
{
lean_object* v___x_5640_; uint8_t v_isShared_5641_; uint8_t v_isSharedCheck_5692_; 
lean_inc(v_r_5560_);
lean_inc(v_v_5558_);
lean_inc(v_k_5557_);
lean_inc(v_size_5556_);
v_isSharedCheck_5692_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5692_ == 0)
{
lean_object* v_unused_5693_; lean_object* v_unused_5694_; lean_object* v_unused_5695_; lean_object* v_unused_5696_; lean_object* v_unused_5697_; 
v_unused_5693_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5693_);
v_unused_5694_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5694_);
v_unused_5695_ = lean_ctor_get(v_r_5372_, 2);
lean_dec(v_unused_5695_);
v_unused_5696_ = lean_ctor_get(v_r_5372_, 1);
lean_dec(v_unused_5696_);
v_unused_5697_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5697_);
v___x_5640_ = v_r_5372_;
v_isShared_5641_ = v_isSharedCheck_5692_;
goto v_resetjp_5639_;
}
else
{
lean_dec(v_r_5372_);
v___x_5640_ = lean_box(0);
v_isShared_5641_ = v_isSharedCheck_5692_;
goto v_resetjp_5639_;
}
v_resetjp_5639_:
{
if (lean_obj_tag(v_l_5559_) == 0)
{
if (lean_obj_tag(v_r_5560_) == 0)
{
lean_object* v_k_5642_; lean_object* v_v_5643_; lean_object* v_size_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5648_; 
lean_inc(v_tree_5567_);
v_k_5642_ = lean_ctor_get(v___x_5566_, 0);
lean_inc(v_k_5642_);
v_v_5643_ = lean_ctor_get(v___x_5566_, 1);
lean_inc(v_v_5643_);
lean_dec_ref(v___x_5566_);
v_size_5644_ = lean_ctor_get(v_l_5559_, 0);
v___x_5645_ = lean_nat_add(v___x_5561_, v_size_5556_);
lean_dec(v_size_5556_);
v___x_5646_ = lean_nat_add(v___x_5561_, v_size_5644_);
if (v_isShared_5641_ == 0)
{
lean_ctor_set(v___x_5640_, 4, v_l_5559_);
lean_ctor_set(v___x_5640_, 3, v_tree_5567_);
lean_ctor_set(v___x_5640_, 2, v_v_5643_);
lean_ctor_set(v___x_5640_, 1, v_k_5642_);
lean_ctor_set(v___x_5640_, 0, v___x_5646_);
v___x_5648_ = v___x_5640_;
goto v_reusejp_5647_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5646_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v_k_5642_);
lean_ctor_set(v_reuseFailAlloc_5652_, 2, v_v_5643_);
lean_ctor_set(v_reuseFailAlloc_5652_, 3, v_tree_5567_);
lean_ctor_set(v_reuseFailAlloc_5652_, 4, v_l_5559_);
v___x_5648_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5647_;
}
v_reusejp_5647_:
{
lean_object* v___x_5650_; 
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v_r_5560_);
lean_ctor_set(v___x_5564_, 3, v___x_5648_);
lean_ctor_set(v___x_5564_, 2, v_v_5558_);
lean_ctor_set(v___x_5564_, 1, v_k_5557_);
lean_ctor_set(v___x_5564_, 0, v___x_5645_);
v___x_5650_ = v___x_5564_;
goto v_reusejp_5649_;
}
else
{
lean_object* v_reuseFailAlloc_5651_; 
v_reuseFailAlloc_5651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5651_, 0, v___x_5645_);
lean_ctor_set(v_reuseFailAlloc_5651_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5651_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5651_, 3, v___x_5648_);
lean_ctor_set(v_reuseFailAlloc_5651_, 4, v_r_5560_);
v___x_5650_ = v_reuseFailAlloc_5651_;
goto v_reusejp_5649_;
}
v_reusejp_5649_:
{
return v___x_5650_;
}
}
}
else
{
lean_object* v_k_5653_; lean_object* v_v_5654_; lean_object* v_k_5655_; lean_object* v_v_5656_; lean_object* v___x_5658_; uint8_t v_isShared_5659_; uint8_t v_isSharedCheck_5670_; 
lean_dec(v_size_5556_);
v_k_5653_ = lean_ctor_get(v___x_5566_, 0);
lean_inc(v_k_5653_);
v_v_5654_ = lean_ctor_get(v___x_5566_, 1);
lean_inc(v_v_5654_);
lean_dec_ref(v___x_5566_);
v_k_5655_ = lean_ctor_get(v_l_5559_, 1);
v_v_5656_ = lean_ctor_get(v_l_5559_, 2);
v_isSharedCheck_5670_ = !lean_is_exclusive(v_l_5559_);
if (v_isSharedCheck_5670_ == 0)
{
lean_object* v_unused_5671_; lean_object* v_unused_5672_; lean_object* v_unused_5673_; 
v_unused_5671_ = lean_ctor_get(v_l_5559_, 4);
lean_dec(v_unused_5671_);
v_unused_5672_ = lean_ctor_get(v_l_5559_, 3);
lean_dec(v_unused_5672_);
v_unused_5673_ = lean_ctor_get(v_l_5559_, 0);
lean_dec(v_unused_5673_);
v___x_5658_ = v_l_5559_;
v_isShared_5659_ = v_isSharedCheck_5670_;
goto v_resetjp_5657_;
}
else
{
lean_inc(v_v_5656_);
lean_inc(v_k_5655_);
lean_dec(v_l_5559_);
v___x_5658_ = lean_box(0);
v_isShared_5659_ = v_isSharedCheck_5670_;
goto v_resetjp_5657_;
}
v_resetjp_5657_:
{
lean_object* v___x_5660_; lean_object* v___x_5662_; 
v___x_5660_ = lean_unsigned_to_nat(3u);
if (v_isShared_5659_ == 0)
{
lean_ctor_set(v___x_5658_, 4, v_r_5560_);
lean_ctor_set(v___x_5658_, 3, v_r_5560_);
lean_ctor_set(v___x_5658_, 2, v_v_5654_);
lean_ctor_set(v___x_5658_, 1, v_k_5653_);
lean_ctor_set(v___x_5658_, 0, v___x_5561_);
v___x_5662_ = v___x_5658_;
goto v_reusejp_5661_;
}
else
{
lean_object* v_reuseFailAlloc_5669_; 
v_reuseFailAlloc_5669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5669_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5669_, 1, v_k_5653_);
lean_ctor_set(v_reuseFailAlloc_5669_, 2, v_v_5654_);
lean_ctor_set(v_reuseFailAlloc_5669_, 3, v_r_5560_);
lean_ctor_set(v_reuseFailAlloc_5669_, 4, v_r_5560_);
v___x_5662_ = v_reuseFailAlloc_5669_;
goto v_reusejp_5661_;
}
v_reusejp_5661_:
{
lean_object* v___x_5664_; 
if (v_isShared_5641_ == 0)
{
lean_ctor_set(v___x_5640_, 3, v_r_5560_);
lean_ctor_set(v___x_5640_, 0, v___x_5561_);
v___x_5664_ = v___x_5640_;
goto v_reusejp_5663_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5668_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5668_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5668_, 3, v_r_5560_);
lean_ctor_set(v_reuseFailAlloc_5668_, 4, v_r_5560_);
v___x_5664_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5663_;
}
v_reusejp_5663_:
{
lean_object* v___x_5666_; 
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v___x_5664_);
lean_ctor_set(v___x_5564_, 3, v___x_5662_);
lean_ctor_set(v___x_5564_, 2, v_v_5656_);
lean_ctor_set(v___x_5564_, 1, v_k_5655_);
lean_ctor_set(v___x_5564_, 0, v___x_5660_);
v___x_5666_ = v___x_5564_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5667_; 
v_reuseFailAlloc_5667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5667_, 0, v___x_5660_);
lean_ctor_set(v_reuseFailAlloc_5667_, 1, v_k_5655_);
lean_ctor_set(v_reuseFailAlloc_5667_, 2, v_v_5656_);
lean_ctor_set(v_reuseFailAlloc_5667_, 3, v___x_5662_);
lean_ctor_set(v_reuseFailAlloc_5667_, 4, v___x_5664_);
v___x_5666_ = v_reuseFailAlloc_5667_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
return v___x_5666_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_5560_) == 0)
{
lean_object* v_k_5674_; lean_object* v_v_5675_; lean_object* v___x_5676_; lean_object* v___x_5678_; 
lean_dec(v_size_5556_);
v_k_5674_ = lean_ctor_get(v___x_5566_, 0);
lean_inc(v_k_5674_);
v_v_5675_ = lean_ctor_get(v___x_5566_, 1);
lean_inc(v_v_5675_);
lean_dec_ref(v___x_5566_);
v___x_5676_ = lean_unsigned_to_nat(3u);
if (v_isShared_5641_ == 0)
{
lean_ctor_set(v___x_5640_, 4, v_l_5559_);
lean_ctor_set(v___x_5640_, 2, v_v_5675_);
lean_ctor_set(v___x_5640_, 1, v_k_5674_);
lean_ctor_set(v___x_5640_, 0, v___x_5561_);
v___x_5678_ = v___x_5640_;
goto v_reusejp_5677_;
}
else
{
lean_object* v_reuseFailAlloc_5682_; 
v_reuseFailAlloc_5682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5682_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5682_, 1, v_k_5674_);
lean_ctor_set(v_reuseFailAlloc_5682_, 2, v_v_5675_);
lean_ctor_set(v_reuseFailAlloc_5682_, 3, v_l_5559_);
lean_ctor_set(v_reuseFailAlloc_5682_, 4, v_l_5559_);
v___x_5678_ = v_reuseFailAlloc_5682_;
goto v_reusejp_5677_;
}
v_reusejp_5677_:
{
lean_object* v___x_5680_; 
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v_r_5560_);
lean_ctor_set(v___x_5564_, 3, v___x_5678_);
lean_ctor_set(v___x_5564_, 2, v_v_5558_);
lean_ctor_set(v___x_5564_, 1, v_k_5557_);
lean_ctor_set(v___x_5564_, 0, v___x_5676_);
v___x_5680_ = v___x_5564_;
goto v_reusejp_5679_;
}
else
{
lean_object* v_reuseFailAlloc_5681_; 
v_reuseFailAlloc_5681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5681_, 0, v___x_5676_);
lean_ctor_set(v_reuseFailAlloc_5681_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5681_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5681_, 3, v___x_5678_);
lean_ctor_set(v_reuseFailAlloc_5681_, 4, v_r_5560_);
v___x_5680_ = v_reuseFailAlloc_5681_;
goto v_reusejp_5679_;
}
v_reusejp_5679_:
{
return v___x_5680_;
}
}
}
else
{
lean_object* v_k_5683_; lean_object* v_v_5684_; lean_object* v___x_5686_; 
v_k_5683_ = lean_ctor_get(v___x_5566_, 0);
lean_inc(v_k_5683_);
v_v_5684_ = lean_ctor_get(v___x_5566_, 1);
lean_inc(v_v_5684_);
lean_dec_ref(v___x_5566_);
if (v_isShared_5641_ == 0)
{
lean_ctor_set(v___x_5640_, 3, v_r_5560_);
v___x_5686_ = v___x_5640_;
goto v_reusejp_5685_;
}
else
{
lean_object* v_reuseFailAlloc_5691_; 
v_reuseFailAlloc_5691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5691_, 0, v_size_5556_);
lean_ctor_set(v_reuseFailAlloc_5691_, 1, v_k_5557_);
lean_ctor_set(v_reuseFailAlloc_5691_, 2, v_v_5558_);
lean_ctor_set(v_reuseFailAlloc_5691_, 3, v_r_5560_);
lean_ctor_set(v_reuseFailAlloc_5691_, 4, v_r_5560_);
v___x_5686_ = v_reuseFailAlloc_5691_;
goto v_reusejp_5685_;
}
v_reusejp_5685_:
{
lean_object* v___x_5687_; lean_object* v___x_5689_; 
v___x_5687_ = lean_unsigned_to_nat(2u);
if (v_isShared_5565_ == 0)
{
lean_ctor_set(v___x_5564_, 4, v___x_5686_);
lean_ctor_set(v___x_5564_, 3, v_r_5560_);
lean_ctor_set(v___x_5564_, 2, v_v_5684_);
lean_ctor_set(v___x_5564_, 1, v_k_5683_);
lean_ctor_set(v___x_5564_, 0, v___x_5687_);
v___x_5689_ = v___x_5564_;
goto v_reusejp_5688_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v___x_5687_);
lean_ctor_set(v_reuseFailAlloc_5690_, 1, v_k_5683_);
lean_ctor_set(v_reuseFailAlloc_5690_, 2, v_v_5684_);
lean_ctor_set(v_reuseFailAlloc_5690_, 3, v_r_5560_);
lean_ctor_set(v_reuseFailAlloc_5690_, 4, v___x_5686_);
v___x_5689_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5688_;
}
v_reusejp_5688_:
{
return v___x_5689_;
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
lean_object* v___x_5705_; uint8_t v_isShared_5706_; uint8_t v_isSharedCheck_5856_; 
lean_inc(v_r_5560_);
lean_inc(v_v_5558_);
lean_inc(v_k_5557_);
v_isSharedCheck_5856_ = !lean_is_exclusive(v_r_5372_);
if (v_isSharedCheck_5856_ == 0)
{
lean_object* v_unused_5857_; lean_object* v_unused_5858_; lean_object* v_unused_5859_; lean_object* v_unused_5860_; lean_object* v_unused_5861_; 
v_unused_5857_ = lean_ctor_get(v_r_5372_, 4);
lean_dec(v_unused_5857_);
v_unused_5858_ = lean_ctor_get(v_r_5372_, 3);
lean_dec(v_unused_5858_);
v_unused_5859_ = lean_ctor_get(v_r_5372_, 2);
lean_dec(v_unused_5859_);
v_unused_5860_ = lean_ctor_get(v_r_5372_, 1);
lean_dec(v_unused_5860_);
v_unused_5861_ = lean_ctor_get(v_r_5372_, 0);
lean_dec(v_unused_5861_);
v___x_5705_ = v_r_5372_;
v_isShared_5706_ = v_isSharedCheck_5856_;
goto v_resetjp_5704_;
}
else
{
lean_dec(v_r_5372_);
v___x_5705_ = lean_box(0);
v_isShared_5706_ = v_isSharedCheck_5856_;
goto v_resetjp_5704_;
}
v_resetjp_5704_:
{
lean_object* v___x_5707_; lean_object* v_tree_5708_; 
v___x_5707_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_5557_, v_v_5558_, v_l_5559_, v_r_5560_);
v_tree_5708_ = lean_ctor_get(v___x_5707_, 2);
lean_inc(v_tree_5708_);
if (lean_obj_tag(v_tree_5708_) == 0)
{
lean_object* v_k_5709_; lean_object* v_v_5710_; lean_object* v_size_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; uint8_t v___x_5714_; 
v_k_5709_ = lean_ctor_get(v___x_5707_, 0);
lean_inc(v_k_5709_);
v_v_5710_ = lean_ctor_get(v___x_5707_, 1);
lean_inc(v_v_5710_);
lean_dec_ref(v___x_5707_);
v_size_5711_ = lean_ctor_get(v_tree_5708_, 0);
v___x_5712_ = lean_unsigned_to_nat(3u);
v___x_5713_ = lean_nat_mul(v___x_5712_, v_size_5711_);
v___x_5714_ = lean_nat_dec_lt(v___x_5713_, v_size_5551_);
lean_dec(v___x_5713_);
if (v___x_5714_ == 0)
{
lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5718_; 
lean_dec(v_r_5555_);
v___x_5715_ = lean_nat_add(v___x_5561_, v_size_5551_);
v___x_5716_ = lean_nat_add(v___x_5715_, v_size_5711_);
lean_dec(v___x_5715_);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_tree_5708_);
lean_ctor_set(v___x_5705_, 3, v_l_5371_);
lean_ctor_set(v___x_5705_, 2, v_v_5710_);
lean_ctor_set(v___x_5705_, 1, v_k_5709_);
lean_ctor_set(v___x_5705_, 0, v___x_5716_);
v___x_5718_ = v___x_5705_;
goto v_reusejp_5717_;
}
else
{
lean_object* v_reuseFailAlloc_5719_; 
v_reuseFailAlloc_5719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5719_, 0, v___x_5716_);
lean_ctor_set(v_reuseFailAlloc_5719_, 1, v_k_5709_);
lean_ctor_set(v_reuseFailAlloc_5719_, 2, v_v_5710_);
lean_ctor_set(v_reuseFailAlloc_5719_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_5719_, 4, v_tree_5708_);
v___x_5718_ = v_reuseFailAlloc_5719_;
goto v_reusejp_5717_;
}
v_reusejp_5717_:
{
return v___x_5718_;
}
}
else
{
lean_object* v___x_5721_; uint8_t v_isShared_5722_; uint8_t v_isSharedCheck_5785_; 
lean_inc(v_l_5554_);
lean_inc(v_v_5553_);
lean_inc(v_k_5552_);
lean_inc(v_size_5551_);
v_isSharedCheck_5785_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5785_ == 0)
{
lean_object* v_unused_5786_; lean_object* v_unused_5787_; lean_object* v_unused_5788_; lean_object* v_unused_5789_; lean_object* v_unused_5790_; 
v_unused_5786_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5786_);
v_unused_5787_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5787_);
v_unused_5788_ = lean_ctor_get(v_l_5371_, 2);
lean_dec(v_unused_5788_);
v_unused_5789_ = lean_ctor_get(v_l_5371_, 1);
lean_dec(v_unused_5789_);
v_unused_5790_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5790_);
v___x_5721_ = v_l_5371_;
v_isShared_5722_ = v_isSharedCheck_5785_;
goto v_resetjp_5720_;
}
else
{
lean_dec(v_l_5371_);
v___x_5721_ = lean_box(0);
v_isShared_5722_ = v_isSharedCheck_5785_;
goto v_resetjp_5720_;
}
v_resetjp_5720_:
{
lean_object* v_size_5723_; lean_object* v_size_5724_; lean_object* v_k_5725_; lean_object* v_v_5726_; lean_object* v_l_5727_; lean_object* v_r_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; uint8_t v___x_5731_; 
v_size_5723_ = lean_ctor_get(v_l_5554_, 0);
v_size_5724_ = lean_ctor_get(v_r_5555_, 0);
v_k_5725_ = lean_ctor_get(v_r_5555_, 1);
v_v_5726_ = lean_ctor_get(v_r_5555_, 2);
v_l_5727_ = lean_ctor_get(v_r_5555_, 3);
v_r_5728_ = lean_ctor_get(v_r_5555_, 4);
v___x_5729_ = lean_unsigned_to_nat(2u);
v___x_5730_ = lean_nat_mul(v___x_5729_, v_size_5723_);
v___x_5731_ = lean_nat_dec_lt(v_size_5724_, v___x_5730_);
lean_dec(v___x_5730_);
if (v___x_5731_ == 0)
{
lean_object* v___x_5733_; uint8_t v_isShared_5734_; uint8_t v_isSharedCheck_5769_; 
lean_inc(v_r_5728_);
lean_inc(v_l_5727_);
lean_inc(v_v_5726_);
lean_inc(v_k_5725_);
lean_del_object(v___x_5721_);
v_isSharedCheck_5769_ = !lean_is_exclusive(v_r_5555_);
if (v_isSharedCheck_5769_ == 0)
{
lean_object* v_unused_5770_; lean_object* v_unused_5771_; lean_object* v_unused_5772_; lean_object* v_unused_5773_; lean_object* v_unused_5774_; 
v_unused_5770_ = lean_ctor_get(v_r_5555_, 4);
lean_dec(v_unused_5770_);
v_unused_5771_ = lean_ctor_get(v_r_5555_, 3);
lean_dec(v_unused_5771_);
v_unused_5772_ = lean_ctor_get(v_r_5555_, 2);
lean_dec(v_unused_5772_);
v_unused_5773_ = lean_ctor_get(v_r_5555_, 1);
lean_dec(v_unused_5773_);
v_unused_5774_ = lean_ctor_get(v_r_5555_, 0);
lean_dec(v_unused_5774_);
v___x_5733_ = v_r_5555_;
v_isShared_5734_ = v_isSharedCheck_5769_;
goto v_resetjp_5732_;
}
else
{
lean_dec(v_r_5555_);
v___x_5733_ = lean_box(0);
v_isShared_5734_ = v_isSharedCheck_5769_;
goto v_resetjp_5732_;
}
v_resetjp_5732_:
{
lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v___x_5757_; lean_object* v___y_5759_; 
v___x_5735_ = lean_nat_add(v___x_5561_, v_size_5551_);
lean_dec(v_size_5551_);
v___x_5736_ = lean_nat_add(v___x_5735_, v_size_5711_);
lean_dec(v___x_5735_);
v___x_5757_ = lean_nat_add(v___x_5561_, v_size_5723_);
if (lean_obj_tag(v_l_5727_) == 0)
{
lean_object* v_size_5767_; 
v_size_5767_ = lean_ctor_get(v_l_5727_, 0);
lean_inc(v_size_5767_);
v___y_5759_ = v_size_5767_;
goto v___jp_5758_;
}
else
{
lean_object* v___x_5768_; 
v___x_5768_ = lean_unsigned_to_nat(0u);
v___y_5759_ = v___x_5768_;
goto v___jp_5758_;
}
v___jp_5737_:
{
lean_object* v___x_5741_; lean_object* v___x_5743_; 
v___x_5741_ = lean_nat_add(v___y_5738_, v___y_5740_);
lean_dec(v___y_5740_);
lean_dec(v___y_5738_);
lean_inc_ref(v_tree_5708_);
if (v_isShared_5734_ == 0)
{
lean_ctor_set(v___x_5733_, 4, v_tree_5708_);
lean_ctor_set(v___x_5733_, 3, v_r_5728_);
lean_ctor_set(v___x_5733_, 2, v_v_5710_);
lean_ctor_set(v___x_5733_, 1, v_k_5709_);
lean_ctor_set(v___x_5733_, 0, v___x_5741_);
v___x_5743_ = v___x_5733_;
goto v_reusejp_5742_;
}
else
{
lean_object* v_reuseFailAlloc_5756_; 
v_reuseFailAlloc_5756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5756_, 0, v___x_5741_);
lean_ctor_set(v_reuseFailAlloc_5756_, 1, v_k_5709_);
lean_ctor_set(v_reuseFailAlloc_5756_, 2, v_v_5710_);
lean_ctor_set(v_reuseFailAlloc_5756_, 3, v_r_5728_);
lean_ctor_set(v_reuseFailAlloc_5756_, 4, v_tree_5708_);
v___x_5743_ = v_reuseFailAlloc_5756_;
goto v_reusejp_5742_;
}
v_reusejp_5742_:
{
lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_5750_; 
v_isSharedCheck_5750_ = !lean_is_exclusive(v_tree_5708_);
if (v_isSharedCheck_5750_ == 0)
{
lean_object* v_unused_5751_; lean_object* v_unused_5752_; lean_object* v_unused_5753_; lean_object* v_unused_5754_; lean_object* v_unused_5755_; 
v_unused_5751_ = lean_ctor_get(v_tree_5708_, 4);
lean_dec(v_unused_5751_);
v_unused_5752_ = lean_ctor_get(v_tree_5708_, 3);
lean_dec(v_unused_5752_);
v_unused_5753_ = lean_ctor_get(v_tree_5708_, 2);
lean_dec(v_unused_5753_);
v_unused_5754_ = lean_ctor_get(v_tree_5708_, 1);
lean_dec(v_unused_5754_);
v_unused_5755_ = lean_ctor_get(v_tree_5708_, 0);
lean_dec(v_unused_5755_);
v___x_5745_ = v_tree_5708_;
v_isShared_5746_ = v_isSharedCheck_5750_;
goto v_resetjp_5744_;
}
else
{
lean_dec(v_tree_5708_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_5750_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v___x_5748_; 
if (v_isShared_5746_ == 0)
{
lean_ctor_set(v___x_5745_, 4, v___x_5743_);
lean_ctor_set(v___x_5745_, 3, v___y_5739_);
lean_ctor_set(v___x_5745_, 2, v_v_5726_);
lean_ctor_set(v___x_5745_, 1, v_k_5725_);
lean_ctor_set(v___x_5745_, 0, v___x_5736_);
v___x_5748_ = v___x_5745_;
goto v_reusejp_5747_;
}
else
{
lean_object* v_reuseFailAlloc_5749_; 
v_reuseFailAlloc_5749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5749_, 0, v___x_5736_);
lean_ctor_set(v_reuseFailAlloc_5749_, 1, v_k_5725_);
lean_ctor_set(v_reuseFailAlloc_5749_, 2, v_v_5726_);
lean_ctor_set(v_reuseFailAlloc_5749_, 3, v___y_5739_);
lean_ctor_set(v_reuseFailAlloc_5749_, 4, v___x_5743_);
v___x_5748_ = v_reuseFailAlloc_5749_;
goto v_reusejp_5747_;
}
v_reusejp_5747_:
{
return v___x_5748_;
}
}
}
}
v___jp_5758_:
{
lean_object* v___x_5760_; lean_object* v___x_5762_; 
v___x_5760_ = lean_nat_add(v___x_5757_, v___y_5759_);
lean_dec(v___y_5759_);
lean_dec(v___x_5757_);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_l_5727_);
lean_ctor_set(v___x_5705_, 3, v_l_5554_);
lean_ctor_set(v___x_5705_, 2, v_v_5553_);
lean_ctor_set(v___x_5705_, 1, v_k_5552_);
lean_ctor_set(v___x_5705_, 0, v___x_5760_);
v___x_5762_ = v___x_5705_;
goto v_reusejp_5761_;
}
else
{
lean_object* v_reuseFailAlloc_5766_; 
v_reuseFailAlloc_5766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5766_, 0, v___x_5760_);
lean_ctor_set(v_reuseFailAlloc_5766_, 1, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5766_, 2, v_v_5553_);
lean_ctor_set(v_reuseFailAlloc_5766_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5766_, 4, v_l_5727_);
v___x_5762_ = v_reuseFailAlloc_5766_;
goto v_reusejp_5761_;
}
v_reusejp_5761_:
{
lean_object* v___x_5763_; 
v___x_5763_ = lean_nat_add(v___x_5561_, v_size_5711_);
if (lean_obj_tag(v_r_5728_) == 0)
{
lean_object* v_size_5764_; 
v_size_5764_ = lean_ctor_get(v_r_5728_, 0);
lean_inc(v_size_5764_);
v___y_5738_ = v___x_5763_;
v___y_5739_ = v___x_5762_;
v___y_5740_ = v_size_5764_;
goto v___jp_5737_;
}
else
{
lean_object* v___x_5765_; 
v___x_5765_ = lean_unsigned_to_nat(0u);
v___y_5738_ = v___x_5763_;
v___y_5739_ = v___x_5762_;
v___y_5740_ = v___x_5765_;
goto v___jp_5737_;
}
}
}
}
}
else
{
lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5780_; 
v___x_5775_ = lean_nat_add(v___x_5561_, v_size_5551_);
lean_dec(v_size_5551_);
v___x_5776_ = lean_nat_add(v___x_5775_, v_size_5711_);
lean_dec(v___x_5775_);
v___x_5777_ = lean_nat_add(v___x_5561_, v_size_5711_);
v___x_5778_ = lean_nat_add(v___x_5777_, v_size_5724_);
lean_dec(v___x_5777_);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_tree_5708_);
lean_ctor_set(v___x_5705_, 3, v_r_5555_);
lean_ctor_set(v___x_5705_, 2, v_v_5710_);
lean_ctor_set(v___x_5705_, 1, v_k_5709_);
lean_ctor_set(v___x_5705_, 0, v___x_5778_);
v___x_5780_ = v___x_5705_;
goto v_reusejp_5779_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v___x_5778_);
lean_ctor_set(v_reuseFailAlloc_5784_, 1, v_k_5709_);
lean_ctor_set(v_reuseFailAlloc_5784_, 2, v_v_5710_);
lean_ctor_set(v_reuseFailAlloc_5784_, 3, v_r_5555_);
lean_ctor_set(v_reuseFailAlloc_5784_, 4, v_tree_5708_);
v___x_5780_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5779_;
}
v_reusejp_5779_:
{
lean_object* v___x_5782_; 
if (v_isShared_5722_ == 0)
{
lean_ctor_set(v___x_5721_, 4, v___x_5780_);
lean_ctor_set(v___x_5721_, 0, v___x_5776_);
v___x_5782_ = v___x_5721_;
goto v_reusejp_5781_;
}
else
{
lean_object* v_reuseFailAlloc_5783_; 
v_reuseFailAlloc_5783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5783_, 0, v___x_5776_);
lean_ctor_set(v_reuseFailAlloc_5783_, 1, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5783_, 2, v_v_5553_);
lean_ctor_set(v_reuseFailAlloc_5783_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5783_, 4, v___x_5780_);
v___x_5782_ = v_reuseFailAlloc_5783_;
goto v_reusejp_5781_;
}
v_reusejp_5781_:
{
return v___x_5782_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_5554_) == 0)
{
lean_object* v___x_5792_; uint8_t v_isShared_5793_; uint8_t v_isSharedCheck_5814_; 
lean_inc_ref(v_l_5554_);
lean_inc(v_v_5553_);
lean_inc(v_k_5552_);
lean_inc(v_size_5551_);
v_isSharedCheck_5814_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5814_ == 0)
{
lean_object* v_unused_5815_; lean_object* v_unused_5816_; lean_object* v_unused_5817_; lean_object* v_unused_5818_; lean_object* v_unused_5819_; 
v_unused_5815_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5815_);
v_unused_5816_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5816_);
v_unused_5817_ = lean_ctor_get(v_l_5371_, 2);
lean_dec(v_unused_5817_);
v_unused_5818_ = lean_ctor_get(v_l_5371_, 1);
lean_dec(v_unused_5818_);
v_unused_5819_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5819_);
v___x_5792_ = v_l_5371_;
v_isShared_5793_ = v_isSharedCheck_5814_;
goto v_resetjp_5791_;
}
else
{
lean_dec(v_l_5371_);
v___x_5792_ = lean_box(0);
v_isShared_5793_ = v_isSharedCheck_5814_;
goto v_resetjp_5791_;
}
v_resetjp_5791_:
{
if (lean_obj_tag(v_r_5555_) == 0)
{
lean_object* v_k_5794_; lean_object* v_v_5795_; lean_object* v_size_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5800_; 
v_k_5794_ = lean_ctor_get(v___x_5707_, 0);
lean_inc(v_k_5794_);
v_v_5795_ = lean_ctor_get(v___x_5707_, 1);
lean_inc(v_v_5795_);
lean_dec_ref(v___x_5707_);
v_size_5796_ = lean_ctor_get(v_r_5555_, 0);
v___x_5797_ = lean_nat_add(v___x_5561_, v_size_5551_);
lean_dec(v_size_5551_);
v___x_5798_ = lean_nat_add(v___x_5561_, v_size_5796_);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_tree_5708_);
lean_ctor_set(v___x_5705_, 3, v_r_5555_);
lean_ctor_set(v___x_5705_, 2, v_v_5795_);
lean_ctor_set(v___x_5705_, 1, v_k_5794_);
lean_ctor_set(v___x_5705_, 0, v___x_5798_);
v___x_5800_ = v___x_5705_;
goto v_reusejp_5799_;
}
else
{
lean_object* v_reuseFailAlloc_5804_; 
v_reuseFailAlloc_5804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5804_, 0, v___x_5798_);
lean_ctor_set(v_reuseFailAlloc_5804_, 1, v_k_5794_);
lean_ctor_set(v_reuseFailAlloc_5804_, 2, v_v_5795_);
lean_ctor_set(v_reuseFailAlloc_5804_, 3, v_r_5555_);
lean_ctor_set(v_reuseFailAlloc_5804_, 4, v_tree_5708_);
v___x_5800_ = v_reuseFailAlloc_5804_;
goto v_reusejp_5799_;
}
v_reusejp_5799_:
{
lean_object* v___x_5802_; 
if (v_isShared_5793_ == 0)
{
lean_ctor_set(v___x_5792_, 4, v___x_5800_);
lean_ctor_set(v___x_5792_, 0, v___x_5797_);
v___x_5802_ = v___x_5792_;
goto v_reusejp_5801_;
}
else
{
lean_object* v_reuseFailAlloc_5803_; 
v_reuseFailAlloc_5803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5803_, 0, v___x_5797_);
lean_ctor_set(v_reuseFailAlloc_5803_, 1, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5803_, 2, v_v_5553_);
lean_ctor_set(v_reuseFailAlloc_5803_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5803_, 4, v___x_5800_);
v___x_5802_ = v_reuseFailAlloc_5803_;
goto v_reusejp_5801_;
}
v_reusejp_5801_:
{
return v___x_5802_;
}
}
}
else
{
lean_object* v_k_5805_; lean_object* v_v_5806_; lean_object* v___x_5807_; lean_object* v___x_5809_; 
lean_dec(v_size_5551_);
v_k_5805_ = lean_ctor_get(v___x_5707_, 0);
lean_inc(v_k_5805_);
v_v_5806_ = lean_ctor_get(v___x_5707_, 1);
lean_inc(v_v_5806_);
lean_dec_ref(v___x_5707_);
v___x_5807_ = lean_unsigned_to_nat(3u);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_r_5555_);
lean_ctor_set(v___x_5705_, 3, v_r_5555_);
lean_ctor_set(v___x_5705_, 2, v_v_5806_);
lean_ctor_set(v___x_5705_, 1, v_k_5805_);
lean_ctor_set(v___x_5705_, 0, v___x_5561_);
v___x_5809_ = v___x_5705_;
goto v_reusejp_5808_;
}
else
{
lean_object* v_reuseFailAlloc_5813_; 
v_reuseFailAlloc_5813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5813_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5813_, 1, v_k_5805_);
lean_ctor_set(v_reuseFailAlloc_5813_, 2, v_v_5806_);
lean_ctor_set(v_reuseFailAlloc_5813_, 3, v_r_5555_);
lean_ctor_set(v_reuseFailAlloc_5813_, 4, v_r_5555_);
v___x_5809_ = v_reuseFailAlloc_5813_;
goto v_reusejp_5808_;
}
v_reusejp_5808_:
{
lean_object* v___x_5811_; 
if (v_isShared_5793_ == 0)
{
lean_ctor_set(v___x_5792_, 4, v___x_5809_);
lean_ctor_set(v___x_5792_, 0, v___x_5807_);
v___x_5811_ = v___x_5792_;
goto v_reusejp_5810_;
}
else
{
lean_object* v_reuseFailAlloc_5812_; 
v_reuseFailAlloc_5812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5812_, 0, v___x_5807_);
lean_ctor_set(v_reuseFailAlloc_5812_, 1, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5812_, 2, v_v_5553_);
lean_ctor_set(v_reuseFailAlloc_5812_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5812_, 4, v___x_5809_);
v___x_5811_ = v_reuseFailAlloc_5812_;
goto v_reusejp_5810_;
}
v_reusejp_5810_:
{
return v___x_5811_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_5555_) == 0)
{
lean_object* v___x_5821_; uint8_t v_isShared_5822_; uint8_t v_isSharedCheck_5844_; 
lean_inc(v_l_5554_);
lean_inc(v_v_5553_);
lean_inc(v_k_5552_);
v_isSharedCheck_5844_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5844_ == 0)
{
lean_object* v_unused_5845_; lean_object* v_unused_5846_; lean_object* v_unused_5847_; lean_object* v_unused_5848_; lean_object* v_unused_5849_; 
v_unused_5845_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5845_);
v_unused_5846_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5846_);
v_unused_5847_ = lean_ctor_get(v_l_5371_, 2);
lean_dec(v_unused_5847_);
v_unused_5848_ = lean_ctor_get(v_l_5371_, 1);
lean_dec(v_unused_5848_);
v_unused_5849_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5849_);
v___x_5821_ = v_l_5371_;
v_isShared_5822_ = v_isSharedCheck_5844_;
goto v_resetjp_5820_;
}
else
{
lean_dec(v_l_5371_);
v___x_5821_ = lean_box(0);
v_isShared_5822_ = v_isSharedCheck_5844_;
goto v_resetjp_5820_;
}
v_resetjp_5820_:
{
lean_object* v_k_5823_; lean_object* v_v_5824_; lean_object* v_k_5825_; lean_object* v_v_5826_; lean_object* v___x_5828_; uint8_t v_isShared_5829_; uint8_t v_isSharedCheck_5840_; 
v_k_5823_ = lean_ctor_get(v___x_5707_, 0);
lean_inc(v_k_5823_);
v_v_5824_ = lean_ctor_get(v___x_5707_, 1);
lean_inc(v_v_5824_);
lean_dec_ref(v___x_5707_);
v_k_5825_ = lean_ctor_get(v_r_5555_, 1);
v_v_5826_ = lean_ctor_get(v_r_5555_, 2);
v_isSharedCheck_5840_ = !lean_is_exclusive(v_r_5555_);
if (v_isSharedCheck_5840_ == 0)
{
lean_object* v_unused_5841_; lean_object* v_unused_5842_; lean_object* v_unused_5843_; 
v_unused_5841_ = lean_ctor_get(v_r_5555_, 4);
lean_dec(v_unused_5841_);
v_unused_5842_ = lean_ctor_get(v_r_5555_, 3);
lean_dec(v_unused_5842_);
v_unused_5843_ = lean_ctor_get(v_r_5555_, 0);
lean_dec(v_unused_5843_);
v___x_5828_ = v_r_5555_;
v_isShared_5829_ = v_isSharedCheck_5840_;
goto v_resetjp_5827_;
}
else
{
lean_inc(v_v_5826_);
lean_inc(v_k_5825_);
lean_dec(v_r_5555_);
v___x_5828_ = lean_box(0);
v_isShared_5829_ = v_isSharedCheck_5840_;
goto v_resetjp_5827_;
}
v_resetjp_5827_:
{
lean_object* v___x_5830_; lean_object* v___x_5832_; 
v___x_5830_ = lean_unsigned_to_nat(3u);
if (v_isShared_5829_ == 0)
{
lean_ctor_set(v___x_5828_, 4, v_l_5554_);
lean_ctor_set(v___x_5828_, 3, v_l_5554_);
lean_ctor_set(v___x_5828_, 2, v_v_5553_);
lean_ctor_set(v___x_5828_, 1, v_k_5552_);
lean_ctor_set(v___x_5828_, 0, v___x_5561_);
v___x_5832_ = v___x_5828_;
goto v_reusejp_5831_;
}
else
{
lean_object* v_reuseFailAlloc_5839_; 
v_reuseFailAlloc_5839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5839_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5839_, 1, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5839_, 2, v_v_5553_);
lean_ctor_set(v_reuseFailAlloc_5839_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5839_, 4, v_l_5554_);
v___x_5832_ = v_reuseFailAlloc_5839_;
goto v_reusejp_5831_;
}
v_reusejp_5831_:
{
lean_object* v___x_5834_; 
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_l_5554_);
lean_ctor_set(v___x_5705_, 3, v_l_5554_);
lean_ctor_set(v___x_5705_, 2, v_v_5824_);
lean_ctor_set(v___x_5705_, 1, v_k_5823_);
lean_ctor_set(v___x_5705_, 0, v___x_5561_);
v___x_5834_ = v___x_5705_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5838_; 
v_reuseFailAlloc_5838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5838_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5838_, 1, v_k_5823_);
lean_ctor_set(v_reuseFailAlloc_5838_, 2, v_v_5824_);
lean_ctor_set(v_reuseFailAlloc_5838_, 3, v_l_5554_);
lean_ctor_set(v_reuseFailAlloc_5838_, 4, v_l_5554_);
v___x_5834_ = v_reuseFailAlloc_5838_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
lean_object* v___x_5836_; 
if (v_isShared_5822_ == 0)
{
lean_ctor_set(v___x_5821_, 4, v___x_5834_);
lean_ctor_set(v___x_5821_, 3, v___x_5832_);
lean_ctor_set(v___x_5821_, 2, v_v_5826_);
lean_ctor_set(v___x_5821_, 1, v_k_5825_);
lean_ctor_set(v___x_5821_, 0, v___x_5830_);
v___x_5836_ = v___x_5821_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5837_; 
v_reuseFailAlloc_5837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5837_, 0, v___x_5830_);
lean_ctor_set(v_reuseFailAlloc_5837_, 1, v_k_5825_);
lean_ctor_set(v_reuseFailAlloc_5837_, 2, v_v_5826_);
lean_ctor_set(v_reuseFailAlloc_5837_, 3, v___x_5832_);
lean_ctor_set(v_reuseFailAlloc_5837_, 4, v___x_5834_);
v___x_5836_ = v_reuseFailAlloc_5837_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
return v___x_5836_;
}
}
}
}
}
}
else
{
lean_object* v_k_5850_; lean_object* v_v_5851_; lean_object* v___x_5852_; lean_object* v___x_5854_; 
v_k_5850_ = lean_ctor_get(v___x_5707_, 0);
lean_inc(v_k_5850_);
v_v_5851_ = lean_ctor_get(v___x_5707_, 1);
lean_inc(v_v_5851_);
lean_dec_ref(v___x_5707_);
v___x_5852_ = lean_unsigned_to_nat(2u);
if (v_isShared_5706_ == 0)
{
lean_ctor_set(v___x_5705_, 4, v_r_5555_);
lean_ctor_set(v___x_5705_, 3, v_l_5371_);
lean_ctor_set(v___x_5705_, 2, v_v_5851_);
lean_ctor_set(v___x_5705_, 1, v_k_5850_);
lean_ctor_set(v___x_5705_, 0, v___x_5852_);
v___x_5854_ = v___x_5705_;
goto v_reusejp_5853_;
}
else
{
lean_object* v_reuseFailAlloc_5855_; 
v_reuseFailAlloc_5855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5855_, 0, v___x_5852_);
lean_ctor_set(v_reuseFailAlloc_5855_, 1, v_k_5850_);
lean_ctor_set(v_reuseFailAlloc_5855_, 2, v_v_5851_);
lean_ctor_set(v_reuseFailAlloc_5855_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_5855_, 4, v_r_5555_);
v___x_5854_ = v_reuseFailAlloc_5855_;
goto v_reusejp_5853_;
}
v_reusejp_5853_:
{
return v___x_5854_;
}
}
}
}
}
}
}
else
{
return v_l_5371_;
}
}
else
{
return v_r_5372_;
}
}
default: 
{
lean_object* v_impl_5862_; lean_object* v___x_5863_; 
v_impl_5862_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5367_, v_r_5372_);
v___x_5863_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_5862_) == 0)
{
if (lean_obj_tag(v_l_5371_) == 0)
{
lean_object* v_size_5864_; lean_object* v_size_5865_; lean_object* v_k_5866_; lean_object* v_v_5867_; lean_object* v_l_5868_; lean_object* v_r_5869_; lean_object* v___x_5870_; lean_object* v___x_5871_; uint8_t v___x_5872_; 
v_size_5864_ = lean_ctor_get(v_impl_5862_, 0);
v_size_5865_ = lean_ctor_get(v_l_5371_, 0);
v_k_5866_ = lean_ctor_get(v_l_5371_, 1);
v_v_5867_ = lean_ctor_get(v_l_5371_, 2);
v_l_5868_ = lean_ctor_get(v_l_5371_, 3);
v_r_5869_ = lean_ctor_get(v_l_5371_, 4);
lean_inc(v_r_5869_);
v___x_5870_ = lean_unsigned_to_nat(3u);
v___x_5871_ = lean_nat_mul(v___x_5870_, v_size_5864_);
v___x_5872_ = lean_nat_dec_lt(v___x_5871_, v_size_5865_);
lean_dec(v___x_5871_);
if (v___x_5872_ == 0)
{
lean_object* v___x_5873_; lean_object* v___x_5874_; lean_object* v___x_5876_; 
lean_dec(v_r_5869_);
v___x_5873_ = lean_nat_add(v___x_5863_, v_size_5865_);
v___x_5874_ = lean_nat_add(v___x_5873_, v_size_5864_);
lean_dec(v___x_5873_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_impl_5862_);
lean_ctor_set(v___x_5374_, 0, v___x_5874_);
v___x_5876_ = v___x_5374_;
goto v_reusejp_5875_;
}
else
{
lean_object* v_reuseFailAlloc_5877_; 
v_reuseFailAlloc_5877_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5877_, 0, v___x_5874_);
lean_ctor_set(v_reuseFailAlloc_5877_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5877_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5877_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_5877_, 4, v_impl_5862_);
v___x_5876_ = v_reuseFailAlloc_5877_;
goto v_reusejp_5875_;
}
v_reusejp_5875_:
{
return v___x_5876_;
}
}
else
{
lean_object* v___x_5879_; uint8_t v_isShared_5880_; uint8_t v_isSharedCheck_5943_; 
lean_inc(v_l_5868_);
lean_inc(v_v_5867_);
lean_inc(v_k_5866_);
lean_inc(v_size_5865_);
v_isSharedCheck_5943_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5943_ == 0)
{
lean_object* v_unused_5944_; lean_object* v_unused_5945_; lean_object* v_unused_5946_; lean_object* v_unused_5947_; lean_object* v_unused_5948_; 
v_unused_5944_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5944_);
v_unused_5945_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5945_);
v_unused_5946_ = lean_ctor_get(v_l_5371_, 2);
lean_dec(v_unused_5946_);
v_unused_5947_ = lean_ctor_get(v_l_5371_, 1);
lean_dec(v_unused_5947_);
v_unused_5948_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5948_);
v___x_5879_ = v_l_5371_;
v_isShared_5880_ = v_isSharedCheck_5943_;
goto v_resetjp_5878_;
}
else
{
lean_dec(v_l_5371_);
v___x_5879_ = lean_box(0);
v_isShared_5880_ = v_isSharedCheck_5943_;
goto v_resetjp_5878_;
}
v_resetjp_5878_:
{
lean_object* v_size_5881_; lean_object* v_size_5882_; lean_object* v_k_5883_; lean_object* v_v_5884_; lean_object* v_l_5885_; lean_object* v_r_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; uint8_t v___x_5889_; 
v_size_5881_ = lean_ctor_get(v_l_5868_, 0);
v_size_5882_ = lean_ctor_get(v_r_5869_, 0);
v_k_5883_ = lean_ctor_get(v_r_5869_, 1);
v_v_5884_ = lean_ctor_get(v_r_5869_, 2);
v_l_5885_ = lean_ctor_get(v_r_5869_, 3);
v_r_5886_ = lean_ctor_get(v_r_5869_, 4);
v___x_5887_ = lean_unsigned_to_nat(2u);
v___x_5888_ = lean_nat_mul(v___x_5887_, v_size_5881_);
v___x_5889_ = lean_nat_dec_lt(v_size_5882_, v___x_5888_);
lean_dec(v___x_5888_);
if (v___x_5889_ == 0)
{
lean_object* v___x_5891_; uint8_t v_isShared_5892_; uint8_t v_isSharedCheck_5918_; 
lean_inc(v_r_5886_);
lean_inc(v_l_5885_);
lean_inc(v_v_5884_);
lean_inc(v_k_5883_);
v_isSharedCheck_5918_ = !lean_is_exclusive(v_r_5869_);
if (v_isSharedCheck_5918_ == 0)
{
lean_object* v_unused_5919_; lean_object* v_unused_5920_; lean_object* v_unused_5921_; lean_object* v_unused_5922_; lean_object* v_unused_5923_; 
v_unused_5919_ = lean_ctor_get(v_r_5869_, 4);
lean_dec(v_unused_5919_);
v_unused_5920_ = lean_ctor_get(v_r_5869_, 3);
lean_dec(v_unused_5920_);
v_unused_5921_ = lean_ctor_get(v_r_5869_, 2);
lean_dec(v_unused_5921_);
v_unused_5922_ = lean_ctor_get(v_r_5869_, 1);
lean_dec(v_unused_5922_);
v_unused_5923_ = lean_ctor_get(v_r_5869_, 0);
lean_dec(v_unused_5923_);
v___x_5891_ = v_r_5869_;
v_isShared_5892_ = v_isSharedCheck_5918_;
goto v_resetjp_5890_;
}
else
{
lean_dec(v_r_5869_);
v___x_5891_ = lean_box(0);
v_isShared_5892_ = v_isSharedCheck_5918_;
goto v_resetjp_5890_;
}
v_resetjp_5890_:
{
lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___y_5896_; lean_object* v___y_5897_; lean_object* v___y_5898_; lean_object* v___x_5906_; lean_object* v___y_5908_; 
v___x_5893_ = lean_nat_add(v___x_5863_, v_size_5865_);
lean_dec(v_size_5865_);
v___x_5894_ = lean_nat_add(v___x_5893_, v_size_5864_);
lean_dec(v___x_5893_);
v___x_5906_ = lean_nat_add(v___x_5863_, v_size_5881_);
if (lean_obj_tag(v_l_5885_) == 0)
{
lean_object* v_size_5916_; 
v_size_5916_ = lean_ctor_get(v_l_5885_, 0);
lean_inc(v_size_5916_);
v___y_5908_ = v_size_5916_;
goto v___jp_5907_;
}
else
{
lean_object* v___x_5917_; 
v___x_5917_ = lean_unsigned_to_nat(0u);
v___y_5908_ = v___x_5917_;
goto v___jp_5907_;
}
v___jp_5895_:
{
lean_object* v___x_5899_; lean_object* v___x_5901_; 
v___x_5899_ = lean_nat_add(v___y_5896_, v___y_5898_);
lean_dec(v___y_5898_);
lean_dec(v___y_5896_);
if (v_isShared_5892_ == 0)
{
lean_ctor_set(v___x_5891_, 4, v_impl_5862_);
lean_ctor_set(v___x_5891_, 3, v_r_5886_);
lean_ctor_set(v___x_5891_, 2, v_v_5370_);
lean_ctor_set(v___x_5891_, 1, v_k_5369_);
lean_ctor_set(v___x_5891_, 0, v___x_5899_);
v___x_5901_ = v___x_5891_;
goto v_reusejp_5900_;
}
else
{
lean_object* v_reuseFailAlloc_5905_; 
v_reuseFailAlloc_5905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5905_, 0, v___x_5899_);
lean_ctor_set(v_reuseFailAlloc_5905_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5905_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5905_, 3, v_r_5886_);
lean_ctor_set(v_reuseFailAlloc_5905_, 4, v_impl_5862_);
v___x_5901_ = v_reuseFailAlloc_5905_;
goto v_reusejp_5900_;
}
v_reusejp_5900_:
{
lean_object* v___x_5903_; 
if (v_isShared_5880_ == 0)
{
lean_ctor_set(v___x_5879_, 4, v___x_5901_);
lean_ctor_set(v___x_5879_, 3, v___y_5897_);
lean_ctor_set(v___x_5879_, 2, v_v_5884_);
lean_ctor_set(v___x_5879_, 1, v_k_5883_);
lean_ctor_set(v___x_5879_, 0, v___x_5894_);
v___x_5903_ = v___x_5879_;
goto v_reusejp_5902_;
}
else
{
lean_object* v_reuseFailAlloc_5904_; 
v_reuseFailAlloc_5904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5904_, 0, v___x_5894_);
lean_ctor_set(v_reuseFailAlloc_5904_, 1, v_k_5883_);
lean_ctor_set(v_reuseFailAlloc_5904_, 2, v_v_5884_);
lean_ctor_set(v_reuseFailAlloc_5904_, 3, v___y_5897_);
lean_ctor_set(v_reuseFailAlloc_5904_, 4, v___x_5901_);
v___x_5903_ = v_reuseFailAlloc_5904_;
goto v_reusejp_5902_;
}
v_reusejp_5902_:
{
return v___x_5903_;
}
}
}
v___jp_5907_:
{
lean_object* v___x_5909_; lean_object* v___x_5911_; 
v___x_5909_ = lean_nat_add(v___x_5906_, v___y_5908_);
lean_dec(v___y_5908_);
lean_dec(v___x_5906_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_l_5885_);
lean_ctor_set(v___x_5374_, 3, v_l_5868_);
lean_ctor_set(v___x_5374_, 2, v_v_5867_);
lean_ctor_set(v___x_5374_, 1, v_k_5866_);
lean_ctor_set(v___x_5374_, 0, v___x_5909_);
v___x_5911_ = v___x_5374_;
goto v_reusejp_5910_;
}
else
{
lean_object* v_reuseFailAlloc_5915_; 
v_reuseFailAlloc_5915_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5915_, 0, v___x_5909_);
lean_ctor_set(v_reuseFailAlloc_5915_, 1, v_k_5866_);
lean_ctor_set(v_reuseFailAlloc_5915_, 2, v_v_5867_);
lean_ctor_set(v_reuseFailAlloc_5915_, 3, v_l_5868_);
lean_ctor_set(v_reuseFailAlloc_5915_, 4, v_l_5885_);
v___x_5911_ = v_reuseFailAlloc_5915_;
goto v_reusejp_5910_;
}
v_reusejp_5910_:
{
lean_object* v___x_5912_; 
v___x_5912_ = lean_nat_add(v___x_5863_, v_size_5864_);
if (lean_obj_tag(v_r_5886_) == 0)
{
lean_object* v_size_5913_; 
v_size_5913_ = lean_ctor_get(v_r_5886_, 0);
lean_inc(v_size_5913_);
v___y_5896_ = v___x_5912_;
v___y_5897_ = v___x_5911_;
v___y_5898_ = v_size_5913_;
goto v___jp_5895_;
}
else
{
lean_object* v___x_5914_; 
v___x_5914_ = lean_unsigned_to_nat(0u);
v___y_5896_ = v___x_5912_;
v___y_5897_ = v___x_5911_;
v___y_5898_ = v___x_5914_;
goto v___jp_5895_;
}
}
}
}
}
else
{
lean_object* v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5929_; 
lean_del_object(v___x_5374_);
v___x_5924_ = lean_nat_add(v___x_5863_, v_size_5865_);
lean_dec(v_size_5865_);
v___x_5925_ = lean_nat_add(v___x_5924_, v_size_5864_);
lean_dec(v___x_5924_);
v___x_5926_ = lean_nat_add(v___x_5863_, v_size_5864_);
v___x_5927_ = lean_nat_add(v___x_5926_, v_size_5882_);
lean_dec(v___x_5926_);
lean_inc_ref(v_impl_5862_);
if (v_isShared_5880_ == 0)
{
lean_ctor_set(v___x_5879_, 4, v_impl_5862_);
lean_ctor_set(v___x_5879_, 3, v_r_5869_);
lean_ctor_set(v___x_5879_, 2, v_v_5370_);
lean_ctor_set(v___x_5879_, 1, v_k_5369_);
lean_ctor_set(v___x_5879_, 0, v___x_5927_);
v___x_5929_ = v___x_5879_;
goto v_reusejp_5928_;
}
else
{
lean_object* v_reuseFailAlloc_5942_; 
v_reuseFailAlloc_5942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5942_, 0, v___x_5927_);
lean_ctor_set(v_reuseFailAlloc_5942_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5942_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5942_, 3, v_r_5869_);
lean_ctor_set(v_reuseFailAlloc_5942_, 4, v_impl_5862_);
v___x_5929_ = v_reuseFailAlloc_5942_;
goto v_reusejp_5928_;
}
v_reusejp_5928_:
{
lean_object* v___x_5931_; uint8_t v_isShared_5932_; uint8_t v_isSharedCheck_5936_; 
v_isSharedCheck_5936_ = !lean_is_exclusive(v_impl_5862_);
if (v_isSharedCheck_5936_ == 0)
{
lean_object* v_unused_5937_; lean_object* v_unused_5938_; lean_object* v_unused_5939_; lean_object* v_unused_5940_; lean_object* v_unused_5941_; 
v_unused_5937_ = lean_ctor_get(v_impl_5862_, 4);
lean_dec(v_unused_5937_);
v_unused_5938_ = lean_ctor_get(v_impl_5862_, 3);
lean_dec(v_unused_5938_);
v_unused_5939_ = lean_ctor_get(v_impl_5862_, 2);
lean_dec(v_unused_5939_);
v_unused_5940_ = lean_ctor_get(v_impl_5862_, 1);
lean_dec(v_unused_5940_);
v_unused_5941_ = lean_ctor_get(v_impl_5862_, 0);
lean_dec(v_unused_5941_);
v___x_5931_ = v_impl_5862_;
v_isShared_5932_ = v_isSharedCheck_5936_;
goto v_resetjp_5930_;
}
else
{
lean_dec(v_impl_5862_);
v___x_5931_ = lean_box(0);
v_isShared_5932_ = v_isSharedCheck_5936_;
goto v_resetjp_5930_;
}
v_resetjp_5930_:
{
lean_object* v___x_5934_; 
if (v_isShared_5932_ == 0)
{
lean_ctor_set(v___x_5931_, 4, v___x_5929_);
lean_ctor_set(v___x_5931_, 3, v_l_5868_);
lean_ctor_set(v___x_5931_, 2, v_v_5867_);
lean_ctor_set(v___x_5931_, 1, v_k_5866_);
lean_ctor_set(v___x_5931_, 0, v___x_5925_);
v___x_5934_ = v___x_5931_;
goto v_reusejp_5933_;
}
else
{
lean_object* v_reuseFailAlloc_5935_; 
v_reuseFailAlloc_5935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5935_, 0, v___x_5925_);
lean_ctor_set(v_reuseFailAlloc_5935_, 1, v_k_5866_);
lean_ctor_set(v_reuseFailAlloc_5935_, 2, v_v_5867_);
lean_ctor_set(v_reuseFailAlloc_5935_, 3, v_l_5868_);
lean_ctor_set(v_reuseFailAlloc_5935_, 4, v___x_5929_);
v___x_5934_ = v_reuseFailAlloc_5935_;
goto v_reusejp_5933_;
}
v_reusejp_5933_:
{
return v___x_5934_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5949_; lean_object* v___x_5950_; lean_object* v___x_5952_; 
v_size_5949_ = lean_ctor_get(v_impl_5862_, 0);
v___x_5950_ = lean_nat_add(v___x_5863_, v_size_5949_);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_impl_5862_);
lean_ctor_set(v___x_5374_, 0, v___x_5950_);
v___x_5952_ = v___x_5374_;
goto v_reusejp_5951_;
}
else
{
lean_object* v_reuseFailAlloc_5953_; 
v_reuseFailAlloc_5953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5953_, 0, v___x_5950_);
lean_ctor_set(v_reuseFailAlloc_5953_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5953_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5953_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_5953_, 4, v_impl_5862_);
v___x_5952_ = v_reuseFailAlloc_5953_;
goto v_reusejp_5951_;
}
v_reusejp_5951_:
{
return v___x_5952_;
}
}
}
else
{
if (lean_obj_tag(v_l_5371_) == 0)
{
lean_object* v_l_5954_; 
v_l_5954_ = lean_ctor_get(v_l_5371_, 3);
if (lean_obj_tag(v_l_5954_) == 0)
{
lean_object* v_r_5955_; 
lean_inc_ref(v_l_5954_);
v_r_5955_ = lean_ctor_get(v_l_5371_, 4);
lean_inc(v_r_5955_);
if (lean_obj_tag(v_r_5955_) == 0)
{
lean_object* v_size_5956_; lean_object* v_k_5957_; lean_object* v_v_5958_; lean_object* v___x_5960_; uint8_t v_isShared_5961_; uint8_t v_isSharedCheck_5971_; 
v_size_5956_ = lean_ctor_get(v_l_5371_, 0);
v_k_5957_ = lean_ctor_get(v_l_5371_, 1);
v_v_5958_ = lean_ctor_get(v_l_5371_, 2);
v_isSharedCheck_5971_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5971_ == 0)
{
lean_object* v_unused_5972_; lean_object* v_unused_5973_; 
v_unused_5972_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5972_);
v_unused_5973_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5973_);
v___x_5960_ = v_l_5371_;
v_isShared_5961_ = v_isSharedCheck_5971_;
goto v_resetjp_5959_;
}
else
{
lean_inc(v_v_5958_);
lean_inc(v_k_5957_);
lean_inc(v_size_5956_);
lean_dec(v_l_5371_);
v___x_5960_ = lean_box(0);
v_isShared_5961_ = v_isSharedCheck_5971_;
goto v_resetjp_5959_;
}
v_resetjp_5959_:
{
lean_object* v_size_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5966_; 
v_size_5962_ = lean_ctor_get(v_r_5955_, 0);
v___x_5963_ = lean_nat_add(v___x_5863_, v_size_5956_);
lean_dec(v_size_5956_);
v___x_5964_ = lean_nat_add(v___x_5863_, v_size_5962_);
if (v_isShared_5961_ == 0)
{
lean_ctor_set(v___x_5960_, 4, v_impl_5862_);
lean_ctor_set(v___x_5960_, 3, v_r_5955_);
lean_ctor_set(v___x_5960_, 2, v_v_5370_);
lean_ctor_set(v___x_5960_, 1, v_k_5369_);
lean_ctor_set(v___x_5960_, 0, v___x_5964_);
v___x_5966_ = v___x_5960_;
goto v_reusejp_5965_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v___x_5964_);
lean_ctor_set(v_reuseFailAlloc_5970_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5970_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5970_, 3, v_r_5955_);
lean_ctor_set(v_reuseFailAlloc_5970_, 4, v_impl_5862_);
v___x_5966_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5965_;
}
v_reusejp_5965_:
{
lean_object* v___x_5968_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v___x_5966_);
lean_ctor_set(v___x_5374_, 3, v_l_5954_);
lean_ctor_set(v___x_5374_, 2, v_v_5958_);
lean_ctor_set(v___x_5374_, 1, v_k_5957_);
lean_ctor_set(v___x_5374_, 0, v___x_5963_);
v___x_5968_ = v___x_5374_;
goto v_reusejp_5967_;
}
else
{
lean_object* v_reuseFailAlloc_5969_; 
v_reuseFailAlloc_5969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5969_, 0, v___x_5963_);
lean_ctor_set(v_reuseFailAlloc_5969_, 1, v_k_5957_);
lean_ctor_set(v_reuseFailAlloc_5969_, 2, v_v_5958_);
lean_ctor_set(v_reuseFailAlloc_5969_, 3, v_l_5954_);
lean_ctor_set(v_reuseFailAlloc_5969_, 4, v___x_5966_);
v___x_5968_ = v_reuseFailAlloc_5969_;
goto v_reusejp_5967_;
}
v_reusejp_5967_:
{
return v___x_5968_;
}
}
}
}
else
{
lean_object* v_k_5974_; lean_object* v_v_5975_; lean_object* v___x_5977_; uint8_t v_isShared_5978_; uint8_t v_isSharedCheck_5986_; 
v_k_5974_ = lean_ctor_get(v_l_5371_, 1);
v_v_5975_ = lean_ctor_get(v_l_5371_, 2);
v_isSharedCheck_5986_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_5986_ == 0)
{
lean_object* v_unused_5987_; lean_object* v_unused_5988_; lean_object* v_unused_5989_; 
v_unused_5987_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_5987_);
v_unused_5988_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_5988_);
v_unused_5989_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_5989_);
v___x_5977_ = v_l_5371_;
v_isShared_5978_ = v_isSharedCheck_5986_;
goto v_resetjp_5976_;
}
else
{
lean_inc(v_v_5975_);
lean_inc(v_k_5974_);
lean_dec(v_l_5371_);
v___x_5977_ = lean_box(0);
v_isShared_5978_ = v_isSharedCheck_5986_;
goto v_resetjp_5976_;
}
v_resetjp_5976_:
{
lean_object* v___x_5979_; lean_object* v___x_5981_; 
v___x_5979_ = lean_unsigned_to_nat(3u);
if (v_isShared_5978_ == 0)
{
lean_ctor_set(v___x_5977_, 3, v_r_5955_);
lean_ctor_set(v___x_5977_, 2, v_v_5370_);
lean_ctor_set(v___x_5977_, 1, v_k_5369_);
lean_ctor_set(v___x_5977_, 0, v___x_5863_);
v___x_5981_ = v___x_5977_;
goto v_reusejp_5980_;
}
else
{
lean_object* v_reuseFailAlloc_5985_; 
v_reuseFailAlloc_5985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5985_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_5985_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_5985_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_5985_, 3, v_r_5955_);
lean_ctor_set(v_reuseFailAlloc_5985_, 4, v_r_5955_);
v___x_5981_ = v_reuseFailAlloc_5985_;
goto v_reusejp_5980_;
}
v_reusejp_5980_:
{
lean_object* v___x_5983_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v___x_5981_);
lean_ctor_set(v___x_5374_, 3, v_l_5954_);
lean_ctor_set(v___x_5374_, 2, v_v_5975_);
lean_ctor_set(v___x_5374_, 1, v_k_5974_);
lean_ctor_set(v___x_5374_, 0, v___x_5979_);
v___x_5983_ = v___x_5374_;
goto v_reusejp_5982_;
}
else
{
lean_object* v_reuseFailAlloc_5984_; 
v_reuseFailAlloc_5984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5984_, 0, v___x_5979_);
lean_ctor_set(v_reuseFailAlloc_5984_, 1, v_k_5974_);
lean_ctor_set(v_reuseFailAlloc_5984_, 2, v_v_5975_);
lean_ctor_set(v_reuseFailAlloc_5984_, 3, v_l_5954_);
lean_ctor_set(v_reuseFailAlloc_5984_, 4, v___x_5981_);
v___x_5983_ = v_reuseFailAlloc_5984_;
goto v_reusejp_5982_;
}
v_reusejp_5982_:
{
return v___x_5983_;
}
}
}
}
}
else
{
lean_object* v_r_5990_; 
v_r_5990_ = lean_ctor_get(v_l_5371_, 4);
lean_inc(v_r_5990_);
if (lean_obj_tag(v_r_5990_) == 0)
{
lean_object* v_k_5991_; lean_object* v_v_5992_; lean_object* v___x_5994_; uint8_t v_isShared_5995_; uint8_t v_isSharedCheck_6015_; 
lean_inc(v_l_5954_);
v_k_5991_ = lean_ctor_get(v_l_5371_, 1);
v_v_5992_ = lean_ctor_get(v_l_5371_, 2);
v_isSharedCheck_6015_ = !lean_is_exclusive(v_l_5371_);
if (v_isSharedCheck_6015_ == 0)
{
lean_object* v_unused_6016_; lean_object* v_unused_6017_; lean_object* v_unused_6018_; 
v_unused_6016_ = lean_ctor_get(v_l_5371_, 4);
lean_dec(v_unused_6016_);
v_unused_6017_ = lean_ctor_get(v_l_5371_, 3);
lean_dec(v_unused_6017_);
v_unused_6018_ = lean_ctor_get(v_l_5371_, 0);
lean_dec(v_unused_6018_);
v___x_5994_ = v_l_5371_;
v_isShared_5995_ = v_isSharedCheck_6015_;
goto v_resetjp_5993_;
}
else
{
lean_inc(v_v_5992_);
lean_inc(v_k_5991_);
lean_dec(v_l_5371_);
v___x_5994_ = lean_box(0);
v_isShared_5995_ = v_isSharedCheck_6015_;
goto v_resetjp_5993_;
}
v_resetjp_5993_:
{
lean_object* v_k_5996_; lean_object* v_v_5997_; lean_object* v___x_5999_; uint8_t v_isShared_6000_; uint8_t v_isSharedCheck_6011_; 
v_k_5996_ = lean_ctor_get(v_r_5990_, 1);
v_v_5997_ = lean_ctor_get(v_r_5990_, 2);
v_isSharedCheck_6011_ = !lean_is_exclusive(v_r_5990_);
if (v_isSharedCheck_6011_ == 0)
{
lean_object* v_unused_6012_; lean_object* v_unused_6013_; lean_object* v_unused_6014_; 
v_unused_6012_ = lean_ctor_get(v_r_5990_, 4);
lean_dec(v_unused_6012_);
v_unused_6013_ = lean_ctor_get(v_r_5990_, 3);
lean_dec(v_unused_6013_);
v_unused_6014_ = lean_ctor_get(v_r_5990_, 0);
lean_dec(v_unused_6014_);
v___x_5999_ = v_r_5990_;
v_isShared_6000_ = v_isSharedCheck_6011_;
goto v_resetjp_5998_;
}
else
{
lean_inc(v_v_5997_);
lean_inc(v_k_5996_);
lean_dec(v_r_5990_);
v___x_5999_ = lean_box(0);
v_isShared_6000_ = v_isSharedCheck_6011_;
goto v_resetjp_5998_;
}
v_resetjp_5998_:
{
lean_object* v___x_6001_; lean_object* v___x_6003_; 
v___x_6001_ = lean_unsigned_to_nat(3u);
if (v_isShared_6000_ == 0)
{
lean_ctor_set(v___x_5999_, 4, v_l_5954_);
lean_ctor_set(v___x_5999_, 3, v_l_5954_);
lean_ctor_set(v___x_5999_, 2, v_v_5992_);
lean_ctor_set(v___x_5999_, 1, v_k_5991_);
lean_ctor_set(v___x_5999_, 0, v___x_5863_);
v___x_6003_ = v___x_5999_;
goto v_reusejp_6002_;
}
else
{
lean_object* v_reuseFailAlloc_6010_; 
v_reuseFailAlloc_6010_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6010_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_6010_, 1, v_k_5991_);
lean_ctor_set(v_reuseFailAlloc_6010_, 2, v_v_5992_);
lean_ctor_set(v_reuseFailAlloc_6010_, 3, v_l_5954_);
lean_ctor_set(v_reuseFailAlloc_6010_, 4, v_l_5954_);
v___x_6003_ = v_reuseFailAlloc_6010_;
goto v_reusejp_6002_;
}
v_reusejp_6002_:
{
lean_object* v___x_6005_; 
if (v_isShared_5995_ == 0)
{
lean_ctor_set(v___x_5994_, 4, v_l_5954_);
lean_ctor_set(v___x_5994_, 2, v_v_5370_);
lean_ctor_set(v___x_5994_, 1, v_k_5369_);
lean_ctor_set(v___x_5994_, 0, v___x_5863_);
v___x_6005_ = v___x_5994_;
goto v_reusejp_6004_;
}
else
{
lean_object* v_reuseFailAlloc_6009_; 
v_reuseFailAlloc_6009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6009_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_6009_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_6009_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_6009_, 3, v_l_5954_);
lean_ctor_set(v_reuseFailAlloc_6009_, 4, v_l_5954_);
v___x_6005_ = v_reuseFailAlloc_6009_;
goto v_reusejp_6004_;
}
v_reusejp_6004_:
{
lean_object* v___x_6007_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v___x_6005_);
lean_ctor_set(v___x_5374_, 3, v___x_6003_);
lean_ctor_set(v___x_5374_, 2, v_v_5997_);
lean_ctor_set(v___x_5374_, 1, v_k_5996_);
lean_ctor_set(v___x_5374_, 0, v___x_6001_);
v___x_6007_ = v___x_5374_;
goto v_reusejp_6006_;
}
else
{
lean_object* v_reuseFailAlloc_6008_; 
v_reuseFailAlloc_6008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6008_, 0, v___x_6001_);
lean_ctor_set(v_reuseFailAlloc_6008_, 1, v_k_5996_);
lean_ctor_set(v_reuseFailAlloc_6008_, 2, v_v_5997_);
lean_ctor_set(v_reuseFailAlloc_6008_, 3, v___x_6003_);
lean_ctor_set(v_reuseFailAlloc_6008_, 4, v___x_6005_);
v___x_6007_ = v_reuseFailAlloc_6008_;
goto v_reusejp_6006_;
}
v_reusejp_6006_:
{
return v___x_6007_;
}
}
}
}
}
}
else
{
lean_object* v___x_6019_; lean_object* v___x_6021_; 
v___x_6019_ = lean_unsigned_to_nat(2u);
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_r_5990_);
lean_ctor_set(v___x_5374_, 0, v___x_6019_);
v___x_6021_ = v___x_5374_;
goto v_reusejp_6020_;
}
else
{
lean_object* v_reuseFailAlloc_6022_; 
v_reuseFailAlloc_6022_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6022_, 0, v___x_6019_);
lean_ctor_set(v_reuseFailAlloc_6022_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_6022_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_6022_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_6022_, 4, v_r_5990_);
v___x_6021_ = v_reuseFailAlloc_6022_;
goto v_reusejp_6020_;
}
v_reusejp_6020_:
{
return v___x_6021_;
}
}
}
}
else
{
lean_object* v___x_6024_; 
if (v_isShared_5375_ == 0)
{
lean_ctor_set(v___x_5374_, 4, v_l_5371_);
lean_ctor_set(v___x_5374_, 0, v___x_5863_);
v___x_6024_ = v___x_5374_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_6025_, 1, v_k_5369_);
lean_ctor_set(v_reuseFailAlloc_6025_, 2, v_v_5370_);
lean_ctor_set(v_reuseFailAlloc_6025_, 3, v_l_5371_);
lean_ctor_set(v_reuseFailAlloc_6025_, 4, v_l_5371_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
}
}
}
}
else
{
return v_t_5368_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_6028_, lean_object* v_t_6029_){
_start:
{
lean_object* v_res_6030_; 
v_res_6030_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6028_, v_t_6029_);
lean_dec(v_k_6028_);
return v_res_6030_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_6031_, lean_object* v_x_6032_){
_start:
{
if (lean_obj_tag(v_x_6032_) == 0)
{
lean_object* v_k_6033_; lean_object* v_l_6034_; lean_object* v_r_6035_; lean_object* v___x_6036_; lean_object* v_ileans_6037_; lean_object* v_workers_6038_; lean_object* v___x_6040_; uint8_t v_isShared_6041_; uint8_t v_isSharedCheck_6047_; 
v_k_6033_ = lean_ctor_get(v_x_6032_, 1);
v_l_6034_ = lean_ctor_get(v_x_6032_, 3);
v_r_6035_ = lean_ctor_get(v_x_6032_, 4);
v___x_6036_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6031_, v_l_6034_);
v_ileans_6037_ = lean_ctor_get(v___x_6036_, 0);
v_workers_6038_ = lean_ctor_get(v___x_6036_, 1);
v_isSharedCheck_6047_ = !lean_is_exclusive(v___x_6036_);
if (v_isSharedCheck_6047_ == 0)
{
v___x_6040_ = v___x_6036_;
v_isShared_6041_ = v_isSharedCheck_6047_;
goto v_resetjp_6039_;
}
else
{
lean_inc(v_workers_6038_);
lean_inc(v_ileans_6037_);
lean_dec(v___x_6036_);
v___x_6040_ = lean_box(0);
v_isShared_6041_ = v_isSharedCheck_6047_;
goto v_resetjp_6039_;
}
v_resetjp_6039_:
{
lean_object* v___x_6042_; lean_object* v___x_6044_; 
v___x_6042_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6033_, v_ileans_6037_);
if (v_isShared_6041_ == 0)
{
lean_ctor_set(v___x_6040_, 0, v___x_6042_);
v___x_6044_ = v___x_6040_;
goto v_reusejp_6043_;
}
else
{
lean_object* v_reuseFailAlloc_6046_; 
v_reuseFailAlloc_6046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6046_, 0, v___x_6042_);
lean_ctor_set(v_reuseFailAlloc_6046_, 1, v_workers_6038_);
v___x_6044_ = v_reuseFailAlloc_6046_;
goto v_reusejp_6043_;
}
v_reusejp_6043_:
{
v_init_6031_ = v___x_6044_;
v_x_6032_ = v_r_6035_;
goto _start;
}
}
}
else
{
return v_init_6031_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_6048_, lean_object* v_x_6049_){
_start:
{
lean_object* v_res_6050_; 
v_res_6050_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6048_, v_x_6049_);
lean_dec(v_x_6049_);
return v_res_6050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_6051_, lean_object* v_path_6052_){
_start:
{
lean_object* v_ileans_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; 
v_ileans_6053_ = lean_ctor_get(v_self_6051_, 0);
lean_inc(v_ileans_6053_);
v___x_6054_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6052_, v_ileans_6053_);
v___x_6055_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_6051_, v___x_6054_);
lean_dec(v___x_6054_);
return v___x_6055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_6056_, lean_object* v_path_6057_){
_start:
{
lean_object* v_res_6058_; 
v_res_6058_ = l_Lean_Server_References_removeIlean(v_self_6056_, v_path_6057_);
lean_dec_ref(v_path_6057_);
return v_res_6058_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_6059_, lean_object* v_k_6060_, lean_object* v_t_6061_, lean_object* v_h_6062_){
_start:
{
lean_object* v___x_6063_; 
v___x_6063_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6060_, v_t_6061_);
return v___x_6063_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_6064_, lean_object* v_k_6065_, lean_object* v_t_6066_, lean_object* v_h_6067_){
_start:
{
lean_object* v_res_6068_; 
v_res_6068_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_6064_, v_k_6065_, v_t_6066_, v_h_6067_);
lean_dec(v_k_6065_);
return v_res_6068_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_6069_, lean_object* v_t_6070_, lean_object* v_hl_6071_){
_start:
{
lean_object* v___x_6072_; 
v___x_6072_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6069_, v_t_6070_);
return v___x_6072_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_6073_, lean_object* v_t_6074_, lean_object* v_hl_6075_){
_start:
{
lean_object* v_res_6076_; 
v_res_6076_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_6073_, v_t_6074_, v_hl_6075_);
lean_dec_ref(v_path_6073_);
return v_res_6076_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_6077_, lean_object* v_t_6078_){
_start:
{
lean_object* v___x_6079_; 
v___x_6079_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6077_, v_t_6078_);
return v___x_6079_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_6080_, lean_object* v_t_6081_){
_start:
{
lean_object* v_res_6082_; 
v_res_6082_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_6080_, v_t_6081_);
lean_dec(v_t_6081_);
return v_res_6082_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_6083_, lean_object* v_k_6084_){
_start:
{
if (lean_obj_tag(v_t_6083_) == 0)
{
lean_object* v_k_6085_; lean_object* v_v_6086_; lean_object* v_l_6087_; lean_object* v_r_6088_; uint8_t v___x_6089_; 
v_k_6085_ = lean_ctor_get(v_t_6083_, 1);
v_v_6086_ = lean_ctor_get(v_t_6083_, 2);
v_l_6087_ = lean_ctor_get(v_t_6083_, 3);
v_r_6088_ = lean_ctor_get(v_t_6083_, 4);
v___x_6089_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_6084_, v_k_6085_);
switch(v___x_6089_)
{
case 0:
{
v_t_6083_ = v_l_6087_;
goto _start;
}
case 1:
{
lean_object* v___x_6091_; 
lean_inc(v_v_6086_);
v___x_6091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6091_, 0, v_v_6086_);
return v___x_6091_;
}
default: 
{
v_t_6083_ = v_r_6088_;
goto _start;
}
}
}
else
{
lean_object* v___x_6093_; 
v___x_6093_ = lean_box(0);
return v___x_6093_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_6094_, lean_object* v_k_6095_){
_start:
{
lean_object* v_res_6096_; 
v_res_6096_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6094_, v_k_6095_);
lean_dec(v_k_6095_);
lean_dec(v_t_6094_);
return v_res_6096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_6097_, lean_object* v_name_6098_, lean_object* v_moduleUri_6099_, lean_object* v_version_6100_, lean_object* v_directImports_6101_, uint8_t v_isSetupFailure_6102_){
_start:
{
lean_object* v___x_6104_; lean_object* v___x_6105_; 
v___x_6104_ = lean_box(1);
v___x_6105_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_6101_);
if (lean_obj_tag(v___x_6105_) == 0)
{
lean_object* v_a_6106_; lean_object* v___x_6108_; uint8_t v_isShared_6109_; uint8_t v_isSharedCheck_6171_; 
v_a_6106_ = lean_ctor_get(v___x_6105_, 0);
v_isSharedCheck_6171_ = !lean_is_exclusive(v___x_6105_);
if (v_isSharedCheck_6171_ == 0)
{
v___x_6108_ = v___x_6105_;
v_isShared_6109_ = v_isSharedCheck_6171_;
goto v_resetjp_6107_;
}
else
{
lean_inc(v_a_6106_);
lean_dec(v___x_6105_);
v___x_6108_ = lean_box(0);
v_isShared_6109_ = v_isSharedCheck_6171_;
goto v_resetjp_6107_;
}
v_resetjp_6107_:
{
lean_object* v_ileans_6110_; lean_object* v_workers_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; 
v_ileans_6110_ = lean_ctor_get(v_self_6097_, 0);
v_workers_6111_ = lean_ctor_get(v_self_6097_, 1);
v___x_6112_ = lean_box(v_isSetupFailure_6102_);
v___x_6113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6113_, 0, v___x_6112_);
v___x_6114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6111_, v_name_6098_);
if (lean_obj_tag(v___x_6114_) == 1)
{
lean_object* v_val_6115_; lean_object* v_version_6116_; lean_object* v_refs_6117_; lean_object* v_decls_6118_; lean_object* v___x_6120_; uint8_t v_isShared_6121_; uint8_t v_isSharedCheck_6153_; 
v_val_6115_ = lean_ctor_get(v___x_6114_, 0);
lean_inc(v_val_6115_);
lean_dec_ref_known(v___x_6114_, 1);
v_version_6116_ = lean_ctor_get(v_val_6115_, 1);
v_refs_6117_ = lean_ctor_get(v_val_6115_, 4);
v_decls_6118_ = lean_ctor_get(v_val_6115_, 5);
v_isSharedCheck_6153_ = !lean_is_exclusive(v_val_6115_);
if (v_isSharedCheck_6153_ == 0)
{
lean_object* v_unused_6154_; lean_object* v_unused_6155_; lean_object* v_unused_6156_; 
v_unused_6154_ = lean_ctor_get(v_val_6115_, 3);
lean_dec(v_unused_6154_);
v_unused_6155_ = lean_ctor_get(v_val_6115_, 2);
lean_dec(v_unused_6155_);
v_unused_6156_ = lean_ctor_get(v_val_6115_, 0);
lean_dec(v_unused_6156_);
v___x_6120_ = v_val_6115_;
v_isShared_6121_ = v_isSharedCheck_6153_;
goto v_resetjp_6119_;
}
else
{
lean_inc(v_decls_6118_);
lean_inc(v_refs_6117_);
lean_inc(v_version_6116_);
lean_dec(v_val_6115_);
v___x_6120_ = lean_box(0);
v_isShared_6121_ = v_isSharedCheck_6153_;
goto v_resetjp_6119_;
}
v_resetjp_6119_:
{
uint8_t v___x_6122_; 
v___x_6122_ = lean_nat_dec_lt(v_version_6100_, v_version_6116_);
if (v___x_6122_ == 0)
{
lean_object* v___x_6124_; uint8_t v_isShared_6125_; uint8_t v_isSharedCheck_6147_; 
lean_inc(v_workers_6111_);
lean_inc(v_ileans_6110_);
v_isSharedCheck_6147_ = !lean_is_exclusive(v_self_6097_);
if (v_isSharedCheck_6147_ == 0)
{
lean_object* v_unused_6148_; lean_object* v_unused_6149_; 
v_unused_6148_ = lean_ctor_get(v_self_6097_, 1);
lean_dec(v_unused_6148_);
v_unused_6149_ = lean_ctor_get(v_self_6097_, 0);
lean_dec(v_unused_6149_);
v___x_6124_ = v_self_6097_;
v_isShared_6125_ = v_isSharedCheck_6147_;
goto v_resetjp_6123_;
}
else
{
lean_dec(v_self_6097_);
v___x_6124_ = lean_box(0);
v_isShared_6125_ = v_isSharedCheck_6147_;
goto v_resetjp_6123_;
}
v_resetjp_6123_:
{
uint8_t v___x_6126_; 
v___x_6126_ = lean_nat_dec_eq(v_version_6100_, v_version_6116_);
lean_dec(v_version_6116_);
if (v___x_6126_ == 0)
{
lean_object* v___x_6128_; 
lean_dec(v_decls_6118_);
lean_dec(v_refs_6117_);
if (v_isShared_6121_ == 0)
{
lean_ctor_set(v___x_6120_, 5, v___x_6104_);
lean_ctor_set(v___x_6120_, 4, v___x_6104_);
lean_ctor_set(v___x_6120_, 3, v___x_6113_);
lean_ctor_set(v___x_6120_, 2, v_a_6106_);
lean_ctor_set(v___x_6120_, 1, v_version_6100_);
lean_ctor_set(v___x_6120_, 0, v_moduleUri_6099_);
v___x_6128_ = v___x_6120_;
goto v_reusejp_6127_;
}
else
{
lean_object* v_reuseFailAlloc_6136_; 
v_reuseFailAlloc_6136_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6136_, 0, v_moduleUri_6099_);
lean_ctor_set(v_reuseFailAlloc_6136_, 1, v_version_6100_);
lean_ctor_set(v_reuseFailAlloc_6136_, 2, v_a_6106_);
lean_ctor_set(v_reuseFailAlloc_6136_, 3, v___x_6113_);
lean_ctor_set(v_reuseFailAlloc_6136_, 4, v___x_6104_);
lean_ctor_set(v_reuseFailAlloc_6136_, 5, v___x_6104_);
v___x_6128_ = v_reuseFailAlloc_6136_;
goto v_reusejp_6127_;
}
v_reusejp_6127_:
{
lean_object* v___x_6129_; lean_object* v___x_6131_; 
v___x_6129_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6098_, v___x_6128_, v_workers_6111_);
if (v_isShared_6125_ == 0)
{
lean_ctor_set(v___x_6124_, 1, v___x_6129_);
v___x_6131_ = v___x_6124_;
goto v_reusejp_6130_;
}
else
{
lean_object* v_reuseFailAlloc_6135_; 
v_reuseFailAlloc_6135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6135_, 0, v_ileans_6110_);
lean_ctor_set(v_reuseFailAlloc_6135_, 1, v___x_6129_);
v___x_6131_ = v_reuseFailAlloc_6135_;
goto v_reusejp_6130_;
}
v_reusejp_6130_:
{
lean_object* v___x_6133_; 
if (v_isShared_6109_ == 0)
{
lean_ctor_set(v___x_6108_, 0, v___x_6131_);
v___x_6133_ = v___x_6108_;
goto v_reusejp_6132_;
}
else
{
lean_object* v_reuseFailAlloc_6134_; 
v_reuseFailAlloc_6134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6134_, 0, v___x_6131_);
v___x_6133_ = v_reuseFailAlloc_6134_;
goto v_reusejp_6132_;
}
v_reusejp_6132_:
{
return v___x_6133_;
}
}
}
}
else
{
lean_object* v___x_6138_; 
if (v_isShared_6121_ == 0)
{
lean_ctor_set(v___x_6120_, 3, v___x_6113_);
lean_ctor_set(v___x_6120_, 2, v_a_6106_);
lean_ctor_set(v___x_6120_, 1, v_version_6100_);
lean_ctor_set(v___x_6120_, 0, v_moduleUri_6099_);
v___x_6138_ = v___x_6120_;
goto v_reusejp_6137_;
}
else
{
lean_object* v_reuseFailAlloc_6146_; 
v_reuseFailAlloc_6146_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6146_, 0, v_moduleUri_6099_);
lean_ctor_set(v_reuseFailAlloc_6146_, 1, v_version_6100_);
lean_ctor_set(v_reuseFailAlloc_6146_, 2, v_a_6106_);
lean_ctor_set(v_reuseFailAlloc_6146_, 3, v___x_6113_);
lean_ctor_set(v_reuseFailAlloc_6146_, 4, v_refs_6117_);
lean_ctor_set(v_reuseFailAlloc_6146_, 5, v_decls_6118_);
v___x_6138_ = v_reuseFailAlloc_6146_;
goto v_reusejp_6137_;
}
v_reusejp_6137_:
{
lean_object* v___x_6139_; lean_object* v___x_6141_; 
v___x_6139_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6098_, v___x_6138_, v_workers_6111_);
if (v_isShared_6125_ == 0)
{
lean_ctor_set(v___x_6124_, 1, v___x_6139_);
v___x_6141_ = v___x_6124_;
goto v_reusejp_6140_;
}
else
{
lean_object* v_reuseFailAlloc_6145_; 
v_reuseFailAlloc_6145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6145_, 0, v_ileans_6110_);
lean_ctor_set(v_reuseFailAlloc_6145_, 1, v___x_6139_);
v___x_6141_ = v_reuseFailAlloc_6145_;
goto v_reusejp_6140_;
}
v_reusejp_6140_:
{
lean_object* v___x_6143_; 
if (v_isShared_6109_ == 0)
{
lean_ctor_set(v___x_6108_, 0, v___x_6141_);
v___x_6143_ = v___x_6108_;
goto v_reusejp_6142_;
}
else
{
lean_object* v_reuseFailAlloc_6144_; 
v_reuseFailAlloc_6144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6144_, 0, v___x_6141_);
v___x_6143_ = v_reuseFailAlloc_6144_;
goto v_reusejp_6142_;
}
v_reusejp_6142_:
{
return v___x_6143_;
}
}
}
}
}
}
else
{
lean_object* v___x_6151_; 
lean_del_object(v___x_6120_);
lean_dec(v_decls_6118_);
lean_dec(v_refs_6117_);
lean_dec(v_version_6116_);
lean_dec_ref_known(v___x_6113_, 1);
lean_dec(v_a_6106_);
lean_dec(v_version_6100_);
lean_dec_ref(v_moduleUri_6099_);
lean_dec(v_name_6098_);
if (v_isShared_6109_ == 0)
{
lean_ctor_set(v___x_6108_, 0, v_self_6097_);
v___x_6151_ = v___x_6108_;
goto v_reusejp_6150_;
}
else
{
lean_object* v_reuseFailAlloc_6152_; 
v_reuseFailAlloc_6152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6152_, 0, v_self_6097_);
v___x_6151_ = v_reuseFailAlloc_6152_;
goto v_reusejp_6150_;
}
v_reusejp_6150_:
{
return v___x_6151_;
}
}
}
}
else
{
lean_object* v___x_6158_; uint8_t v_isShared_6159_; uint8_t v_isSharedCheck_6168_; 
lean_inc(v_workers_6111_);
lean_inc(v_ileans_6110_);
lean_dec(v___x_6114_);
v_isSharedCheck_6168_ = !lean_is_exclusive(v_self_6097_);
if (v_isSharedCheck_6168_ == 0)
{
lean_object* v_unused_6169_; lean_object* v_unused_6170_; 
v_unused_6169_ = lean_ctor_get(v_self_6097_, 1);
lean_dec(v_unused_6169_);
v_unused_6170_ = lean_ctor_get(v_self_6097_, 0);
lean_dec(v_unused_6170_);
v___x_6158_ = v_self_6097_;
v_isShared_6159_ = v_isSharedCheck_6168_;
goto v_resetjp_6157_;
}
else
{
lean_dec(v_self_6097_);
v___x_6158_ = lean_box(0);
v_isShared_6159_ = v_isSharedCheck_6168_;
goto v_resetjp_6157_;
}
v_resetjp_6157_:
{
lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6163_; 
v___x_6160_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6160_, 0, v_moduleUri_6099_);
lean_ctor_set(v___x_6160_, 1, v_version_6100_);
lean_ctor_set(v___x_6160_, 2, v_a_6106_);
lean_ctor_set(v___x_6160_, 3, v___x_6113_);
lean_ctor_set(v___x_6160_, 4, v___x_6104_);
lean_ctor_set(v___x_6160_, 5, v___x_6104_);
v___x_6161_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6098_, v___x_6160_, v_workers_6111_);
if (v_isShared_6159_ == 0)
{
lean_ctor_set(v___x_6158_, 1, v___x_6161_);
v___x_6163_ = v___x_6158_;
goto v_reusejp_6162_;
}
else
{
lean_object* v_reuseFailAlloc_6167_; 
v_reuseFailAlloc_6167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6167_, 0, v_ileans_6110_);
lean_ctor_set(v_reuseFailAlloc_6167_, 1, v___x_6161_);
v___x_6163_ = v_reuseFailAlloc_6167_;
goto v_reusejp_6162_;
}
v_reusejp_6162_:
{
lean_object* v___x_6165_; 
if (v_isShared_6109_ == 0)
{
lean_ctor_set(v___x_6108_, 0, v___x_6163_);
v___x_6165_ = v___x_6108_;
goto v_reusejp_6164_;
}
else
{
lean_object* v_reuseFailAlloc_6166_; 
v_reuseFailAlloc_6166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6166_, 0, v___x_6163_);
v___x_6165_ = v_reuseFailAlloc_6166_;
goto v_reusejp_6164_;
}
v_reusejp_6164_:
{
return v___x_6165_;
}
}
}
}
}
}
else
{
lean_object* v_a_6172_; lean_object* v___x_6174_; uint8_t v_isShared_6175_; uint8_t v_isSharedCheck_6179_; 
lean_dec(v_version_6100_);
lean_dec_ref(v_moduleUri_6099_);
lean_dec(v_name_6098_);
lean_dec_ref(v_self_6097_);
v_a_6172_ = lean_ctor_get(v___x_6105_, 0);
v_isSharedCheck_6179_ = !lean_is_exclusive(v___x_6105_);
if (v_isSharedCheck_6179_ == 0)
{
v___x_6174_ = v___x_6105_;
v_isShared_6175_ = v_isSharedCheck_6179_;
goto v_resetjp_6173_;
}
else
{
lean_inc(v_a_6172_);
lean_dec(v___x_6105_);
v___x_6174_ = lean_box(0);
v_isShared_6175_ = v_isSharedCheck_6179_;
goto v_resetjp_6173_;
}
v_resetjp_6173_:
{
lean_object* v___x_6177_; 
if (v_isShared_6175_ == 0)
{
v___x_6177_ = v___x_6174_;
goto v_reusejp_6176_;
}
else
{
lean_object* v_reuseFailAlloc_6178_; 
v_reuseFailAlloc_6178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6178_, 0, v_a_6172_);
v___x_6177_ = v_reuseFailAlloc_6178_;
goto v_reusejp_6176_;
}
v_reusejp_6176_:
{
return v___x_6177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_6180_, lean_object* v_name_6181_, lean_object* v_moduleUri_6182_, lean_object* v_version_6183_, lean_object* v_directImports_6184_, lean_object* v_isSetupFailure_6185_, lean_object* v_a_6186_){
_start:
{
uint8_t v_isSetupFailure_boxed_6187_; lean_object* v_res_6188_; 
v_isSetupFailure_boxed_6187_ = lean_unbox(v_isSetupFailure_6185_);
v_res_6188_ = l_Lean_Server_References_updateWorkerSetupInfo(v_self_6180_, v_name_6181_, v_moduleUri_6182_, v_version_6183_, v_directImports_6184_, v_isSetupFailure_boxed_6187_);
lean_dec_ref(v_directImports_6184_);
return v_res_6188_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_6189_, lean_object* v_t_6190_, lean_object* v_k_6191_){
_start:
{
lean_object* v___x_6192_; 
v___x_6192_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6190_, v_k_6191_);
return v___x_6192_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_6193_, lean_object* v_t_6194_, lean_object* v_k_6195_){
_start:
{
lean_object* v_res_6196_; 
v_res_6196_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_6193_, v_t_6194_, v_k_6195_);
lean_dec(v_k_6195_);
lean_dec(v_t_6194_);
return v_res_6196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_6197_, lean_object* v_____s_6198_){
_start:
{
lean_object* v_fst_6199_; lean_object* v_snd_6200_; lean_object* v_r_6201_; lean_object* v___x_6202_; 
v_fst_6199_ = lean_ctor_get(v_x_6197_, 0);
lean_inc(v_fst_6199_);
v_snd_6200_ = lean_ctor_get(v_x_6197_, 1);
lean_inc(v_snd_6200_);
lean_dec_ref(v_x_6197_);
v_r_6201_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_6199_, v_snd_6200_, v_____s_6198_);
v___x_6202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6202_, 0, v_r_6201_);
return v___x_6202_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_6203_, lean_object* v_k_6204_, lean_object* v_fallback_6205_){
_start:
{
if (lean_obj_tag(v_t_6203_) == 0)
{
lean_object* v_k_6206_; lean_object* v_v_6207_; lean_object* v_l_6208_; lean_object* v_r_6209_; uint8_t v___x_6210_; 
v_k_6206_ = lean_ctor_get(v_t_6203_, 1);
v_v_6207_ = lean_ctor_get(v_t_6203_, 2);
v_l_6208_ = lean_ctor_get(v_t_6203_, 3);
v_r_6209_ = lean_ctor_get(v_t_6203_, 4);
v___x_6210_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6204_, v_k_6206_);
switch(v___x_6210_)
{
case 0:
{
v_t_6203_ = v_l_6208_;
goto _start;
}
case 1:
{
lean_inc(v_v_6207_);
return v_v_6207_;
}
default: 
{
v_t_6203_ = v_r_6209_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_6205_);
return v_fallback_6205_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_6213_, lean_object* v_k_6214_, lean_object* v_fallback_6215_){
_start:
{
lean_object* v_res_6216_; 
v_res_6216_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6213_, v_k_6214_, v_fallback_6215_);
lean_dec(v_fallback_6215_);
lean_dec_ref(v_k_6214_);
lean_dec(v_t_6213_);
return v_res_6216_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_6217_, lean_object* v_x_6218_){
_start:
{
if (lean_obj_tag(v_x_6218_) == 0)
{
lean_object* v_k_6219_; lean_object* v_v_6220_; lean_object* v_l_6221_; lean_object* v_r_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; 
v_k_6219_ = lean_ctor_get(v_x_6218_, 1);
lean_inc(v_k_6219_);
v_v_6220_ = lean_ctor_get(v_x_6218_, 2);
lean_inc(v_v_6220_);
v_l_6221_ = lean_ctor_get(v_x_6218_, 3);
lean_inc(v_l_6221_);
v_r_6222_ = lean_ctor_get(v_x_6218_, 4);
lean_inc(v_r_6222_);
lean_dec_ref_known(v_x_6218_, 5);
v___x_6223_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6217_, v_l_6221_);
v___x_6224_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_6225_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_6223_, v_k_6219_, v___x_6224_);
v___x_6226_ = l_Lean_Lsp_RefInfo_merge(v___x_6225_, v_v_6220_);
v___x_6227_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_6219_, v___x_6226_, v___x_6223_);
v_init_6217_ = v___x_6227_;
v_x_6218_ = v_r_6222_;
goto _start;
}
else
{
return v_init_6217_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_6230_, lean_object* v_name_6231_, lean_object* v_moduleUri_6232_, lean_object* v_version_6233_, lean_object* v_refs_6234_, lean_object* v_decls_6235_){
_start:
{
lean_object* v_ileans_6237_; lean_object* v_workers_6238_; lean_object* v___x_6239_; 
v_ileans_6237_ = lean_ctor_get(v_self_6230_, 0);
v_workers_6238_ = lean_ctor_get(v_self_6230_, 1);
v___x_6239_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6238_, v_name_6231_);
if (lean_obj_tag(v___x_6239_) == 1)
{
lean_object* v_val_6240_; lean_object* v___x_6242_; uint8_t v_isShared_6243_; uint8_t v_isSharedCheck_6288_; 
v_val_6240_ = lean_ctor_get(v___x_6239_, 0);
v_isSharedCheck_6288_ = !lean_is_exclusive(v___x_6239_);
if (v_isSharedCheck_6288_ == 0)
{
v___x_6242_ = v___x_6239_;
v_isShared_6243_ = v_isSharedCheck_6288_;
goto v_resetjp_6241_;
}
else
{
lean_inc(v_val_6240_);
lean_dec(v___x_6239_);
v___x_6242_ = lean_box(0);
v_isShared_6243_ = v_isSharedCheck_6288_;
goto v_resetjp_6241_;
}
v_resetjp_6241_:
{
lean_object* v_version_6244_; lean_object* v_directImports_6245_; lean_object* v_isSetupFailure_x3f_6246_; lean_object* v_refs_6247_; lean_object* v_decls_6248_; lean_object* v___x_6250_; uint8_t v_isShared_6251_; uint8_t v_isSharedCheck_6286_; 
v_version_6244_ = lean_ctor_get(v_val_6240_, 1);
v_directImports_6245_ = lean_ctor_get(v_val_6240_, 2);
v_isSetupFailure_x3f_6246_ = lean_ctor_get(v_val_6240_, 3);
v_refs_6247_ = lean_ctor_get(v_val_6240_, 4);
v_decls_6248_ = lean_ctor_get(v_val_6240_, 5);
v_isSharedCheck_6286_ = !lean_is_exclusive(v_val_6240_);
if (v_isSharedCheck_6286_ == 0)
{
lean_object* v_unused_6287_; 
v_unused_6287_ = lean_ctor_get(v_val_6240_, 0);
lean_dec(v_unused_6287_);
v___x_6250_ = v_val_6240_;
v_isShared_6251_ = v_isSharedCheck_6286_;
goto v_resetjp_6249_;
}
else
{
lean_inc(v_decls_6248_);
lean_inc(v_refs_6247_);
lean_inc(v_isSetupFailure_x3f_6246_);
lean_inc(v_directImports_6245_);
lean_inc(v_version_6244_);
lean_dec(v_val_6240_);
v___x_6250_ = lean_box(0);
v_isShared_6251_ = v_isSharedCheck_6286_;
goto v_resetjp_6249_;
}
v_resetjp_6249_:
{
uint8_t v___x_6252_; 
v___x_6252_ = lean_nat_dec_lt(v_version_6233_, v_version_6244_);
if (v___x_6252_ == 0)
{
lean_object* v___x_6254_; uint8_t v_isShared_6255_; uint8_t v_isSharedCheck_6280_; 
lean_inc(v_workers_6238_);
lean_inc(v_ileans_6237_);
v_isSharedCheck_6280_ = !lean_is_exclusive(v_self_6230_);
if (v_isSharedCheck_6280_ == 0)
{
lean_object* v_unused_6281_; lean_object* v_unused_6282_; 
v_unused_6281_ = lean_ctor_get(v_self_6230_, 1);
lean_dec(v_unused_6281_);
v_unused_6282_ = lean_ctor_get(v_self_6230_, 0);
lean_dec(v_unused_6282_);
v___x_6254_ = v_self_6230_;
v_isShared_6255_ = v_isSharedCheck_6280_;
goto v_resetjp_6253_;
}
else
{
lean_dec(v_self_6230_);
v___x_6254_ = lean_box(0);
v_isShared_6255_ = v_isSharedCheck_6280_;
goto v_resetjp_6253_;
}
v_resetjp_6253_:
{
uint8_t v___x_6256_; 
v___x_6256_ = lean_nat_dec_eq(v_version_6233_, v_version_6244_);
lean_dec(v_version_6244_);
if (v___x_6256_ == 0)
{
lean_object* v___x_6258_; 
lean_dec(v_decls_6248_);
lean_dec(v_refs_6247_);
if (v_isShared_6251_ == 0)
{
lean_ctor_set(v___x_6250_, 5, v_decls_6235_);
lean_ctor_set(v___x_6250_, 4, v_refs_6234_);
lean_ctor_set(v___x_6250_, 1, v_version_6233_);
lean_ctor_set(v___x_6250_, 0, v_moduleUri_6232_);
v___x_6258_ = v___x_6250_;
goto v_reusejp_6257_;
}
else
{
lean_object* v_reuseFailAlloc_6266_; 
v_reuseFailAlloc_6266_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6266_, 0, v_moduleUri_6232_);
lean_ctor_set(v_reuseFailAlloc_6266_, 1, v_version_6233_);
lean_ctor_set(v_reuseFailAlloc_6266_, 2, v_directImports_6245_);
lean_ctor_set(v_reuseFailAlloc_6266_, 3, v_isSetupFailure_x3f_6246_);
lean_ctor_set(v_reuseFailAlloc_6266_, 4, v_refs_6234_);
lean_ctor_set(v_reuseFailAlloc_6266_, 5, v_decls_6235_);
v___x_6258_ = v_reuseFailAlloc_6266_;
goto v_reusejp_6257_;
}
v_reusejp_6257_:
{
lean_object* v___x_6259_; lean_object* v___x_6261_; 
v___x_6259_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6231_, v___x_6258_, v_workers_6238_);
if (v_isShared_6255_ == 0)
{
lean_ctor_set(v___x_6254_, 1, v___x_6259_);
v___x_6261_ = v___x_6254_;
goto v_reusejp_6260_;
}
else
{
lean_object* v_reuseFailAlloc_6265_; 
v_reuseFailAlloc_6265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6265_, 0, v_ileans_6237_);
lean_ctor_set(v_reuseFailAlloc_6265_, 1, v___x_6259_);
v___x_6261_ = v_reuseFailAlloc_6265_;
goto v_reusejp_6260_;
}
v_reusejp_6260_:
{
lean_object* v___x_6263_; 
if (v_isShared_6243_ == 0)
{
lean_ctor_set_tag(v___x_6242_, 0);
lean_ctor_set(v___x_6242_, 0, v___x_6261_);
v___x_6263_ = v___x_6242_;
goto v_reusejp_6262_;
}
else
{
lean_object* v_reuseFailAlloc_6264_; 
v_reuseFailAlloc_6264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6264_, 0, v___x_6261_);
v___x_6263_ = v_reuseFailAlloc_6264_;
goto v_reusejp_6262_;
}
v_reusejp_6262_:
{
return v___x_6263_;
}
}
}
}
else
{
lean_object* v___f_6267_; lean_object* v_mergedRefs_6268_; lean_object* v_mergedDecls_6269_; lean_object* v___x_6271_; 
v___f_6267_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_6268_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_6247_, v_refs_6234_);
v_mergedDecls_6269_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_6235_, v_decls_6248_, v___f_6267_);
lean_dec(v_decls_6235_);
if (v_isShared_6251_ == 0)
{
lean_ctor_set(v___x_6250_, 5, v_mergedDecls_6269_);
lean_ctor_set(v___x_6250_, 4, v_mergedRefs_6268_);
lean_ctor_set(v___x_6250_, 1, v_version_6233_);
lean_ctor_set(v___x_6250_, 0, v_moduleUri_6232_);
v___x_6271_ = v___x_6250_;
goto v_reusejp_6270_;
}
else
{
lean_object* v_reuseFailAlloc_6279_; 
v_reuseFailAlloc_6279_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6279_, 0, v_moduleUri_6232_);
lean_ctor_set(v_reuseFailAlloc_6279_, 1, v_version_6233_);
lean_ctor_set(v_reuseFailAlloc_6279_, 2, v_directImports_6245_);
lean_ctor_set(v_reuseFailAlloc_6279_, 3, v_isSetupFailure_x3f_6246_);
lean_ctor_set(v_reuseFailAlloc_6279_, 4, v_mergedRefs_6268_);
lean_ctor_set(v_reuseFailAlloc_6279_, 5, v_mergedDecls_6269_);
v___x_6271_ = v_reuseFailAlloc_6279_;
goto v_reusejp_6270_;
}
v_reusejp_6270_:
{
lean_object* v___x_6272_; lean_object* v___x_6274_; 
v___x_6272_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6231_, v___x_6271_, v_workers_6238_);
if (v_isShared_6255_ == 0)
{
lean_ctor_set(v___x_6254_, 1, v___x_6272_);
v___x_6274_ = v___x_6254_;
goto v_reusejp_6273_;
}
else
{
lean_object* v_reuseFailAlloc_6278_; 
v_reuseFailAlloc_6278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6278_, 0, v_ileans_6237_);
lean_ctor_set(v_reuseFailAlloc_6278_, 1, v___x_6272_);
v___x_6274_ = v_reuseFailAlloc_6278_;
goto v_reusejp_6273_;
}
v_reusejp_6273_:
{
lean_object* v___x_6276_; 
if (v_isShared_6243_ == 0)
{
lean_ctor_set_tag(v___x_6242_, 0);
lean_ctor_set(v___x_6242_, 0, v___x_6274_);
v___x_6276_ = v___x_6242_;
goto v_reusejp_6275_;
}
else
{
lean_object* v_reuseFailAlloc_6277_; 
v_reuseFailAlloc_6277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6277_, 0, v___x_6274_);
v___x_6276_ = v_reuseFailAlloc_6277_;
goto v_reusejp_6275_;
}
v_reusejp_6275_:
{
return v___x_6276_;
}
}
}
}
}
}
else
{
lean_object* v___x_6284_; 
lean_del_object(v___x_6250_);
lean_dec(v_decls_6248_);
lean_dec(v_refs_6247_);
lean_dec(v_isSetupFailure_x3f_6246_);
lean_dec_ref(v_directImports_6245_);
lean_dec(v_version_6244_);
lean_dec(v_decls_6235_);
lean_dec(v_refs_6234_);
lean_dec(v_version_6233_);
lean_dec_ref(v_moduleUri_6232_);
lean_dec(v_name_6231_);
if (v_isShared_6243_ == 0)
{
lean_ctor_set_tag(v___x_6242_, 0);
lean_ctor_set(v___x_6242_, 0, v_self_6230_);
v___x_6284_ = v___x_6242_;
goto v_reusejp_6283_;
}
else
{
lean_object* v_reuseFailAlloc_6285_; 
v_reuseFailAlloc_6285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6285_, 0, v_self_6230_);
v___x_6284_ = v_reuseFailAlloc_6285_;
goto v_reusejp_6283_;
}
v_reusejp_6283_:
{
return v___x_6284_;
}
}
}
}
}
else
{
lean_object* v___x_6290_; uint8_t v_isShared_6291_; uint8_t v_isSharedCheck_6300_; 
lean_inc(v_workers_6238_);
lean_inc(v_ileans_6237_);
lean_dec(v___x_6239_);
v_isSharedCheck_6300_ = !lean_is_exclusive(v_self_6230_);
if (v_isSharedCheck_6300_ == 0)
{
lean_object* v_unused_6301_; lean_object* v_unused_6302_; 
v_unused_6301_ = lean_ctor_get(v_self_6230_, 1);
lean_dec(v_unused_6301_);
v_unused_6302_ = lean_ctor_get(v_self_6230_, 0);
lean_dec(v_unused_6302_);
v___x_6290_ = v_self_6230_;
v_isShared_6291_ = v_isSharedCheck_6300_;
goto v_resetjp_6289_;
}
else
{
lean_dec(v_self_6230_);
v___x_6290_ = lean_box(0);
v_isShared_6291_ = v_isSharedCheck_6300_;
goto v_resetjp_6289_;
}
v_resetjp_6289_:
{
lean_object* v___x_6292_; lean_object* v___x_6293_; lean_object* v___x_6294_; lean_object* v___x_6295_; lean_object* v___x_6297_; 
v___x_6292_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6293_ = lean_box(0);
v___x_6294_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6294_, 0, v_moduleUri_6232_);
lean_ctor_set(v___x_6294_, 1, v_version_6233_);
lean_ctor_set(v___x_6294_, 2, v___x_6292_);
lean_ctor_set(v___x_6294_, 3, v___x_6293_);
lean_ctor_set(v___x_6294_, 4, v_refs_6234_);
lean_ctor_set(v___x_6294_, 5, v_decls_6235_);
v___x_6295_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6231_, v___x_6294_, v_workers_6238_);
if (v_isShared_6291_ == 0)
{
lean_ctor_set(v___x_6290_, 1, v___x_6295_);
v___x_6297_ = v___x_6290_;
goto v_reusejp_6296_;
}
else
{
lean_object* v_reuseFailAlloc_6299_; 
v_reuseFailAlloc_6299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6299_, 0, v_ileans_6237_);
lean_ctor_set(v_reuseFailAlloc_6299_, 1, v___x_6295_);
v___x_6297_ = v_reuseFailAlloc_6299_;
goto v_reusejp_6296_;
}
v_reusejp_6296_:
{
lean_object* v___x_6298_; 
v___x_6298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6298_, 0, v___x_6297_);
return v___x_6298_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_6303_, lean_object* v_name_6304_, lean_object* v_moduleUri_6305_, lean_object* v_version_6306_, lean_object* v_refs_6307_, lean_object* v_decls_6308_, lean_object* v_a_6309_){
_start:
{
lean_object* v_res_6310_; 
v_res_6310_ = l_Lean_Server_References_updateWorkerRefs(v_self_6303_, v_name_6304_, v_moduleUri_6305_, v_version_6306_, v_refs_6307_, v_decls_6308_);
return v_res_6310_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_6311_, lean_object* v_t_6312_, lean_object* v_k_6313_, lean_object* v_fallback_6314_){
_start:
{
lean_object* v___x_6315_; 
v___x_6315_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6312_, v_k_6313_, v_fallback_6314_);
return v___x_6315_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_6316_, lean_object* v_t_6317_, lean_object* v_k_6318_, lean_object* v_fallback_6319_){
_start:
{
lean_object* v_res_6320_; 
v_res_6320_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_6316_, v_t_6317_, v_k_6318_, v_fallback_6319_);
lean_dec(v_fallback_6319_);
lean_dec_ref(v_k_6318_);
lean_dec(v_t_6317_);
return v_res_6320_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_6321_, lean_object* v_t_6322_){
_start:
{
lean_object* v___x_6323_; 
v___x_6323_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6321_, v_t_6322_);
return v___x_6323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_6324_, lean_object* v_name_6325_, lean_object* v_moduleUri_6326_, lean_object* v_version_6327_, lean_object* v_refs_6328_, lean_object* v_decls_6329_){
_start:
{
lean_object* v_ileans_6331_; lean_object* v_workers_6332_; lean_object* v___x_6333_; 
v_ileans_6331_ = lean_ctor_get(v_self_6324_, 0);
v_workers_6332_ = lean_ctor_get(v_self_6324_, 1);
v___x_6333_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6332_, v_name_6325_);
if (lean_obj_tag(v___x_6333_) == 1)
{
lean_object* v_val_6334_; lean_object* v___x_6336_; uint8_t v_isShared_6337_; uint8_t v_isSharedCheck_6368_; 
v_val_6334_ = lean_ctor_get(v___x_6333_, 0);
v_isSharedCheck_6368_ = !lean_is_exclusive(v___x_6333_);
if (v_isSharedCheck_6368_ == 0)
{
v___x_6336_ = v___x_6333_;
v_isShared_6337_ = v_isSharedCheck_6368_;
goto v_resetjp_6335_;
}
else
{
lean_inc(v_val_6334_);
lean_dec(v___x_6333_);
v___x_6336_ = lean_box(0);
v_isShared_6337_ = v_isSharedCheck_6368_;
goto v_resetjp_6335_;
}
v_resetjp_6335_:
{
lean_object* v_version_6338_; lean_object* v_directImports_6339_; lean_object* v_isSetupFailure_x3f_6340_; lean_object* v___x_6342_; uint8_t v_isShared_6343_; uint8_t v_isSharedCheck_6364_; 
v_version_6338_ = lean_ctor_get(v_val_6334_, 1);
v_directImports_6339_ = lean_ctor_get(v_val_6334_, 2);
v_isSetupFailure_x3f_6340_ = lean_ctor_get(v_val_6334_, 3);
v_isSharedCheck_6364_ = !lean_is_exclusive(v_val_6334_);
if (v_isSharedCheck_6364_ == 0)
{
lean_object* v_unused_6365_; lean_object* v_unused_6366_; lean_object* v_unused_6367_; 
v_unused_6365_ = lean_ctor_get(v_val_6334_, 5);
lean_dec(v_unused_6365_);
v_unused_6366_ = lean_ctor_get(v_val_6334_, 4);
lean_dec(v_unused_6366_);
v_unused_6367_ = lean_ctor_get(v_val_6334_, 0);
lean_dec(v_unused_6367_);
v___x_6342_ = v_val_6334_;
v_isShared_6343_ = v_isSharedCheck_6364_;
goto v_resetjp_6341_;
}
else
{
lean_inc(v_isSetupFailure_x3f_6340_);
lean_inc(v_directImports_6339_);
lean_inc(v_version_6338_);
lean_dec(v_val_6334_);
v___x_6342_ = lean_box(0);
v_isShared_6343_ = v_isSharedCheck_6364_;
goto v_resetjp_6341_;
}
v_resetjp_6341_:
{
uint8_t v___x_6344_; 
v___x_6344_ = lean_nat_dec_lt(v_version_6327_, v_version_6338_);
lean_dec(v_version_6338_);
if (v___x_6344_ == 0)
{
lean_object* v___x_6346_; uint8_t v_isShared_6347_; uint8_t v_isSharedCheck_6358_; 
lean_inc(v_workers_6332_);
lean_inc(v_ileans_6331_);
v_isSharedCheck_6358_ = !lean_is_exclusive(v_self_6324_);
if (v_isSharedCheck_6358_ == 0)
{
lean_object* v_unused_6359_; lean_object* v_unused_6360_; 
v_unused_6359_ = lean_ctor_get(v_self_6324_, 1);
lean_dec(v_unused_6359_);
v_unused_6360_ = lean_ctor_get(v_self_6324_, 0);
lean_dec(v_unused_6360_);
v___x_6346_ = v_self_6324_;
v_isShared_6347_ = v_isSharedCheck_6358_;
goto v_resetjp_6345_;
}
else
{
lean_dec(v_self_6324_);
v___x_6346_ = lean_box(0);
v_isShared_6347_ = v_isSharedCheck_6358_;
goto v_resetjp_6345_;
}
v_resetjp_6345_:
{
lean_object* v___x_6349_; 
if (v_isShared_6343_ == 0)
{
lean_ctor_set(v___x_6342_, 5, v_decls_6329_);
lean_ctor_set(v___x_6342_, 4, v_refs_6328_);
lean_ctor_set(v___x_6342_, 1, v_version_6327_);
lean_ctor_set(v___x_6342_, 0, v_moduleUri_6326_);
v___x_6349_ = v___x_6342_;
goto v_reusejp_6348_;
}
else
{
lean_object* v_reuseFailAlloc_6357_; 
v_reuseFailAlloc_6357_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6357_, 0, v_moduleUri_6326_);
lean_ctor_set(v_reuseFailAlloc_6357_, 1, v_version_6327_);
lean_ctor_set(v_reuseFailAlloc_6357_, 2, v_directImports_6339_);
lean_ctor_set(v_reuseFailAlloc_6357_, 3, v_isSetupFailure_x3f_6340_);
lean_ctor_set(v_reuseFailAlloc_6357_, 4, v_refs_6328_);
lean_ctor_set(v_reuseFailAlloc_6357_, 5, v_decls_6329_);
v___x_6349_ = v_reuseFailAlloc_6357_;
goto v_reusejp_6348_;
}
v_reusejp_6348_:
{
lean_object* v___x_6350_; lean_object* v___x_6352_; 
v___x_6350_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6325_, v___x_6349_, v_workers_6332_);
if (v_isShared_6347_ == 0)
{
lean_ctor_set(v___x_6346_, 1, v___x_6350_);
v___x_6352_ = v___x_6346_;
goto v_reusejp_6351_;
}
else
{
lean_object* v_reuseFailAlloc_6356_; 
v_reuseFailAlloc_6356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6356_, 0, v_ileans_6331_);
lean_ctor_set(v_reuseFailAlloc_6356_, 1, v___x_6350_);
v___x_6352_ = v_reuseFailAlloc_6356_;
goto v_reusejp_6351_;
}
v_reusejp_6351_:
{
lean_object* v___x_6354_; 
if (v_isShared_6337_ == 0)
{
lean_ctor_set_tag(v___x_6336_, 0);
lean_ctor_set(v___x_6336_, 0, v___x_6352_);
v___x_6354_ = v___x_6336_;
goto v_reusejp_6353_;
}
else
{
lean_object* v_reuseFailAlloc_6355_; 
v_reuseFailAlloc_6355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6355_, 0, v___x_6352_);
v___x_6354_ = v_reuseFailAlloc_6355_;
goto v_reusejp_6353_;
}
v_reusejp_6353_:
{
return v___x_6354_;
}
}
}
}
}
else
{
lean_object* v___x_6362_; 
lean_del_object(v___x_6342_);
lean_dec(v_isSetupFailure_x3f_6340_);
lean_dec_ref(v_directImports_6339_);
lean_dec(v_decls_6329_);
lean_dec(v_refs_6328_);
lean_dec(v_version_6327_);
lean_dec_ref(v_moduleUri_6326_);
lean_dec(v_name_6325_);
if (v_isShared_6337_ == 0)
{
lean_ctor_set_tag(v___x_6336_, 0);
lean_ctor_set(v___x_6336_, 0, v_self_6324_);
v___x_6362_ = v___x_6336_;
goto v_reusejp_6361_;
}
else
{
lean_object* v_reuseFailAlloc_6363_; 
v_reuseFailAlloc_6363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6363_, 0, v_self_6324_);
v___x_6362_ = v_reuseFailAlloc_6363_;
goto v_reusejp_6361_;
}
v_reusejp_6361_:
{
return v___x_6362_;
}
}
}
}
}
else
{
lean_object* v___x_6370_; uint8_t v_isShared_6371_; uint8_t v_isSharedCheck_6380_; 
lean_inc(v_workers_6332_);
lean_inc(v_ileans_6331_);
lean_dec(v___x_6333_);
v_isSharedCheck_6380_ = !lean_is_exclusive(v_self_6324_);
if (v_isSharedCheck_6380_ == 0)
{
lean_object* v_unused_6381_; lean_object* v_unused_6382_; 
v_unused_6381_ = lean_ctor_get(v_self_6324_, 1);
lean_dec(v_unused_6381_);
v_unused_6382_ = lean_ctor_get(v_self_6324_, 0);
lean_dec(v_unused_6382_);
v___x_6370_ = v_self_6324_;
v_isShared_6371_ = v_isSharedCheck_6380_;
goto v_resetjp_6369_;
}
else
{
lean_dec(v_self_6324_);
v___x_6370_ = lean_box(0);
v_isShared_6371_ = v_isSharedCheck_6380_;
goto v_resetjp_6369_;
}
v_resetjp_6369_:
{
lean_object* v___x_6372_; lean_object* v___x_6373_; lean_object* v___x_6374_; lean_object* v___x_6375_; lean_object* v___x_6377_; 
v___x_6372_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6373_ = lean_box(0);
v___x_6374_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6374_, 0, v_moduleUri_6326_);
lean_ctor_set(v___x_6374_, 1, v_version_6327_);
lean_ctor_set(v___x_6374_, 2, v___x_6372_);
lean_ctor_set(v___x_6374_, 3, v___x_6373_);
lean_ctor_set(v___x_6374_, 4, v_refs_6328_);
lean_ctor_set(v___x_6374_, 5, v_decls_6329_);
v___x_6375_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6325_, v___x_6374_, v_workers_6332_);
if (v_isShared_6371_ == 0)
{
lean_ctor_set(v___x_6370_, 1, v___x_6375_);
v___x_6377_ = v___x_6370_;
goto v_reusejp_6376_;
}
else
{
lean_object* v_reuseFailAlloc_6379_; 
v_reuseFailAlloc_6379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6379_, 0, v_ileans_6331_);
lean_ctor_set(v_reuseFailAlloc_6379_, 1, v___x_6375_);
v___x_6377_ = v_reuseFailAlloc_6379_;
goto v_reusejp_6376_;
}
v_reusejp_6376_:
{
lean_object* v___x_6378_; 
v___x_6378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6378_, 0, v___x_6377_);
return v___x_6378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_6383_, lean_object* v_name_6384_, lean_object* v_moduleUri_6385_, lean_object* v_version_6386_, lean_object* v_refs_6387_, lean_object* v_decls_6388_, lean_object* v_a_6389_){
_start:
{
lean_object* v_res_6390_; 
v_res_6390_ = l_Lean_Server_References_finalizeWorkerRefs(v_self_6383_, v_name_6384_, v_moduleUri_6385_, v_version_6386_, v_refs_6387_, v_decls_6388_);
return v_res_6390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_6391_, lean_object* v_name_6392_){
_start:
{
lean_object* v_ileans_6393_; lean_object* v_workers_6394_; lean_object* v___x_6396_; uint8_t v_isShared_6397_; uint8_t v_isSharedCheck_6402_; 
v_ileans_6393_ = lean_ctor_get(v_self_6391_, 0);
v_workers_6394_ = lean_ctor_get(v_self_6391_, 1);
v_isSharedCheck_6402_ = !lean_is_exclusive(v_self_6391_);
if (v_isSharedCheck_6402_ == 0)
{
v___x_6396_ = v_self_6391_;
v_isShared_6397_ = v_isSharedCheck_6402_;
goto v_resetjp_6395_;
}
else
{
lean_inc(v_workers_6394_);
lean_inc(v_ileans_6393_);
lean_dec(v_self_6391_);
v___x_6396_ = lean_box(0);
v_isShared_6397_ = v_isSharedCheck_6402_;
goto v_resetjp_6395_;
}
v_resetjp_6395_:
{
lean_object* v___x_6398_; lean_object* v___x_6400_; 
v___x_6398_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_6392_, v_workers_6394_);
if (v_isShared_6397_ == 0)
{
lean_ctor_set(v___x_6396_, 1, v___x_6398_);
v___x_6400_ = v___x_6396_;
goto v_reusejp_6399_;
}
else
{
lean_object* v_reuseFailAlloc_6401_; 
v_reuseFailAlloc_6401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6401_, 0, v_ileans_6393_);
lean_ctor_set(v_reuseFailAlloc_6401_, 1, v___x_6398_);
v___x_6400_ = v_reuseFailAlloc_6401_;
goto v_reusejp_6399_;
}
v_reusejp_6399_:
{
return v___x_6400_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_6403_, lean_object* v_name_6404_){
_start:
{
lean_object* v_res_6405_; 
v_res_6405_ = l_Lean_Server_References_removeWorkerRefs(v_self_6403_, v_name_6404_);
lean_dec(v_name_6404_);
return v_res_6405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_6406_, lean_object* v_x_6407_){
_start:
{
if (lean_obj_tag(v_x_6407_) == 0)
{
lean_object* v_v_6408_; lean_object* v_k_6409_; lean_object* v_l_6410_; lean_object* v_r_6411_; lean_object* v_moduleUri_6412_; lean_object* v_refs_6413_; lean_object* v_decls_6414_; lean_object* v___x_6415_; lean_object* v___x_6416_; lean_object* v___x_6417_; lean_object* v___x_6418_; 
v_v_6408_ = lean_ctor_get(v_x_6407_, 2);
lean_inc(v_v_6408_);
v_k_6409_ = lean_ctor_get(v_x_6407_, 1);
lean_inc(v_k_6409_);
v_l_6410_ = lean_ctor_get(v_x_6407_, 3);
lean_inc(v_l_6410_);
v_r_6411_ = lean_ctor_get(v_x_6407_, 4);
lean_inc(v_r_6411_);
lean_dec_ref_known(v_x_6407_, 5);
v_moduleUri_6412_ = lean_ctor_get(v_v_6408_, 0);
lean_inc_ref(v_moduleUri_6412_);
v_refs_6413_ = lean_ctor_get(v_v_6408_, 3);
lean_inc(v_refs_6413_);
v_decls_6414_ = lean_ctor_get(v_v_6408_, 4);
lean_inc(v_decls_6414_);
lean_dec(v_v_6408_);
v___x_6415_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6406_, v_l_6410_);
v___x_6416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6416_, 0, v_refs_6413_);
lean_ctor_set(v___x_6416_, 1, v_decls_6414_);
v___x_6417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6417_, 0, v_moduleUri_6412_);
lean_ctor_set(v___x_6417_, 1, v___x_6416_);
v___x_6418_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6409_, v___x_6417_, v___x_6415_);
v_init_6406_ = v___x_6418_;
v_x_6407_ = v_r_6411_;
goto _start;
}
else
{
return v_init_6406_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_6420_, lean_object* v_x_6421_){
_start:
{
if (lean_obj_tag(v_x_6421_) == 0)
{
lean_object* v_v_6422_; lean_object* v_k_6423_; lean_object* v_l_6424_; lean_object* v_r_6425_; lean_object* v_moduleUri_6426_; lean_object* v_refs_6427_; lean_object* v_decls_6428_; lean_object* v___x_6429_; uint8_t v___x_6430_; 
v_v_6422_ = lean_ctor_get(v_x_6421_, 2);
lean_inc(v_v_6422_);
v_k_6423_ = lean_ctor_get(v_x_6421_, 1);
lean_inc(v_k_6423_);
v_l_6424_ = lean_ctor_get(v_x_6421_, 3);
lean_inc(v_l_6424_);
v_r_6425_ = lean_ctor_get(v_x_6421_, 4);
lean_inc(v_r_6425_);
lean_dec_ref_known(v_x_6421_, 5);
v_moduleUri_6426_ = lean_ctor_get(v_v_6422_, 0);
lean_inc_ref(v_moduleUri_6426_);
v_refs_6427_ = lean_ctor_get(v_v_6422_, 4);
lean_inc(v_refs_6427_);
v_decls_6428_ = lean_ctor_get(v_v_6422_, 5);
lean_inc(v_decls_6428_);
v___x_6429_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6420_, v_l_6424_);
v___x_6430_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6422_);
lean_dec(v_v_6422_);
if (v___x_6430_ == 0)
{
lean_dec(v_decls_6428_);
lean_dec(v_refs_6427_);
lean_dec_ref(v_moduleUri_6426_);
lean_dec(v_k_6423_);
v_init_6420_ = v___x_6429_;
v_x_6421_ = v_r_6425_;
goto _start;
}
else
{
lean_object* v___x_6432_; lean_object* v___x_6433_; lean_object* v___x_6434_; 
v___x_6432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6432_, 0, v_refs_6427_);
lean_ctor_set(v___x_6432_, 1, v_decls_6428_);
v___x_6433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6433_, 0, v_moduleUri_6426_);
lean_ctor_set(v___x_6433_, 1, v___x_6432_);
v___x_6434_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6423_, v___x_6433_, v___x_6429_);
v_init_6420_ = v___x_6434_;
v_x_6421_ = v_r_6425_;
goto _start;
}
}
else
{
return v_init_6420_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_6436_){
_start:
{
lean_object* v_ileans_6437_; lean_object* v_workers_6438_; lean_object* v___x_6439_; lean_object* v_ileanRefs_6440_; lean_object* v___x_6441_; 
v_ileans_6437_ = lean_ctor_get(v_self_6436_, 0);
lean_inc(v_ileans_6437_);
v_workers_6438_ = lean_ctor_get(v_self_6436_, 1);
lean_inc(v_workers_6438_);
lean_dec_ref(v_self_6436_);
v___x_6439_ = lean_box(1);
v_ileanRefs_6440_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_6439_, v_ileans_6437_);
v___x_6441_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_6440_, v_workers_6438_);
return v___x_6441_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_6442_, lean_object* v_t_6443_){
_start:
{
lean_object* v___x_6444_; 
v___x_6444_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6442_, v_t_6443_);
return v___x_6444_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_6445_, lean_object* v_t_6446_){
_start:
{
lean_object* v___x_6447_; 
v___x_6447_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6445_, v_t_6446_);
return v___x_6447_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_6448_, lean_object* v_x_6449_){
_start:
{
if (lean_obj_tag(v_x_6449_) == 0)
{
lean_object* v_k_6450_; lean_object* v_v_6451_; lean_object* v_l_6452_; lean_object* v_r_6453_; lean_object* v___x_6454_; lean_object* v_a_6455_; uint8_t v___x_6456_; 
v_k_6450_ = lean_ctor_get(v_x_6449_, 1);
lean_inc(v_k_6450_);
v_v_6451_ = lean_ctor_get(v_x_6449_, 2);
lean_inc(v_v_6451_);
v_l_6452_ = lean_ctor_get(v_x_6449_, 3);
lean_inc(v_l_6452_);
v_r_6453_ = lean_ctor_get(v_x_6449_, 4);
lean_inc(v_r_6453_);
lean_dec_ref_known(v_x_6449_, 5);
v___x_6454_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_6448_, v_l_6452_);
v_a_6455_ = lean_ctor_get(v___x_6454_, 0);
lean_inc(v_a_6455_);
lean_dec_ref(v___x_6454_);
v___x_6456_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6451_);
if (v___x_6456_ == 0)
{
lean_dec(v_v_6451_);
lean_dec(v_k_6450_);
v_init_6448_ = v_a_6455_;
v_x_6449_ = v_r_6453_;
goto _start;
}
else
{
lean_object* v_moduleUri_6458_; lean_object* v_directImports_6459_; lean_object* v___x_6460_; lean_object* v___x_6461_; 
v_moduleUri_6458_ = lean_ctor_get(v_v_6451_, 0);
lean_inc_ref(v_moduleUri_6458_);
v_directImports_6459_ = lean_ctor_get(v_v_6451_, 2);
lean_inc_ref(v_directImports_6459_);
lean_dec(v_v_6451_);
v___x_6460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6460_, 0, v_moduleUri_6458_);
lean_ctor_set(v___x_6460_, 1, v_directImports_6459_);
v___x_6461_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6450_, v___x_6460_, v_a_6455_);
v_init_6448_ = v___x_6461_;
v_x_6449_ = v_r_6453_;
goto _start;
}
}
else
{
lean_object* v___x_6463_; 
v___x_6463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6463_, 0, v_init_6448_);
return v___x_6463_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_6464_, lean_object* v_x_6465_){
_start:
{
if (lean_obj_tag(v_x_6465_) == 0)
{
lean_object* v_k_6466_; lean_object* v_v_6467_; lean_object* v_l_6468_; lean_object* v_r_6469_; lean_object* v___x_6470_; lean_object* v_a_6471_; lean_object* v_moduleUri_6472_; lean_object* v_directImports_6473_; lean_object* v___x_6474_; lean_object* v___x_6475_; 
v_k_6466_ = lean_ctor_get(v_x_6465_, 1);
lean_inc(v_k_6466_);
v_v_6467_ = lean_ctor_get(v_x_6465_, 2);
lean_inc(v_v_6467_);
v_l_6468_ = lean_ctor_get(v_x_6465_, 3);
lean_inc(v_l_6468_);
v_r_6469_ = lean_ctor_get(v_x_6465_, 4);
lean_inc(v_r_6469_);
lean_dec_ref_known(v_x_6465_, 5);
v___x_6470_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_6464_, v_l_6468_);
v_a_6471_ = lean_ctor_get(v___x_6470_, 0);
lean_inc(v_a_6471_);
lean_dec_ref(v___x_6470_);
v_moduleUri_6472_ = lean_ctor_get(v_v_6467_, 0);
lean_inc_ref(v_moduleUri_6472_);
v_directImports_6473_ = lean_ctor_get(v_v_6467_, 2);
lean_inc_ref(v_directImports_6473_);
lean_dec(v_v_6467_);
v___x_6474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6474_, 0, v_moduleUri_6472_);
lean_ctor_set(v___x_6474_, 1, v_directImports_6473_);
v___x_6475_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6466_, v___x_6474_, v_a_6471_);
v_init_6464_ = v___x_6475_;
v_x_6465_ = v_r_6469_;
goto _start;
}
else
{
lean_object* v___x_6477_; 
v___x_6477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6477_, 0, v_init_6464_);
return v___x_6477_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_6478_){
_start:
{
lean_object* v_ileans_6479_; lean_object* v_workers_6480_; lean_object* v___y_6482_; lean_object* v_allDirectImports_6485_; lean_object* v___x_6486_; lean_object* v_a_6487_; 
v_ileans_6479_ = lean_ctor_get(v_self_6478_, 0);
lean_inc(v_ileans_6479_);
v_workers_6480_ = lean_ctor_get(v_self_6478_, 1);
lean_inc(v_workers_6480_);
lean_dec_ref(v_self_6478_);
v_allDirectImports_6485_ = lean_box(1);
v___x_6486_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_6485_, v_ileans_6479_);
v_a_6487_ = lean_ctor_get(v___x_6486_, 0);
lean_inc(v_a_6487_);
lean_dec_ref(v___x_6486_);
v___y_6482_ = v_a_6487_;
goto v___jp_6481_;
v___jp_6481_:
{
lean_object* v___x_6483_; lean_object* v_a_6484_; 
v___x_6483_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_6482_, v_workers_6480_);
v_a_6484_ = lean_ctor_get(v___x_6483_, 0);
lean_inc(v_a_6484_);
lean_dec_ref(v___x_6483_);
return v_a_6484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_6488_, lean_object* v_mod_6489_){
_start:
{
lean_object* v_ileans_6490_; lean_object* v_workers_6491_; lean_object* v___x_6493_; uint8_t v_isShared_6494_; uint8_t v_isSharedCheck_6528_; 
v_ileans_6490_ = lean_ctor_get(v_self_6488_, 0);
v_workers_6491_ = lean_ctor_get(v_self_6488_, 1);
v_isSharedCheck_6528_ = !lean_is_exclusive(v_self_6488_);
if (v_isSharedCheck_6528_ == 0)
{
v___x_6493_ = v_self_6488_;
v_isShared_6494_ = v_isSharedCheck_6528_;
goto v_resetjp_6492_;
}
else
{
lean_inc(v_workers_6491_);
lean_inc(v_ileans_6490_);
lean_dec(v_self_6488_);
v___x_6493_ = lean_box(0);
v_isShared_6494_ = v_isSharedCheck_6528_;
goto v_resetjp_6492_;
}
v_resetjp_6492_:
{
lean_object* v___x_6513_; 
v___x_6513_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6491_, v_mod_6489_);
lean_dec(v_workers_6491_);
if (lean_obj_tag(v___x_6513_) == 1)
{
lean_object* v_val_6514_; lean_object* v___x_6516_; uint8_t v_isShared_6517_; uint8_t v_isSharedCheck_6527_; 
v_val_6514_ = lean_ctor_get(v___x_6513_, 0);
v_isSharedCheck_6527_ = !lean_is_exclusive(v___x_6513_);
if (v_isSharedCheck_6527_ == 0)
{
v___x_6516_ = v___x_6513_;
v_isShared_6517_ = v_isSharedCheck_6527_;
goto v_resetjp_6515_;
}
else
{
lean_inc(v_val_6514_);
lean_dec(v___x_6513_);
v___x_6516_ = lean_box(0);
v_isShared_6517_ = v_isSharedCheck_6527_;
goto v_resetjp_6515_;
}
v_resetjp_6515_:
{
uint8_t v___x_6518_; 
v___x_6518_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6514_);
if (v___x_6518_ == 0)
{
lean_del_object(v___x_6516_);
lean_dec(v_val_6514_);
goto v___jp_6495_;
}
else
{
lean_object* v_moduleUri_6519_; lean_object* v_refs_6520_; lean_object* v_decls_6521_; lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6525_; 
lean_del_object(v___x_6493_);
lean_dec(v_ileans_6490_);
v_moduleUri_6519_ = lean_ctor_get(v_val_6514_, 0);
lean_inc_ref(v_moduleUri_6519_);
v_refs_6520_ = lean_ctor_get(v_val_6514_, 4);
lean_inc(v_refs_6520_);
v_decls_6521_ = lean_ctor_get(v_val_6514_, 5);
lean_inc(v_decls_6521_);
lean_dec(v_val_6514_);
v___x_6522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6522_, 0, v_refs_6520_);
lean_ctor_set(v___x_6522_, 1, v_decls_6521_);
v___x_6523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6523_, 0, v_moduleUri_6519_);
lean_ctor_set(v___x_6523_, 1, v___x_6522_);
if (v_isShared_6517_ == 0)
{
lean_ctor_set(v___x_6516_, 0, v___x_6523_);
v___x_6525_ = v___x_6516_;
goto v_reusejp_6524_;
}
else
{
lean_object* v_reuseFailAlloc_6526_; 
v_reuseFailAlloc_6526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6526_, 0, v___x_6523_);
v___x_6525_ = v_reuseFailAlloc_6526_;
goto v_reusejp_6524_;
}
v_reusejp_6524_:
{
return v___x_6525_;
}
}
}
}
else
{
lean_dec(v___x_6513_);
goto v___jp_6495_;
}
v___jp_6495_:
{
lean_object* v___x_6496_; 
v___x_6496_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6490_, v_mod_6489_);
lean_dec(v_ileans_6490_);
if (lean_obj_tag(v___x_6496_) == 1)
{
lean_object* v_val_6497_; lean_object* v___x_6499_; uint8_t v_isShared_6500_; uint8_t v_isSharedCheck_6511_; 
v_val_6497_ = lean_ctor_get(v___x_6496_, 0);
v_isSharedCheck_6511_ = !lean_is_exclusive(v___x_6496_);
if (v_isSharedCheck_6511_ == 0)
{
v___x_6499_ = v___x_6496_;
v_isShared_6500_ = v_isSharedCheck_6511_;
goto v_resetjp_6498_;
}
else
{
lean_inc(v_val_6497_);
lean_dec(v___x_6496_);
v___x_6499_ = lean_box(0);
v_isShared_6500_ = v_isSharedCheck_6511_;
goto v_resetjp_6498_;
}
v_resetjp_6498_:
{
lean_object* v_moduleUri_6501_; lean_object* v_refs_6502_; lean_object* v_decls_6503_; lean_object* v___x_6505_; 
v_moduleUri_6501_ = lean_ctor_get(v_val_6497_, 0);
lean_inc_ref(v_moduleUri_6501_);
v_refs_6502_ = lean_ctor_get(v_val_6497_, 3);
lean_inc(v_refs_6502_);
v_decls_6503_ = lean_ctor_get(v_val_6497_, 4);
lean_inc(v_decls_6503_);
lean_dec(v_val_6497_);
if (v_isShared_6494_ == 0)
{
lean_ctor_set(v___x_6493_, 1, v_decls_6503_);
lean_ctor_set(v___x_6493_, 0, v_refs_6502_);
v___x_6505_ = v___x_6493_;
goto v_reusejp_6504_;
}
else
{
lean_object* v_reuseFailAlloc_6510_; 
v_reuseFailAlloc_6510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6510_, 0, v_refs_6502_);
lean_ctor_set(v_reuseFailAlloc_6510_, 1, v_decls_6503_);
v___x_6505_ = v_reuseFailAlloc_6510_;
goto v_reusejp_6504_;
}
v_reusejp_6504_:
{
lean_object* v___x_6506_; lean_object* v___x_6508_; 
v___x_6506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6506_, 0, v_moduleUri_6501_);
lean_ctor_set(v___x_6506_, 1, v___x_6505_);
if (v_isShared_6500_ == 0)
{
lean_ctor_set(v___x_6499_, 0, v___x_6506_);
v___x_6508_ = v___x_6499_;
goto v_reusejp_6507_;
}
else
{
lean_object* v_reuseFailAlloc_6509_; 
v_reuseFailAlloc_6509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6509_, 0, v___x_6506_);
v___x_6508_ = v_reuseFailAlloc_6509_;
goto v_reusejp_6507_;
}
v_reusejp_6507_:
{
return v___x_6508_;
}
}
}
}
else
{
lean_object* v___x_6512_; 
lean_dec(v___x_6496_);
lean_del_object(v___x_6493_);
v___x_6512_ = lean_box(0);
return v___x_6512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_6529_, lean_object* v_mod_6530_){
_start:
{
lean_object* v_res_6531_; 
v_res_6531_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6529_, v_mod_6530_);
lean_dec(v_mod_6530_);
return v_res_6531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_6532_, lean_object* v_mod_6533_){
_start:
{
lean_object* v_ileans_6534_; lean_object* v_workers_6535_; lean_object* v___x_6548_; 
v_ileans_6534_ = lean_ctor_get(v_self_6532_, 0);
v_workers_6535_ = lean_ctor_get(v_self_6532_, 1);
v___x_6548_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6535_, v_mod_6533_);
if (lean_obj_tag(v___x_6548_) == 1)
{
lean_object* v_val_6549_; lean_object* v___x_6551_; uint8_t v_isShared_6552_; uint8_t v_isSharedCheck_6558_; 
v_val_6549_ = lean_ctor_get(v___x_6548_, 0);
v_isSharedCheck_6558_ = !lean_is_exclusive(v___x_6548_);
if (v_isSharedCheck_6558_ == 0)
{
v___x_6551_ = v___x_6548_;
v_isShared_6552_ = v_isSharedCheck_6558_;
goto v_resetjp_6550_;
}
else
{
lean_inc(v_val_6549_);
lean_dec(v___x_6548_);
v___x_6551_ = lean_box(0);
v_isShared_6552_ = v_isSharedCheck_6558_;
goto v_resetjp_6550_;
}
v_resetjp_6550_:
{
uint8_t v___x_6553_; 
v___x_6553_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6549_);
if (v___x_6553_ == 0)
{
lean_del_object(v___x_6551_);
lean_dec(v_val_6549_);
goto v___jp_6536_;
}
else
{
lean_object* v_directImports_6554_; lean_object* v___x_6556_; 
v_directImports_6554_ = lean_ctor_get(v_val_6549_, 2);
lean_inc_ref(v_directImports_6554_);
lean_dec(v_val_6549_);
if (v_isShared_6552_ == 0)
{
lean_ctor_set(v___x_6551_, 0, v_directImports_6554_);
v___x_6556_ = v___x_6551_;
goto v_reusejp_6555_;
}
else
{
lean_object* v_reuseFailAlloc_6557_; 
v_reuseFailAlloc_6557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6557_, 0, v_directImports_6554_);
v___x_6556_ = v_reuseFailAlloc_6557_;
goto v_reusejp_6555_;
}
v_reusejp_6555_:
{
return v___x_6556_;
}
}
}
}
else
{
lean_dec(v___x_6548_);
goto v___jp_6536_;
}
v___jp_6536_:
{
lean_object* v___x_6537_; 
v___x_6537_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6534_, v_mod_6533_);
if (lean_obj_tag(v___x_6537_) == 1)
{
lean_object* v_val_6538_; lean_object* v___x_6540_; uint8_t v_isShared_6541_; uint8_t v_isSharedCheck_6546_; 
v_val_6538_ = lean_ctor_get(v___x_6537_, 0);
v_isSharedCheck_6546_ = !lean_is_exclusive(v___x_6537_);
if (v_isSharedCheck_6546_ == 0)
{
v___x_6540_ = v___x_6537_;
v_isShared_6541_ = v_isSharedCheck_6546_;
goto v_resetjp_6539_;
}
else
{
lean_inc(v_val_6538_);
lean_dec(v___x_6537_);
v___x_6540_ = lean_box(0);
v_isShared_6541_ = v_isSharedCheck_6546_;
goto v_resetjp_6539_;
}
v_resetjp_6539_:
{
lean_object* v_directImports_6542_; lean_object* v___x_6544_; 
v_directImports_6542_ = lean_ctor_get(v_val_6538_, 2);
lean_inc_ref(v_directImports_6542_);
lean_dec(v_val_6538_);
if (v_isShared_6541_ == 0)
{
lean_ctor_set(v___x_6540_, 0, v_directImports_6542_);
v___x_6544_ = v___x_6540_;
goto v_reusejp_6543_;
}
else
{
lean_object* v_reuseFailAlloc_6545_; 
v_reuseFailAlloc_6545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6545_, 0, v_directImports_6542_);
v___x_6544_ = v_reuseFailAlloc_6545_;
goto v_reusejp_6543_;
}
v_reusejp_6543_:
{
return v___x_6544_;
}
}
}
else
{
lean_object* v___x_6547_; 
lean_dec(v___x_6537_);
v___x_6547_ = lean_box(0);
return v___x_6547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_6559_, lean_object* v_mod_6560_){
_start:
{
lean_object* v_res_6561_; 
v_res_6561_ = l_Lean_Server_References_getDirectImports_x3f(v_self_6559_, v_mod_6560_);
lean_dec(v_mod_6560_);
lean_dec_ref(v_self_6559_);
return v_res_6561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_6562_, lean_object* v_mod_6563_){
_start:
{
lean_object* v_ileans_6564_; lean_object* v_workers_6565_; lean_object* v___x_6578_; 
v_ileans_6564_ = lean_ctor_get(v_self_6562_, 0);
v_workers_6565_ = lean_ctor_get(v_self_6562_, 1);
v___x_6578_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6565_, v_mod_6563_);
if (lean_obj_tag(v___x_6578_) == 1)
{
lean_object* v_val_6579_; lean_object* v___x_6581_; uint8_t v_isShared_6582_; uint8_t v_isSharedCheck_6588_; 
v_val_6579_ = lean_ctor_get(v___x_6578_, 0);
v_isSharedCheck_6588_ = !lean_is_exclusive(v___x_6578_);
if (v_isSharedCheck_6588_ == 0)
{
v___x_6581_ = v___x_6578_;
v_isShared_6582_ = v_isSharedCheck_6588_;
goto v_resetjp_6580_;
}
else
{
lean_inc(v_val_6579_);
lean_dec(v___x_6578_);
v___x_6581_ = lean_box(0);
v_isShared_6582_ = v_isSharedCheck_6588_;
goto v_resetjp_6580_;
}
v_resetjp_6580_:
{
uint8_t v___x_6583_; 
v___x_6583_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6579_);
if (v___x_6583_ == 0)
{
lean_del_object(v___x_6581_);
lean_dec(v_val_6579_);
goto v___jp_6566_;
}
else
{
lean_object* v_decls_6584_; lean_object* v___x_6586_; 
v_decls_6584_ = lean_ctor_get(v_val_6579_, 5);
lean_inc(v_decls_6584_);
lean_dec(v_val_6579_);
if (v_isShared_6582_ == 0)
{
lean_ctor_set(v___x_6581_, 0, v_decls_6584_);
v___x_6586_ = v___x_6581_;
goto v_reusejp_6585_;
}
else
{
lean_object* v_reuseFailAlloc_6587_; 
v_reuseFailAlloc_6587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6587_, 0, v_decls_6584_);
v___x_6586_ = v_reuseFailAlloc_6587_;
goto v_reusejp_6585_;
}
v_reusejp_6585_:
{
return v___x_6586_;
}
}
}
}
else
{
lean_dec(v___x_6578_);
goto v___jp_6566_;
}
v___jp_6566_:
{
lean_object* v___x_6567_; 
v___x_6567_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6564_, v_mod_6563_);
if (lean_obj_tag(v___x_6567_) == 1)
{
lean_object* v_val_6568_; lean_object* v___x_6570_; uint8_t v_isShared_6571_; uint8_t v_isSharedCheck_6576_; 
v_val_6568_ = lean_ctor_get(v___x_6567_, 0);
v_isSharedCheck_6576_ = !lean_is_exclusive(v___x_6567_);
if (v_isSharedCheck_6576_ == 0)
{
v___x_6570_ = v___x_6567_;
v_isShared_6571_ = v_isSharedCheck_6576_;
goto v_resetjp_6569_;
}
else
{
lean_inc(v_val_6568_);
lean_dec(v___x_6567_);
v___x_6570_ = lean_box(0);
v_isShared_6571_ = v_isSharedCheck_6576_;
goto v_resetjp_6569_;
}
v_resetjp_6569_:
{
lean_object* v_decls_6572_; lean_object* v___x_6574_; 
v_decls_6572_ = lean_ctor_get(v_val_6568_, 4);
lean_inc(v_decls_6572_);
lean_dec(v_val_6568_);
if (v_isShared_6571_ == 0)
{
lean_ctor_set(v___x_6570_, 0, v_decls_6572_);
v___x_6574_ = v___x_6570_;
goto v_reusejp_6573_;
}
else
{
lean_object* v_reuseFailAlloc_6575_; 
v_reuseFailAlloc_6575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6575_, 0, v_decls_6572_);
v___x_6574_ = v_reuseFailAlloc_6575_;
goto v_reusejp_6573_;
}
v_reusejp_6573_:
{
return v___x_6574_;
}
}
}
else
{
lean_object* v___x_6577_; 
lean_dec(v___x_6567_);
v___x_6577_ = lean_box(0);
return v___x_6577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_6589_, lean_object* v_mod_6590_){
_start:
{
lean_object* v_res_6591_; 
v_res_6591_ = l_Lean_Server_References_getDecls_x3f(v_self_6589_, v_mod_6590_);
lean_dec(v_mod_6590_);
lean_dec_ref(v_self_6589_);
return v_res_6591_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_6592_, lean_object* v_x_6593_){
_start:
{
if (lean_obj_tag(v_x_6593_) == 0)
{
lean_object* v_k_6594_; lean_object* v_v_6595_; lean_object* v_l_6596_; lean_object* v_r_6597_; lean_object* v___x_6598_; lean_object* v___x_6599_; lean_object* v___x_6600_; 
v_k_6594_ = lean_ctor_get(v_x_6593_, 1);
v_v_6595_ = lean_ctor_get(v_x_6593_, 2);
v_l_6596_ = lean_ctor_get(v_x_6593_, 3);
v_r_6597_ = lean_ctor_get(v_x_6593_, 4);
v___x_6598_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6592_, v_l_6596_);
lean_inc(v_v_6595_);
lean_inc(v_k_6594_);
v___x_6599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6599_, 0, v_k_6594_);
lean_ctor_set(v___x_6599_, 1, v_v_6595_);
v___x_6600_ = lean_array_push(v___x_6598_, v___x_6599_);
v_init_6592_ = v___x_6600_;
v_x_6593_ = v_r_6597_;
goto _start;
}
else
{
return v_init_6592_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_6602_, lean_object* v_x_6603_){
_start:
{
lean_object* v_res_6604_; 
v_res_6604_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6602_, v_x_6603_);
lean_dec(v_x_6603_);
return v_res_6604_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_6605_, lean_object* v_k_6606_){
_start:
{
if (lean_obj_tag(v_t_6605_) == 0)
{
lean_object* v_k_6607_; lean_object* v_v_6608_; lean_object* v_l_6609_; lean_object* v_r_6610_; uint8_t v___x_6611_; 
v_k_6607_ = lean_ctor_get(v_t_6605_, 1);
v_v_6608_ = lean_ctor_get(v_t_6605_, 2);
v_l_6609_ = lean_ctor_get(v_t_6605_, 3);
v_r_6610_ = lean_ctor_get(v_t_6605_, 4);
v___x_6611_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6606_, v_k_6607_);
switch(v___x_6611_)
{
case 0:
{
v_t_6605_ = v_l_6609_;
goto _start;
}
case 1:
{
lean_object* v___x_6613_; 
lean_inc(v_v_6608_);
v___x_6613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6613_, 0, v_v_6608_);
return v___x_6613_;
}
default: 
{
v_t_6605_ = v_r_6610_;
goto _start;
}
}
}
else
{
lean_object* v___x_6615_; 
v___x_6615_ = lean_box(0);
return v___x_6615_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_6616_, lean_object* v_k_6617_){
_start:
{
lean_object* v_res_6618_; 
v_res_6618_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6616_, v_k_6617_);
lean_dec_ref(v_k_6617_);
lean_dec(v_t_6616_);
return v_res_6618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_6619_, lean_object* v_as_6620_, size_t v_sz_6621_, size_t v_i_6622_, lean_object* v_b_6623_){
_start:
{
lean_object* v_a_6625_; uint8_t v___x_6629_; 
v___x_6629_ = lean_usize_dec_lt(v_i_6622_, v_sz_6621_);
if (v___x_6629_ == 0)
{
return v_b_6623_;
}
else
{
lean_object* v_a_6630_; lean_object* v_snd_6631_; lean_object* v_snd_6632_; lean_object* v_fst_6633_; lean_object* v___x_6635_; uint8_t v_isShared_6636_; uint8_t v_isSharedCheck_6661_; 
v_a_6630_ = lean_array_uget(v_as_6620_, v_i_6622_);
v_snd_6631_ = lean_ctor_get(v_a_6630_, 1);
lean_inc(v_snd_6631_);
v_snd_6632_ = lean_ctor_get(v_snd_6631_, 1);
lean_inc(v_snd_6632_);
v_fst_6633_ = lean_ctor_get(v_a_6630_, 0);
v_isSharedCheck_6661_ = !lean_is_exclusive(v_a_6630_);
if (v_isSharedCheck_6661_ == 0)
{
lean_object* v_unused_6662_; 
v_unused_6662_ = lean_ctor_get(v_a_6630_, 1);
lean_dec(v_unused_6662_);
v___x_6635_ = v_a_6630_;
v_isShared_6636_ = v_isSharedCheck_6661_;
goto v_resetjp_6634_;
}
else
{
lean_inc(v_fst_6633_);
lean_dec(v_a_6630_);
v___x_6635_ = lean_box(0);
v_isShared_6636_ = v_isSharedCheck_6661_;
goto v_resetjp_6634_;
}
v_resetjp_6634_:
{
lean_object* v_fst_6637_; lean_object* v___x_6639_; uint8_t v_isShared_6640_; uint8_t v_isSharedCheck_6659_; 
v_fst_6637_ = lean_ctor_get(v_snd_6631_, 0);
v_isSharedCheck_6659_ = !lean_is_exclusive(v_snd_6631_);
if (v_isSharedCheck_6659_ == 0)
{
lean_object* v_unused_6660_; 
v_unused_6660_ = lean_ctor_get(v_snd_6631_, 1);
lean_dec(v_unused_6660_);
v___x_6639_ = v_snd_6631_;
v_isShared_6640_ = v_isSharedCheck_6659_;
goto v_resetjp_6638_;
}
else
{
lean_inc(v_fst_6637_);
lean_dec(v_snd_6631_);
v___x_6639_ = lean_box(0);
v_isShared_6640_ = v_isSharedCheck_6659_;
goto v_resetjp_6638_;
}
v_resetjp_6638_:
{
lean_object* v_fst_6641_; lean_object* v_snd_6642_; lean_object* v___x_6644_; uint8_t v_isShared_6645_; uint8_t v_isSharedCheck_6658_; 
v_fst_6641_ = lean_ctor_get(v_snd_6632_, 0);
v_snd_6642_ = lean_ctor_get(v_snd_6632_, 1);
v_isSharedCheck_6658_ = !lean_is_exclusive(v_snd_6632_);
if (v_isSharedCheck_6658_ == 0)
{
v___x_6644_ = v_snd_6632_;
v_isShared_6645_ = v_isSharedCheck_6658_;
goto v_resetjp_6643_;
}
else
{
lean_inc(v_snd_6642_);
lean_inc(v_fst_6641_);
lean_dec(v_snd_6632_);
v___x_6644_ = lean_box(0);
v_isShared_6645_ = v_isSharedCheck_6658_;
goto v_resetjp_6643_;
}
v_resetjp_6643_:
{
lean_object* v___x_6646_; 
v___x_6646_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_6641_, v_ident_6619_);
lean_dec(v_fst_6641_);
if (lean_obj_tag(v___x_6646_) == 1)
{
lean_object* v_val_6647_; lean_object* v___x_6649_; 
v_val_6647_ = lean_ctor_get(v___x_6646_, 0);
lean_inc(v_val_6647_);
lean_dec_ref_known(v___x_6646_, 1);
if (v_isShared_6645_ == 0)
{
lean_ctor_set(v___x_6644_, 0, v_val_6647_);
v___x_6649_ = v___x_6644_;
goto v_reusejp_6648_;
}
else
{
lean_object* v_reuseFailAlloc_6657_; 
v_reuseFailAlloc_6657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6657_, 0, v_val_6647_);
lean_ctor_set(v_reuseFailAlloc_6657_, 1, v_snd_6642_);
v___x_6649_ = v_reuseFailAlloc_6657_;
goto v_reusejp_6648_;
}
v_reusejp_6648_:
{
lean_object* v___x_6651_; 
if (v_isShared_6640_ == 0)
{
lean_ctor_set(v___x_6639_, 1, v___x_6649_);
lean_ctor_set(v___x_6639_, 0, v_fst_6633_);
v___x_6651_ = v___x_6639_;
goto v_reusejp_6650_;
}
else
{
lean_object* v_reuseFailAlloc_6656_; 
v_reuseFailAlloc_6656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6656_, 0, v_fst_6633_);
lean_ctor_set(v_reuseFailAlloc_6656_, 1, v___x_6649_);
v___x_6651_ = v_reuseFailAlloc_6656_;
goto v_reusejp_6650_;
}
v_reusejp_6650_:
{
lean_object* v___x_6653_; 
if (v_isShared_6636_ == 0)
{
lean_ctor_set(v___x_6635_, 1, v___x_6651_);
lean_ctor_set(v___x_6635_, 0, v_fst_6637_);
v___x_6653_ = v___x_6635_;
goto v_reusejp_6652_;
}
else
{
lean_object* v_reuseFailAlloc_6655_; 
v_reuseFailAlloc_6655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6655_, 0, v_fst_6637_);
lean_ctor_set(v_reuseFailAlloc_6655_, 1, v___x_6651_);
v___x_6653_ = v_reuseFailAlloc_6655_;
goto v_reusejp_6652_;
}
v_reusejp_6652_:
{
lean_object* v___x_6654_; 
v___x_6654_ = lean_array_push(v_b_6623_, v___x_6653_);
v_a_6625_ = v___x_6654_;
goto v___jp_6624_;
}
}
}
}
else
{
lean_dec(v___x_6646_);
lean_del_object(v___x_6644_);
lean_dec(v_snd_6642_);
lean_del_object(v___x_6639_);
lean_dec(v_fst_6637_);
lean_del_object(v___x_6635_);
lean_dec(v_fst_6633_);
v_a_6625_ = v_b_6623_;
goto v___jp_6624_;
}
}
}
}
}
v___jp_6624_:
{
size_t v___x_6626_; size_t v___x_6627_; 
v___x_6626_ = ((size_t)1ULL);
v___x_6627_ = lean_usize_add(v_i_6622_, v___x_6626_);
v_i_6622_ = v___x_6627_;
v_b_6623_ = v_a_6625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_6663_, lean_object* v_as_6664_, lean_object* v_sz_6665_, lean_object* v_i_6666_, lean_object* v_b_6667_){
_start:
{
size_t v_sz_boxed_6668_; size_t v_i_boxed_6669_; lean_object* v_res_6670_; 
v_sz_boxed_6668_ = lean_unbox_usize(v_sz_6665_);
lean_dec(v_sz_6665_);
v_i_boxed_6669_ = lean_unbox_usize(v_i_6666_);
lean_dec(v_i_6666_);
v_res_6670_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6663_, v_as_6664_, v_sz_boxed_6668_, v_i_boxed_6669_, v_b_6667_);
lean_dec_ref(v_as_6664_);
lean_dec_ref(v_ident_6663_);
return v_res_6670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_6677_, lean_object* v_ident_6678_){
_start:
{
lean_object* v___y_6680_; 
if (lean_obj_tag(v_ident_6678_) == 0)
{
lean_object* v___x_6685_; lean_object* v___x_6686_; lean_object* v___x_6687_; 
v___x_6685_ = l_Lean_Server_References_allRefs(v_self_6677_);
v___x_6686_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_6687_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_6686_, v___x_6685_);
lean_dec(v___x_6685_);
v___y_6680_ = v___x_6687_;
goto v___jp_6679_;
}
else
{
lean_object* v_moduleName_6688_; lean_object* v_identModuleName_6689_; lean_object* v___x_6690_; 
v_moduleName_6688_ = lean_ctor_get(v_ident_6678_, 0);
lean_inc_ref(v_moduleName_6688_);
v_identModuleName_6689_ = l_String_toName(v_moduleName_6688_);
v___x_6690_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6677_, v_identModuleName_6689_);
if (lean_obj_tag(v___x_6690_) == 0)
{
lean_object* v___x_6691_; 
lean_dec(v_identModuleName_6689_);
v___x_6691_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_6680_ = v___x_6691_;
goto v___jp_6679_;
}
else
{
lean_object* v_val_6692_; lean_object* v___x_6693_; lean_object* v___x_6694_; lean_object* v___x_6695_; lean_object* v___x_6696_; 
v_val_6692_ = lean_ctor_get(v___x_6690_, 0);
lean_inc(v_val_6692_);
lean_dec_ref_known(v___x_6690_, 1);
v___x_6693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6693_, 0, v_identModuleName_6689_);
lean_ctor_set(v___x_6693_, 1, v_val_6692_);
v___x_6694_ = lean_unsigned_to_nat(1u);
v___x_6695_ = lean_mk_empty_array_with_capacity(v___x_6694_);
v___x_6696_ = lean_array_push(v___x_6695_, v___x_6693_);
v___y_6680_ = v___x_6696_;
goto v___jp_6679_;
}
}
v___jp_6679_:
{
lean_object* v_result_6681_; size_t v_sz_6682_; size_t v___x_6683_; lean_object* v___x_6684_; 
v_result_6681_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_6682_ = lean_array_size(v___y_6680_);
v___x_6683_ = ((size_t)0ULL);
v___x_6684_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6678_, v___y_6680_, v_sz_6682_, v___x_6683_, v_result_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v_ident_6678_);
return v___x_6684_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_6697_, lean_object* v_t_6698_, lean_object* v_k_6699_){
_start:
{
lean_object* v___x_6700_; 
v___x_6700_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6698_, v_k_6699_);
return v___x_6700_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_6701_, lean_object* v_t_6702_, lean_object* v_k_6703_){
_start:
{
lean_object* v_res_6704_; 
v_res_6704_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_6701_, v_t_6702_, v_k_6703_);
lean_dec_ref(v_k_6703_);
lean_dec(v_t_6702_);
return v_res_6704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_6705_, lean_object* v_t_6706_){
_start:
{
lean_object* v___x_6707_; 
v___x_6707_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6705_, v_t_6706_);
return v___x_6707_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_6708_, lean_object* v_t_6709_){
_start:
{
lean_object* v_res_6710_; 
v_res_6710_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_6708_, v_t_6709_);
lean_dec(v_t_6709_);
return v_res_6710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_6711_, lean_object* v_module_6712_, lean_object* v_pos_6713_, uint8_t v_includeStop_6714_){
_start:
{
lean_object* v___x_6715_; 
v___x_6715_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6711_, v_module_6712_);
if (lean_obj_tag(v___x_6715_) == 1)
{
lean_object* v_val_6716_; lean_object* v_snd_6717_; lean_object* v_fst_6718_; lean_object* v___x_6719_; 
v_val_6716_ = lean_ctor_get(v___x_6715_, 0);
lean_inc(v_val_6716_);
lean_dec_ref_known(v___x_6715_, 1);
v_snd_6717_ = lean_ctor_get(v_val_6716_, 1);
lean_inc(v_snd_6717_);
lean_dec(v_val_6716_);
v_fst_6718_ = lean_ctor_get(v_snd_6717_, 0);
lean_inc(v_fst_6718_);
lean_dec(v_snd_6717_);
v___x_6719_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_6718_, v_pos_6713_, v_includeStop_6714_);
return v___x_6719_;
}
else
{
lean_object* v___x_6720_; 
lean_dec(v___x_6715_);
v___x_6720_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_6720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_6721_, lean_object* v_module_6722_, lean_object* v_pos_6723_, lean_object* v_includeStop_6724_){
_start:
{
uint8_t v_includeStop_boxed_6725_; lean_object* v_res_6726_; 
v_includeStop_boxed_6725_ = lean_unbox(v_includeStop_6724_);
v_res_6726_ = l_Lean_Server_References_findAt(v_self_6721_, v_module_6722_, v_pos_6723_, v_includeStop_boxed_6725_);
lean_dec_ref(v_pos_6723_);
lean_dec(v_module_6722_);
return v_res_6726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_6727_, lean_object* v_module_6728_, lean_object* v_pos_6729_, uint8_t v_includeStop_6730_){
_start:
{
lean_object* v___x_6731_; 
v___x_6731_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6727_, v_module_6728_);
if (lean_obj_tag(v___x_6731_) == 0)
{
lean_object* v___x_6732_; 
v___x_6732_ = lean_box(0);
return v___x_6732_;
}
else
{
lean_object* v_val_6733_; lean_object* v_snd_6734_; lean_object* v_fst_6735_; lean_object* v___x_6736_; 
v_val_6733_ = lean_ctor_get(v___x_6731_, 0);
lean_inc(v_val_6733_);
lean_dec_ref_known(v___x_6731_, 1);
v_snd_6734_ = lean_ctor_get(v_val_6733_, 1);
lean_inc(v_snd_6734_);
lean_dec(v_val_6733_);
v_fst_6735_ = lean_ctor_get(v_snd_6734_, 0);
lean_inc(v_fst_6735_);
lean_dec(v_snd_6734_);
v___x_6736_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_6735_, v_pos_6729_, v_includeStop_6730_);
lean_dec(v_fst_6735_);
return v___x_6736_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_6737_, lean_object* v_module_6738_, lean_object* v_pos_6739_, lean_object* v_includeStop_6740_){
_start:
{
uint8_t v_includeStop_boxed_6741_; lean_object* v_res_6742_; 
v_includeStop_boxed_6741_ = lean_unbox(v_includeStop_6740_);
v_res_6742_ = l_Lean_Server_References_findRange_x3f(v_self_6737_, v_module_6738_, v_pos_6739_, v_includeStop_boxed_6741_);
lean_dec_ref(v_pos_6739_);
lean_dec(v_module_6738_);
return v_res_6742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_6743_, lean_object* v_k_6744_){
_start:
{
if (lean_obj_tag(v_t_6743_) == 0)
{
lean_object* v_k_6745_; lean_object* v_v_6746_; lean_object* v_l_6747_; lean_object* v_r_6748_; uint8_t v___x_6749_; 
v_k_6745_ = lean_ctor_get(v_t_6743_, 1);
v_v_6746_ = lean_ctor_get(v_t_6743_, 2);
v_l_6747_ = lean_ctor_get(v_t_6743_, 3);
v_r_6748_ = lean_ctor_get(v_t_6743_, 4);
v___x_6749_ = lean_string_compare(v_k_6744_, v_k_6745_);
switch(v___x_6749_)
{
case 0:
{
v_t_6743_ = v_l_6747_;
goto _start;
}
case 1:
{
lean_object* v___x_6751_; 
lean_inc(v_v_6746_);
v___x_6751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6751_, 0, v_v_6746_);
return v___x_6751_;
}
default: 
{
v_t_6743_ = v_r_6748_;
goto _start;
}
}
}
else
{
lean_object* v___x_6753_; 
v___x_6753_ = lean_box(0);
return v___x_6753_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_6754_, lean_object* v_k_6755_){
_start:
{
lean_object* v_res_6756_; 
v_res_6756_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6754_, v_k_6755_);
lean_dec_ref(v_k_6755_);
lean_dec(v_t_6754_);
return v_res_6756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_6757_, lean_object* v_name_6758_){
_start:
{
lean_object* v___x_6759_; 
v___x_6759_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_6757_, v_name_6758_);
if (lean_obj_tag(v___x_6759_) == 0)
{
lean_object* v___x_6760_; 
lean_dec_ref(v_name_6758_);
v___x_6760_ = lean_box(0);
return v___x_6760_;
}
else
{
lean_object* v_val_6761_; lean_object* v___x_6763_; uint8_t v_isShared_6764_; uint8_t v_isSharedCheck_6771_; 
v_val_6761_ = lean_ctor_get(v___x_6759_, 0);
v_isSharedCheck_6771_ = !lean_is_exclusive(v___x_6759_);
if (v_isSharedCheck_6771_ == 0)
{
v___x_6763_ = v___x_6759_;
v_isShared_6764_ = v_isSharedCheck_6771_;
goto v_resetjp_6762_;
}
else
{
lean_inc(v_val_6761_);
lean_dec(v___x_6759_);
v___x_6763_ = lean_box(0);
v_isShared_6764_ = v_isSharedCheck_6771_;
goto v_resetjp_6762_;
}
v_resetjp_6762_:
{
lean_object* v___x_6765_; lean_object* v___x_6766_; lean_object* v___x_6767_; lean_object* v___x_6769_; 
v___x_6765_ = l_Lean_Lsp_DeclInfo_range(v_val_6761_);
v___x_6766_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_6761_);
lean_dec(v_val_6761_);
v___x_6767_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6767_, 0, v_name_6758_);
lean_ctor_set(v___x_6767_, 1, v___x_6765_);
lean_ctor_set(v___x_6767_, 2, v___x_6766_);
if (v_isShared_6764_ == 0)
{
lean_ctor_set(v___x_6763_, 0, v___x_6767_);
v___x_6769_ = v___x_6763_;
goto v_reusejp_6768_;
}
else
{
lean_object* v_reuseFailAlloc_6770_; 
v_reuseFailAlloc_6770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6770_, 0, v___x_6767_);
v___x_6769_ = v_reuseFailAlloc_6770_;
goto v_reusejp_6768_;
}
v_reusejp_6768_:
{
return v___x_6769_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_6772_, lean_object* v_name_6773_){
_start:
{
lean_object* v_res_6774_; 
v_res_6774_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_6772_, v_name_6773_);
lean_dec(v_ds_6772_);
return v_res_6774_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_6775_, lean_object* v_t_6776_, lean_object* v_k_6777_){
_start:
{
lean_object* v___x_6778_; 
v___x_6778_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6776_, v_k_6777_);
return v___x_6778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_6779_, lean_object* v_t_6780_, lean_object* v_k_6781_){
_start:
{
lean_object* v_res_6782_; 
v_res_6782_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_6779_, v_t_6780_, v_k_6781_);
lean_dec_ref(v_k_6781_);
lean_dec(v_t_6780_);
return v_res_6782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_6783_, lean_object* v_fst_6784_, lean_object* v_snd_6785_, lean_object* v_as_6786_, size_t v_sz_6787_, size_t v_i_6788_, lean_object* v_b_6789_){
_start:
{
uint8_t v___x_6790_; 
v___x_6790_ = lean_usize_dec_lt(v_i_6788_, v_sz_6787_);
if (v___x_6790_ == 0)
{
lean_dec(v_fst_6784_);
lean_dec_ref(v_fst_6783_);
return v_b_6789_;
}
else
{
lean_object* v_a_6791_; lean_object* v___y_6793_; lean_object* v___x_6801_; 
v_a_6791_ = lean_array_uget_borrowed(v_as_6786_, v_i_6788_);
v___x_6801_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_6791_);
if (lean_obj_tag(v___x_6801_) == 0)
{
lean_object* v___x_6802_; 
v___x_6802_ = lean_box(0);
v___y_6793_ = v___x_6802_;
goto v___jp_6792_;
}
else
{
lean_object* v_val_6803_; lean_object* v___x_6804_; 
v_val_6803_ = lean_ctor_get(v___x_6801_, 0);
lean_inc(v_val_6803_);
lean_dec_ref_known(v___x_6801_, 1);
v___x_6804_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6785_, v_val_6803_);
v___y_6793_ = v___x_6804_;
goto v___jp_6792_;
}
v___jp_6792_:
{
lean_object* v___x_6794_; lean_object* v___x_6795_; lean_object* v___x_6796_; lean_object* v___x_6797_; size_t v___x_6798_; size_t v___x_6799_; 
v___x_6794_ = l_Lean_Lsp_RefInfo_Location_range(v_a_6791_);
lean_inc_ref(v_fst_6783_);
v___x_6795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6795_, 0, v_fst_6783_);
lean_ctor_set(v___x_6795_, 1, v___x_6794_);
lean_inc(v_fst_6784_);
v___x_6796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6796_, 0, v___x_6795_);
lean_ctor_set(v___x_6796_, 1, v_fst_6784_);
lean_ctor_set(v___x_6796_, 2, v___y_6793_);
v___x_6797_ = lean_array_push(v_b_6789_, v___x_6796_);
v___x_6798_ = ((size_t)1ULL);
v___x_6799_ = lean_usize_add(v_i_6788_, v___x_6798_);
v_i_6788_ = v___x_6799_;
v_b_6789_ = v___x_6797_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_6805_, lean_object* v_fst_6806_, lean_object* v_snd_6807_, lean_object* v_as_6808_, lean_object* v_sz_6809_, lean_object* v_i_6810_, lean_object* v_b_6811_){
_start:
{
size_t v_sz_boxed_6812_; size_t v_i_boxed_6813_; lean_object* v_res_6814_; 
v_sz_boxed_6812_ = lean_unbox_usize(v_sz_6809_);
lean_dec(v_sz_6809_);
v_i_boxed_6813_ = lean_unbox_usize(v_i_6810_);
lean_dec(v_i_6810_);
v_res_6814_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6805_, v_fst_6806_, v_snd_6807_, v_as_6808_, v_sz_boxed_6812_, v_i_boxed_6813_, v_b_6811_);
lean_dec_ref(v_as_6808_);
lean_dec(v_snd_6807_);
return v_res_6814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_6815_, lean_object* v_as_6816_, size_t v_sz_6817_, size_t v_i_6818_, lean_object* v_b_6819_){
_start:
{
uint8_t v___x_6820_; 
v___x_6820_ = lean_usize_dec_lt(v_i_6818_, v_sz_6817_);
if (v___x_6820_ == 0)
{
return v_b_6819_;
}
else
{
lean_object* v_a_6821_; lean_object* v_snd_6822_; lean_object* v_snd_6823_; lean_object* v_fst_6824_; lean_object* v_fst_6825_; lean_object* v_fst_6826_; lean_object* v_snd_6827_; lean_object* v___x_6829_; uint8_t v_isShared_6830_; uint8_t v_isSharedCheck_6854_; 
v_a_6821_ = lean_array_uget_borrowed(v_as_6816_, v_i_6818_);
v_snd_6822_ = lean_ctor_get(v_a_6821_, 1);
v_snd_6823_ = lean_ctor_get(v_snd_6822_, 1);
lean_inc(v_snd_6823_);
v_fst_6824_ = lean_ctor_get(v_a_6821_, 0);
v_fst_6825_ = lean_ctor_get(v_snd_6822_, 0);
v_fst_6826_ = lean_ctor_get(v_snd_6823_, 0);
v_snd_6827_ = lean_ctor_get(v_snd_6823_, 1);
v_isSharedCheck_6854_ = !lean_is_exclusive(v_snd_6823_);
if (v_isSharedCheck_6854_ == 0)
{
v___x_6829_ = v_snd_6823_;
v_isShared_6830_ = v_isSharedCheck_6854_;
goto v_resetjp_6828_;
}
else
{
lean_inc(v_snd_6827_);
lean_inc(v_fst_6826_);
lean_dec(v_snd_6823_);
v___x_6829_ = lean_box(0);
v_isShared_6830_ = v_isSharedCheck_6854_;
goto v_resetjp_6828_;
}
v_resetjp_6828_:
{
lean_object* v_result_6832_; 
if (v_includeDefinition_6815_ == 0)
{
lean_del_object(v___x_6829_);
v_result_6832_ = v_b_6819_;
goto v___jp_6831_;
}
else
{
lean_object* v_definition_x3f_6840_; 
v_definition_x3f_6840_ = lean_ctor_get(v_fst_6826_, 0);
if (lean_obj_tag(v_definition_x3f_6840_) == 1)
{
lean_object* v_val_6841_; lean_object* v___y_6843_; lean_object* v___x_6850_; 
v_val_6841_ = lean_ctor_get(v_definition_x3f_6840_, 0);
v___x_6850_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6841_);
if (lean_obj_tag(v___x_6850_) == 0)
{
lean_object* v___x_6851_; 
v___x_6851_ = lean_box(0);
v___y_6843_ = v___x_6851_;
goto v___jp_6842_;
}
else
{
lean_object* v_val_6852_; lean_object* v___x_6853_; 
v_val_6852_ = lean_ctor_get(v___x_6850_, 0);
lean_inc(v_val_6852_);
lean_dec_ref_known(v___x_6850_, 1);
v___x_6853_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6827_, v_val_6852_);
v___y_6843_ = v___x_6853_;
goto v___jp_6842_;
}
v___jp_6842_:
{
lean_object* v___x_6844_; lean_object* v___x_6846_; 
v___x_6844_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6841_);
lean_inc(v_fst_6824_);
if (v_isShared_6830_ == 0)
{
lean_ctor_set(v___x_6829_, 1, v___x_6844_);
lean_ctor_set(v___x_6829_, 0, v_fst_6824_);
v___x_6846_ = v___x_6829_;
goto v_reusejp_6845_;
}
else
{
lean_object* v_reuseFailAlloc_6849_; 
v_reuseFailAlloc_6849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6849_, 0, v_fst_6824_);
lean_ctor_set(v_reuseFailAlloc_6849_, 1, v___x_6844_);
v___x_6846_ = v_reuseFailAlloc_6849_;
goto v_reusejp_6845_;
}
v_reusejp_6845_:
{
lean_object* v___x_6847_; lean_object* v___x_6848_; 
lean_inc(v_fst_6825_);
v___x_6847_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6847_, 0, v___x_6846_);
lean_ctor_set(v___x_6847_, 1, v_fst_6825_);
lean_ctor_set(v___x_6847_, 2, v___y_6843_);
v___x_6848_ = lean_array_push(v_b_6819_, v___x_6847_);
v_result_6832_ = v___x_6848_;
goto v___jp_6831_;
}
}
}
else
{
lean_del_object(v___x_6829_);
v_result_6832_ = v_b_6819_;
goto v___jp_6831_;
}
}
v___jp_6831_:
{
lean_object* v_usages_6833_; size_t v_sz_6834_; size_t v___x_6835_; lean_object* v___x_6836_; size_t v___x_6837_; size_t v___x_6838_; 
v_usages_6833_ = lean_ctor_get(v_fst_6826_, 1);
lean_inc_ref(v_usages_6833_);
lean_dec(v_fst_6826_);
v_sz_6834_ = lean_array_size(v_usages_6833_);
v___x_6835_ = ((size_t)0ULL);
lean_inc(v_fst_6825_);
lean_inc(v_fst_6824_);
v___x_6836_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6824_, v_fst_6825_, v_snd_6827_, v_usages_6833_, v_sz_6834_, v___x_6835_, v_result_6832_);
lean_dec_ref(v_usages_6833_);
lean_dec(v_snd_6827_);
v___x_6837_ = ((size_t)1ULL);
v___x_6838_ = lean_usize_add(v_i_6818_, v___x_6837_);
v_i_6818_ = v___x_6838_;
v_b_6819_ = v___x_6836_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_6855_, lean_object* v_as_6856_, lean_object* v_sz_6857_, lean_object* v_i_6858_, lean_object* v_b_6859_){
_start:
{
uint8_t v_includeDefinition_boxed_6860_; size_t v_sz_boxed_6861_; size_t v_i_boxed_6862_; lean_object* v_res_6863_; 
v_includeDefinition_boxed_6860_ = lean_unbox(v_includeDefinition_6855_);
v_sz_boxed_6861_ = lean_unbox_usize(v_sz_6857_);
lean_dec(v_sz_6857_);
v_i_boxed_6862_ = lean_unbox_usize(v_i_6858_);
lean_dec(v_i_6858_);
v_res_6863_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_6860_, v_as_6856_, v_sz_boxed_6861_, v_i_boxed_6862_, v_b_6859_);
lean_dec_ref(v_as_6856_);
return v_res_6863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_6866_, lean_object* v_ident_6867_, uint8_t v_includeDefinition_6868_){
_start:
{
lean_object* v_result_6869_; lean_object* v___x_6870_; size_t v_sz_6871_; size_t v___x_6872_; lean_object* v___x_6873_; 
v_result_6869_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_6870_ = l_Lean_Server_References_allRefsFor(v_self_6866_, v_ident_6867_);
v_sz_6871_ = lean_array_size(v___x_6870_);
v___x_6872_ = ((size_t)0ULL);
v___x_6873_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_6868_, v___x_6870_, v_sz_6871_, v___x_6872_, v_result_6869_);
lean_dec_ref(v___x_6870_);
return v___x_6873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_6874_, lean_object* v_ident_6875_, lean_object* v_includeDefinition_6876_){
_start:
{
uint8_t v_includeDefinition_boxed_6877_; lean_object* v_res_6878_; 
v_includeDefinition_boxed_6877_ = lean_unbox(v_includeDefinition_6876_);
v_res_6878_ = l_Lean_Server_References_referringTo(v_self_6874_, v_ident_6875_, v_includeDefinition_boxed_6877_);
return v_res_6878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_6882_, size_t v_sz_6883_, size_t v_i_6884_, lean_object* v_b_6885_){
_start:
{
uint8_t v___x_6886_; 
v___x_6886_ = lean_usize_dec_lt(v_i_6884_, v_sz_6883_);
if (v___x_6886_ == 0)
{
lean_inc_ref(v_b_6885_);
return v_b_6885_;
}
else
{
lean_object* v_a_6887_; lean_object* v_snd_6888_; lean_object* v_snd_6889_; lean_object* v_fst_6890_; lean_object* v_fst_6891_; lean_object* v_fst_6892_; lean_object* v_snd_6893_; lean_object* v___x_6895_; uint8_t v_isShared_6896_; uint8_t v_isSharedCheck_6931_; 
v_a_6887_ = lean_array_uget_borrowed(v_as_6882_, v_i_6884_);
v_snd_6888_ = lean_ctor_get(v_a_6887_, 1);
v_snd_6889_ = lean_ctor_get(v_snd_6888_, 1);
lean_inc(v_snd_6889_);
v_fst_6890_ = lean_ctor_get(v_snd_6889_, 0);
lean_inc(v_fst_6890_);
v_fst_6891_ = lean_ctor_get(v_a_6887_, 0);
v_fst_6892_ = lean_ctor_get(v_snd_6888_, 0);
v_snd_6893_ = lean_ctor_get(v_snd_6889_, 1);
v_isSharedCheck_6931_ = !lean_is_exclusive(v_snd_6889_);
if (v_isSharedCheck_6931_ == 0)
{
lean_object* v_unused_6932_; 
v_unused_6932_ = lean_ctor_get(v_snd_6889_, 0);
lean_dec(v_unused_6932_);
v___x_6895_ = v_snd_6889_;
v_isShared_6896_ = v_isSharedCheck_6931_;
goto v_resetjp_6894_;
}
else
{
lean_inc(v_snd_6893_);
lean_dec(v_snd_6889_);
v___x_6895_ = lean_box(0);
v_isShared_6896_ = v_isSharedCheck_6931_;
goto v_resetjp_6894_;
}
v_resetjp_6894_:
{
lean_object* v_definition_x3f_6897_; lean_object* v___x_6899_; uint8_t v_isShared_6900_; uint8_t v_isSharedCheck_6929_; 
v_definition_x3f_6897_ = lean_ctor_get(v_fst_6890_, 0);
v_isSharedCheck_6929_ = !lean_is_exclusive(v_fst_6890_);
if (v_isSharedCheck_6929_ == 0)
{
lean_object* v_unused_6930_; 
v_unused_6930_ = lean_ctor_get(v_fst_6890_, 1);
lean_dec(v_unused_6930_);
v___x_6899_ = v_fst_6890_;
v_isShared_6900_ = v_isSharedCheck_6929_;
goto v_resetjp_6898_;
}
else
{
lean_inc(v_definition_x3f_6897_);
lean_dec(v_fst_6890_);
v___x_6899_ = lean_box(0);
v_isShared_6900_ = v_isSharedCheck_6929_;
goto v_resetjp_6898_;
}
v_resetjp_6898_:
{
lean_object* v___x_6901_; 
v___x_6901_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_6897_) == 1)
{
lean_object* v_val_6902_; lean_object* v___x_6904_; uint8_t v_isShared_6905_; uint8_t v_isSharedCheck_6924_; 
v_val_6902_ = lean_ctor_get(v_definition_x3f_6897_, 0);
v_isSharedCheck_6924_ = !lean_is_exclusive(v_definition_x3f_6897_);
if (v_isSharedCheck_6924_ == 0)
{
v___x_6904_ = v_definition_x3f_6897_;
v_isShared_6905_ = v_isSharedCheck_6924_;
goto v_resetjp_6903_;
}
else
{
lean_inc(v_val_6902_);
lean_dec(v_definition_x3f_6897_);
v___x_6904_ = lean_box(0);
v_isShared_6905_ = v_isSharedCheck_6924_;
goto v_resetjp_6903_;
}
v_resetjp_6903_:
{
lean_object* v___y_6907_; lean_object* v___x_6920_; 
v___x_6920_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6902_);
if (lean_obj_tag(v___x_6920_) == 0)
{
lean_object* v___x_6921_; 
lean_dec(v_snd_6893_);
v___x_6921_ = lean_box(0);
v___y_6907_ = v___x_6921_;
goto v___jp_6906_;
}
else
{
lean_object* v_val_6922_; lean_object* v___x_6923_; 
v_val_6922_ = lean_ctor_get(v___x_6920_, 0);
lean_inc(v_val_6922_);
lean_dec_ref_known(v___x_6920_, 1);
v___x_6923_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6893_, v_val_6922_);
lean_dec(v_snd_6893_);
v___y_6907_ = v___x_6923_;
goto v___jp_6906_;
}
v___jp_6906_:
{
lean_object* v___x_6908_; lean_object* v___x_6910_; 
v___x_6908_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6902_);
lean_dec(v_val_6902_);
lean_inc(v_fst_6891_);
if (v_isShared_6900_ == 0)
{
lean_ctor_set(v___x_6899_, 1, v___x_6908_);
lean_ctor_set(v___x_6899_, 0, v_fst_6891_);
v___x_6910_ = v___x_6899_;
goto v_reusejp_6909_;
}
else
{
lean_object* v_reuseFailAlloc_6919_; 
v_reuseFailAlloc_6919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6919_, 0, v_fst_6891_);
lean_ctor_set(v_reuseFailAlloc_6919_, 1, v___x_6908_);
v___x_6910_ = v_reuseFailAlloc_6919_;
goto v_reusejp_6909_;
}
v_reusejp_6909_:
{
lean_object* v___x_6911_; lean_object* v___x_6913_; 
lean_inc(v_fst_6892_);
v___x_6911_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6911_, 0, v___x_6910_);
lean_ctor_set(v___x_6911_, 1, v_fst_6892_);
lean_ctor_set(v___x_6911_, 2, v___y_6907_);
if (v_isShared_6905_ == 0)
{
lean_ctor_set(v___x_6904_, 0, v___x_6911_);
v___x_6913_ = v___x_6904_;
goto v_reusejp_6912_;
}
else
{
lean_object* v_reuseFailAlloc_6918_; 
v_reuseFailAlloc_6918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6918_, 0, v___x_6911_);
v___x_6913_ = v_reuseFailAlloc_6918_;
goto v_reusejp_6912_;
}
v_reusejp_6912_:
{
lean_object* v___x_6914_; lean_object* v___x_6916_; 
v___x_6914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6914_, 0, v___x_6913_);
if (v_isShared_6896_ == 0)
{
lean_ctor_set(v___x_6895_, 1, v___x_6901_);
lean_ctor_set(v___x_6895_, 0, v___x_6914_);
v___x_6916_ = v___x_6895_;
goto v_reusejp_6915_;
}
else
{
lean_object* v_reuseFailAlloc_6917_; 
v_reuseFailAlloc_6917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6917_, 0, v___x_6914_);
lean_ctor_set(v_reuseFailAlloc_6917_, 1, v___x_6901_);
v___x_6916_ = v_reuseFailAlloc_6917_;
goto v_reusejp_6915_;
}
v_reusejp_6915_:
{
return v___x_6916_;
}
}
}
}
}
}
else
{
lean_object* v___x_6925_; size_t v___x_6926_; size_t v___x_6927_; 
lean_del_object(v___x_6899_);
lean_dec(v_definition_x3f_6897_);
lean_del_object(v___x_6895_);
lean_dec(v_snd_6893_);
v___x_6925_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_6926_ = ((size_t)1ULL);
v___x_6927_ = lean_usize_add(v_i_6884_, v___x_6926_);
v_i_6884_ = v___x_6927_;
v_b_6885_ = v___x_6925_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_6933_, lean_object* v_sz_6934_, lean_object* v_i_6935_, lean_object* v_b_6936_){
_start:
{
size_t v_sz_boxed_6937_; size_t v_i_boxed_6938_; lean_object* v_res_6939_; 
v_sz_boxed_6937_ = lean_unbox_usize(v_sz_6934_);
lean_dec(v_sz_6934_);
v_i_boxed_6938_ = lean_unbox_usize(v_i_6935_);
lean_dec(v_i_6935_);
v_res_6939_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_6933_, v_sz_boxed_6937_, v_i_boxed_6938_, v_b_6936_);
lean_dec_ref(v_b_6936_);
lean_dec_ref(v_as_6933_);
return v_res_6939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_6940_, lean_object* v_ident_6941_){
_start:
{
lean_object* v___x_6942_; lean_object* v___x_6943_; lean_object* v___x_6944_; size_t v_sz_6945_; size_t v___x_6946_; lean_object* v___x_6947_; lean_object* v_fst_6948_; 
v___x_6942_ = l_Lean_Server_References_allRefsFor(v_self_6940_, v_ident_6941_);
v___x_6943_ = lean_box(0);
v___x_6944_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_6945_ = lean_array_size(v___x_6942_);
v___x_6946_ = ((size_t)0ULL);
v___x_6947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_6942_, v_sz_6945_, v___x_6946_, v___x_6944_);
lean_dec_ref(v___x_6942_);
v_fst_6948_ = lean_ctor_get(v___x_6947_, 0);
lean_inc(v_fst_6948_);
lean_dec_ref(v___x_6947_);
if (lean_obj_tag(v_fst_6948_) == 0)
{
return v___x_6943_;
}
else
{
lean_object* v_val_6949_; 
v_val_6949_ = lean_ctor_get(v_fst_6948_, 0);
lean_inc(v_val_6949_);
lean_dec_ref_known(v_fst_6948_, 1);
return v_val_6949_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_6950_, lean_object* v_a_6951_, lean_object* v_fst_6952_, lean_object* v_init_6953_, lean_object* v_x_6954_){
_start:
{
if (lean_obj_tag(v_x_6954_) == 0)
{
lean_object* v_k_6956_; lean_object* v_v_6957_; lean_object* v_l_6958_; lean_object* v_r_6959_; lean_object* v___x_6960_; 
v_k_6956_ = lean_ctor_get(v_x_6954_, 1);
lean_inc(v_k_6956_);
v_v_6957_ = lean_ctor_get(v_x_6954_, 2);
lean_inc(v_v_6957_);
v_l_6958_ = lean_ctor_get(v_x_6954_, 3);
lean_inc(v_l_6958_);
v_r_6959_ = lean_ctor_get(v_x_6954_, 4);
lean_inc(v_r_6959_);
lean_dec_ref_known(v_x_6954_, 5);
lean_inc_ref(v_fst_6952_);
lean_inc(v_a_6951_);
lean_inc_ref(v_filterMapIdent_6950_);
v___x_6960_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6950_, v_a_6951_, v_fst_6952_, v_init_6953_, v_l_6958_);
if (lean_obj_tag(v_k_6956_) == 0)
{
lean_object* v_definition_x3f_6961_; 
v_definition_x3f_6961_ = lean_ctor_get(v_v_6957_, 0);
lean_inc(v_definition_x3f_6961_);
lean_dec(v_v_6957_);
if (lean_obj_tag(v_definition_x3f_6961_) == 1)
{
lean_object* v_a_6962_; lean_object* v_identName_6963_; lean_object* v_val_6964_; lean_object* v___x_6965_; lean_object* v___x_6966_; 
v_a_6962_ = lean_ctor_get(v___x_6960_, 0);
lean_inc(v_a_6962_);
lean_dec_ref(v___x_6960_);
v_identName_6963_ = lean_ctor_get(v_k_6956_, 1);
lean_inc_ref(v_identName_6963_);
lean_dec_ref_known(v_k_6956_, 2);
v_val_6964_ = lean_ctor_get(v_definition_x3f_6961_, 0);
lean_inc(v_val_6964_);
lean_dec_ref_known(v_definition_x3f_6961_, 1);
v___x_6965_ = l_String_toName(v_identName_6963_);
lean_inc_ref(v_filterMapIdent_6950_);
v___x_6966_ = lean_apply_1(v_filterMapIdent_6950_, v___x_6965_);
if (lean_obj_tag(v___x_6966_) == 1)
{
lean_object* v_val_6967_; lean_object* v___x_6968_; lean_object* v___x_6969_; lean_object* v___x_6970_; 
v_val_6967_ = lean_ctor_get(v___x_6966_, 0);
lean_inc(v_val_6967_);
lean_dec_ref_known(v___x_6966_, 1);
v___x_6968_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6964_);
lean_dec(v_val_6964_);
lean_inc_ref(v_fst_6952_);
lean_inc(v_a_6951_);
v___x_6969_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6969_, 0, v_a_6951_);
lean_ctor_set(v___x_6969_, 1, v_fst_6952_);
lean_ctor_set(v___x_6969_, 2, v_val_6967_);
lean_ctor_set(v___x_6969_, 3, v___x_6968_);
v___x_6970_ = lean_array_push(v_a_6962_, v___x_6969_);
v_init_6953_ = v___x_6970_;
v_x_6954_ = v_r_6959_;
goto _start;
}
else
{
lean_dec(v___x_6966_);
lean_dec(v_val_6964_);
v_init_6953_ = v_a_6962_;
v_x_6954_ = v_r_6959_;
goto _start;
}
}
else
{
lean_object* v_a_6973_; 
lean_dec(v_definition_x3f_6961_);
lean_dec_ref_known(v_k_6956_, 2);
v_a_6973_ = lean_ctor_get(v___x_6960_, 0);
lean_inc(v_a_6973_);
lean_dec_ref(v___x_6960_);
v_init_6953_ = v_a_6973_;
v_x_6954_ = v_r_6959_;
goto _start;
}
}
else
{
lean_object* v_a_6975_; 
lean_dec(v_v_6957_);
lean_dec(v_k_6956_);
v_a_6975_ = lean_ctor_get(v___x_6960_, 0);
lean_inc(v_a_6975_);
lean_dec_ref(v___x_6960_);
v_init_6953_ = v_a_6975_;
v_x_6954_ = v_r_6959_;
goto _start;
}
}
else
{
lean_object* v___x_6977_; 
lean_dec_ref(v_fst_6952_);
lean_dec(v_a_6951_);
lean_dec_ref(v_filterMapIdent_6950_);
v___x_6977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6977_, 0, v_init_6953_);
return v___x_6977_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_6978_, lean_object* v_a_6979_, lean_object* v_fst_6980_, lean_object* v_init_6981_, lean_object* v_x_6982_, lean_object* v___y_6983_){
_start:
{
lean_object* v_res_6984_; 
v_res_6984_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6978_, v_a_6979_, v_fst_6980_, v_init_6981_, v_x_6982_);
return v_res_6984_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_6985_, lean_object* v_cancelTk_x3f_6986_, lean_object* v_init_6987_, lean_object* v_x_6988_){
_start:
{
lean_object* v_d_6991_; 
if (lean_obj_tag(v_x_6988_) == 0)
{
lean_object* v_k_6993_; lean_object* v_v_6994_; lean_object* v_l_6995_; lean_object* v_r_6996_; lean_object* v___x_6997_; lean_object* v_val_6999_; lean_object* v___x_7002_; 
v_k_6993_ = lean_ctor_get(v_x_6988_, 1);
lean_inc(v_k_6993_);
v_v_6994_ = lean_ctor_get(v_x_6988_, 2);
lean_inc(v_v_6994_);
v_l_6995_ = lean_ctor_get(v_x_6988_, 3);
lean_inc(v_l_6995_);
v_r_6996_ = lean_ctor_get(v_x_6988_, 4);
lean_inc(v_r_6996_);
lean_dec_ref_known(v_x_6988_, 5);
v___x_6997_ = lean_box(0);
lean_inc(v_cancelTk_x3f_6986_);
lean_inc_ref(v_filterMapIdent_6985_);
v___x_7002_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6985_, v_cancelTk_x3f_6986_, v_init_6987_, v_l_6995_);
if (lean_obj_tag(v___x_7002_) == 0)
{
lean_object* v_a_7003_; 
lean_dec(v_r_6996_);
lean_dec(v_v_6994_);
lean_dec(v_k_6993_);
lean_dec(v_cancelTk_x3f_6986_);
lean_dec_ref(v_filterMapIdent_6985_);
v_a_7003_ = lean_ctor_get(v___x_7002_, 0);
lean_inc(v_a_7003_);
lean_dec_ref_known(v___x_7002_, 1);
v_d_6991_ = v_a_7003_;
goto v___jp_6990_;
}
else
{
lean_object* v_snd_7004_; lean_object* v_a_7005_; lean_object* v_fst_7006_; lean_object* v_fst_7007_; lean_object* v_snd_7008_; lean_object* v___x_7010_; uint8_t v_isShared_7011_; uint8_t v_isSharedCheck_7028_; 
v_snd_7004_ = lean_ctor_get(v_v_6994_, 1);
lean_inc(v_snd_7004_);
v_a_7005_ = lean_ctor_get(v___x_7002_, 0);
lean_inc(v_a_7005_);
lean_dec_ref_known(v___x_7002_, 1);
v_fst_7006_ = lean_ctor_get(v_v_6994_, 0);
lean_inc(v_fst_7006_);
lean_dec(v_v_6994_);
v_fst_7007_ = lean_ctor_get(v_snd_7004_, 0);
lean_inc(v_fst_7007_);
lean_dec(v_snd_7004_);
v_snd_7008_ = lean_ctor_get(v_a_7005_, 1);
v_isSharedCheck_7028_ = !lean_is_exclusive(v_a_7005_);
if (v_isSharedCheck_7028_ == 0)
{
lean_object* v_unused_7029_; 
v_unused_7029_ = lean_ctor_get(v_a_7005_, 0);
lean_dec(v_unused_7029_);
v___x_7010_ = v_a_7005_;
v_isShared_7011_ = v_isSharedCheck_7028_;
goto v_resetjp_7009_;
}
else
{
lean_inc(v_snd_7008_);
lean_dec(v_a_7005_);
v___x_7010_ = lean_box(0);
v_isShared_7011_ = v_isSharedCheck_7028_;
goto v_resetjp_7009_;
}
v_resetjp_7009_:
{
if (lean_obj_tag(v_cancelTk_x3f_6986_) == 1)
{
lean_object* v_val_7015_; uint8_t v___x_7016_; 
v_val_7015_ = lean_ctor_get(v_cancelTk_x3f_6986_, 0);
v___x_7016_ = l_IO_CancelToken_isSet(v_val_7015_);
if (v___x_7016_ == 0)
{
lean_del_object(v___x_7010_);
goto v___jp_7012_;
}
else
{
lean_object* v___x_7018_; uint8_t v_isShared_7019_; uint8_t v_isSharedCheck_7026_; 
lean_dec(v_fst_7007_);
lean_dec(v_fst_7006_);
lean_dec(v_r_6996_);
lean_dec(v_k_6993_);
lean_dec_ref(v_filterMapIdent_6985_);
v_isSharedCheck_7026_ = !lean_is_exclusive(v_cancelTk_x3f_6986_);
if (v_isSharedCheck_7026_ == 0)
{
lean_object* v_unused_7027_; 
v_unused_7027_ = lean_ctor_get(v_cancelTk_x3f_6986_, 0);
lean_dec(v_unused_7027_);
v___x_7018_ = v_cancelTk_x3f_6986_;
v_isShared_7019_ = v_isSharedCheck_7026_;
goto v_resetjp_7017_;
}
else
{
lean_dec(v_cancelTk_x3f_6986_);
v___x_7018_ = lean_box(0);
v_isShared_7019_ = v_isSharedCheck_7026_;
goto v_resetjp_7017_;
}
v_resetjp_7017_:
{
lean_object* v___x_7021_; 
lean_inc(v_snd_7008_);
if (v_isShared_7019_ == 0)
{
lean_ctor_set(v___x_7018_, 0, v_snd_7008_);
v___x_7021_ = v___x_7018_;
goto v_reusejp_7020_;
}
else
{
lean_object* v_reuseFailAlloc_7025_; 
v_reuseFailAlloc_7025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7025_, 0, v_snd_7008_);
v___x_7021_ = v_reuseFailAlloc_7025_;
goto v_reusejp_7020_;
}
v_reusejp_7020_:
{
lean_object* v___x_7023_; 
if (v_isShared_7011_ == 0)
{
lean_ctor_set(v___x_7010_, 0, v___x_7021_);
v___x_7023_ = v___x_7010_;
goto v_reusejp_7022_;
}
else
{
lean_object* v_reuseFailAlloc_7024_; 
v_reuseFailAlloc_7024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7024_, 0, v___x_7021_);
lean_ctor_set(v_reuseFailAlloc_7024_, 1, v_snd_7008_);
v___x_7023_ = v_reuseFailAlloc_7024_;
goto v_reusejp_7022_;
}
v_reusejp_7022_:
{
v_d_6991_ = v___x_7023_;
goto v___jp_6990_;
}
}
}
}
}
else
{
lean_del_object(v___x_7010_);
goto v___jp_7012_;
}
v___jp_7012_:
{
lean_object* v___x_7013_; lean_object* v_a_7014_; 
lean_inc_ref(v_filterMapIdent_6985_);
v___x_7013_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6985_, v_k_6993_, v_fst_7006_, v_snd_7008_, v_fst_7007_);
v_a_7014_ = lean_ctor_get(v___x_7013_, 0);
lean_inc(v_a_7014_);
lean_dec_ref(v___x_7013_);
v_val_6999_ = v_a_7014_;
goto v___jp_6998_;
}
}
}
v___jp_6998_:
{
lean_object* v___x_7000_; 
v___x_7000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7000_, 0, v___x_6997_);
lean_ctor_set(v___x_7000_, 1, v_val_6999_);
v_init_6987_ = v___x_7000_;
v_x_6988_ = v_r_6996_;
goto _start;
}
}
else
{
lean_object* v___x_7030_; 
lean_dec(v_cancelTk_x3f_6986_);
lean_dec_ref(v_filterMapIdent_6985_);
v___x_7030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7030_, 0, v_init_6987_);
return v___x_7030_;
}
v___jp_6990_:
{
lean_object* v___x_6992_; 
v___x_6992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6992_, 0, v_d_6991_);
return v___x_6992_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_7031_, lean_object* v_cancelTk_x3f_7032_, lean_object* v_init_7033_, lean_object* v_x_7034_, lean_object* v___y_7035_){
_start:
{
lean_object* v_res_7036_; 
v_res_7036_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7031_, v_cancelTk_x3f_7032_, v_init_7033_, v_x_7034_);
return v_res_7036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_7042_, lean_object* v_filterMapIdent_7043_, lean_object* v_cancelTk_x3f_7044_){
_start:
{
lean_object* v_val_7047_; lean_object* v___x_7051_; lean_object* v___x_7052_; lean_object* v___x_7053_; lean_object* v_a_7054_; 
v___x_7051_ = l_Lean_Server_References_allRefs(v_self_7042_);
v___x_7052_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_7053_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7043_, v_cancelTk_x3f_7044_, v___x_7052_, v___x_7051_);
v_a_7054_ = lean_ctor_get(v___x_7053_, 0);
lean_inc(v_a_7054_);
lean_dec_ref(v___x_7053_);
v_val_7047_ = v_a_7054_;
goto v___jp_7046_;
v___jp_7046_:
{
lean_object* v_fst_7048_; 
v_fst_7048_ = lean_ctor_get(v_val_7047_, 0);
if (lean_obj_tag(v_fst_7048_) == 0)
{
lean_object* v_snd_7049_; 
v_snd_7049_ = lean_ctor_get(v_val_7047_, 1);
lean_inc(v_snd_7049_);
lean_dec_ref(v_val_7047_);
return v_snd_7049_;
}
else
{
lean_object* v_val_7050_; 
lean_inc_ref(v_fst_7048_);
lean_dec_ref(v_val_7047_);
v_val_7050_ = lean_ctor_get(v_fst_7048_, 0);
lean_inc(v_val_7050_);
lean_dec_ref_known(v_fst_7048_, 1);
return v_val_7050_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_7055_, lean_object* v_filterMapIdent_7056_, lean_object* v_cancelTk_x3f_7057_, lean_object* v_a_7058_){
_start:
{
lean_object* v_res_7059_; 
v_res_7059_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7055_, v_filterMapIdent_7056_, v_cancelTk_x3f_7057_);
return v_res_7059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_7060_, lean_object* v_self_7061_, lean_object* v_filterMapIdent_7062_, lean_object* v_cancelTk_x3f_7063_){
_start:
{
lean_object* v___x_7065_; 
v___x_7065_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7061_, v_filterMapIdent_7062_, v_cancelTk_x3f_7063_);
return v___x_7065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_7066_, lean_object* v_self_7067_, lean_object* v_filterMapIdent_7068_, lean_object* v_cancelTk_x3f_7069_, lean_object* v_a_7070_){
_start:
{
lean_object* v_res_7071_; 
v_res_7071_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_7066_, v_self_7067_, v_filterMapIdent_7068_, v_cancelTk_x3f_7069_);
return v_res_7071_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_7072_, lean_object* v_filterMapIdent_7073_, lean_object* v_a_7074_, lean_object* v_fst_7075_, lean_object* v_init_7076_, lean_object* v_x_7077_){
_start:
{
lean_object* v___x_7079_; 
v___x_7079_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_7073_, v_a_7074_, v_fst_7075_, v_init_7076_, v_x_7077_);
return v___x_7079_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_7080_, lean_object* v_filterMapIdent_7081_, lean_object* v_a_7082_, lean_object* v_fst_7083_, lean_object* v_init_7084_, lean_object* v_x_7085_, lean_object* v___y_7086_){
_start:
{
lean_object* v_res_7087_; 
v_res_7087_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_7080_, v_filterMapIdent_7081_, v_a_7082_, v_fst_7083_, v_init_7084_, v_x_7085_);
return v_res_7087_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_7088_, lean_object* v_filterMapIdent_7089_, lean_object* v_cancelTk_x3f_7090_, lean_object* v_init_7091_, lean_object* v_x_7092_){
_start:
{
lean_object* v___x_7094_; 
v___x_7094_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7089_, v_cancelTk_x3f_7090_, v_init_7091_, v_x_7092_);
return v___x_7094_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_7095_, lean_object* v_filterMapIdent_7096_, lean_object* v_cancelTk_x3f_7097_, lean_object* v_init_7098_, lean_object* v_x_7099_, lean_object* v___y_7100_){
_start:
{
lean_object* v_res_7101_; 
v_res_7101_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_7095_, v_filterMapIdent_7096_, v_cancelTk_x3f_7097_, v_init_7098_, v_x_7099_);
return v_res_7101_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_7102_){
_start:
{
lean_object* v___x_7103_; lean_object* v___x_7104_; 
v___x_7103_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_7104_ = lean_panic_fn_borrowed(v___x_7103_, v_msg_7102_);
return v___x_7104_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_7108_; lean_object* v___x_7109_; lean_object* v___x_7110_; lean_object* v___x_7111_; lean_object* v___x_7112_; lean_object* v___x_7113_; 
v___x_7108_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_7109_ = lean_unsigned_to_nat(14u);
v___x_7110_ = lean_unsigned_to_nat(22u);
v___x_7111_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_7112_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_7113_ = l_mkPanicMessageWithDecl(v___x_7112_, v___x_7111_, v___x_7110_, v___x_7109_, v___x_7108_);
return v___x_7113_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_7114_, lean_object* v_init_7115_, lean_object* v_x_7116_){
_start:
{
if (lean_obj_tag(v_x_7116_) == 0)
{
lean_object* v_k_7117_; lean_object* v_v_7118_; lean_object* v_l_7119_; lean_object* v_r_7120_; lean_object* v___x_7121_; lean_object* v_a_7122_; lean_object* v_fst_7123_; lean_object* v_snd_7124_; lean_object* v___y_7126_; lean_object* v_index_7141_; lean_object* v___x_7142_; 
v_k_7117_ = lean_ctor_get(v_x_7116_, 1);
v_v_7118_ = lean_ctor_get(v_x_7116_, 2);
v_l_7119_ = lean_ctor_get(v_x_7116_, 3);
v_r_7120_ = lean_ctor_get(v_x_7116_, 4);
v___x_7121_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7114_, v_init_7115_, v_l_7119_);
v_a_7122_ = lean_ctor_get(v___x_7121_, 0);
lean_inc(v_a_7122_);
lean_dec_ref(v___x_7121_);
v_fst_7123_ = lean_ctor_get(v_v_7118_, 0);
v_snd_7124_ = lean_ctor_get(v_v_7118_, 1);
v_index_7141_ = lean_ctor_get(v_snd_7124_, 1);
v___x_7142_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_7141_, v_requestedMod_7114_);
if (lean_obj_tag(v___x_7142_) == 1)
{
lean_object* v_val_7143_; lean_object* v___x_7144_; 
v_val_7143_ = lean_ctor_get(v___x_7142_, 0);
lean_inc(v_val_7143_);
lean_dec_ref_known(v___x_7142_, 1);
v___x_7144_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_7143_);
lean_dec(v_val_7143_);
if (lean_obj_tag(v___x_7144_) == 0)
{
lean_object* v___x_7145_; lean_object* v___x_7146_; 
v___x_7145_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_7146_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_7145_);
v___y_7126_ = v___x_7146_;
goto v___jp_7125_;
}
else
{
lean_object* v_val_7147_; 
v_val_7147_ = lean_ctor_get(v___x_7144_, 0);
lean_inc(v_val_7147_);
lean_dec_ref_known(v___x_7144_, 1);
v___y_7126_ = v_val_7147_;
goto v___jp_7125_;
}
}
else
{
lean_dec(v___x_7142_);
v_init_7115_ = v_a_7122_;
v_x_7116_ = v_r_7120_;
goto _start;
}
v___jp_7125_:
{
uint8_t v_isAll_7127_; uint8_t v_isPrivate_7128_; uint8_t v_metaKind_7129_; lean_object* v___x_7131_; uint8_t v_isShared_7132_; uint8_t v_isSharedCheck_7138_; 
v_isAll_7127_ = lean_ctor_get_uint8(v___y_7126_, sizeof(void*)*2);
v_isPrivate_7128_ = lean_ctor_get_uint8(v___y_7126_, sizeof(void*)*2 + 1);
v_metaKind_7129_ = lean_ctor_get_uint8(v___y_7126_, sizeof(void*)*2 + 2);
v_isSharedCheck_7138_ = !lean_is_exclusive(v___y_7126_);
if (v_isSharedCheck_7138_ == 0)
{
lean_object* v_unused_7139_; lean_object* v_unused_7140_; 
v_unused_7139_ = lean_ctor_get(v___y_7126_, 1);
lean_dec(v_unused_7139_);
v_unused_7140_ = lean_ctor_get(v___y_7126_, 0);
lean_dec(v_unused_7140_);
v___x_7131_ = v___y_7126_;
v_isShared_7132_ = v_isSharedCheck_7138_;
goto v_resetjp_7130_;
}
else
{
lean_dec(v___y_7126_);
v___x_7131_ = lean_box(0);
v_isShared_7132_ = v_isSharedCheck_7138_;
goto v_resetjp_7130_;
}
v_resetjp_7130_:
{
lean_object* v___x_7134_; 
lean_inc(v_fst_7123_);
lean_inc(v_k_7117_);
if (v_isShared_7132_ == 0)
{
lean_ctor_set(v___x_7131_, 1, v_fst_7123_);
lean_ctor_set(v___x_7131_, 0, v_k_7117_);
v___x_7134_ = v___x_7131_;
goto v_reusejp_7133_;
}
else
{
lean_object* v_reuseFailAlloc_7137_; 
v_reuseFailAlloc_7137_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_7137_, 0, v_k_7117_);
lean_ctor_set(v_reuseFailAlloc_7137_, 1, v_fst_7123_);
lean_ctor_set_uint8(v_reuseFailAlloc_7137_, sizeof(void*)*2, v_isAll_7127_);
lean_ctor_set_uint8(v_reuseFailAlloc_7137_, sizeof(void*)*2 + 1, v_isPrivate_7128_);
lean_ctor_set_uint8(v_reuseFailAlloc_7137_, sizeof(void*)*2 + 2, v_metaKind_7129_);
v___x_7134_ = v_reuseFailAlloc_7137_;
goto v_reusejp_7133_;
}
v_reusejp_7133_:
{
lean_object* v___x_7135_; 
v___x_7135_ = lean_array_push(v_a_7122_, v___x_7134_);
v_init_7115_ = v___x_7135_;
v_x_7116_ = v_r_7120_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_7149_; 
v___x_7149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7149_, 0, v_init_7115_);
return v___x_7149_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_7150_, lean_object* v_init_7151_, lean_object* v_x_7152_){
_start:
{
lean_object* v_res_7153_; 
v_res_7153_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7150_, v_init_7151_, v_x_7152_);
lean_dec(v_x_7152_);
lean_dec(v_requestedMod_7150_);
return v_res_7153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_7154_, lean_object* v_requestedMod_7155_){
_start:
{
lean_object* v_result_7156_; lean_object* v___x_7157_; lean_object* v___x_7158_; lean_object* v_a_7159_; 
v_result_7156_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_7157_ = l_Lean_Server_References_allDirectImports(v_self_7154_);
v___x_7158_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7155_, v_result_7156_, v___x_7157_);
lean_dec(v___x_7157_);
v_a_7159_ = lean_ctor_get(v___x_7158_, 0);
lean_inc(v_a_7159_);
lean_dec_ref(v___x_7158_);
return v_a_7159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_7160_, lean_object* v_requestedMod_7161_){
_start:
{
lean_object* v_res_7162_; 
v_res_7162_ = l_Lean_Server_References_importedBy(v_self_7160_, v_requestedMod_7161_);
lean_dec(v_requestedMod_7161_);
return v_res_7162_;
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
