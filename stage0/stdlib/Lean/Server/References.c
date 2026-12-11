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
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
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
if (lean_obj_tag(v_r_104_) == 0)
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
if (lean_obj_tag(v___y_381_) == 0)
{
lean_dec(v___y_382_);
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
else
{
if (lean_obj_tag(v___y_382_) == 0)
{
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
else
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
if (lean_obj_tag(v___y_460_) == 0)
{
lean_dec(v___y_461_);
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
else
{
if (lean_obj_tag(v___y_461_) == 0)
{
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
else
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
if (lean_obj_tag(v_definition_x3f_970_) == 0)
{
goto v___jp_972_;
}
else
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
if (lean_obj_tag(v___x_1052_) == 0)
{
lean_object* v___x_1053_; 
v___x_1053_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v_init_1039_ = v___x_1053_;
v_x_1040_ = v_r_1047_;
goto _start;
}
else
{
lean_object* v_val_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1064_; 
v_val_1055_ = lean_ctor_get(v___x_1052_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1052_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1057_ = v___x_1052_;
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_val_1055_);
lean_dec(v___x_1052_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1059_ = l_Lean_Lsp_RefInfo_Location_range(v_val_1055_);
lean_dec(v_val_1055_);
if (v_isShared_1058_ == 0)
{
lean_ctor_set(v___x_1057_, 0, v___x_1059_);
v___x_1061_ = v___x_1057_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
lean_ctor_set(v___x_1062_, 1, v___x_1051_);
v_d_1042_ = v___x_1062_;
goto v___jp_1041_;
}
}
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
lean_object* v_j_1427_; 
if (lean_obj_tag(v_x_1425_) == 0)
{
lean_object* v___x_1446_; 
v___x_1446_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9___closed__0));
return v___x_1446_;
}
else
{
v_j_1427_ = v_x_1425_;
goto v___jp_1426_;
}
v___jp_1426_:
{
lean_object* v___x_1428_; 
v___x_1428_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8(v_j_1427_);
if (lean_obj_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1436_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1431_ = v___x_1428_;
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1428_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1434_; 
if (v_isShared_1432_ == 0)
{
v___x_1434_ = v___x_1431_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_a_1429_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1445_; 
v_a_1437_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1439_ = v___x_1428_;
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1428_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1441_; lean_object* v___x_1443_; 
v___x_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1441_, 0, v_a_1437_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set(v___x_1439_, 0, v___x_1441_);
v___x_1443_ = v___x_1439_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(lean_object* v_j_1447_, lean_object* v_k_1448_){
_start:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; 
v___x_1449_ = l_Lean_Json_getObjValD(v_j_1447_, v_k_1448_);
v___x_1450_ = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6_spec__9(v___x_1449_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6___boxed(lean_object* v_j_1451_, lean_object* v_k_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v_j_1451_, v_k_1452_);
lean_dec_ref(v_k_1452_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(lean_object* v_upperBound_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_b_1459_){
_start:
{
uint8_t v___x_1460_; 
v___x_1460_ = lean_nat_dec_lt(v_a_1458_, v_upperBound_1456_);
if (v___x_1460_ == 0)
{
lean_object* v___x_1461_; 
lean_dec(v_a_1458_);
v___x_1461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1461_, 0, v_b_1459_);
return v___x_1461_;
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1462_ = lean_unsigned_to_nat(2u);
v___x_1463_ = lean_nat_mul(v___x_1462_, v_a_1458_);
v___x_1464_ = lean_array_fget_borrowed(v_a_1457_, v___x_1463_);
lean_inc(v___x_1464_);
v___x_1465_ = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1464_);
if (lean_obj_tag(v___x_1465_) == 0)
{
lean_object* v_a_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1473_; 
lean_dec(v___x_1463_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1466_ = lean_ctor_get(v___x_1465_, 0);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1468_ = v___x_1465_;
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_a_1466_);
lean_dec(v___x_1465_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v_a_1466_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
else
{
lean_object* v_a_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v_definition_x3f_1479_; lean_object* v_a_1508_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v_a_1474_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_a_1474_);
lean_dec_ref_known(v___x_1465_, 1);
v___x_1475_ = lean_unsigned_to_nat(1u);
v___x_1476_ = lean_nat_add(v___x_1463_, v___x_1475_);
lean_dec(v___x_1463_);
v___x_1477_ = lean_array_fget_borrowed(v_a_1457_, v___x_1476_);
lean_dec(v___x_1476_);
v___x_1510_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
lean_inc(v___x_1477_);
v___x_1511_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__6(v___x_1477_, v___x_1510_);
if (lean_obj_tag(v___x_1511_) == 0)
{
lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1519_; 
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1512_ = lean_ctor_get(v___x_1511_, 0);
v_isSharedCheck_1519_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1519_ == 0)
{
v___x_1514_ = v___x_1511_;
v_isShared_1515_ = v_isSharedCheck_1519_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1519_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v___x_1517_; 
if (v_isShared_1515_ == 0)
{
v___x_1517_ = v___x_1514_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v_a_1512_);
v___x_1517_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
return v___x_1517_;
}
}
}
else
{
lean_object* v_a_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1600_; 
v_a_1520_ = lean_ctor_get(v___x_1511_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1522_ = v___x_1511_;
v_isShared_1523_ = v_isSharedCheck_1600_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_a_1520_);
lean_dec(v___x_1511_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1600_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
if (lean_obj_tag(v_a_1520_) == 0)
{
lean_object* v___x_1524_; 
lean_del_object(v___x_1522_);
v___x_1524_ = lean_box(0);
v_definition_x3f_1479_ = v___x_1524_;
goto v___jp_1478_;
}
else
{
lean_object* v_val_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; uint8_t v___x_1591_; 
v_val_1525_ = lean_ctor_get(v_a_1520_, 0);
lean_inc(v_val_1525_);
lean_dec_ref_known(v_a_1520_, 1);
v___x_1526_ = lean_unsigned_to_nat(0u);
v___x_1527_ = lean_array_get_size(v_val_1525_);
v___x_1528_ = lean_unsigned_to_nat(4u);
v___x_1591_ = lean_nat_dec_eq(v___x_1527_, v___x_1528_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; uint8_t v___x_1593_; 
v___x_1592_ = lean_unsigned_to_nat(5u);
v___x_1593_ = lean_nat_dec_eq(v___x_1527_, v___x_1592_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1598_; 
lean_dec(v_val_1525_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v___x_1594_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__1));
v___x_1595_ = l_Nat_reprFast(v___x_1527_);
v___x_1596_ = lean_string_append(v___x_1594_, v___x_1595_);
lean_dec_ref(v___x_1595_);
if (v_isShared_1523_ == 0)
{
lean_ctor_set_tag(v___x_1522_, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1596_);
v___x_1598_ = v___x_1522_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1596_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
else
{
lean_del_object(v___x_1522_);
goto v___jp_1529_;
}
}
else
{
lean_del_object(v___x_1522_);
goto v___jp_1529_;
}
v___jp_1529_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = lean_array_fget_borrowed(v_val_1525_, v___x_1526_);
lean_inc(v___x_1530_);
v___x_1531_ = l_Lean_Json_getNat_x3f(v___x_1530_);
if (lean_obj_tag(v___x_1531_) == 0)
{
lean_object* v_a_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1539_; 
lean_dec(v_val_1525_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
v_isSharedCheck_1539_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1539_ == 0)
{
v___x_1534_ = v___x_1531_;
v_isShared_1535_ = v_isSharedCheck_1539_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_a_1532_);
lean_dec(v___x_1531_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1539_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1537_; 
if (v_isShared_1535_ == 0)
{
v___x_1537_ = v___x_1534_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_a_1532_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
}
else
{
lean_object* v_a_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v_a_1540_ = lean_ctor_get(v___x_1531_, 0);
lean_inc(v_a_1540_);
lean_dec_ref_known(v___x_1531_, 1);
v___x_1541_ = lean_array_fget_borrowed(v_val_1525_, v___x_1475_);
lean_inc(v___x_1541_);
v___x_1542_ = l_Lean_Json_getNat_x3f(v___x_1541_);
if (lean_obj_tag(v___x_1542_) == 0)
{
lean_object* v_a_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1550_; 
lean_dec(v_a_1540_);
lean_dec(v_val_1525_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1543_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1545_ = v___x_1542_;
v_isShared_1546_ = v_isSharedCheck_1550_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_a_1543_);
lean_dec(v___x_1542_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1550_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1548_; 
if (v_isShared_1546_ == 0)
{
v___x_1548_ = v___x_1545_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_a_1543_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
else
{
lean_object* v_a_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v_a_1551_ = lean_ctor_get(v___x_1542_, 0);
lean_inc(v_a_1551_);
lean_dec_ref_known(v___x_1542_, 1);
v___x_1552_ = lean_array_fget_borrowed(v_val_1525_, v___x_1462_);
lean_inc(v___x_1552_);
v___x_1553_ = l_Lean_Json_getNat_x3f(v___x_1552_);
if (lean_obj_tag(v___x_1553_) == 0)
{
lean_object* v_a_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1561_; 
lean_dec(v_a_1551_);
lean_dec(v_a_1540_);
lean_dec(v_val_1525_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1554_ = lean_ctor_get(v___x_1553_, 0);
v_isSharedCheck_1561_ = !lean_is_exclusive(v___x_1553_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1556_ = v___x_1553_;
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_a_1554_);
lean_dec(v___x_1553_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1559_; 
if (v_isShared_1557_ == 0)
{
v___x_1559_ = v___x_1556_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_a_1554_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
}
else
{
lean_object* v_a_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v_a_1562_ = lean_ctor_get(v___x_1553_, 0);
lean_inc(v_a_1562_);
lean_dec_ref_known(v___x_1553_, 1);
v___x_1563_ = lean_unsigned_to_nat(3u);
v___x_1564_ = lean_array_fget_borrowed(v_val_1525_, v___x_1563_);
lean_inc(v___x_1564_);
v___x_1565_ = l_Lean_Json_getNat_x3f(v___x_1564_);
if (lean_obj_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1573_; 
lean_dec(v_a_1562_);
lean_dec(v_a_1551_);
lean_dec(v_a_1540_);
lean_dec(v_val_1525_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1568_ = v___x_1565_;
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v___x_1565_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1571_; 
if (v_isShared_1569_ == 0)
{
v___x_1571_ = v___x_1568_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_a_1566_);
v___x_1571_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
return v___x_1571_;
}
}
}
else
{
lean_object* v_a_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v_a_1574_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v___x_1565_, 1);
v___x_1575_ = lean_unsigned_to_nat(5u);
v___x_1576_ = lean_nat_dec_eq(v___x_1527_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
lean_dec(v_val_1525_);
v___x_1577_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5___closed__0));
v___x_1578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1578_, 0, v_a_1540_);
lean_ctor_set(v___x_1578_, 1, v_a_1551_);
lean_ctor_set(v___x_1578_, 2, v_a_1562_);
lean_ctor_set(v___x_1578_, 3, v_a_1574_);
lean_ctor_set(v___x_1578_, 4, v___x_1577_);
v_a_1508_ = v___x_1578_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1579_ = lean_array_fget(v_val_1525_, v___x_1528_);
lean_dec(v_val_1525_);
v___x_1580_ = l_Lean_Json_getStr_x3f(v___x_1579_);
if (lean_obj_tag(v___x_1580_) == 0)
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1588_; 
lean_dec(v_a_1574_);
lean_dec(v_a_1562_);
lean_dec(v_a_1551_);
lean_dec(v_a_1540_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1581_ = lean_ctor_get(v___x_1580_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1583_ = v___x_1580_;
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1580_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1581_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1590_; 
v_a_1589_ = lean_ctor_get(v___x_1580_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v___x_1580_, 1);
v___x_1590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1590_, 0, v_a_1540_);
lean_ctor_set(v___x_1590_, 1, v_a_1551_);
lean_ctor_set(v___x_1590_, 2, v_a_1562_);
lean_ctor_set(v___x_1590_, 3, v_a_1574_);
lean_ctor_set(v___x_1590_, 4, v_a_1589_);
v_a_1508_ = v___x_1590_;
goto v___jp_1507_;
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
v___jp_1478_:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
lean_inc(v___x_1477_);
v___x_1481_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4(v___x_1477_, v___x_1480_);
if (lean_obj_tag(v___x_1481_) == 0)
{
lean_object* v_a_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1489_; 
lean_dec(v_definition_x3f_1479_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1482_ = lean_ctor_get(v___x_1481_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1481_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1484_ = v___x_1481_;
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_a_1482_);
lean_dec(v___x_1481_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
if (v_isShared_1485_ == 0)
{
v___x_1487_ = v___x_1484_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1482_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
else
{
lean_object* v_a_1490_; size_t v_sz_1491_; size_t v___x_1492_; lean_object* v___x_1493_; 
v_a_1490_ = lean_ctor_get(v___x_1481_, 0);
lean_inc(v_a_1490_);
lean_dec_ref_known(v___x_1481_, 1);
v_sz_1491_ = lean_array_size(v_a_1490_);
v___x_1492_ = ((size_t)0ULL);
v___x_1493_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__5(v_sz_1491_, v___x_1492_, v_a_1490_);
if (lean_obj_tag(v___x_1493_) == 0)
{
lean_object* v_a_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1501_; 
lean_dec(v_definition_x3f_1479_);
lean_dec(v_a_1474_);
lean_dec(v_b_1459_);
lean_dec(v_a_1458_);
v_a_1494_ = lean_ctor_get(v___x_1493_, 0);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1496_ = v___x_1493_;
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_a_1494_);
lean_dec(v___x_1493_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1499_; 
if (v_isShared_1497_ == 0)
{
v___x_1499_ = v___x_1496_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_a_1494_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
}
}
}
else
{
lean_object* v_a_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v_a_1502_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_a_1502_);
lean_dec_ref_known(v___x_1493_, 1);
v___x_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1503_, 0, v_definition_x3f_1479_);
lean_ctor_set(v___x_1503_, 1, v_a_1502_);
v___x_1504_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_a_1474_, v___x_1503_, v_b_1459_);
v___x_1505_ = lean_nat_add(v_a_1458_, v___x_1475_);
lean_dec(v_a_1458_);
v_a_1458_ = v___x_1505_;
v_b_1459_ = v___x_1504_;
goto _start;
}
}
}
v___jp_1507_:
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_a_1508_);
v_definition_x3f_1479_ = v___x_1509_;
goto v___jp_1478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___boxed(lean_object* v_upperBound_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_b_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1601_, v_a_1602_, v_a_1603_, v_b_1604_);
lean_dec_ref(v_a_1602_);
lean_dec(v_upperBound_1601_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object* v_j_1609_, lean_object* v_k_1610_){
_start:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1611_ = l_Lean_Json_getObjValD(v_j_1609_, v_k_1610_);
v___x_1612_ = l_Lean_Json_getArr_x3f(v___x_1611_);
if (lean_obj_tag(v___x_1612_) == 0)
{
lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1620_; 
v_a_1613_ = lean_ctor_get(v___x_1612_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1615_ = v___x_1612_;
v_isShared_1616_ = v_isSharedCheck_1620_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_dec(v___x_1612_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1620_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1618_; 
if (v_isShared_1616_ == 0)
{
v___x_1618_ = v___x_1615_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_a_1613_);
v___x_1618_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
return v___x_1618_;
}
}
}
else
{
lean_object* v_a_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v_a_1621_ = lean_ctor_get(v___x_1612_, 0);
lean_inc(v_a_1621_);
lean_dec_ref_known(v___x_1612_, 1);
v___x_1622_ = lean_array_get_size(v_a_1621_);
v___x_1623_ = lean_unsigned_to_nat(2u);
v___x_1624_ = lean_nat_mod(v___x_1622_, v___x_1623_);
v___x_1625_ = lean_unsigned_to_nat(0u);
v___x_1626_ = lean_nat_dec_eq(v___x_1624_, v___x_1625_);
lean_dec(v___x_1624_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; 
lean_dec(v_a_1621_);
v___x_1627_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___closed__1));
return v___x_1627_;
}
else
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1628_ = lean_box(1);
v___x_1629_ = lean_unsigned_to_nat(1u);
v___x_1630_ = lean_nat_shiftr(v___x_1622_, v___x_1629_);
v___x_1631_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v___x_1630_, v_a_1621_, v___x_1625_, v___x_1628_);
lean_dec(v_a_1621_);
lean_dec(v___x_1630_);
return v___x_1631_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object* v_j_1632_, lean_object* v_k_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_j_1632_, v_k_1633_);
lean_dec_ref(v_k_1633_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(size_t v_sz_1638_, size_t v_i_1639_, lean_object* v_bs_1640_){
_start:
{
uint8_t v___x_1643_; 
v___x_1643_ = lean_usize_dec_lt(v_i_1639_, v_sz_1638_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1644_, 0, v_bs_1640_);
return v___x_1644_;
}
else
{
lean_object* v_v_1645_; 
v_v_1645_ = lean_array_uget_borrowed(v_bs_1640_, v_i_1639_);
if (lean_obj_tag(v_v_1645_) == 4)
{
lean_object* v_elems_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; 
v_elems_1646_ = lean_ctor_get(v_v_1645_, 0);
v___x_1647_ = lean_array_get_size(v_elems_1646_);
v___x_1648_ = lean_unsigned_to_nat(4u);
v___x_1649_ = lean_nat_dec_eq(v___x_1647_, v___x_1648_);
if (v___x_1649_ == 0)
{
lean_dec_ref(v_bs_1640_);
goto v___jp_1641_;
}
else
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1650_ = lean_unsigned_to_nat(0u);
v___x_1651_ = lean_array_fget_borrowed(v_elems_1646_, v___x_1650_);
lean_inc(v___x_1651_);
v___x_1652_ = l_Lean_Json_getStr_x3f(v___x_1651_);
if (lean_obj_tag(v___x_1652_) == 0)
{
lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1660_; 
lean_dec_ref(v_bs_1640_);
v_a_1653_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1655_ = v___x_1652_;
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_dec(v___x_1652_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1656_ == 0)
{
v___x_1658_ = v___x_1655_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_a_1653_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
else
{
lean_object* v_a_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v_a_1661_ = lean_ctor_get(v___x_1652_, 0);
lean_inc(v_a_1661_);
lean_dec_ref_known(v___x_1652_, 1);
v___x_1662_ = lean_unsigned_to_nat(1u);
v___x_1663_ = lean_array_fget_borrowed(v_elems_1646_, v___x_1662_);
v___x_1664_ = l_Lean_Json_getBool_x3f(v___x_1663_);
if (lean_obj_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
lean_dec(v_a_1661_);
lean_dec_ref(v_bs_1640_);
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1664_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1667_ = v___x_1664_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_a_1665_);
lean_dec(v___x_1664_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_a_1665_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
else
{
lean_object* v_a_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v_a_1673_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1664_, 1);
v___x_1674_ = lean_unsigned_to_nat(2u);
v___x_1675_ = lean_array_fget_borrowed(v_elems_1646_, v___x_1674_);
v___x_1676_ = l_Lean_Json_getBool_x3f(v___x_1675_);
if (lean_obj_tag(v___x_1676_) == 0)
{
lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1684_; 
lean_dec(v_a_1673_);
lean_dec(v_a_1661_);
lean_dec_ref(v_bs_1640_);
v_a_1677_ = lean_ctor_get(v___x_1676_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v___x_1676_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1679_ = v___x_1676_;
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_dec(v___x_1676_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1682_; 
if (v_isShared_1680_ == 0)
{
v___x_1682_ = v___x_1679_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_a_1677_);
v___x_1682_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
return v___x_1682_;
}
}
}
else
{
lean_object* v_a_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v_a_1685_ = lean_ctor_get(v___x_1676_, 0);
lean_inc(v_a_1685_);
lean_dec_ref_known(v___x_1676_, 1);
v___x_1686_ = lean_unsigned_to_nat(3u);
v___x_1687_ = lean_array_fget_borrowed(v_elems_1646_, v___x_1686_);
v___x_1688_ = l_Lean_Json_getBool_x3f(v___x_1687_);
if (lean_obj_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1696_; 
lean_dec(v_a_1685_);
lean_dec(v_a_1673_);
lean_dec(v_a_1661_);
lean_dec_ref(v_bs_1640_);
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1691_ = v___x_1688_;
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___x_1688_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1694_; 
if (v_isShared_1692_ == 0)
{
v___x_1694_ = v___x_1691_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_a_1689_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
else
{
lean_object* v_a_1697_; lean_object* v_bs_x27_1698_; lean_object* v___x_1699_; uint8_t v___x_1700_; uint8_t v___x_1701_; uint8_t v___x_1702_; size_t v___x_1703_; size_t v___x_1704_; lean_object* v___x_1705_; 
v_a_1697_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1697_);
lean_dec_ref_known(v___x_1688_, 1);
v_bs_x27_1698_ = lean_array_uset(v_bs_1640_, v_i_1639_, v___x_1650_);
v___x_1699_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1699_, 0, v_a_1661_);
v___x_1700_ = lean_unbox(v_a_1673_);
lean_dec(v_a_1673_);
lean_ctor_set_uint8(v___x_1699_, sizeof(void*)*1, v___x_1700_);
v___x_1701_ = lean_unbox(v_a_1685_);
lean_dec(v_a_1685_);
lean_ctor_set_uint8(v___x_1699_, sizeof(void*)*1 + 1, v___x_1701_);
v___x_1702_ = lean_unbox(v_a_1697_);
lean_dec(v_a_1697_);
lean_ctor_set_uint8(v___x_1699_, sizeof(void*)*1 + 2, v___x_1702_);
v___x_1703_ = ((size_t)1ULL);
v___x_1704_ = lean_usize_add(v_i_1639_, v___x_1703_);
v___x_1705_ = lean_array_uset(v_bs_x27_1698_, v_i_1639_, v___x_1699_);
v_i_1639_ = v___x_1704_;
v_bs_1640_ = v___x_1705_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_1640_);
goto v___jp_1641_;
}
}
v___jp_1641_:
{
lean_object* v___x_1642_; 
v___x_1642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___closed__1));
return v___x_1642_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1707_, lean_object* v_i_1708_, lean_object* v_bs_1709_){
_start:
{
size_t v_sz_boxed_1710_; size_t v_i_boxed_1711_; lean_object* v_res_1712_; 
v_sz_boxed_1710_ = lean_unbox_usize(v_sz_1707_);
lean_dec(v_sz_1707_);
v_i_boxed_1711_ = lean_unbox_usize(v_i_1708_);
lean_dec(v_i_1708_);
v_res_1712_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_1710_, v_i_boxed_1711_, v_bs_1709_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(lean_object* v_x_1713_){
_start:
{
if (lean_obj_tag(v_x_1713_) == 4)
{
lean_object* v_elems_1714_; size_t v_sz_1715_; size_t v___x_1716_; lean_object* v___x_1717_; 
v_elems_1714_ = lean_ctor_get(v_x_1713_, 0);
lean_inc_ref(v_elems_1714_);
lean_dec_ref_known(v_x_1713_, 1);
v_sz_1715_ = lean_array_size(v_elems_1714_);
v___x_1716_ = ((size_t)0ULL);
v___x_1717_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2_spec__3(v_sz_1715_, v___x_1716_, v_elems_1714_);
return v___x_1717_;
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1718_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__0));
v___x_1719_ = lean_unsigned_to_nat(80u);
v___x_1720_ = l_Lean_Json_pretty(v_x_1713_, v___x_1719_);
v___x_1721_ = lean_string_append(v___x_1718_, v___x_1720_);
lean_dec_ref(v___x_1720_);
v___x_1722_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__4_spec__6_spec__8___closed__1));
v___x_1723_ = lean_string_append(v___x_1721_, v___x_1722_);
v___x_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
return v___x_1724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object* v_j_1725_, lean_object* v_k_1726_){
_start:
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1727_ = l_Lean_Json_getObjValD(v_j_1725_, v_k_1726_);
v___x_1728_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__2(v___x_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object* v_j_1729_, lean_object* v_k_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_j_1729_, v_k_1730_);
lean_dec_ref(v_k_1730_);
return v_res_1731_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1740_ = 1;
v___x_1741_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__4));
v___x_1742_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1741_, v___x_1740_);
return v___x_1742_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__6));
v___x_1745_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__5, &l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5);
v___x_1746_ = lean_string_append(v___x_1745_, v___x_1744_);
return v___x_1746_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1749_ = 1;
v___x_1750_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__8));
v___x_1751_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1750_, v___x_1749_);
return v___x_1751_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1752_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__9, &l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9);
v___x_1753_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1754_ = lean_string_append(v___x_1753_, v___x_1752_);
return v___x_1754_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1756_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1757_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__10, &l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10);
v___x_1758_ = lean_string_append(v___x_1757_, v___x_1756_);
return v___x_1758_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1762_ = 1;
v___x_1763_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__14));
v___x_1764_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1763_, v___x_1762_);
return v___x_1764_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1765_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__15, &l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15);
v___x_1766_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1767_ = lean_string_append(v___x_1766_, v___x_1765_);
return v___x_1767_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
v___x_1768_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1769_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__16, &l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16);
v___x_1770_ = lean_string_append(v___x_1769_, v___x_1768_);
return v___x_1770_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1774_ = 1;
v___x_1775_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__19));
v___x_1776_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1775_, v___x_1774_);
return v___x_1776_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1777_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__20, &l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20);
v___x_1778_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1779_ = lean_string_append(v___x_1778_, v___x_1777_);
return v___x_1779_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v___x_1780_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1781_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__21, &l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21);
v___x_1782_ = lean_string_append(v___x_1781_, v___x_1780_);
return v___x_1782_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1786_ = 1;
v___x_1787_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__24));
v___x_1788_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1787_, v___x_1786_);
return v___x_1788_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1789_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__25, &l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25);
v___x_1790_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1791_ = lean_string_append(v___x_1790_, v___x_1789_);
return v___x_1791_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1792_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1793_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__26, &l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26);
v___x_1794_ = lean_string_append(v___x_1793_, v___x_1792_);
return v___x_1794_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30(void){
_start:
{
uint8_t v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1798_ = 1;
v___x_1799_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__29));
v___x_1800_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1799_, v___x_1798_);
return v___x_1800_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1801_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__30, &l_Lean_Server_instFromJsonIlean_fromJson___closed__30_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__30);
v___x_1802_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1803_ = lean_string_append(v___x_1802_, v___x_1801_);
return v___x_1803_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32(void){
_start:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1804_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1805_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__31, &l_Lean_Server_instFromJsonIlean_fromJson___closed__31_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__31);
v___x_1806_ = lean_string_append(v___x_1805_, v___x_1804_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object* v_json_1807_){
_start:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1808_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
lean_inc(v_json_1807_);
v___x_1809_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_json_1807_, v___x_1808_);
if (lean_obj_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1819_; 
lean_dec(v_json_1807_);
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1812_ = v___x_1809_;
v_isShared_1813_ = v_isSharedCheck_1819_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_a_1810_);
lean_dec(v___x_1809_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1819_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1817_; 
v___x_1814_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__12, &l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12);
v___x_1815_ = lean_string_append(v___x_1814_, v_a_1810_);
lean_dec(v_a_1810_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 0, v___x_1815_);
v___x_1817_ = v___x_1812_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v___x_1815_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v_a_1820_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1820_);
lean_dec_ref_known(v___x_1809_, 1);
v___x_1821_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
lean_inc(v_json_1807_);
v___x_1822_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_json_1807_, v___x_1821_);
if (lean_obj_tag(v___x_1822_) == 0)
{
lean_object* v_a_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1832_; 
lean_dec(v_a_1820_);
lean_dec(v_json_1807_);
v_a_1823_ = lean_ctor_get(v___x_1822_, 0);
v_isSharedCheck_1832_ = !lean_is_exclusive(v___x_1822_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1825_ = v___x_1822_;
v_isShared_1826_ = v_isSharedCheck_1832_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_a_1823_);
lean_dec(v___x_1822_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1832_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1830_; 
v___x_1827_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__17, &l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17);
v___x_1828_ = lean_string_append(v___x_1827_, v_a_1823_);
lean_dec(v_a_1823_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 0, v___x_1828_);
v___x_1830_ = v___x_1825_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v___x_1828_);
v___x_1830_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
return v___x_1830_;
}
}
}
else
{
lean_object* v_a_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v_a_1833_ = lean_ctor_get(v___x_1822_, 0);
lean_inc(v_a_1833_);
lean_dec_ref_known(v___x_1822_, 1);
v___x_1834_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
lean_inc(v_json_1807_);
v___x_1835_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_json_1807_, v___x_1834_);
if (lean_obj_tag(v___x_1835_) == 0)
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1845_; 
lean_dec(v_a_1833_);
lean_dec(v_a_1820_);
lean_dec(v_json_1807_);
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1845_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1845_ == 0)
{
v___x_1838_ = v___x_1835_;
v_isShared_1839_ = v_isSharedCheck_1845_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1835_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1845_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1843_; 
v___x_1840_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__22, &l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22);
v___x_1841_ = lean_string_append(v___x_1840_, v_a_1836_);
lean_dec(v_a_1836_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 0, v___x_1841_);
v___x_1843_ = v___x_1838_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1841_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
return v___x_1843_;
}
}
}
else
{
lean_object* v_a_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v_a_1846_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1835_, 1);
v___x_1847_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
lean_inc(v_json_1807_);
v___x_1848_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_json_1807_, v___x_1847_);
if (lean_obj_tag(v___x_1848_) == 0)
{
lean_object* v_a_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1858_; 
lean_dec(v_a_1846_);
lean_dec(v_a_1833_);
lean_dec(v_a_1820_);
lean_dec(v_json_1807_);
v_a_1849_ = lean_ctor_get(v___x_1848_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1848_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1851_ = v___x_1848_;
v_isShared_1852_ = v_isSharedCheck_1858_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_a_1849_);
lean_dec(v___x_1848_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1858_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1856_; 
v___x_1853_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__27, &l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27);
v___x_1854_ = lean_string_append(v___x_1853_, v_a_1849_);
lean_dec(v_a_1849_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 0, v___x_1854_);
v___x_1856_ = v___x_1851_;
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
lean_object* v_a_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v_a_1859_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1848_, 1);
v___x_1860_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
v___x_1861_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__4(v_json_1807_, v___x_1860_);
if (lean_obj_tag(v___x_1861_) == 0)
{
lean_object* v_a_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1871_; 
lean_dec(v_a_1859_);
lean_dec(v_a_1846_);
lean_dec(v_a_1833_);
lean_dec(v_a_1820_);
v_a_1862_ = lean_ctor_get(v___x_1861_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1861_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1864_ = v___x_1861_;
v_isShared_1865_ = v_isSharedCheck_1871_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_a_1862_);
lean_dec(v___x_1861_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1871_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
v___x_1866_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__32, &l_Lean_Server_instFromJsonIlean_fromJson___closed__32_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__32);
v___x_1867_ = lean_string_append(v___x_1866_, v_a_1862_);
lean_dec(v_a_1862_);
if (v_isShared_1865_ == 0)
{
lean_ctor_set(v___x_1864_, 0, v___x_1867_);
v___x_1869_ = v___x_1864_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
else
{
lean_object* v_a_1872_; lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1880_; 
v_a_1872_ = lean_ctor_get(v___x_1861_, 0);
v_isSharedCheck_1880_ = !lean_is_exclusive(v___x_1861_);
if (v_isSharedCheck_1880_ == 0)
{
v___x_1874_ = v___x_1861_;
v_isShared_1875_ = v_isSharedCheck_1880_;
goto v_resetjp_1873_;
}
else
{
lean_inc(v_a_1872_);
lean_dec(v___x_1861_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1880_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___x_1876_; lean_object* v___x_1878_; 
v___x_1876_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1876_, 0, v_a_1820_);
lean_ctor_set(v___x_1876_, 1, v_a_1833_);
lean_ctor_set(v___x_1876_, 2, v_a_1846_);
lean_ctor_set(v___x_1876_, 3, v_a_1859_);
lean_ctor_set(v___x_1876_, 4, v_a_1872_);
if (v_isShared_1875_ == 0)
{
lean_ctor_set(v___x_1874_, 0, v___x_1876_);
v___x_1878_ = v___x_1874_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(lean_object* v_upperBound_1881_, lean_object* v_a_1882_, lean_object* v_inst_1883_, lean_object* v_R_1884_, lean_object* v_a_1885_, lean_object* v_b_1886_, lean_object* v_c_1887_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg(v_upperBound_1881_, v_a_1882_, v_a_1885_, v_b_1886_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___boxed(lean_object* v_upperBound_1889_, lean_object* v_a_1890_, lean_object* v_inst_1891_, lean_object* v_R_1892_, lean_object* v_a_1893_, lean_object* v_b_1894_, lean_object* v_c_1895_){
_start:
{
lean_object* v_res_1896_; 
v_res_1896_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7(v_upperBound_1889_, v_a_1890_, v_inst_1891_, v_R_1892_, v_a_1893_, v_b_1894_, v_c_1895_);
lean_dec_ref(v_a_1890_);
lean_dec(v_upperBound_1889_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(size_t v_sz_1899_, size_t v_i_1900_, lean_object* v_bs_1901_){
_start:
{
uint8_t v___x_1902_; 
v___x_1902_ = lean_usize_dec_lt(v_i_1900_, v_sz_1899_);
if (v___x_1902_ == 0)
{
return v_bs_1901_;
}
else
{
lean_object* v_v_1903_; lean_object* v_module_1904_; uint8_t v_isPrivate_1905_; uint8_t v_isAll_1906_; uint8_t v_isMeta_1907_; lean_object* v___x_1908_; lean_object* v_bs_x27_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; size_t v___x_1921_; size_t v___x_1922_; lean_object* v___x_1923_; 
v_v_1903_ = lean_array_uget_borrowed(v_bs_1901_, v_i_1900_);
v_module_1904_ = lean_ctor_get(v_v_1903_, 0);
lean_inc_ref(v_module_1904_);
v_isPrivate_1905_ = lean_ctor_get_uint8(v_v_1903_, sizeof(void*)*1);
v_isAll_1906_ = lean_ctor_get_uint8(v_v_1903_, sizeof(void*)*1 + 1);
v_isMeta_1907_ = lean_ctor_get_uint8(v_v_1903_, sizeof(void*)*1 + 2);
v___x_1908_ = lean_unsigned_to_nat(0u);
v_bs_x27_1909_ = lean_array_uset(v_bs_1901_, v_i_1900_, v___x_1908_);
v___x_1910_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1910_, 0, v_module_1904_);
v___x_1911_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1911_, 0, v_isPrivate_1905_);
v___x_1912_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1912_, 0, v_isAll_1906_);
v___x_1913_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1913_, 0, v_isMeta_1907_);
v___x_1914_ = lean_unsigned_to_nat(4u);
v___x_1915_ = lean_mk_empty_array_with_capacity(v___x_1914_);
v___x_1916_ = lean_array_push(v___x_1915_, v___x_1910_);
v___x_1917_ = lean_array_push(v___x_1916_, v___x_1911_);
v___x_1918_ = lean_array_push(v___x_1917_, v___x_1912_);
v___x_1919_ = lean_array_push(v___x_1918_, v___x_1913_);
v___x_1920_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
v___x_1921_ = ((size_t)1ULL);
v___x_1922_ = lean_usize_add(v_i_1900_, v___x_1921_);
v___x_1923_ = lean_array_uset(v_bs_x27_1909_, v_i_1900_, v___x_1920_);
v_i_1900_ = v___x_1922_;
v_bs_1901_ = v___x_1923_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6___boxed(lean_object* v_sz_1925_, lean_object* v_i_1926_, lean_object* v_bs_1927_){
_start:
{
size_t v_sz_boxed_1928_; size_t v_i_boxed_1929_; lean_object* v_res_1930_; 
v_sz_boxed_1928_ = lean_unbox_usize(v_sz_1925_);
lean_dec(v_sz_1925_);
v_i_boxed_1929_ = lean_unbox_usize(v_i_1926_);
lean_dec(v_i_1926_);
v_res_1930_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_boxed_1928_, v_i_boxed_1929_, v_bs_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(lean_object* v_a_1931_){
_start:
{
size_t v_sz_1932_; size_t v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v_sz_1932_ = lean_array_size(v_a_1931_);
v___x_1933_ = ((size_t)0ULL);
v___x_1934_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4_spec__6(v_sz_1932_, v___x_1933_, v_a_1931_);
v___x_1935_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(lean_object* v_a_1936_, lean_object* v_a_1937_){
_start:
{
if (lean_obj_tag(v_a_1936_) == 0)
{
lean_object* v___x_1938_; 
v___x_1938_ = l_List_reverse___redArg(v_a_1937_);
return v___x_1938_;
}
else
{
lean_object* v_head_1939_; lean_object* v_snd_1940_; lean_object* v_tail_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1993_; 
v_head_1939_ = lean_ctor_get(v_a_1936_, 0);
lean_inc(v_head_1939_);
v_snd_1940_ = lean_ctor_get(v_head_1939_, 1);
lean_inc(v_snd_1940_);
v_tail_1941_ = lean_ctor_get(v_a_1936_, 1);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_a_1936_);
if (v_isSharedCheck_1993_ == 0)
{
lean_object* v_unused_1994_; 
v_unused_1994_ = lean_ctor_get(v_a_1936_, 0);
lean_dec(v_unused_1994_);
v___x_1943_ = v_a_1936_;
v_isShared_1944_ = v_isSharedCheck_1993_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_tail_1941_);
lean_dec(v_a_1936_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1993_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v_fst_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1991_; 
v_fst_1945_ = lean_ctor_get(v_head_1939_, 0);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_head_1939_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; 
v_unused_1992_ = lean_ctor_get(v_head_1939_, 1);
lean_dec(v_unused_1992_);
v___x_1947_ = v_head_1939_;
v_isShared_1948_ = v_isSharedCheck_1991_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_fst_1945_);
lean_dec(v_head_1939_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1991_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v_rangeStartPosLine_1949_; lean_object* v_rangeStartPosCharacter_1950_; lean_object* v_rangeEndPosLine_1951_; lean_object* v_rangeEndPosCharacter_1952_; lean_object* v_selectionRangeStartPosLine_1953_; lean_object* v_selectionRangeStartPosCharacter_1954_; lean_object* v_selectionRangeEndPosLine_1955_; lean_object* v_selectionRangeEndPosCharacter_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1985_; 
v_rangeStartPosLine_1949_ = lean_ctor_get(v_snd_1940_, 0);
lean_inc(v_rangeStartPosLine_1949_);
v_rangeStartPosCharacter_1950_ = lean_ctor_get(v_snd_1940_, 1);
lean_inc(v_rangeStartPosCharacter_1950_);
v_rangeEndPosLine_1951_ = lean_ctor_get(v_snd_1940_, 2);
lean_inc(v_rangeEndPosLine_1951_);
v_rangeEndPosCharacter_1952_ = lean_ctor_get(v_snd_1940_, 3);
lean_inc(v_rangeEndPosCharacter_1952_);
v_selectionRangeStartPosLine_1953_ = lean_ctor_get(v_snd_1940_, 4);
lean_inc(v_selectionRangeStartPosLine_1953_);
v_selectionRangeStartPosCharacter_1954_ = lean_ctor_get(v_snd_1940_, 5);
lean_inc(v_selectionRangeStartPosCharacter_1954_);
v_selectionRangeEndPosLine_1955_ = lean_ctor_get(v_snd_1940_, 6);
lean_inc(v_selectionRangeEndPosLine_1955_);
v_selectionRangeEndPosCharacter_1956_ = lean_ctor_get(v_snd_1940_, 7);
lean_inc(v_selectionRangeEndPosCharacter_1956_);
lean_dec(v_snd_1940_);
v___x_1957_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_1949_);
v___x_1958_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
v___x_1959_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_1950_);
v___x_1960_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_1951_);
v___x_1962_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
v___x_1963_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_1952_);
v___x_1964_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
v___x_1965_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_1953_);
v___x_1966_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
v___x_1967_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_1954_);
v___x_1968_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
v___x_1969_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_1955_);
v___x_1970_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_1956_);
v___x_1972_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
v___x_1973_ = lean_unsigned_to_nat(8u);
v___x_1974_ = lean_mk_empty_array_with_capacity(v___x_1973_);
v___x_1975_ = lean_array_push(v___x_1974_, v___x_1958_);
v___x_1976_ = lean_array_push(v___x_1975_, v___x_1960_);
v___x_1977_ = lean_array_push(v___x_1976_, v___x_1962_);
v___x_1978_ = lean_array_push(v___x_1977_, v___x_1964_);
v___x_1979_ = lean_array_push(v___x_1978_, v___x_1966_);
v___x_1980_ = lean_array_push(v___x_1979_, v___x_1968_);
v___x_1981_ = lean_array_push(v___x_1980_, v___x_1970_);
v___x_1982_ = lean_array_push(v___x_1981_, v___x_1972_);
v___x_1983_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 1, v___x_1983_);
v___x_1985_ = v___x_1947_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_fst_1945_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v___x_1983_);
v___x_1985_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
lean_object* v___x_1987_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 1, v_a_1937_);
lean_ctor_set(v___x_1943_, 0, v___x_1985_);
v___x_1987_ = v___x_1943_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1985_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_a_1937_);
v___x_1987_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
v_a_1936_ = v_tail_1941_;
v_a_1937_ = v___x_1987_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(lean_object* v_init_1995_, lean_object* v_x_1996_){
_start:
{
if (lean_obj_tag(v_x_1996_) == 0)
{
lean_object* v_k_1997_; lean_object* v_v_1998_; lean_object* v_l_1999_; lean_object* v_r_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v_k_1997_ = lean_ctor_get(v_x_1996_, 1);
v_v_1998_ = lean_ctor_get(v_x_1996_, 2);
v_l_1999_ = lean_ctor_get(v_x_1996_, 3);
v_r_2000_ = lean_ctor_get(v_x_1996_, 4);
v___x_2001_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_1995_, v_r_2000_);
lean_inc(v_v_1998_);
lean_inc(v_k_1997_);
v___x_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2002_, 0, v_k_1997_);
lean_ctor_set(v___x_2002_, 1, v_v_1998_);
v___x_2003_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
lean_ctor_set(v___x_2003_, 1, v___x_2001_);
v_init_1995_ = v___x_2003_;
v_x_1996_ = v_l_1999_;
goto _start;
}
else
{
return v_init_1995_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5___boxed(lean_object* v_init_2005_, lean_object* v_x_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v_init_2005_, v_x_2006_);
lean_dec(v_x_2006_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(lean_object* v_a_2008_, lean_object* v_a_2009_){
_start:
{
if (lean_obj_tag(v_a_2008_) == 0)
{
lean_object* v___x_2010_; 
v___x_2010_ = l_List_reverse___redArg(v_a_2009_);
return v___x_2010_;
}
else
{
lean_object* v_head_2011_; lean_object* v_tail_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2022_; 
v_head_2011_ = lean_ctor_get(v_a_2008_, 0);
v_tail_2012_ = lean_ctor_get(v_a_2008_, 1);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_a_2008_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2014_ = v_a_2008_;
v_isShared_2015_ = v_isSharedCheck_2022_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_tail_2012_);
lean_inc(v_head_2011_);
lean_dec(v_a_2008_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2022_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2019_; 
v___x_2016_ = l_Lean_JsonNumber_fromNat(v_head_2011_);
v___x_2017_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
if (v_isShared_2015_ == 0)
{
lean_ctor_set(v___x_2014_, 1, v_a_2009_);
lean_ctor_set(v___x_2014_, 0, v___x_2017_);
v___x_2019_ = v___x_2014_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2021_, 1, v_a_2009_);
v___x_2019_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
v_a_2008_ = v_tail_2012_;
v_a_2009_ = v___x_2019_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(size_t v_sz_2023_, size_t v_i_2024_, lean_object* v_bs_2025_){
_start:
{
uint8_t v___x_2026_; 
v___x_2026_ = lean_usize_dec_lt(v_i_2024_, v_sz_2023_);
if (v___x_2026_ == 0)
{
return v_bs_2025_;
}
else
{
lean_object* v_v_2027_; lean_object* v___x_2028_; lean_object* v_bs_x27_2029_; size_t v___x_2030_; size_t v___x_2031_; lean_object* v___x_2032_; 
v_v_2027_ = lean_array_uget(v_bs_2025_, v_i_2024_);
v___x_2028_ = lean_unsigned_to_nat(0u);
v_bs_x27_2029_ = lean_array_uset(v_bs_2025_, v_i_2024_, v___x_2028_);
v___x_2030_ = ((size_t)1ULL);
v___x_2031_ = lean_usize_add(v_i_2024_, v___x_2030_);
v___x_2032_ = lean_array_uset(v_bs_x27_2029_, v_i_2024_, v_v_2027_);
v_i_2024_ = v___x_2031_;
v_bs_2025_ = v___x_2032_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10___boxed(lean_object* v_sz_2034_, lean_object* v_i_2035_, lean_object* v_bs_2036_){
_start:
{
size_t v_sz_boxed_2037_; size_t v_i_boxed_2038_; lean_object* v_res_2039_; 
v_sz_boxed_2037_ = lean_unbox_usize(v_sz_2034_);
lean_dec(v_sz_2034_);
v_i_boxed_2038_ = lean_unbox_usize(v_i_2035_);
lean_dec(v_i_2035_);
v_res_2039_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_boxed_2037_, v_i_boxed_2038_, v_bs_2036_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(lean_object* v_a_2040_){
_start:
{
size_t v_sz_2041_; size_t v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v_sz_2041_ = lean_array_size(v_a_2040_);
v___x_2042_ = ((size_t)0ULL);
v___x_2043_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2_spec__10(v_sz_2041_, v___x_2042_, v_a_2040_);
v___x_2044_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(lean_object* v_a_2045_){
_start:
{
lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2046_ = lean_array_mk(v_a_2045_);
v___x_2047_ = l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1_spec__2(v___x_2046_);
return v___x_2047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(lean_object* v_x_2048_){
_start:
{
if (lean_obj_tag(v_x_2048_) == 0)
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_box(0);
return v___x_2049_;
}
else
{
lean_object* v_val_2050_; lean_object* v___x_2051_; 
v_val_2050_ = lean_ctor_get(v_x_2048_, 0);
lean_inc(v_val_2050_);
lean_dec_ref_known(v_x_2048_, 1);
v___x_2051_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_val_2050_);
return v___x_2051_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(size_t v_sz_2052_, size_t v_i_2053_, lean_object* v_bs_2054_){
_start:
{
uint8_t v___x_2055_; 
v___x_2055_ = lean_usize_dec_lt(v_i_2053_, v_sz_2052_);
if (v___x_2055_ == 0)
{
return v_bs_2054_;
}
else
{
lean_object* v_v_2056_; lean_object* v_startPosLine_2057_; lean_object* v_startPosCharacter_2058_; lean_object* v_endPosLine_2059_; lean_object* v_endPosCharacter_2060_; lean_object* v___x_2061_; lean_object* v_bs_x27_2062_; lean_object* v___y_2064_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v_range_2074_; lean_object* v___x_2075_; 
v_v_2056_ = lean_array_uget(v_bs_2054_, v_i_2053_);
v_startPosLine_2057_ = lean_ctor_get(v_v_2056_, 0);
v_startPosCharacter_2058_ = lean_ctor_get(v_v_2056_, 1);
v_endPosLine_2059_ = lean_ctor_get(v_v_2056_, 2);
v_endPosCharacter_2060_ = lean_ctor_get(v_v_2056_, 3);
v___x_2061_ = lean_unsigned_to_nat(0u);
v_bs_x27_2062_ = lean_array_uset(v_bs_2054_, v_i_2053_, v___x_2061_);
v___x_2069_ = lean_box(0);
lean_inc(v_endPosCharacter_2060_);
v___x_2070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_endPosCharacter_2060_);
lean_ctor_set(v___x_2070_, 1, v___x_2069_);
lean_inc(v_endPosLine_2059_);
v___x_2071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2071_, 0, v_endPosLine_2059_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
lean_inc(v_startPosCharacter_2058_);
v___x_2072_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2072_, 0, v_startPosCharacter_2058_);
lean_ctor_set(v___x_2072_, 1, v___x_2071_);
lean_inc(v_startPosLine_2057_);
v___x_2073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2073_, 0, v_startPosLine_2057_);
lean_ctor_set(v___x_2073_, 1, v___x_2072_);
v_range_2074_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_2073_, v___x_2069_);
v___x_2075_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_v_2056_);
lean_dec(v_v_2056_);
if (lean_obj_tag(v___x_2075_) == 0)
{
lean_object* v___x_2076_; 
v___x_2076_ = l_List_appendTR___redArg(v_range_2074_, v___x_2069_);
v___y_2064_ = v___x_2076_;
goto v___jp_2063_;
}
else
{
lean_object* v_val_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2086_; 
v_val_2077_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2086_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2086_ == 0)
{
v___x_2079_ = v___x_2075_;
v_isShared_2080_ = v_isSharedCheck_2086_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_val_2077_);
lean_dec(v___x_2075_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2086_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2082_; 
if (v_isShared_2080_ == 0)
{
lean_ctor_set_tag(v___x_2079_, 3);
v___x_2082_ = v___x_2079_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v_val_2077_);
v___x_2082_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
lean_ctor_set(v___x_2083_, 1, v___x_2069_);
v___x_2084_ = l_List_appendTR___redArg(v_range_2074_, v___x_2083_);
v___y_2064_ = v___x_2084_;
goto v___jp_2063_;
}
}
}
v___jp_2063_:
{
size_t v___x_2065_; size_t v___x_2066_; lean_object* v___x_2067_; 
v___x_2065_ = ((size_t)1ULL);
v___x_2066_ = lean_usize_add(v_i_2053_, v___x_2065_);
v___x_2067_ = lean_array_uset(v_bs_x27_2062_, v_i_2053_, v___y_2064_);
v_i_2053_ = v___x_2066_;
v_bs_2054_ = v___x_2067_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2___boxed(lean_object* v_sz_2087_, lean_object* v_i_2088_, lean_object* v_bs_2089_){
_start:
{
size_t v_sz_boxed_2090_; size_t v_i_boxed_2091_; lean_object* v_res_2092_; 
v_sz_boxed_2090_ = lean_unbox_usize(v_sz_2087_);
lean_dec(v_sz_2087_);
v_i_boxed_2091_ = lean_unbox_usize(v_i_2088_);
lean_dec(v_i_2088_);
v_res_2092_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_boxed_2090_, v_i_boxed_2091_, v_bs_2089_);
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(size_t v_sz_2093_, size_t v_i_2094_, lean_object* v_bs_2095_){
_start:
{
uint8_t v___x_2096_; 
v___x_2096_ = lean_usize_dec_lt(v_i_2094_, v_sz_2093_);
if (v___x_2096_ == 0)
{
return v_bs_2095_;
}
else
{
lean_object* v_v_2097_; lean_object* v___x_2098_; lean_object* v_bs_x27_2099_; lean_object* v___x_2100_; size_t v___x_2101_; size_t v___x_2102_; lean_object* v___x_2103_; 
v_v_2097_ = lean_array_uget(v_bs_2095_, v_i_2094_);
v___x_2098_ = lean_unsigned_to_nat(0u);
v_bs_x27_2099_ = lean_array_uset(v_bs_2095_, v_i_2094_, v___x_2098_);
v___x_2100_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1_spec__1(v_v_2097_);
v___x_2101_ = ((size_t)1ULL);
v___x_2102_ = lean_usize_add(v_i_2094_, v___x_2101_);
v___x_2103_ = lean_array_uset(v_bs_x27_2099_, v_i_2094_, v___x_2100_);
v_i_2094_ = v___x_2102_;
v_bs_2095_ = v___x_2103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4___boxed(lean_object* v_sz_2105_, lean_object* v_i_2106_, lean_object* v_bs_2107_){
_start:
{
size_t v_sz_boxed_2108_; size_t v_i_boxed_2109_; lean_object* v_res_2110_; 
v_sz_boxed_2108_ = lean_unbox_usize(v_sz_2105_);
lean_dec(v_sz_2105_);
v_i_boxed_2109_ = lean_unbox_usize(v_i_2106_);
lean_dec(v_i_2106_);
v_res_2110_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_boxed_2108_, v_i_boxed_2109_, v_bs_2107_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(lean_object* v_a_2111_){
_start:
{
size_t v_sz_2112_; size_t v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v_sz_2112_ = lean_array_size(v_a_2111_);
v___x_2113_ = ((size_t)0ULL);
v___x_2114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3_spec__4(v_sz_2112_, v___x_2113_, v_a_2111_);
v___x_2115_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(lean_object* v_init_2116_, lean_object* v_x_2117_){
_start:
{
if (lean_obj_tag(v_x_2117_) == 0)
{
lean_object* v_k_2118_; lean_object* v_v_2119_; lean_object* v_l_2120_; lean_object* v_r_2121_; lean_object* v___x_2122_; lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2183_; 
v_k_2118_ = lean_ctor_get(v_x_2117_, 1);
lean_inc(v_k_2118_);
v_v_2119_ = lean_ctor_get(v_x_2117_, 2);
lean_inc(v_v_2119_);
v_l_2120_ = lean_ctor_get(v_x_2117_, 3);
lean_inc(v_l_2120_);
v_r_2121_ = lean_ctor_get(v_x_2117_, 4);
lean_inc(v_r_2121_);
lean_dec_ref_known(v_x_2117_, 5);
v___x_2122_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_init_2116_, v_l_2120_);
v_a_2123_ = lean_ctor_get(v___x_2122_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2125_ = v___x_2122_;
v_isShared_2126_ = v_isSharedCheck_2183_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2122_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2183_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v_definition_x3f_2127_; lean_object* v_usages_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2182_; 
v_definition_x3f_2127_ = lean_ctor_get(v_v_2119_, 0);
v_usages_2128_ = lean_ctor_get(v_v_2119_, 1);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_v_2119_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2130_ = v_v_2119_;
v_isShared_2131_ = v_isSharedCheck_2182_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_usages_2128_);
lean_inc(v_definition_x3f_2127_);
lean_dec(v_v_2119_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2182_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___y_2136_; lean_object* v___y_2154_; 
v___x_2132_ = l_Lean_Lsp_RefIdent_toJson(v_k_2118_);
lean_dec(v_k_2118_);
v___x_2133_ = lean_array_push(v_a_2123_, v___x_2132_);
v___x_2134_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__1));
if (lean_obj_tag(v_definition_x3f_2127_) == 0)
{
lean_object* v___x_2158_; 
lean_del_object(v___x_2125_);
v___x_2158_ = lean_box(0);
v___y_2136_ = v___x_2158_;
goto v___jp_2135_;
}
else
{
lean_object* v_val_2159_; lean_object* v_startPosLine_2160_; lean_object* v_startPosCharacter_2161_; lean_object* v_endPosLine_2162_; lean_object* v_endPosCharacter_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v_range_2169_; lean_object* v___x_2170_; 
v_val_2159_ = lean_ctor_get(v_definition_x3f_2127_, 0);
lean_inc(v_val_2159_);
lean_dec_ref_known(v_definition_x3f_2127_, 1);
v_startPosLine_2160_ = lean_ctor_get(v_val_2159_, 0);
v_startPosCharacter_2161_ = lean_ctor_get(v_val_2159_, 1);
v_endPosLine_2162_ = lean_ctor_get(v_val_2159_, 2);
v_endPosCharacter_2163_ = lean_ctor_get(v_val_2159_, 3);
v___x_2164_ = lean_box(0);
lean_inc(v_endPosCharacter_2163_);
v___x_2165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2165_, 0, v_endPosCharacter_2163_);
lean_ctor_set(v___x_2165_, 1, v___x_2164_);
lean_inc(v_endPosLine_2162_);
v___x_2166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2166_, 0, v_endPosLine_2162_);
lean_ctor_set(v___x_2166_, 1, v___x_2165_);
lean_inc(v_startPosCharacter_2161_);
v___x_2167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2167_, 0, v_startPosCharacter_2161_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
lean_inc(v_startPosLine_2160_);
v___x_2168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2168_, 0, v_startPosLine_2160_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
v_range_2169_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__0(v___x_2168_, v___x_2164_);
v___x_2170_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_2159_);
lean_dec(v_val_2159_);
if (lean_obj_tag(v___x_2170_) == 0)
{
lean_object* v___x_2171_; 
v___x_2171_ = l_List_appendTR___redArg(v_range_2169_, v___x_2164_);
v___y_2154_ = v___x_2171_;
goto v___jp_2153_;
}
else
{
lean_object* v_val_2172_; lean_object* v___x_2174_; uint8_t v_isShared_2175_; uint8_t v_isSharedCheck_2181_; 
v_val_2172_ = lean_ctor_get(v___x_2170_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2170_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2174_ = v___x_2170_;
v_isShared_2175_ = v_isSharedCheck_2181_;
goto v_resetjp_2173_;
}
else
{
lean_inc(v_val_2172_);
lean_dec(v___x_2170_);
v___x_2174_ = lean_box(0);
v_isShared_2175_ = v_isSharedCheck_2181_;
goto v_resetjp_2173_;
}
v_resetjp_2173_:
{
lean_object* v___x_2177_; 
if (v_isShared_2175_ == 0)
{
lean_ctor_set_tag(v___x_2174_, 3);
v___x_2177_ = v___x_2174_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v_val_2172_);
v___x_2177_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
v___x_2178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
lean_ctor_set(v___x_2178_, 1, v___x_2164_);
v___x_2179_ = l_List_appendTR___redArg(v_range_2169_, v___x_2178_);
v___y_2154_ = v___x_2179_;
goto v___jp_2153_;
}
}
}
}
v___jp_2135_:
{
lean_object* v___x_2137_; lean_object* v___x_2139_; 
v___x_2137_ = l_Lean_Option_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__1(v___y_2136_);
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 1, v___x_2137_);
lean_ctor_set(v___x_2130_, 0, v___x_2134_);
v___x_2139_ = v___x_2130_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v___x_2134_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v___x_2137_);
v___x_2139_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
lean_object* v___x_2140_; size_t v_sz_2141_; size_t v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2140_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__7___redArg___closed__0));
v_sz_2141_ = lean_array_size(v_usages_2128_);
v___x_2142_ = ((size_t)0ULL);
v___x_2143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_instToJsonIlean_toJson_spec__2(v_sz_2141_, v___x_2142_, v_usages_2128_);
v___x_2144_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__3(v___x_2143_);
v___x_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2140_);
lean_ctor_set(v___x_2145_, 1, v___x_2144_);
v___x_2146_ = lean_box(0);
v___x_2147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2145_);
lean_ctor_set(v___x_2147_, 1, v___x_2146_);
v___x_2148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2139_);
lean_ctor_set(v___x_2148_, 1, v___x_2147_);
v___x_2149_ = l_Lean_Json_mkObj(v___x_2148_);
lean_dec_ref_known(v___x_2148_, 2);
v___x_2150_ = lean_array_push(v___x_2133_, v___x_2149_);
v_init_2116_ = v___x_2150_;
v_x_2117_ = v_r_2121_;
goto _start;
}
}
v___jp_2153_:
{
lean_object* v___x_2156_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v___y_2154_);
v___x_2156_ = v___x_2125_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___y_2154_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
v___y_2136_ = v___x_2156_;
goto v___jp_2135_;
}
}
}
}
}
else
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2184_, 0, v_init_2116_);
return v___x_2184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(lean_object* v_a_2185_, lean_object* v_a_2186_){
_start:
{
if (lean_obj_tag(v_a_2185_) == 0)
{
lean_object* v___x_2187_; 
v___x_2187_ = lean_array_to_list(v_a_2186_);
return v___x_2187_;
}
else
{
lean_object* v_head_2188_; lean_object* v_tail_2189_; lean_object* v___x_2190_; 
v_head_2188_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_head_2188_);
v_tail_2189_ = lean_ctor_get(v_a_2185_, 1);
lean_inc(v_tail_2189_);
lean_dec_ref_known(v_a_2185_, 2);
v___x_2190_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2186_, v_head_2188_);
v_a_2185_ = v_tail_2189_;
v_a_2186_ = v___x_2190_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object* v_x_2196_){
_start:
{
lean_object* v_version_2197_; lean_object* v_module_2198_; lean_object* v_directImports_2199_; lean_object* v_references_2200_; lean_object* v_decls_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; uint8_t v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___y_2220_; lean_object* v_a_2237_; lean_object* v___x_2238_; lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2246_; 
v_version_2197_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_version_2197_);
v_module_2198_ = lean_ctor_get(v_x_2196_, 1);
lean_inc(v_module_2198_);
v_directImports_2199_ = lean_ctor_get(v_x_2196_, 2);
lean_inc_ref(v_directImports_2199_);
v_references_2200_ = lean_ctor_get(v_x_2196_, 3);
lean_inc(v_references_2200_);
v_decls_2201_ = lean_ctor_get(v_x_2196_, 4);
lean_inc(v_decls_2201_);
lean_dec_ref(v_x_2196_);
v___x_2202_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
v___x_2203_ = l_Lean_JsonNumber_fromNat(v_version_2197_);
v___x_2204_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2203_);
v___x_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2202_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
v___x_2206_ = lean_box(0);
v___x_2207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2205_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
v___x_2208_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
v___x_2209_ = 1;
v___x_2210_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_2198_, v___x_2209_);
v___x_2211_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2210_);
v___x_2212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2208_);
lean_ctor_set(v___x_2212_, 1, v___x_2211_);
v___x_2213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v___x_2206_);
v___x_2214_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
v___x_2215_ = l_Lean_Array_toJson___at___00Lean_Server_instToJsonIlean_toJson_spec__4(v_directImports_2199_);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2214_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
v___x_2217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
lean_ctor_set(v___x_2217_, 1, v___x_2206_);
v___x_2218_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
v_a_2237_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__1));
v___x_2238_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_instToJsonIlean_toJson_spec__8(v_a_2237_, v_references_2200_);
v_a_2239_ = lean_ctor_get(v___x_2238_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___x_2238_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2241_ = v___x_2238_;
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___x_2238_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
v___jp_2219_:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2221_, 0, v___x_2218_);
lean_ctor_set(v___x_2221_, 1, v___y_2220_);
v___x_2222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2221_);
lean_ctor_set(v___x_2222_, 1, v___x_2206_);
v___x_2223_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__28));
v___x_2224_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Server_instToJsonIlean_toJson_spec__5(v___x_2206_, v_decls_2201_);
lean_dec(v_decls_2201_);
v___x_2225_ = l_List_mapTR_loop___at___00Lean_Server_instToJsonIlean_toJson_spec__6(v___x_2224_, v___x_2206_);
v___x_2226_ = l_Lean_Json_mkObj(v___x_2225_);
lean_dec(v___x_2225_);
v___x_2227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2223_);
lean_ctor_set(v___x_2227_, 1, v___x_2226_);
v___x_2228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2227_);
lean_ctor_set(v___x_2228_, 1, v___x_2206_);
v___x_2229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2228_);
lean_ctor_set(v___x_2229_, 1, v___x_2206_);
v___x_2230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2222_);
lean_ctor_set(v___x_2230_, 1, v___x_2229_);
v___x_2231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2217_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
v___x_2232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2213_);
lean_ctor_set(v___x_2232_, 1, v___x_2231_);
v___x_2233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2207_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v___x_2234_ = ((lean_object*)(l_Lean_Server_instToJsonIlean_toJson___closed__0));
v___x_2235_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_instToJsonIlean_toJson_spec__7(v___x_2233_, v___x_2234_);
v___x_2236_ = l_Lean_Json_mkObj(v___x_2235_);
lean_dec(v___x_2235_);
return v___x_2236_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
lean_ctor_set_tag(v___x_2241_, 4);
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_a_2239_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
v___y_2220_ = v___x_2244_;
goto v___jp_2219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object* v_compactedIleanPath_2253_){
_start:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2255_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_2256_ = lean_compacted_region_read(v_compactedIleanPath_2253_, v___x_2255_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object* v_compactedIleanPath_2257_, lean_object* v_a_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(v_compactedIleanPath_2257_);
lean_dec_ref(v_compactedIleanPath_2257_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object* v_ileanPath_2265_){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; uint8_t v___x_2270_; 
v___x_2267_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v_ileanPath_2265_);
v___x_2268_ = l_System_FilePath_extension(v_ileanPath_2265_);
v___x_2269_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__1));
v___x_2270_ = l_Option_instDecidableEq___redArg(v___x_2267_, v___x_2268_, v___x_2269_);
if (v___x_2270_ == 0)
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2271_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__2));
v___x_2272_ = lean_string_append(v___x_2271_, v_ileanPath_2265_);
lean_dec_ref(v_ileanPath_2265_);
v___x_2273_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__3));
v___x_2274_ = lean_string_append(v___x_2272_, v___x_2273_);
v___x_2275_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2275_);
return v___x_2276_;
}
else
{
lean_object* v___x_2277_; lean_object* v_compactedIleanPath_2278_; lean_object* v___x_2279_; 
v___x_2277_ = ((lean_object*)(l_Lean_Server_Ilean_compactedExt___closed__0));
lean_inc_ref(v_ileanPath_2265_);
v_compactedIleanPath_2278_ = l_System_FilePath_withExtension(v_ileanPath_2265_, v___x_2277_);
v___x_2279_ = lean_io_metadata(v_compactedIleanPath_2278_);
if (lean_obj_tag(v___x_2279_) == 0)
{
lean_object* v_a_2280_; lean_object* v_modified_2281_; lean_object* v___x_2282_; 
v_a_2280_ = lean_ctor_get(v___x_2279_, 0);
lean_inc(v_a_2280_);
lean_dec_ref_known(v___x_2279_, 1);
v_modified_2281_ = lean_ctor_get(v_a_2280_, 1);
lean_inc_ref(v_modified_2281_);
lean_dec(v_a_2280_);
v___x_2282_ = lean_io_metadata(v_ileanPath_2265_);
lean_dec_ref(v_ileanPath_2265_);
if (lean_obj_tag(v___x_2282_) == 0)
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2314_; 
v_a_2283_ = lean_ctor_get(v___x_2282_, 0);
v_isSharedCheck_2314_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2285_ = v___x_2282_;
v_isShared_2286_ = v_isSharedCheck_2314_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2282_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2314_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v_modified_2308_; uint8_t v___x_2309_; 
v_modified_2308_ = lean_ctor_get(v_a_2283_, 1);
lean_inc_ref(v_modified_2308_);
lean_dec(v_a_2283_);
v___x_2309_ = l_IO_FS_instOrdSystemTime_ord(v_modified_2281_, v_modified_2308_);
lean_dec_ref(v_modified_2308_);
lean_dec_ref(v_modified_2281_);
if (v___x_2309_ == 0)
{
lean_object* v___x_2310_; lean_object* v___x_2312_; 
lean_dec_ref(v_compactedIleanPath_2278_);
v___x_2310_ = lean_box(0);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 0, v___x_2310_);
v___x_2312_ = v___x_2285_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v___x_2310_);
v___x_2312_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
return v___x_2312_;
}
}
else
{
lean_del_object(v___x_2285_);
goto v___jp_2287_;
}
v___jp_2287_:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; 
v___x_2288_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_2289_ = lean_compacted_region_read(v_compactedIleanPath_2278_, v___x_2288_);
lean_dec_ref(v_compactedIleanPath_2278_);
if (lean_obj_tag(v___x_2289_) == 0)
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2299_; 
v_a_2290_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2292_ = v___x_2289_;
v_isShared_2293_ = v_isSharedCheck_2299_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2289_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2299_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v_fst_2294_; lean_object* v___x_2295_; lean_object* v___x_2297_; 
v_fst_2294_ = lean_ctor_get(v_a_2290_, 0);
lean_inc(v_fst_2294_);
lean_dec(v_a_2290_);
v___x_2295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2295_, 0, v_fst_2294_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 0, v___x_2295_);
v___x_2297_ = v___x_2292_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v___x_2295_);
v___x_2297_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
return v___x_2297_;
}
}
}
else
{
lean_object* v_a_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2307_; 
v_a_2300_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2307_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2302_ = v___x_2289_;
v_isShared_2303_ = v_isSharedCheck_2307_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_a_2300_);
lean_dec(v___x_2289_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2307_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2305_; 
if (v_isShared_2303_ == 0)
{
v___x_2305_ = v___x_2302_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_a_2300_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
}
}
}
else
{
lean_object* v_a_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2322_; 
lean_dec_ref(v_modified_2281_);
lean_dec_ref(v_compactedIleanPath_2278_);
v_a_2315_ = lean_ctor_get(v___x_2282_, 0);
v_isSharedCheck_2322_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2322_ == 0)
{
v___x_2317_ = v___x_2282_;
v_isShared_2318_ = v_isSharedCheck_2322_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_a_2315_);
lean_dec(v___x_2282_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2322_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v___x_2320_; 
if (v_isShared_2318_ == 0)
{
v___x_2320_ = v___x_2317_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2321_; 
v_reuseFailAlloc_2321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2321_, 0, v_a_2315_);
v___x_2320_ = v_reuseFailAlloc_2321_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
return v___x_2320_;
}
}
}
}
else
{
lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2330_; 
lean_dec_ref(v_compactedIleanPath_2278_);
lean_dec_ref(v_ileanPath_2265_);
v_isSharedCheck_2330_ = !lean_is_exclusive(v___x_2279_);
if (v_isSharedCheck_2330_ == 0)
{
lean_object* v_unused_2331_; 
v_unused_2331_ = lean_ctor_get(v___x_2279_, 0);
lean_dec(v_unused_2331_);
v___x_2324_ = v___x_2279_;
v_isShared_2325_ = v_isSharedCheck_2330_;
goto v_resetjp_2323_;
}
else
{
lean_dec(v___x_2279_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2330_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___x_2326_; lean_object* v___x_2328_; 
v___x_2326_ = lean_box(0);
if (v_isShared_2325_ == 0)
{
lean_ctor_set_tag(v___x_2324_, 0);
lean_ctor_set(v___x_2324_, 0, v___x_2326_);
v___x_2328_ = v___x_2324_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v___x_2326_);
v___x_2328_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
return v___x_2328_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object* v_ileanPath_2332_, lean_object* v_a_2333_){
_start:
{
lean_object* v_res_2334_; 
v_res_2334_ = l_Lean_Server_Ilean_loadCompacted_x3f(v_ileanPath_2332_);
return v_res_2334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object* v_path_2336_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_IO_FS_readFile(v_path_2336_);
if (lean_obj_tag(v___x_2338_) == 0)
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2360_; 
v_a_2339_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2360_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2341_ = v___x_2338_;
v_isShared_2342_ = v_isSharedCheck_2360_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2338_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2360_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v_a_2344_; lean_object* v___x_2351_; 
v___x_2351_ = l_Lean_Json_parse(v_a_2339_);
if (lean_obj_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; 
lean_del_object(v___x_2341_);
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2352_);
lean_dec_ref_known(v___x_2351_, 1);
v_a_2344_ = v_a_2352_;
goto v___jp_2343_;
}
else
{
lean_object* v_a_2353_; lean_object* v___x_2354_; 
v_a_2353_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2353_);
lean_dec_ref_known(v___x_2351_, 1);
v___x_2354_ = l_Lean_Server_instFromJsonIlean_fromJson(v_a_2353_);
if (lean_obj_tag(v___x_2354_) == 0)
{
lean_object* v_a_2355_; 
lean_del_object(v___x_2341_);
v_a_2355_ = lean_ctor_get(v___x_2354_, 0);
lean_inc(v_a_2355_);
lean_dec_ref_known(v___x_2354_, 1);
v_a_2344_ = v_a_2355_;
goto v___jp_2343_;
}
else
{
lean_object* v_a_2356_; lean_object* v___x_2358_; 
v_a_2356_ = lean_ctor_get(v___x_2354_, 0);
lean_inc(v_a_2356_);
lean_dec_ref_known(v___x_2354_, 1);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v_a_2356_);
v___x_2358_ = v___x_2341_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_a_2356_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
v___jp_2343_:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2345_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_2346_ = lean_string_append(v___x_2345_, v_path_2336_);
v___x_2347_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_2348_ = lean_string_append(v___x_2346_, v___x_2347_);
v___x_2349_ = lean_string_append(v___x_2348_, v_a_2344_);
lean_dec_ref(v_a_2344_);
v___x_2350_ = l_Lean_IO_throwServerError___redArg(v___x_2349_);
return v___x_2350_;
}
}
}
else
{
lean_object* v_a_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2368_; 
v_a_2361_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2368_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2368_ == 0)
{
v___x_2363_ = v___x_2338_;
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_a_2361_);
lean_dec(v___x_2338_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2366_; 
if (v_isShared_2364_ == 0)
{
v___x_2366_ = v___x_2363_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_a_2361_);
v___x_2366_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
return v___x_2366_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object* v_path_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v_res_2371_; 
v_res_2371_ = l_Lean_Server_Ilean_load(v_path_2369_);
lean_dec_ref(v_path_2369_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object* v_env_2372_, lean_object* v_declName_2373_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2372_, v_declName_2373_);
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_object* v___x_2375_; lean_object* v_mainModule_2376_; lean_object* v___x_2377_; 
v___x_2375_ = l_Lean_Environment_header(v_env_2372_);
v_mainModule_2376_ = lean_ctor_get(v___x_2375_, 0);
lean_inc(v_mainModule_2376_);
lean_dec_ref(v___x_2375_);
v___x_2377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2377_, 0, v_mainModule_2376_);
return v___x_2377_;
}
else
{
lean_object* v_val_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2390_; 
v_val_2378_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2390_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2390_ == 0)
{
v___x_2380_ = v___x_2374_;
v_isShared_2381_ = v_isSharedCheck_2390_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_val_2378_);
lean_dec(v___x_2374_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2390_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; 
v___x_2382_ = l_Lean_Environment_allImportedModuleNames(v_env_2372_);
v___x_2383_ = lean_array_get_size(v___x_2382_);
v___x_2384_ = lean_nat_dec_lt(v_val_2378_, v___x_2383_);
if (v___x_2384_ == 0)
{
lean_object* v___x_2385_; 
lean_dec_ref(v___x_2382_);
lean_del_object(v___x_2380_);
lean_dec(v_val_2378_);
v___x_2385_ = lean_box(0);
return v___x_2385_;
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2388_; 
v___x_2386_ = lean_array_fget(v___x_2382_, v_val_2378_);
lean_dec(v_val_2378_);
lean_dec_ref(v___x_2382_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v___x_2386_);
v___x_2388_ = v___x_2380_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2386_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
return v___x_2388_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object* v_env_2391_, lean_object* v_declName_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2391_, v_declName_2392_);
lean_dec(v_declName_2392_);
lean_dec_ref(v_env_2391_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object* v_ci_2394_, lean_object* v_i_2395_){
_start:
{
switch(lean_obj_tag(v_i_2395_))
{
case 1:
{
lean_object* v_i_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2437_; 
v_i_2396_ = lean_ctor_get(v_i_2395_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v_i_2395_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2398_ = v_i_2395_;
v_isShared_2399_ = v_isSharedCheck_2437_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_i_2396_);
lean_dec(v_i_2395_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2437_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
lean_object* v_expr_2400_; 
v_expr_2400_ = lean_ctor_get(v_i_2396_, 3);
lean_inc_ref(v_expr_2400_);
switch(lean_obj_tag(v_expr_2400_))
{
case 1:
{
lean_object* v_toCommandContextInfo_2401_; uint8_t v_isBinder_2402_; lean_object* v_fvarId_2403_; lean_object* v_env_2404_; lean_object* v___x_2405_; lean_object* v_mainModule_2406_; uint8_t v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2414_; 
v_toCommandContextInfo_2401_ = lean_ctor_get(v_ci_2394_, 0);
v_isBinder_2402_ = lean_ctor_get_uint8(v_i_2396_, sizeof(void*)*4);
lean_dec_ref(v_i_2396_);
v_fvarId_2403_ = lean_ctor_get(v_expr_2400_, 0);
lean_inc(v_fvarId_2403_);
lean_dec_ref_known(v_expr_2400_, 1);
v_env_2404_ = lean_ctor_get(v_toCommandContextInfo_2401_, 0);
v___x_2405_ = l_Lean_Environment_header(v_env_2404_);
v_mainModule_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_mainModule_2406_);
lean_dec_ref(v___x_2405_);
v___x_2407_ = 1;
v___x_2408_ = l_Lean_Name_toString(v_mainModule_2406_, v___x_2407_);
v___x_2409_ = l_Lean_Name_toString(v_fvarId_2403_, v___x_2407_);
v___x_2410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2408_);
lean_ctor_set(v___x_2410_, 1, v___x_2409_);
v___x_2411_ = lean_box(v_isBinder_2402_);
v___x_2412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
lean_ctor_set(v___x_2412_, 1, v___x_2411_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v___x_2412_);
v___x_2414_ = v___x_2398_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v___x_2412_);
v___x_2414_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
return v___x_2414_;
}
}
case 4:
{
lean_object* v_toCommandContextInfo_2416_; uint8_t v_isBinder_2417_; lean_object* v_declName_2418_; lean_object* v_env_2419_; lean_object* v___x_2420_; 
lean_del_object(v___x_2398_);
v_toCommandContextInfo_2416_ = lean_ctor_get(v_ci_2394_, 0);
v_isBinder_2417_ = lean_ctor_get_uint8(v_i_2396_, sizeof(void*)*4);
lean_dec_ref(v_i_2396_);
v_declName_2418_ = lean_ctor_get(v_expr_2400_, 0);
lean_inc(v_declName_2418_);
lean_dec_ref_known(v_expr_2400_, 2);
v_env_2419_ = lean_ctor_get(v_toCommandContextInfo_2416_, 0);
v___x_2420_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2419_, v_declName_2418_);
if (lean_obj_tag(v___x_2420_) == 0)
{
lean_object* v___x_2421_; 
lean_dec(v_declName_2418_);
v___x_2421_ = lean_box(0);
return v___x_2421_;
}
else
{
lean_object* v_val_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2435_; 
v_val_2422_ = lean_ctor_get(v___x_2420_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2420_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2424_ = v___x_2420_;
v_isShared_2425_ = v_isSharedCheck_2435_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_val_2422_);
lean_dec(v___x_2420_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2435_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
uint8_t v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___x_2426_ = 1;
v___x_2427_ = l_Lean_Name_toString(v_val_2422_, v___x_2426_);
v___x_2428_ = l_Lean_Name_toString(v_declName_2418_, v___x_2426_);
v___x_2429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2427_);
lean_ctor_set(v___x_2429_, 1, v___x_2428_);
v___x_2430_ = lean_box(v_isBinder_2417_);
v___x_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2429_);
lean_ctor_set(v___x_2431_, 1, v___x_2430_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 0, v___x_2431_);
v___x_2433_ = v___x_2424_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v___x_2431_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
}
}
}
}
default: 
{
lean_object* v___x_2436_; 
lean_dec_ref(v_expr_2400_);
lean_del_object(v___x_2398_);
lean_dec_ref(v_i_2396_);
v___x_2436_ = lean_box(0);
return v___x_2436_;
}
}
}
}
case 5:
{
lean_object* v_toCommandContextInfo_2438_; lean_object* v_i_2439_; lean_object* v_env_2440_; lean_object* v_declName_2441_; lean_object* v___x_2442_; 
v_toCommandContextInfo_2438_ = lean_ctor_get(v_ci_2394_, 0);
v_i_2439_ = lean_ctor_get(v_i_2395_, 0);
lean_inc_ref(v_i_2439_);
lean_dec_ref_known(v_i_2395_, 1);
v_env_2440_ = lean_ctor_get(v_toCommandContextInfo_2438_, 0);
v_declName_2441_ = lean_ctor_get(v_i_2439_, 2);
lean_inc(v_declName_2441_);
lean_dec_ref(v_i_2439_);
v___x_2442_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2440_, v_declName_2441_);
if (lean_obj_tag(v___x_2442_) == 0)
{
lean_object* v___x_2443_; 
lean_dec(v_declName_2441_);
v___x_2443_ = lean_box(0);
return v___x_2443_;
}
else
{
lean_object* v_val_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2458_; 
v_val_2444_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2446_ = v___x_2442_;
v_isShared_2447_ = v_isSharedCheck_2458_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_val_2444_);
lean_dec(v___x_2442_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2458_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
uint8_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v___x_2448_ = 1;
v___x_2449_ = l_Lean_Name_toString(v_val_2444_, v___x_2448_);
v___x_2450_ = l_Lean_Name_toString(v_declName_2441_, v___x_2448_);
v___x_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2449_);
lean_ctor_set(v___x_2451_, 1, v___x_2450_);
v___x_2452_ = 0;
v___x_2453_ = lean_box(v___x_2452_);
v___x_2454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2454_, 0, v___x_2451_);
lean_ctor_set(v___x_2454_, 1, v___x_2453_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 0, v___x_2454_);
v___x_2456_ = v___x_2446_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
case 7:
{
lean_object* v_toCommandContextInfo_2459_; lean_object* v_i_2460_; lean_object* v_env_2461_; lean_object* v_projName_2462_; lean_object* v___x_2463_; 
v_toCommandContextInfo_2459_ = lean_ctor_get(v_ci_2394_, 0);
v_i_2460_ = lean_ctor_get(v_i_2395_, 0);
lean_inc_ref(v_i_2460_);
lean_dec_ref_known(v_i_2395_, 1);
v_env_2461_ = lean_ctor_get(v_toCommandContextInfo_2459_, 0);
v_projName_2462_ = lean_ctor_get(v_i_2460_, 0);
lean_inc(v_projName_2462_);
lean_dec_ref(v_i_2460_);
v___x_2463_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2461_, v_projName_2462_);
if (lean_obj_tag(v___x_2463_) == 0)
{
lean_object* v___x_2464_; 
lean_dec(v_projName_2462_);
v___x_2464_ = lean_box(0);
return v___x_2464_;
}
else
{
lean_object* v_val_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2479_; 
v_val_2465_ = lean_ctor_get(v___x_2463_, 0);
v_isSharedCheck_2479_ = !lean_is_exclusive(v___x_2463_);
if (v_isSharedCheck_2479_ == 0)
{
v___x_2467_ = v___x_2463_;
v_isShared_2468_ = v_isSharedCheck_2479_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_val_2465_);
lean_dec(v___x_2463_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2479_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
uint8_t v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; uint8_t v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2477_; 
v___x_2469_ = 1;
v___x_2470_ = l_Lean_Name_toString(v_val_2465_, v___x_2469_);
v___x_2471_ = l_Lean_Name_toString(v_projName_2462_, v___x_2469_);
v___x_2472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2470_);
lean_ctor_set(v___x_2472_, 1, v___x_2471_);
v___x_2473_ = 0;
v___x_2474_ = lean_box(v___x_2473_);
v___x_2475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2472_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 0, v___x_2475_);
v___x_2477_ = v___x_2467_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2478_; 
v_reuseFailAlloc_2478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2478_, 0, v___x_2475_);
v___x_2477_ = v_reuseFailAlloc_2478_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
return v___x_2477_;
}
}
}
}
case 17:
{
lean_object* v_toCommandContextInfo_2480_; lean_object* v_i_2481_; lean_object* v_env_2482_; lean_object* v_name_2483_; lean_object* v___x_2484_; 
v_toCommandContextInfo_2480_ = lean_ctor_get(v_ci_2394_, 0);
v_i_2481_ = lean_ctor_get(v_i_2395_, 0);
lean_inc_ref(v_i_2481_);
lean_dec_ref_known(v_i_2395_, 1);
v_env_2482_ = lean_ctor_get(v_toCommandContextInfo_2480_, 0);
v_name_2483_ = lean_ctor_get(v_i_2481_, 1);
lean_inc(v_name_2483_);
lean_dec_ref(v_i_2481_);
v___x_2484_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_2482_, v_name_2483_);
if (lean_obj_tag(v___x_2484_) == 0)
{
lean_object* v___x_2485_; 
lean_dec(v_name_2483_);
v___x_2485_ = lean_box(0);
return v___x_2485_;
}
else
{
lean_object* v_val_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2500_; 
v_val_2486_ = lean_ctor_get(v___x_2484_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2484_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2488_ = v___x_2484_;
v_isShared_2489_ = v_isSharedCheck_2500_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_val_2486_);
lean_dec(v___x_2484_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2500_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
uint8_t v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; uint8_t v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2490_ = 1;
v___x_2491_ = l_Lean_Name_toString(v_val_2486_, v___x_2490_);
v___x_2492_ = l_Lean_Name_toString(v_name_2483_, v___x_2490_);
v___x_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2491_);
lean_ctor_set(v___x_2493_, 1, v___x_2492_);
v___x_2494_ = 0;
v___x_2495_ = lean_box(v___x_2494_);
v___x_2496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2493_);
lean_ctor_set(v___x_2496_, 1, v___x_2495_);
if (v_isShared_2489_ == 0)
{
lean_ctor_set(v___x_2488_, 0, v___x_2496_);
v___x_2498_ = v___x_2488_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
return v___x_2498_;
}
}
}
}
default: 
{
lean_object* v___x_2501_; 
lean_dec_ref(v_i_2395_);
v___x_2501_ = lean_box(0);
return v___x_2501_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object* v_ci_2502_, lean_object* v_i_2503_){
_start:
{
lean_object* v_res_2504_; 
v_res_2504_ = l_Lean_Server_identOf(v_ci_2502_, v_i_2503_);
lean_dec_ref(v_ci_2502_);
return v_res_2504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t v___x_2505_, lean_object* v_x_2506_, lean_object* v_x_2507_, lean_object* v_x_2508_, lean_object* v___y_2509_){
_start:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2510_ = lean_box(v___x_2505_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2510_);
lean_ctor_set(v___x_2511_, 1, v___y_2509_);
return v___x_2511_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object* v___x_2512_, lean_object* v_x_2513_, lean_object* v_x_2514_, lean_object* v_x_2515_, lean_object* v___y_2516_){
_start:
{
uint8_t v___x_3557__boxed_2517_; lean_object* v_res_2518_; 
v___x_3557__boxed_2517_ = lean_unbox(v___x_2512_);
v_res_2518_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_3557__boxed_2517_, v_x_2513_, v_x_2514_, v_x_2515_, v___y_2516_);
lean_dec_ref(v_x_2515_);
lean_dec_ref(v_x_2514_);
lean_dec_ref(v_x_2513_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object* v_text_2519_, lean_object* v_ci_2520_, lean_object* v_info_2521_, lean_object* v_x_2522_, lean_object* v___y_2523_){
_start:
{
lean_object* v___x_2527_; 
lean_inc_ref(v_info_2521_);
v___x_2527_ = l_Lean_Server_identOf(v_ci_2520_, v_info_2521_);
if (lean_obj_tag(v___x_2527_) == 0)
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
lean_dec_ref(v_info_2521_);
lean_dec_ref(v_ci_2520_);
lean_dec_ref(v_text_2519_);
v___x_2528_ = lean_box(0);
v___x_2529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
lean_ctor_set(v___x_2529_, 1, v___y_2523_);
return v___x_2529_;
}
else
{
lean_object* v_val_2530_; lean_object* v_fst_2531_; lean_object* v_snd_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2553_; 
v_val_2530_ = lean_ctor_get(v___x_2527_, 0);
lean_inc(v_val_2530_);
lean_dec_ref_known(v___x_2527_, 1);
v_fst_2531_ = lean_ctor_get(v_val_2530_, 0);
v_snd_2532_ = lean_ctor_get(v_val_2530_, 1);
v_isSharedCheck_2553_ = !lean_is_exclusive(v_val_2530_);
if (v_isSharedCheck_2553_ == 0)
{
v___x_2534_ = v_val_2530_;
v_isShared_2535_ = v_isSharedCheck_2553_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_snd_2532_);
lean_inc(v_fst_2531_);
lean_dec(v_val_2530_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2553_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___x_2536_; 
v___x_2536_ = l_Lean_Elab_Info_range_x3f(v_info_2521_);
if (lean_obj_tag(v___x_2536_) == 0)
{
lean_object* v___x_2537_; lean_object* v___x_2539_; 
lean_dec(v_snd_2532_);
lean_dec(v_fst_2531_);
lean_dec_ref(v_info_2521_);
lean_dec_ref(v_ci_2520_);
lean_dec_ref(v_text_2519_);
v___x_2537_ = lean_box(0);
if (v_isShared_2535_ == 0)
{
lean_ctor_set(v___x_2534_, 1, v___y_2523_);
lean_ctor_set(v___x_2534_, 0, v___x_2537_);
v___x_2539_ = v___x_2534_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2537_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v___y_2523_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
return v___x_2539_;
}
}
else
{
lean_object* v_val_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; 
v_val_2541_ = lean_ctor_get(v___x_2536_, 0);
lean_inc(v_val_2541_);
lean_dec_ref_known(v___x_2536_, 1);
v___x_2542_ = l_Lean_Elab_Info_stx(v_info_2521_);
v___x_2543_ = l_Lean_Syntax_getHeadInfo(v___x_2542_);
if (lean_obj_tag(v___x_2543_) == 0)
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2551_; 
lean_dec_ref_known(v___x_2543_, 4);
v___x_2544_ = lean_box(0);
v___x_2545_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_2546_ = l_Lean_Syntax_Range_toLspRange(v_text_2519_, v_val_2541_);
v___x_2547_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_2547_, 0, v_fst_2531_);
lean_ctor_set(v___x_2547_, 1, v___x_2545_);
lean_ctor_set(v___x_2547_, 2, v___x_2546_);
lean_ctor_set(v___x_2547_, 3, v___x_2542_);
lean_ctor_set(v___x_2547_, 4, v_ci_2520_);
lean_ctor_set(v___x_2547_, 5, v_info_2521_);
v___x_2548_ = lean_unbox(v_snd_2532_);
lean_dec(v_snd_2532_);
lean_ctor_set_uint8(v___x_2547_, sizeof(void*)*6, v___x_2548_);
v___x_2549_ = lean_array_push(v___y_2523_, v___x_2547_);
if (v_isShared_2535_ == 0)
{
lean_ctor_set(v___x_2534_, 1, v___x_2549_);
lean_ctor_set(v___x_2534_, 0, v___x_2544_);
v___x_2551_ = v___x_2534_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2544_);
lean_ctor_set(v_reuseFailAlloc_2552_, 1, v___x_2549_);
v___x_2551_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
return v___x_2551_;
}
}
else
{
lean_dec(v___x_2543_);
lean_dec(v___x_2542_);
lean_dec(v_val_2541_);
lean_del_object(v___x_2534_);
lean_dec(v_snd_2532_);
lean_dec(v_fst_2531_);
lean_dec_ref(v_info_2521_);
lean_dec_ref(v_ci_2520_);
lean_dec_ref(v_text_2519_);
goto v___jp_2524_;
}
}
}
}
v___jp_2524_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = lean_box(0);
v___x_2526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2525_);
lean_ctor_set(v___x_2526_, 1, v___y_2523_);
return v___x_2526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object* v_text_2554_, lean_object* v_ci_2555_, lean_object* v_info_2556_, lean_object* v_x_2557_, lean_object* v___y_2558_){
_start:
{
lean_object* v_res_2559_; 
v_res_2559_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(v_text_2554_, v_ci_2555_, v_info_2556_, v_x_2557_, v___y_2558_);
lean_dec_ref(v_x_2557_);
return v_res_2559_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2567_, lean_object* v___y_2568_){
_start:
{
lean_object* v___f_2569_; lean_object* v___f_2570_; lean_object* v___f_2571_; lean_object* v___f_2572_; lean_object* v___f_2573_; lean_object* v___f_2574_; lean_object* v___f_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___f_2579_; lean_object* v___f_2580_; lean_object* v___f_2581_; lean_object* v___f_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_3144__overap_2591_; lean_object* v___x_2592_; 
v___f_2569_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_2570_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_2571_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_2572_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_2573_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_2574_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_2575_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2576_, 0, v___f_2569_);
lean_ctor_set(v___x_2576_, 1, v___f_2570_);
v___x_2577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
lean_ctor_set(v___x_2577_, 1, v___f_2571_);
lean_ctor_set(v___x_2577_, 2, v___f_2572_);
lean_ctor_set(v___x_2577_, 3, v___f_2573_);
lean_ctor_set(v___x_2577_, 4, v___f_2574_);
v___x_2578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2577_);
lean_ctor_set(v___x_2578_, 1, v___f_2575_);
lean_inc_ref_n(v___x_2578_, 6);
v___f_2579_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2579_, 0, v___x_2578_);
v___f_2580_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2580_, 0, v___x_2578_);
v___f_2581_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2581_, 0, v___x_2578_);
v___f_2582_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2582_, 0, v___x_2578_);
v___x_2583_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2583_, 0, lean_box(0));
lean_closure_set(v___x_2583_, 1, lean_box(0));
lean_closure_set(v___x_2583_, 2, v___x_2578_);
v___x_2584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2583_);
lean_ctor_set(v___x_2584_, 1, v___f_2579_);
v___x_2585_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2585_, 0, lean_box(0));
lean_closure_set(v___x_2585_, 1, lean_box(0));
lean_closure_set(v___x_2585_, 2, v___x_2578_);
v___x_2586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2586_, 0, v___x_2584_);
lean_ctor_set(v___x_2586_, 1, v___x_2585_);
lean_ctor_set(v___x_2586_, 2, v___f_2580_);
lean_ctor_set(v___x_2586_, 3, v___f_2581_);
lean_ctor_set(v___x_2586_, 4, v___f_2582_);
v___x_2587_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2587_, 0, lean_box(0));
lean_closure_set(v___x_2587_, 1, lean_box(0));
lean_closure_set(v___x_2587_, 2, v___x_2578_);
v___x_2588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2588_, 0, v___x_2586_);
lean_ctor_set(v___x_2588_, 1, v___x_2587_);
v___x_2589_ = lean_box(0);
v___x_2590_ = l_instInhabitedOfMonad___redArg(v___x_2588_, v___x_2589_);
v___x_3144__overap_2591_ = lean_panic_fn_borrowed(v___x_2590_, v_msg_2567_);
lean_dec(v___x_2590_);
v___x_2592_ = lean_apply_1(v___x_3144__overap_2591_, v___y_2568_);
return v___x_2592_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2596_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2));
v___x_2597_ = lean_unsigned_to_nat(21u);
v___x_2598_ = lean_unsigned_to_nat(65u);
v___x_2599_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1));
v___x_2600_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0));
v___x_2601_ = l_mkPanicMessageWithDecl(v___x_2600_, v___x_2599_, v___x_2598_, v___x_2597_, v___x_2596_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object* v_preNode_2602_, lean_object* v_postNode_2603_, lean_object* v_x_2604_, lean_object* v_x_2605_, lean_object* v___y_2606_){
_start:
{
switch(lean_obj_tag(v_x_2605_))
{
case 0:
{
lean_object* v_i_2607_; lean_object* v_t_2608_; lean_object* v___x_2609_; 
v_i_2607_ = lean_ctor_get(v_x_2605_, 0);
lean_inc_ref(v_i_2607_);
v_t_2608_ = lean_ctor_get(v_x_2605_, 1);
lean_inc_ref(v_t_2608_);
lean_dec_ref_known(v_x_2605_, 2);
v___x_2609_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_2607_, v_x_2604_);
v_x_2604_ = v___x_2609_;
v_x_2605_ = v_t_2608_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_2604_) == 0)
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
lean_dec_ref_known(v_x_2605_, 2);
lean_dec_ref(v_postNode_2603_);
lean_dec_ref(v_preNode_2602_);
v___x_2611_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_2612_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v___x_2611_, v___y_2606_);
return v___x_2612_;
}
else
{
lean_object* v_i_2613_; lean_object* v_children_2614_; lean_object* v_val_2615_; lean_object* v___x_2616_; lean_object* v_fst_2617_; uint8_t v___x_2618_; 
v_i_2613_ = lean_ctor_get(v_x_2605_, 0);
lean_inc_ref_n(v_i_2613_, 2);
v_children_2614_ = lean_ctor_get(v_x_2605_, 1);
lean_inc_ref_n(v_children_2614_, 2);
lean_dec_ref_known(v_x_2605_, 2);
v_val_2615_ = lean_ctor_get(v_x_2604_, 0);
lean_inc_n(v_val_2615_, 2);
lean_inc_ref(v_preNode_2602_);
v___x_2616_ = lean_apply_4(v_preNode_2602_, v_val_2615_, v_i_2613_, v_children_2614_, v___y_2606_);
v_fst_2617_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_fst_2617_);
v___x_2618_ = lean_unbox(v_fst_2617_);
lean_dec(v_fst_2617_);
if (v___x_2618_ == 0)
{
lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2637_; 
lean_dec_ref(v_preNode_2602_);
v_isSharedCheck_2637_ = !lean_is_exclusive(v_x_2604_);
if (v_isSharedCheck_2637_ == 0)
{
lean_object* v_unused_2638_; 
v_unused_2638_ = lean_ctor_get(v_x_2604_, 0);
lean_dec(v_unused_2638_);
v___x_2620_ = v_x_2604_;
v_isShared_2621_ = v_isSharedCheck_2637_;
goto v_resetjp_2619_;
}
else
{
lean_dec(v_x_2604_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2637_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v_snd_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v_fst_2625_; lean_object* v_snd_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2636_; 
v_snd_2622_ = lean_ctor_get(v___x_2616_, 1);
lean_inc(v_snd_2622_);
lean_dec_ref(v___x_2616_);
v___x_2623_ = lean_box(0);
v___x_2624_ = lean_apply_5(v_postNode_2603_, v_val_2615_, v_i_2613_, v_children_2614_, v___x_2623_, v_snd_2622_);
v_fst_2625_ = lean_ctor_get(v___x_2624_, 0);
v_snd_2626_ = lean_ctor_get(v___x_2624_, 1);
v_isSharedCheck_2636_ = !lean_is_exclusive(v___x_2624_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2628_ = v___x_2624_;
v_isShared_2629_ = v_isSharedCheck_2636_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_snd_2626_);
lean_inc(v_fst_2625_);
lean_dec(v___x_2624_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2636_;
goto v_resetjp_2627_;
}
v_resetjp_2627_:
{
lean_object* v___x_2631_; 
if (v_isShared_2621_ == 0)
{
lean_ctor_set(v___x_2620_, 0, v_fst_2625_);
v___x_2631_ = v___x_2620_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v_fst_2625_);
v___x_2631_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
lean_object* v___x_2633_; 
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 0, v___x_2631_);
v___x_2633_ = v___x_2628_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_snd_2626_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
}
else
{
lean_object* v_snd_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v_fst_2644_; lean_object* v_snd_2645_; lean_object* v___x_2646_; lean_object* v_fst_2647_; lean_object* v_snd_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2656_; 
v_snd_2639_ = lean_ctor_get(v___x_2616_, 1);
lean_inc(v_snd_2639_);
lean_dec_ref(v___x_2616_);
v___x_2640_ = l_Lean_Elab_Info_updateContext_x3f(v_x_2604_, v_i_2613_);
v___x_2641_ = l_Lean_PersistentArray_toList___redArg(v_children_2614_);
v___x_2642_ = lean_box(0);
lean_inc_ref(v_postNode_2603_);
v___x_2643_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_2602_, v_postNode_2603_, v___x_2640_, v___x_2641_, v___x_2642_, v_snd_2639_);
v_fst_2644_ = lean_ctor_get(v___x_2643_, 0);
lean_inc(v_fst_2644_);
v_snd_2645_ = lean_ctor_get(v___x_2643_, 1);
lean_inc(v_snd_2645_);
lean_dec_ref(v___x_2643_);
v___x_2646_ = lean_apply_5(v_postNode_2603_, v_val_2615_, v_i_2613_, v_children_2614_, v_fst_2644_, v_snd_2645_);
v_fst_2647_ = lean_ctor_get(v___x_2646_, 0);
v_snd_2648_ = lean_ctor_get(v___x_2646_, 1);
v_isSharedCheck_2656_ = !lean_is_exclusive(v___x_2646_);
if (v_isSharedCheck_2656_ == 0)
{
v___x_2650_ = v___x_2646_;
v_isShared_2651_ = v_isSharedCheck_2656_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_snd_2648_);
lean_inc(v_fst_2647_);
lean_dec(v___x_2646_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2656_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2652_, 0, v_fst_2647_);
if (v_isShared_2651_ == 0)
{
lean_ctor_set(v___x_2650_, 0, v___x_2652_);
v___x_2654_ = v___x_2650_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_snd_2648_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
}
}
default: 
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
lean_dec_ref_known(v_x_2605_, 1);
lean_dec(v_x_2604_);
lean_dec_ref(v_postNode_2603_);
lean_dec_ref(v_preNode_2602_);
v___x_2657_ = lean_box(0);
v___x_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2657_);
lean_ctor_set(v___x_2658_, 1, v___y_2606_);
return v___x_2658_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_2659_, lean_object* v_postNode_2660_, lean_object* v___x_2661_, lean_object* v_x_2662_, lean_object* v_x_2663_, lean_object* v___y_2664_){
_start:
{
if (lean_obj_tag(v_x_2662_) == 0)
{
lean_object* v___x_2665_; lean_object* v___x_2666_; 
lean_dec(v___x_2661_);
lean_dec_ref(v_postNode_2660_);
lean_dec_ref(v_preNode_2659_);
v___x_2665_ = l_List_reverse___redArg(v_x_2663_);
v___x_2666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2666_, 0, v___x_2665_);
lean_ctor_set(v___x_2666_, 1, v___y_2664_);
return v___x_2666_;
}
else
{
lean_object* v_head_2667_; lean_object* v_tail_2668_; lean_object* v___x_2670_; uint8_t v_isShared_2671_; uint8_t v_isSharedCheck_2679_; 
v_head_2667_ = lean_ctor_get(v_x_2662_, 0);
v_tail_2668_ = lean_ctor_get(v_x_2662_, 1);
v_isSharedCheck_2679_ = !lean_is_exclusive(v_x_2662_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2670_ = v_x_2662_;
v_isShared_2671_ = v_isSharedCheck_2679_;
goto v_resetjp_2669_;
}
else
{
lean_inc(v_tail_2668_);
lean_inc(v_head_2667_);
lean_dec(v_x_2662_);
v___x_2670_ = lean_box(0);
v_isShared_2671_ = v_isSharedCheck_2679_;
goto v_resetjp_2669_;
}
v_resetjp_2669_:
{
lean_object* v___x_2672_; lean_object* v_fst_2673_; lean_object* v_snd_2674_; lean_object* v___x_2676_; 
lean_inc(v___x_2661_);
lean_inc_ref(v_postNode_2660_);
lean_inc_ref(v_preNode_2659_);
v___x_2672_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2659_, v_postNode_2660_, v___x_2661_, v_head_2667_, v___y_2664_);
v_fst_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_fst_2673_);
v_snd_2674_ = lean_ctor_get(v___x_2672_, 1);
lean_inc(v_snd_2674_);
lean_dec_ref(v___x_2672_);
if (v_isShared_2671_ == 0)
{
lean_ctor_set(v___x_2670_, 1, v_x_2663_);
lean_ctor_set(v___x_2670_, 0, v_fst_2673_);
v___x_2676_ = v___x_2670_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_fst_2673_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v_x_2663_);
v___x_2676_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
v_x_2662_ = v_tail_2668_;
v_x_2663_ = v___x_2676_;
v___y_2664_ = v_snd_2674_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object* v_postNode_2680_, lean_object* v_ci_2681_, lean_object* v_i_2682_, lean_object* v_cs_2683_, lean_object* v_x_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_apply_4(v_postNode_2680_, v_ci_2681_, v_i_2682_, v_cs_2683_, v___y_2685_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object* v_postNode_2687_, lean_object* v_ci_2688_, lean_object* v_i_2689_, lean_object* v_cs_2690_, lean_object* v_x_2691_, lean_object* v___y_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(v_postNode_2687_, v_ci_2688_, v_i_2689_, v_cs_2690_, v_x_2691_, v___y_2692_);
lean_dec(v_x_2691_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object* v_preNode_2694_, lean_object* v_postNode_2695_, lean_object* v_ctx_x3f_2696_, lean_object* v_t_2697_, lean_object* v___y_2698_){
_start:
{
lean_object* v___f_2699_; lean_object* v___x_2700_; lean_object* v_snd_2701_; lean_object* v___x_2703_; uint8_t v_isShared_2704_; uint8_t v_isSharedCheck_2709_; 
v___f_2699_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2699_, 0, v_postNode_2695_);
v___x_2700_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2694_, v___f_2699_, v_ctx_x3f_2696_, v_t_2697_, v___y_2698_);
v_snd_2701_ = lean_ctor_get(v___x_2700_, 1);
v_isSharedCheck_2709_ = !lean_is_exclusive(v___x_2700_);
if (v_isSharedCheck_2709_ == 0)
{
lean_object* v_unused_2710_; 
v_unused_2710_ = lean_ctor_get(v___x_2700_, 0);
lean_dec(v_unused_2710_);
v___x_2703_ = v___x_2700_;
v_isShared_2704_ = v_isSharedCheck_2709_;
goto v_resetjp_2702_;
}
else
{
lean_inc(v_snd_2701_);
lean_dec(v___x_2700_);
v___x_2703_ = lean_box(0);
v_isShared_2704_ = v_isSharedCheck_2709_;
goto v_resetjp_2702_;
}
v_resetjp_2702_:
{
lean_object* v___x_2705_; lean_object* v___x_2707_; 
v___x_2705_ = lean_box(0);
if (v_isShared_2704_ == 0)
{
lean_ctor_set(v___x_2703_, 0, v___x_2705_);
v___x_2707_ = v___x_2703_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2705_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_snd_2701_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
return v___x_2707_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object* v_text_2711_, lean_object* v_as_2712_, size_t v_sz_2713_, size_t v_i_2714_, lean_object* v_b_2715_, lean_object* v___y_2716_){
_start:
{
uint8_t v___x_2717_; 
v___x_2717_ = lean_usize_dec_lt(v_i_2714_, v_sz_2713_);
if (v___x_2717_ == 0)
{
lean_object* v___x_2718_; 
lean_dec_ref(v_text_2711_);
v___x_2718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2718_, 0, v_b_2715_);
lean_ctor_set(v___x_2718_, 1, v___y_2716_);
return v___x_2718_;
}
else
{
lean_object* v___x_2719_; lean_object* v___f_2720_; lean_object* v___f_2721_; lean_object* v_a_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v_snd_2725_; lean_object* v___x_2726_; size_t v___x_2727_; size_t v___x_2728_; 
v___x_2719_ = lean_box(v___x_2717_);
v___f_2720_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2720_, 0, v___x_2719_);
lean_inc_ref(v_text_2711_);
v___f_2721_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed), 5, 1);
lean_closure_set(v___f_2721_, 0, v_text_2711_);
v_a_2722_ = lean_array_uget_borrowed(v_as_2712_, v_i_2714_);
v___x_2723_ = lean_box(0);
lean_inc(v_a_2722_);
v___x_2724_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(v___f_2720_, v___f_2721_, v___x_2723_, v_a_2722_, v___y_2716_);
v_snd_2725_ = lean_ctor_get(v___x_2724_, 1);
lean_inc(v_snd_2725_);
lean_dec_ref(v___x_2724_);
v___x_2726_ = lean_box(0);
v___x_2727_ = ((size_t)1ULL);
v___x_2728_ = lean_usize_add(v_i_2714_, v___x_2727_);
v_i_2714_ = v___x_2728_;
v_b_2715_ = v___x_2726_;
v___y_2716_ = v_snd_2725_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object* v_text_2730_, lean_object* v_as_2731_, lean_object* v_sz_2732_, lean_object* v_i_2733_, lean_object* v_b_2734_, lean_object* v___y_2735_){
_start:
{
size_t v_sz_boxed_2736_; size_t v_i_boxed_2737_; lean_object* v_res_2738_; 
v_sz_boxed_2736_ = lean_unbox_usize(v_sz_2732_);
lean_dec(v_sz_2732_);
v_i_boxed_2737_ = lean_unbox_usize(v_i_2733_);
lean_dec(v_i_2733_);
v_res_2738_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2730_, v_as_2731_, v_sz_boxed_2736_, v_i_boxed_2737_, v_b_2734_, v___y_2735_);
lean_dec_ref(v_as_2731_);
return v_res_2738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object* v_text_2739_, lean_object* v_trees_2740_){
_start:
{
lean_object* v___x_2741_; size_t v_sz_2742_; size_t v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v_snd_2746_; 
v___x_2741_ = lean_box(0);
v_sz_2742_ = lean_array_size(v_trees_2740_);
v___x_2743_ = ((size_t)0ULL);
v___x_2744_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_2745_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_2739_, v_trees_2740_, v_sz_2742_, v___x_2743_, v___x_2741_, v___x_2744_);
v_snd_2746_ = lean_ctor_get(v___x_2745_, 1);
lean_inc(v_snd_2746_);
lean_dec_ref(v___x_2745_);
return v_snd_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object* v_text_2747_, lean_object* v_trees_2748_){
_start:
{
lean_object* v_res_2749_; 
v_res_2749_ = l_Lean_Server_findReferences(v_text_2747_, v_trees_2748_);
lean_dec_ref(v_trees_2748_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2750_, lean_object* v_msg_2751_, lean_object* v___y_2752_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v_msg_2751_, v___y_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object* v_00_u03b1_2754_, lean_object* v_preNode_2755_, lean_object* v_postNode_2756_, lean_object* v_x_2757_, lean_object* v_x_2758_, lean_object* v___y_2759_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_2755_, v_postNode_2756_, v_x_2757_, v_x_2758_, v___y_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2761_, lean_object* v_preNode_2762_, lean_object* v_postNode_2763_, lean_object* v___x_2764_, lean_object* v_x_2765_, lean_object* v_x_2766_, lean_object* v___y_2767_){
_start:
{
lean_object* v___x_2768_; 
v___x_2768_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_2762_, v_postNode_2763_, v___x_2764_, v_x_2765_, v_x_2766_, v___y_2767_);
return v___x_2768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object* v_a_2769_, lean_object* v_x_2770_){
_start:
{
lean_object* v_key_2771_; lean_object* v_value_2772_; lean_object* v_tail_2773_; uint8_t v___x_2774_; 
v_key_2771_ = lean_ctor_get(v_x_2770_, 0);
v_value_2772_ = lean_ctor_get(v_x_2770_, 1);
v_tail_2773_ = lean_ctor_get(v_x_2770_, 2);
v___x_2774_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2771_, v_a_2769_);
if (v___x_2774_ == 0)
{
v_x_2770_ = v_tail_2773_;
goto _start;
}
else
{
lean_inc(v_value_2772_);
return v_value_2772_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object* v_a_2776_, lean_object* v_x_2777_){
_start:
{
lean_object* v_res_2778_; 
v_res_2778_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2776_, v_x_2777_);
lean_dec(v_x_2777_);
lean_dec_ref(v_a_2776_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object* v_m_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v_buckets_2781_; lean_object* v___x_2782_; uint64_t v___x_2783_; uint64_t v___x_2784_; uint64_t v___x_2785_; uint64_t v_fold_2786_; uint64_t v___x_2787_; uint64_t v___x_2788_; uint64_t v___x_2789_; size_t v___x_2790_; size_t v___x_2791_; size_t v___x_2792_; size_t v___x_2793_; size_t v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v_buckets_2781_ = lean_ctor_get(v_m_2779_, 1);
v___x_2782_ = lean_array_get_size(v_buckets_2781_);
v___x_2783_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2780_);
v___x_2784_ = 32ULL;
v___x_2785_ = lean_uint64_shift_right(v___x_2783_, v___x_2784_);
v_fold_2786_ = lean_uint64_xor(v___x_2783_, v___x_2785_);
v___x_2787_ = 16ULL;
v___x_2788_ = lean_uint64_shift_right(v_fold_2786_, v___x_2787_);
v___x_2789_ = lean_uint64_xor(v_fold_2786_, v___x_2788_);
v___x_2790_ = lean_uint64_to_usize(v___x_2789_);
v___x_2791_ = lean_usize_of_nat(v___x_2782_);
v___x_2792_ = ((size_t)1ULL);
v___x_2793_ = lean_usize_sub(v___x_2791_, v___x_2792_);
v___x_2794_ = lean_usize_land(v___x_2790_, v___x_2793_);
v___x_2795_ = lean_array_uget_borrowed(v_buckets_2781_, v___x_2794_);
v___x_2796_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2780_, v___x_2795_);
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object* v_m_2797_, lean_object* v_a_2798_){
_start:
{
lean_object* v_res_2799_; 
v_res_2799_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2797_, v_a_2798_);
lean_dec_ref(v_a_2798_);
lean_dec_ref(v_m_2797_);
return v_res_2799_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object* v_a_2800_, lean_object* v_x_2801_){
_start:
{
if (lean_obj_tag(v_x_2801_) == 0)
{
uint8_t v___x_2802_; 
v___x_2802_ = 0;
return v___x_2802_;
}
else
{
lean_object* v_key_2803_; lean_object* v_tail_2804_; uint8_t v___x_2805_; 
v_key_2803_ = lean_ctor_get(v_x_2801_, 0);
v_tail_2804_ = lean_ctor_get(v_x_2801_, 2);
v___x_2805_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2803_, v_a_2800_);
if (v___x_2805_ == 0)
{
v_x_2801_ = v_tail_2804_;
goto _start;
}
else
{
return v___x_2805_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object* v_a_2807_, lean_object* v_x_2808_){
_start:
{
uint8_t v_res_2809_; lean_object* v_r_2810_; 
v_res_2809_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2807_, v_x_2808_);
lean_dec(v_x_2808_);
lean_dec_ref(v_a_2807_);
v_r_2810_ = lean_box(v_res_2809_);
return v_r_2810_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object* v_m_2811_, lean_object* v_a_2812_){
_start:
{
lean_object* v_buckets_2813_; lean_object* v___x_2814_; uint64_t v___x_2815_; uint64_t v___x_2816_; uint64_t v___x_2817_; uint64_t v_fold_2818_; uint64_t v___x_2819_; uint64_t v___x_2820_; uint64_t v___x_2821_; size_t v___x_2822_; size_t v___x_2823_; size_t v___x_2824_; size_t v___x_2825_; size_t v___x_2826_; lean_object* v___x_2827_; uint8_t v___x_2828_; 
v_buckets_2813_ = lean_ctor_get(v_m_2811_, 1);
v___x_2814_ = lean_array_get_size(v_buckets_2813_);
v___x_2815_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2812_);
v___x_2816_ = 32ULL;
v___x_2817_ = lean_uint64_shift_right(v___x_2815_, v___x_2816_);
v_fold_2818_ = lean_uint64_xor(v___x_2815_, v___x_2817_);
v___x_2819_ = 16ULL;
v___x_2820_ = lean_uint64_shift_right(v_fold_2818_, v___x_2819_);
v___x_2821_ = lean_uint64_xor(v_fold_2818_, v___x_2820_);
v___x_2822_ = lean_uint64_to_usize(v___x_2821_);
v___x_2823_ = lean_usize_of_nat(v___x_2814_);
v___x_2824_ = ((size_t)1ULL);
v___x_2825_ = lean_usize_sub(v___x_2823_, v___x_2824_);
v___x_2826_ = lean_usize_land(v___x_2822_, v___x_2825_);
v___x_2827_ = lean_array_uget_borrowed(v_buckets_2813_, v___x_2826_);
v___x_2828_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2812_, v___x_2827_);
return v___x_2828_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object* v_m_2829_, lean_object* v_a_2830_){
_start:
{
uint8_t v_res_2831_; lean_object* v_r_2832_; 
v_res_2831_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2829_, v_a_2830_);
lean_dec_ref(v_a_2830_);
lean_dec_ref(v_m_2829_);
v_r_2832_ = lean_box(v_res_2831_);
return v_r_2832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object* v_idMap_2833_, lean_object* v_a_2834_){
_start:
{
uint8_t v___x_2835_; 
v___x_2835_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_idMap_2833_, v_a_2834_);
if (v___x_2835_ == 0)
{
return v_a_2834_;
}
else
{
lean_object* v___x_2836_; 
v___x_2836_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_idMap_2833_, v_a_2834_);
lean_dec_ref(v_a_2834_);
v_a_2834_ = v___x_2836_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object* v_idMap_2838_, lean_object* v_a_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2838_, v_a_2839_);
lean_dec_ref(v_idMap_2838_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object* v_idMap_2841_, lean_object* v_id_2842_){
_start:
{
lean_object* v___x_2843_; 
v___x_2843_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2841_, v_id_2842_);
return v___x_2843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object* v_idMap_2844_, lean_object* v_id_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(v_idMap_2844_, v_id_2845_);
lean_dec_ref(v_idMap_2844_);
return v_res_2846_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object* v_00_u03b2_2847_, lean_object* v_m_2848_, lean_object* v_a_2849_){
_start:
{
uint8_t v___x_2850_; 
v___x_2850_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_2848_, v_a_2849_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object* v_00_u03b2_2851_, lean_object* v_m_2852_, lean_object* v_a_2853_){
_start:
{
uint8_t v_res_2854_; lean_object* v_r_2855_; 
v_res_2854_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(v_00_u03b2_2851_, v_m_2852_, v_a_2853_);
lean_dec_ref(v_a_2853_);
lean_dec_ref(v_m_2852_);
v_r_2855_ = lean_box(v_res_2854_);
return v_r_2855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object* v_00_u03b2_2856_, lean_object* v_m_2857_, lean_object* v_a_2858_, lean_object* v_hma_2859_){
_start:
{
lean_object* v___x_2860_; 
v___x_2860_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_2857_, v_a_2858_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object* v_00_u03b2_2861_, lean_object* v_m_2862_, lean_object* v_a_2863_, lean_object* v_hma_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(v_00_u03b2_2861_, v_m_2862_, v_a_2863_, v_hma_2864_);
lean_dec_ref(v_a_2863_);
lean_dec_ref(v_m_2862_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object* v_idMap_2866_, lean_object* v_inst_2867_, lean_object* v_a_2868_){
_start:
{
lean_object* v___x_2869_; 
v___x_2869_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2866_, v_a_2868_);
return v___x_2869_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object* v_idMap_2870_, lean_object* v_inst_2871_, lean_object* v_a_2872_){
_start:
{
lean_object* v_res_2873_; 
v_res_2873_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(v_idMap_2870_, v_inst_2871_, v_a_2872_);
lean_dec_ref(v_idMap_2870_);
return v_res_2873_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object* v_00_u03b2_2874_, lean_object* v_a_2875_, lean_object* v_x_2876_){
_start:
{
uint8_t v___x_2877_; 
v___x_2877_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2875_, v_x_2876_);
return v___x_2877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2878_, lean_object* v_a_2879_, lean_object* v_x_2880_){
_start:
{
uint8_t v_res_2881_; lean_object* v_r_2882_; 
v_res_2881_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(v_00_u03b2_2878_, v_a_2879_, v_x_2880_);
lean_dec(v_x_2880_);
lean_dec_ref(v_a_2879_);
v_r_2882_ = lean_box(v_res_2881_);
return v_r_2882_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object* v_00_u03b2_2883_, lean_object* v_a_2884_, lean_object* v_x_2885_, lean_object* v_x_2886_){
_start:
{
lean_object* v___x_2887_; 
v___x_2887_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_2884_, v_x_2885_);
return v___x_2887_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2888_, lean_object* v_a_2889_, lean_object* v_x_2890_, lean_object* v_x_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(v_00_u03b2_2888_, v_a_2889_, v_x_2890_, v_x_2891_);
lean_dec(v_x_2890_);
lean_dec_ref(v_a_2889_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object* v_a_2893_, lean_object* v_a_2894_){
_start:
{
if (lean_obj_tag(v_a_2893_) == 0)
{
lean_object* v___x_2895_; 
v___x_2895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2895_, 0, v_a_2894_);
return v___x_2895_;
}
else
{
if (lean_obj_tag(v_a_2894_) == 0)
{
lean_object* v_tail_2896_; 
v_tail_2896_ = lean_ctor_get(v_a_2893_, 2);
lean_inc(v_tail_2896_);
lean_dec_ref_known(v_a_2893_, 3);
v_a_2893_ = v_tail_2896_;
goto _start;
}
else
{
lean_object* v_key_2898_; 
v_key_2898_ = lean_ctor_get(v_a_2893_, 0);
if (lean_obj_tag(v_key_2898_) == 0)
{
lean_object* v_tail_2899_; 
lean_inc_ref(v_key_2898_);
lean_dec_ref_known(v_a_2894_, 2);
v_tail_2899_ = lean_ctor_get(v_a_2893_, 2);
lean_inc(v_tail_2899_);
lean_dec_ref_known(v_a_2893_, 3);
v_a_2893_ = v_tail_2899_;
v_a_2894_ = v_key_2898_;
goto _start;
}
else
{
lean_object* v_tail_2901_; 
v_tail_2901_ = lean_ctor_get(v_a_2893_, 2);
lean_inc(v_tail_2901_);
lean_dec_ref_known(v_a_2893_, 3);
v_a_2893_ = v_tail_2901_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object* v_as_2903_, size_t v_sz_2904_, size_t v_i_2905_, lean_object* v_b_2906_){
_start:
{
uint8_t v___x_2907_; 
v___x_2907_ = lean_usize_dec_lt(v_i_2905_, v_sz_2904_);
if (v___x_2907_ == 0)
{
return v_b_2906_;
}
else
{
lean_object* v_a_2908_; lean_object* v___x_2909_; 
v_a_2908_ = lean_array_uget_borrowed(v_as_2903_, v_i_2905_);
lean_inc(v_a_2908_);
v___x_2909_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(v_a_2908_, v_b_2906_);
if (lean_obj_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2909_, 1);
return v_a_2910_;
}
else
{
lean_object* v_a_2911_; size_t v___x_2912_; size_t v___x_2913_; 
v_a_2911_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2911_);
lean_dec_ref_known(v___x_2909_, 1);
v___x_2912_ = ((size_t)1ULL);
v___x_2913_ = lean_usize_add(v_i_2905_, v___x_2912_);
v_i_2905_ = v___x_2913_;
v_b_2906_ = v_a_2911_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object* v_as_2915_, lean_object* v_sz_2916_, lean_object* v_i_2917_, lean_object* v_b_2918_){
_start:
{
size_t v_sz_boxed_2919_; size_t v_i_boxed_2920_; lean_object* v_res_2921_; 
v_sz_boxed_2919_ = lean_unbox_usize(v_sz_2916_);
lean_dec(v_sz_2916_);
v_i_boxed_2920_ = lean_unbox_usize(v_i_2917_);
lean_dec(v_i_2917_);
v_res_2921_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_as_2915_, v_sz_boxed_2919_, v_i_boxed_2920_, v_b_2918_);
lean_dec_ref(v_as_2915_);
return v_res_2921_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object* v_a_2922_, lean_object* v_b_2923_, lean_object* v_x_2924_){
_start:
{
if (lean_obj_tag(v_x_2924_) == 0)
{
lean_dec(v_b_2923_);
lean_dec_ref(v_a_2922_);
return v_x_2924_;
}
else
{
lean_object* v_key_2925_; lean_object* v_value_2926_; lean_object* v_tail_2927_; lean_object* v___x_2929_; uint8_t v_isShared_2930_; uint8_t v_isSharedCheck_2939_; 
v_key_2925_ = lean_ctor_get(v_x_2924_, 0);
v_value_2926_ = lean_ctor_get(v_x_2924_, 1);
v_tail_2927_ = lean_ctor_get(v_x_2924_, 2);
v_isSharedCheck_2939_ = !lean_is_exclusive(v_x_2924_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2929_ = v_x_2924_;
v_isShared_2930_ = v_isSharedCheck_2939_;
goto v_resetjp_2928_;
}
else
{
lean_inc(v_tail_2927_);
lean_inc(v_value_2926_);
lean_inc(v_key_2925_);
lean_dec(v_x_2924_);
v___x_2929_ = lean_box(0);
v_isShared_2930_ = v_isSharedCheck_2939_;
goto v_resetjp_2928_;
}
v_resetjp_2928_:
{
uint8_t v___x_2931_; 
v___x_2931_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2925_, v_a_2922_);
if (v___x_2931_ == 0)
{
lean_object* v___x_2932_; lean_object* v___x_2934_; 
v___x_2932_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2922_, v_b_2923_, v_tail_2927_);
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 2, v___x_2932_);
v___x_2934_ = v___x_2929_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v_key_2925_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v_value_2926_);
lean_ctor_set(v_reuseFailAlloc_2935_, 2, v___x_2932_);
v___x_2934_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
return v___x_2934_;
}
}
else
{
lean_object* v___x_2937_; 
lean_dec(v_value_2926_);
lean_dec(v_key_2925_);
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v_b_2923_);
lean_ctor_set(v___x_2929_, 0, v_a_2922_);
v___x_2937_ = v___x_2929_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_a_2922_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_b_2923_);
lean_ctor_set(v_reuseFailAlloc_2938_, 2, v_tail_2927_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_2940_, lean_object* v_x_2941_){
_start:
{
if (lean_obj_tag(v_x_2941_) == 0)
{
return v_x_2940_;
}
else
{
lean_object* v_key_2942_; lean_object* v_value_2943_; lean_object* v_tail_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2967_; 
v_key_2942_ = lean_ctor_get(v_x_2941_, 0);
v_value_2943_ = lean_ctor_get(v_x_2941_, 1);
v_tail_2944_ = lean_ctor_get(v_x_2941_, 2);
v_isSharedCheck_2967_ = !lean_is_exclusive(v_x_2941_);
if (v_isSharedCheck_2967_ == 0)
{
v___x_2946_ = v_x_2941_;
v_isShared_2947_ = v_isSharedCheck_2967_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_tail_2944_);
lean_inc(v_value_2943_);
lean_inc(v_key_2942_);
lean_dec(v_x_2941_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2967_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___x_2948_; uint64_t v___x_2949_; uint64_t v___x_2950_; uint64_t v___x_2951_; uint64_t v_fold_2952_; uint64_t v___x_2953_; uint64_t v___x_2954_; uint64_t v___x_2955_; size_t v___x_2956_; size_t v___x_2957_; size_t v___x_2958_; size_t v___x_2959_; size_t v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2963_; 
v___x_2948_ = lean_array_get_size(v_x_2940_);
v___x_2949_ = l_Lean_Lsp_instHashableRefIdent_hash(v_key_2942_);
v___x_2950_ = 32ULL;
v___x_2951_ = lean_uint64_shift_right(v___x_2949_, v___x_2950_);
v_fold_2952_ = lean_uint64_xor(v___x_2949_, v___x_2951_);
v___x_2953_ = 16ULL;
v___x_2954_ = lean_uint64_shift_right(v_fold_2952_, v___x_2953_);
v___x_2955_ = lean_uint64_xor(v_fold_2952_, v___x_2954_);
v___x_2956_ = lean_uint64_to_usize(v___x_2955_);
v___x_2957_ = lean_usize_of_nat(v___x_2948_);
v___x_2958_ = ((size_t)1ULL);
v___x_2959_ = lean_usize_sub(v___x_2957_, v___x_2958_);
v___x_2960_ = lean_usize_land(v___x_2956_, v___x_2959_);
v___x_2961_ = lean_array_uget_borrowed(v_x_2940_, v___x_2960_);
lean_inc(v___x_2961_);
if (v_isShared_2947_ == 0)
{
lean_ctor_set(v___x_2946_, 2, v___x_2961_);
v___x_2963_ = v___x_2946_;
goto v_reusejp_2962_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v_key_2942_);
lean_ctor_set(v_reuseFailAlloc_2966_, 1, v_value_2943_);
lean_ctor_set(v_reuseFailAlloc_2966_, 2, v___x_2961_);
v___x_2963_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2962_;
}
v_reusejp_2962_:
{
lean_object* v___x_2964_; 
v___x_2964_ = lean_array_uset(v_x_2940_, v___x_2960_, v___x_2963_);
v_x_2940_ = v___x_2964_;
v_x_2941_ = v_tail_2944_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object* v_i_2968_, lean_object* v_source_2969_, lean_object* v_target_2970_){
_start:
{
lean_object* v___x_2971_; uint8_t v___x_2972_; 
v___x_2971_ = lean_array_get_size(v_source_2969_);
v___x_2972_ = lean_nat_dec_lt(v_i_2968_, v___x_2971_);
if (v___x_2972_ == 0)
{
lean_dec_ref(v_source_2969_);
lean_dec(v_i_2968_);
return v_target_2970_;
}
else
{
lean_object* v_es_2973_; lean_object* v___x_2974_; lean_object* v_source_2975_; lean_object* v_target_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v_es_2973_ = lean_array_fget(v_source_2969_, v_i_2968_);
v___x_2974_ = lean_box(0);
v_source_2975_ = lean_array_fset(v_source_2969_, v_i_2968_, v___x_2974_);
v_target_2976_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_2970_, v_es_2973_);
v___x_2977_ = lean_unsigned_to_nat(1u);
v___x_2978_ = lean_nat_add(v_i_2968_, v___x_2977_);
lean_dec(v_i_2968_);
v_i_2968_ = v___x_2978_;
v_source_2969_ = v_source_2975_;
v_target_2970_ = v_target_2976_;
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
if (lean_obj_tag(v_a_3038_) == 0)
{
lean_object* v___x_3040_; 
lean_dec_ref(v___x_3037_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v_a_3039_);
return v___x_3040_;
}
else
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
if (lean_obj_tag(v___x_3054_) == 0)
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
if (lean_obj_tag(v_a_3068_) == 0)
{
lean_object* v___x_3070_; 
v___x_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3070_, 0, v_a_3069_);
return v___x_3070_;
}
else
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
if (lean_obj_tag(v___x_3086_) == 0)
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
if (lean_obj_tag(v_x_3100_) == 0)
{
return v_x_3100_;
}
else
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
if (lean_obj_tag(v_x_3198_) == 0)
{
lean_inc(v_fallback_3197_);
return v_fallback_3197_;
}
else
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
if (lean_obj_tag(v_a_3252_) == 0)
{
lean_object* v___x_3254_; 
v___x_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3254_, 0, v_a_3253_);
return v___x_3254_;
}
else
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
if (lean_obj_tag(v___x_3272_) == 0)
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
if (lean_obj_tag(v_info_3372_) == 11)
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
lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___f_3412_; lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___f_3415_; lean_object* v___f_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___f_3420_; lean_object* v___f_3421_; lean_object* v___f_3422_; lean_object* v___f_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3817__overap_3432_; lean_object* v___x_3433_; 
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
v___x_3817__overap_3432_ = lean_panic_fn_borrowed(v___x_3431_, v_msg_3408_);
lean_dec(v___x_3431_);
v___x_3433_ = lean_apply_1(v___x_3817__overap_3432_, v___y_3409_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object* v_preNode_3434_, lean_object* v_postNode_3435_, lean_object* v_x_3436_, lean_object* v_x_3437_, lean_object* v___y_3438_){
_start:
{
switch(lean_obj_tag(v_x_3437_))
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
if (lean_obj_tag(v_x_3436_) == 0)
{
lean_object* v___x_3443_; lean_object* v___x_3444_; 
lean_dec_ref_known(v_x_3437_, 2);
lean_dec_ref(v_postNode_3435_);
lean_dec_ref(v_preNode_3434_);
v___x_3443_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_3444_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v___x_3443_, v___y_3438_);
return v___x_3444_;
}
else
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
if (lean_obj_tag(v_x_3494_) == 0)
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
else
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
if (lean_obj_tag(v_x_3571_) == 0)
{
lean_object* v___x_3572_; 
v___x_3572_ = lean_box(0);
return v___x_3572_;
}
else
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
if (lean_obj_tag(v___x_3621_) == 0)
{
v_a_3610_ = v___x_3620_;
v_snd_3611_ = v___y_3608_;
goto v___jp_3609_;
}
else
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
if (lean_obj_tag(v_x_3690_) == 0)
{
lean_dec(v_b_3689_);
lean_dec_ref(v_a_3688_);
return v_x_3690_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_3706_, lean_object* v_x_3707_){
_start:
{
if (lean_obj_tag(v_x_3707_) == 0)
{
return v_x_3706_;
}
else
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
lean_object* v_es_3739_; lean_object* v___x_3740_; lean_object* v_source_3741_; lean_object* v_target_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; 
v_es_3739_ = lean_array_fget(v_source_3735_, v_i_3734_);
v___x_3740_ = lean_box(0);
v_source_3741_ = lean_array_fset(v_source_3735_, v_i_3734_, v___x_3740_);
v_target_3742_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_3736_, v_es_3739_);
v___x_3743_ = lean_unsigned_to_nat(1u);
v___x_3744_ = lean_nat_add(v_i_3734_, v___x_3743_);
lean_dec(v_i_3734_);
v_i_3734_ = v___x_3744_;
v_source_3735_ = v_source_3741_;
v_target_3736_ = v_target_3742_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_3746_){
_start:
{
lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v_nbuckets_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3747_ = lean_array_get_size(v_data_3746_);
v___x_3748_ = lean_unsigned_to_nat(2u);
v_nbuckets_3749_ = lean_nat_mul(v___x_3747_, v___x_3748_);
v___x_3750_ = lean_unsigned_to_nat(0u);
v___x_3751_ = lean_box(0);
v___x_3752_ = lean_mk_array(v_nbuckets_3749_, v___x_3751_);
v___x_3753_ = lean_array_propagate_mark(v_data_3746_, v___x_3752_);
v___x_3754_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_3750_, v_data_3746_, v___x_3753_);
return v___x_3754_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_3755_, lean_object* v_x_3756_){
_start:
{
if (lean_obj_tag(v_x_3756_) == 0)
{
uint8_t v___x_3757_; 
v___x_3757_ = 0;
return v___x_3757_;
}
else
{
lean_object* v_key_3758_; lean_object* v_tail_3759_; uint8_t v___x_3760_; 
v_key_3758_ = lean_ctor_get(v_x_3756_, 0);
v_tail_3759_ = lean_ctor_get(v_x_3756_, 2);
v___x_3760_ = l_Lean_Lsp_instBEqRange_beq(v_key_3758_, v_a_3755_);
if (v___x_3760_ == 0)
{
v_x_3756_ = v_tail_3759_;
goto _start;
}
else
{
return v___x_3760_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_3762_, lean_object* v_x_3763_){
_start:
{
uint8_t v_res_3764_; lean_object* v_r_3765_; 
v_res_3764_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3762_, v_x_3763_);
lean_dec(v_x_3763_);
lean_dec_ref(v_a_3762_);
v_r_3765_ = lean_box(v_res_3764_);
return v_r_3765_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_3766_, lean_object* v_a_3767_, lean_object* v_b_3768_){
_start:
{
lean_object* v_size_3769_; lean_object* v_buckets_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3813_; 
v_size_3769_ = lean_ctor_get(v_m_3766_, 0);
v_buckets_3770_ = lean_ctor_get(v_m_3766_, 1);
v_isSharedCheck_3813_ = !lean_is_exclusive(v_m_3766_);
if (v_isSharedCheck_3813_ == 0)
{
v___x_3772_ = v_m_3766_;
v_isShared_3773_ = v_isSharedCheck_3813_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_buckets_3770_);
lean_inc(v_size_3769_);
lean_dec(v_m_3766_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3813_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3774_; uint64_t v___x_3775_; uint64_t v___x_3776_; uint64_t v___x_3777_; uint64_t v_fold_3778_; uint64_t v___x_3779_; uint64_t v___x_3780_; uint64_t v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; size_t v___x_3786_; lean_object* v_bkt_3787_; uint8_t v___x_3788_; 
v___x_3774_ = lean_array_get_size(v_buckets_3770_);
v___x_3775_ = l_Lean_Lsp_instHashableRange_hash(v_a_3767_);
v___x_3776_ = 32ULL;
v___x_3777_ = lean_uint64_shift_right(v___x_3775_, v___x_3776_);
v_fold_3778_ = lean_uint64_xor(v___x_3775_, v___x_3777_);
v___x_3779_ = 16ULL;
v___x_3780_ = lean_uint64_shift_right(v_fold_3778_, v___x_3779_);
v___x_3781_ = lean_uint64_xor(v_fold_3778_, v___x_3780_);
v___x_3782_ = lean_uint64_to_usize(v___x_3781_);
v___x_3783_ = lean_usize_of_nat(v___x_3774_);
v___x_3784_ = ((size_t)1ULL);
v___x_3785_ = lean_usize_sub(v___x_3783_, v___x_3784_);
v___x_3786_ = lean_usize_land(v___x_3782_, v___x_3785_);
v_bkt_3787_ = lean_array_uget_borrowed(v_buckets_3770_, v___x_3786_);
v___x_3788_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3767_, v_bkt_3787_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; lean_object* v_size_x27_3790_; lean_object* v___x_3791_; lean_object* v_buckets_x27_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; uint8_t v___x_3798_; 
v___x_3789_ = lean_unsigned_to_nat(1u);
v_size_x27_3790_ = lean_nat_add(v_size_3769_, v___x_3789_);
lean_dec(v_size_3769_);
lean_inc(v_bkt_3787_);
v___x_3791_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3791_, 0, v_a_3767_);
lean_ctor_set(v___x_3791_, 1, v_b_3768_);
lean_ctor_set(v___x_3791_, 2, v_bkt_3787_);
v_buckets_x27_3792_ = lean_array_uset(v_buckets_3770_, v___x_3786_, v___x_3791_);
v___x_3793_ = lean_unsigned_to_nat(4u);
v___x_3794_ = lean_nat_mul(v_size_x27_3790_, v___x_3793_);
v___x_3795_ = lean_unsigned_to_nat(3u);
v___x_3796_ = lean_nat_div(v___x_3794_, v___x_3795_);
lean_dec(v___x_3794_);
v___x_3797_ = lean_array_get_size(v_buckets_x27_3792_);
v___x_3798_ = lean_nat_dec_le(v___x_3796_, v___x_3797_);
lean_dec(v___x_3796_);
if (v___x_3798_ == 0)
{
lean_object* v_val_3799_; lean_object* v___x_3801_; 
v_val_3799_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_3792_);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v_val_3799_);
lean_ctor_set(v___x_3772_, 0, v_size_x27_3790_);
v___x_3801_ = v___x_3772_;
goto v_reusejp_3800_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v_size_x27_3790_);
lean_ctor_set(v_reuseFailAlloc_3802_, 1, v_val_3799_);
v___x_3801_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3800_;
}
v_reusejp_3800_:
{
return v___x_3801_;
}
}
else
{
lean_object* v___x_3804_; 
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v_buckets_x27_3792_);
lean_ctor_set(v___x_3772_, 0, v_size_x27_3790_);
v___x_3804_ = v___x_3772_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v_size_x27_3790_);
lean_ctor_set(v_reuseFailAlloc_3805_, 1, v_buckets_x27_3792_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
else
{
lean_object* v___x_3806_; lean_object* v_buckets_x27_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3811_; 
lean_inc(v_bkt_3787_);
v___x_3806_ = lean_box(0);
v_buckets_x27_3807_ = lean_array_uset(v_buckets_3770_, v___x_3786_, v___x_3806_);
v___x_3808_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3767_, v_b_3768_, v_bkt_3787_);
v___x_3809_ = lean_array_uset(v_buckets_x27_3807_, v___x_3786_, v___x_3808_);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v___x_3809_);
v___x_3811_ = v___x_3772_;
goto v_reusejp_3810_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v_size_3769_);
lean_ctor_set(v_reuseFailAlloc_3812_, 1, v___x_3809_);
v___x_3811_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3810_;
}
v_reusejp_3810_:
{
return v___x_3811_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_3814_, size_t v_sz_3815_, size_t v_i_3816_, lean_object* v_b_3817_){
_start:
{
lean_object* v_a_3819_; uint8_t v___x_3823_; 
v___x_3823_ = lean_usize_dec_lt(v_i_3816_, v_sz_3815_);
if (v___x_3823_ == 0)
{
return v_b_3817_;
}
else
{
lean_object* v_a_3824_; uint8_t v_isBinder_3825_; 
v_a_3824_ = lean_array_uget_borrowed(v_as_3814_, v_i_3816_);
v_isBinder_3825_ = lean_ctor_get_uint8(v_a_3824_, sizeof(void*)*6);
if (v_isBinder_3825_ == 0)
{
v_a_3819_ = v_b_3817_;
goto v___jp_3818_;
}
else
{
lean_object* v_ident_3826_; lean_object* v_range_3827_; lean_object* v___x_3828_; 
v_ident_3826_ = lean_ctor_get(v_a_3824_, 0);
v_range_3827_ = lean_ctor_get(v_a_3824_, 2);
lean_inc_ref(v_ident_3826_);
lean_inc_ref(v_range_3827_);
v___x_3828_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_3817_, v_range_3827_, v_ident_3826_);
v_a_3819_ = v___x_3828_;
goto v___jp_3818_;
}
}
v___jp_3818_:
{
size_t v___x_3820_; size_t v___x_3821_; 
v___x_3820_ = ((size_t)1ULL);
v___x_3821_ = lean_usize_add(v_i_3816_, v___x_3820_);
v_i_3816_ = v___x_3821_;
v_b_3817_ = v_a_3819_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_3829_, lean_object* v_sz_3830_, lean_object* v_i_3831_, lean_object* v_b_3832_){
_start:
{
size_t v_sz_boxed_3833_; size_t v_i_boxed_3834_; lean_object* v_res_3835_; 
v_sz_boxed_3833_ = lean_unbox_usize(v_sz_3830_);
lean_dec(v_sz_3830_);
v_i_boxed_3834_ = lean_unbox_usize(v_i_3831_);
lean_dec(v_i_3831_);
v_res_3835_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_3829_, v_sz_boxed_3833_, v_i_boxed_3834_, v_b_3832_);
lean_dec_ref(v_as_3829_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_3836_, lean_object* v_as_3837_, size_t v_sz_3838_, size_t v_i_3839_, lean_object* v_b_3840_){
_start:
{
lean_object* v_a_3842_; uint8_t v___x_3846_; 
v___x_3846_ = lean_usize_dec_lt(v_i_3839_, v_sz_3838_);
if (v___x_3846_ == 0)
{
return v_b_3840_;
}
else
{
lean_object* v_a_3847_; lean_object* v_ident_3848_; lean_object* v_range_3849_; lean_object* v_stx_3850_; lean_object* v_ci_3851_; lean_object* v_info_3852_; uint8_t v_isBinder_3853_; uint8_t v___x_3854_; 
v_a_3847_ = lean_array_uget(v_as_3837_, v_i_3839_);
v_ident_3848_ = lean_ctor_get(v_a_3847_, 0);
v_range_3849_ = lean_ctor_get(v_a_3847_, 2);
v_stx_3850_ = lean_ctor_get(v_a_3847_, 3);
v_ci_3851_ = lean_ctor_get(v_a_3847_, 4);
v_info_3852_ = lean_ctor_get(v_a_3847_, 5);
v_isBinder_3853_ = lean_ctor_get_uint8(v_a_3847_, sizeof(void*)*6);
v___x_3854_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_3836_, v_ident_3848_);
if (v___x_3854_ == 0)
{
lean_object* v___x_3855_; 
v___x_3855_ = lean_array_push(v_b_3840_, v_a_3847_);
v_a_3842_ = v___x_3855_;
goto v___jp_3841_;
}
else
{
lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3867_; 
lean_inc_ref(v_info_3852_);
lean_inc_ref(v_ci_3851_);
lean_inc(v_stx_3850_);
lean_inc_ref(v_range_3849_);
lean_inc_ref(v_ident_3848_);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_a_3847_);
if (v_isSharedCheck_3867_ == 0)
{
lean_object* v_unused_3868_; lean_object* v_unused_3869_; lean_object* v_unused_3870_; lean_object* v_unused_3871_; lean_object* v_unused_3872_; lean_object* v_unused_3873_; 
v_unused_3868_ = lean_ctor_get(v_a_3847_, 5);
lean_dec(v_unused_3868_);
v_unused_3869_ = lean_ctor_get(v_a_3847_, 4);
lean_dec(v_unused_3869_);
v_unused_3870_ = lean_ctor_get(v_a_3847_, 3);
lean_dec(v_unused_3870_);
v_unused_3871_ = lean_ctor_get(v_a_3847_, 2);
lean_dec(v_unused_3871_);
v_unused_3872_ = lean_ctor_get(v_a_3847_, 1);
lean_dec(v_unused_3872_);
v_unused_3873_ = lean_ctor_get(v_a_3847_, 0);
lean_dec(v_unused_3873_);
v___x_3857_ = v_a_3847_;
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
else
{
lean_dec(v_a_3847_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3864_; 
lean_inc_ref(v_ident_3848_);
v___x_3859_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_3836_, v_ident_3848_);
v___x_3860_ = lean_unsigned_to_nat(1u);
v___x_3861_ = lean_mk_empty_array_with_capacity(v___x_3860_);
v___x_3862_ = lean_array_push(v___x_3861_, v_ident_3848_);
if (v_isShared_3858_ == 0)
{
lean_ctor_set(v___x_3857_, 1, v___x_3862_);
lean_ctor_set(v___x_3857_, 0, v___x_3859_);
v___x_3864_ = v___x_3857_;
goto v_reusejp_3863_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v___x_3859_);
lean_ctor_set(v_reuseFailAlloc_3866_, 1, v___x_3862_);
lean_ctor_set(v_reuseFailAlloc_3866_, 2, v_range_3849_);
lean_ctor_set(v_reuseFailAlloc_3866_, 3, v_stx_3850_);
lean_ctor_set(v_reuseFailAlloc_3866_, 4, v_ci_3851_);
lean_ctor_set(v_reuseFailAlloc_3866_, 5, v_info_3852_);
lean_ctor_set_uint8(v_reuseFailAlloc_3866_, sizeof(void*)*6, v_isBinder_3853_);
v___x_3864_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3863_;
}
v_reusejp_3863_:
{
lean_object* v___x_3865_; 
v___x_3865_ = lean_array_push(v_b_3840_, v___x_3864_);
v_a_3842_ = v___x_3865_;
goto v___jp_3841_;
}
}
}
}
v___jp_3841_:
{
size_t v___x_3843_; size_t v___x_3844_; 
v___x_3843_ = ((size_t)1ULL);
v___x_3844_ = lean_usize_add(v_i_3839_, v___x_3843_);
v_i_3839_ = v___x_3844_;
v_b_3840_ = v_a_3842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_3874_, lean_object* v_as_3875_, lean_object* v_sz_3876_, lean_object* v_i_3877_, lean_object* v_b_3878_){
_start:
{
size_t v_sz_boxed_3879_; size_t v_i_boxed_3880_; lean_object* v_res_3881_; 
v_sz_boxed_3879_ = lean_unbox_usize(v_sz_3876_);
lean_dec(v_sz_3876_);
v_i_boxed_3880_ = lean_unbox_usize(v_i_3877_);
lean_dec(v_i_3877_);
v_res_3881_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3874_, v_as_3875_, v_sz_boxed_3879_, v_i_boxed_3880_, v_b_3878_);
lean_dec_ref(v_as_3875_);
lean_dec_ref(v___x_3874_);
return v_res_3881_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3882_ = lean_box(0);
v___x_3883_ = lean_unsigned_to_nat(16u);
v___x_3884_ = lean_mk_array(v___x_3883_, v___x_3882_);
return v___x_3884_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v_posMap_3887_; 
v___x_3885_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_3886_ = lean_unsigned_to_nat(0u);
v_posMap_3887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_3887_, 0, v___x_3886_);
lean_ctor_set(v_posMap_3887_, 1, v___x_3885_);
return v_posMap_3887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_3888_, lean_object* v_refs_3889_){
_start:
{
lean_object* v_posMap_3890_; size_t v_sz_3891_; size_t v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; 
v_posMap_3890_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_3891_ = lean_array_size(v_refs_3889_);
v___x_3892_ = ((size_t)0ULL);
v___x_3893_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_3889_, v_sz_3891_, v___x_3892_, v_posMap_3890_);
v___x_3894_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_3888_, v_refs_3889_, v___x_3893_);
lean_dec_ref(v___x_3893_);
v___x_3895_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_3894_);
lean_dec_ref(v___x_3894_);
v___x_3896_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3897_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_3895_, v_refs_3889_, v_sz_3891_, v___x_3892_, v___x_3896_);
lean_dec_ref(v___x_3895_);
return v___x_3897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_3898_, lean_object* v_refs_3899_){
_start:
{
lean_object* v_res_3900_; 
v_res_3900_ = l_Lean_Server_combineIdents(v_trees_3898_, v_refs_3899_);
lean_dec_ref(v_refs_3899_);
lean_dec_ref(v_trees_3898_);
return v_res_3900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_3901_, lean_object* v_m_3902_, lean_object* v_a_3903_, lean_object* v_b_3904_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_3902_, v_a_3903_, v_b_3904_);
return v___x_3905_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_3906_, lean_object* v_a_3907_, lean_object* v_x_3908_){
_start:
{
uint8_t v___x_3909_; 
v___x_3909_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_3907_, v_x_3908_);
return v___x_3909_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3910_, lean_object* v_a_3911_, lean_object* v_x_3912_){
_start:
{
uint8_t v_res_3913_; lean_object* v_r_3914_; 
v_res_3913_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_3910_, v_a_3911_, v_x_3912_);
lean_dec(v_x_3912_);
lean_dec_ref(v_a_3911_);
v_r_3914_ = lean_box(v_res_3913_);
return v_r_3914_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_3915_, lean_object* v_data_3916_){
_start:
{
lean_object* v___x_3917_; 
v___x_3917_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_3916_);
return v___x_3917_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_3918_, lean_object* v_a_3919_, lean_object* v_b_3920_, lean_object* v_x_3921_){
_start:
{
lean_object* v___x_3922_; 
v___x_3922_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_3919_, v_b_3920_, v_x_3921_);
return v___x_3922_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3923_, lean_object* v_i_3924_, lean_object* v_source_3925_, lean_object* v_target_3926_){
_start:
{
lean_object* v___x_3927_; 
v___x_3927_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_3924_, v_source_3925_, v_target_3926_);
return v___x_3927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_3928_, lean_object* v_x_3929_, lean_object* v_x_3930_){
_start:
{
lean_object* v___x_3931_; 
v___x_3931_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_3929_, v_x_3930_);
return v___x_3931_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object* v_hi_3932_, lean_object* v_pivot_3933_, lean_object* v_as_3934_, lean_object* v_i_3935_, lean_object* v_k_3936_){
_start:
{
uint8_t v___x_3941_; 
v___x_3941_ = lean_nat_dec_lt(v_k_3936_, v_hi_3932_);
if (v___x_3941_ == 0)
{
lean_object* v___x_3942_; lean_object* v___x_3943_; 
lean_dec(v_k_3936_);
v___x_3942_ = lean_array_fswap(v_as_3934_, v_i_3935_, v_hi_3932_);
v___x_3943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3943_, 0, v_i_3935_);
lean_ctor_set(v___x_3943_, 1, v___x_3942_);
return v___x_3943_;
}
else
{
lean_object* v___x_3944_; lean_object* v_range_3945_; lean_object* v_range_3946_; uint8_t v___x_3947_; 
v___x_3944_ = lean_array_fget_borrowed(v_as_3934_, v_k_3936_);
v_range_3945_ = lean_ctor_get(v___x_3944_, 2);
v_range_3946_ = lean_ctor_get(v_pivot_3933_, 2);
v___x_3947_ = l_Lean_Lsp_instOrdRange_ord(v_range_3945_, v_range_3946_);
if (v___x_3947_ == 0)
{
lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3948_ = lean_array_fswap(v_as_3934_, v_i_3935_, v_k_3936_);
v___x_3949_ = lean_unsigned_to_nat(1u);
v___x_3950_ = lean_nat_add(v_i_3935_, v___x_3949_);
lean_dec(v_i_3935_);
v___x_3951_ = lean_nat_add(v_k_3936_, v___x_3949_);
lean_dec(v_k_3936_);
v_as_3934_ = v___x_3948_;
v_i_3935_ = v___x_3950_;
v_k_3936_ = v___x_3951_;
goto _start;
}
else
{
goto v___jp_3937_;
}
}
v___jp_3937_:
{
lean_object* v___x_3938_; lean_object* v___x_3939_; 
v___x_3938_ = lean_unsigned_to_nat(1u);
v___x_3939_ = lean_nat_add(v_k_3936_, v___x_3938_);
lean_dec(v_k_3936_);
v_k_3936_ = v___x_3939_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object* v_hi_3953_, lean_object* v_pivot_3954_, lean_object* v_as_3955_, lean_object* v_i_3956_, lean_object* v_k_3957_){
_start:
{
lean_object* v_res_3958_; 
v_res_3958_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3953_, v_pivot_3954_, v_as_3955_, v_i_3956_, v_k_3957_);
lean_dec_ref(v_pivot_3954_);
lean_dec(v_hi_3953_);
return v_res_3958_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_3959_, lean_object* v_x1_3960_, lean_object* v_x2_3961_){
_start:
{
lean_object* v_range_3962_; lean_object* v_range_3963_; uint8_t v___x_3964_; 
v_range_3962_ = lean_ctor_get(v_x1_3960_, 2);
v_range_3963_ = lean_ctor_get(v_x2_3961_, 2);
v___x_3964_ = l_Lean_Lsp_instOrdRange_ord(v_range_3962_, v_range_3963_);
if (v___x_3964_ == 0)
{
return v___x_3959_;
}
else
{
uint8_t v___x_3965_; 
v___x_3965_ = 0;
return v___x_3965_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_3966_, lean_object* v_x1_3967_, lean_object* v_x2_3968_){
_start:
{
uint8_t v___x_2172__boxed_3969_; uint8_t v_res_3970_; lean_object* v_r_3971_; 
v___x_2172__boxed_3969_ = lean_unbox(v___x_3966_);
v_res_3970_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2172__boxed_3969_, v_x1_3967_, v_x2_3968_);
lean_dec_ref(v_x2_3968_);
lean_dec_ref(v_x1_3967_);
v_r_3971_ = lean_box(v_res_3970_);
return v_r_3971_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_n_3972_, lean_object* v_as_3973_, lean_object* v_lo_3974_, lean_object* v_hi_3975_){
_start:
{
lean_object* v___y_3977_; uint8_t v___x_3987_; 
v___x_3987_ = lean_nat_dec_lt(v_lo_3974_, v_hi_3975_);
if (v___x_3987_ == 0)
{
lean_dec(v_lo_3974_);
return v_as_3973_;
}
else
{
lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v_mid_3990_; lean_object* v___y_3992_; lean_object* v___y_3998_; lean_object* v___x_4003_; lean_object* v___x_4004_; uint8_t v___x_4005_; 
v___x_3988_ = lean_nat_add(v_lo_3974_, v_hi_3975_);
v___x_3989_ = lean_unsigned_to_nat(1u);
v_mid_3990_ = lean_nat_shiftr(v___x_3988_, v___x_3989_);
lean_dec(v___x_3988_);
v___x_4003_ = lean_array_fget_borrowed(v_as_3973_, v_mid_3990_);
v___x_4004_ = lean_array_fget_borrowed(v_as_3973_, v_lo_3974_);
v___x_4005_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3987_, v___x_4003_, v___x_4004_);
if (v___x_4005_ == 0)
{
v___y_3998_ = v_as_3973_;
goto v___jp_3997_;
}
else
{
lean_object* v___x_4006_; 
v___x_4006_ = lean_array_fswap(v_as_3973_, v_lo_3974_, v_mid_3990_);
v___y_3998_ = v___x_4006_;
goto v___jp_3997_;
}
v___jp_3991_:
{
lean_object* v___x_3993_; lean_object* v___x_3994_; uint8_t v___x_3995_; 
v___x_3993_ = lean_array_fget_borrowed(v___y_3992_, v_mid_3990_);
v___x_3994_ = lean_array_fget_borrowed(v___y_3992_, v_hi_3975_);
v___x_3995_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3987_, v___x_3993_, v___x_3994_);
if (v___x_3995_ == 0)
{
lean_dec(v_mid_3990_);
v___y_3977_ = v___y_3992_;
goto v___jp_3976_;
}
else
{
lean_object* v___x_3996_; 
v___x_3996_ = lean_array_fswap(v___y_3992_, v_mid_3990_, v_hi_3975_);
lean_dec(v_mid_3990_);
v___y_3977_ = v___x_3996_;
goto v___jp_3976_;
}
}
v___jp_3997_:
{
lean_object* v___x_3999_; lean_object* v___x_4000_; uint8_t v___x_4001_; 
v___x_3999_ = lean_array_fget_borrowed(v___y_3998_, v_hi_3975_);
v___x_4000_ = lean_array_fget_borrowed(v___y_3998_, v_lo_3974_);
v___x_4001_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_3987_, v___x_3999_, v___x_4000_);
if (v___x_4001_ == 0)
{
v___y_3992_ = v___y_3998_;
goto v___jp_3991_;
}
else
{
lean_object* v___x_4002_; 
v___x_4002_ = lean_array_fswap(v___y_3998_, v_lo_3974_, v_hi_3975_);
v___y_3992_ = v___x_4002_;
goto v___jp_3991_;
}
}
}
v___jp_3976_:
{
lean_object* v_pivot_3978_; lean_object* v___x_3979_; lean_object* v_fst_3980_; lean_object* v_snd_3981_; uint8_t v___x_3982_; 
v_pivot_3978_ = lean_array_fget(v___y_3977_, v_hi_3975_);
lean_inc_n(v_lo_3974_, 2);
v___x_3979_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3975_, v_pivot_3978_, v___y_3977_, v_lo_3974_, v_lo_3974_);
lean_dec(v_pivot_3978_);
v_fst_3980_ = lean_ctor_get(v___x_3979_, 0);
lean_inc(v_fst_3980_);
v_snd_3981_ = lean_ctor_get(v___x_3979_, 1);
lean_inc(v_snd_3981_);
lean_dec_ref(v___x_3979_);
v___x_3982_ = lean_nat_dec_le(v_hi_3975_, v_fst_3980_);
if (v___x_3982_ == 0)
{
lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3983_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_3972_, v_snd_3981_, v_lo_3974_, v_fst_3980_);
v___x_3984_ = lean_unsigned_to_nat(1u);
v___x_3985_ = lean_nat_add(v_fst_3980_, v___x_3984_);
lean_dec(v_fst_3980_);
v_as_3973_ = v___x_3983_;
v_lo_3974_ = v___x_3985_;
goto _start;
}
else
{
lean_dec(v_fst_3980_);
lean_dec(v_lo_3974_);
return v_snd_3981_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_n_4007_, lean_object* v_as_4008_, lean_object* v_lo_4009_, lean_object* v_hi_4010_){
_start:
{
lean_object* v_res_4011_; 
v_res_4011_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4007_, v_as_4008_, v_lo_4009_, v_hi_4010_);
lean_dec(v_hi_4010_);
lean_dec(v_n_4007_);
return v_res_4011_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object* v_x_4012_, lean_object* v_x_4013_){
_start:
{
if (lean_obj_tag(v_x_4013_) == 0)
{
return v_x_4012_;
}
else
{
lean_object* v_key_4014_; lean_object* v_snd_4015_; lean_object* v_value_4016_; lean_object* v_tail_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4057_; 
v_key_4014_ = lean_ctor_get(v_x_4013_, 0);
lean_inc(v_key_4014_);
v_snd_4015_ = lean_ctor_get(v_key_4014_, 1);
v_value_4016_ = lean_ctor_get(v_x_4013_, 1);
v_tail_4017_ = lean_ctor_get(v_x_4013_, 2);
v_isSharedCheck_4057_ = !lean_is_exclusive(v_x_4013_);
if (v_isSharedCheck_4057_ == 0)
{
lean_object* v_unused_4058_; 
v_unused_4058_ = lean_ctor_get(v_x_4013_, 0);
lean_dec(v_unused_4058_);
v___x_4019_ = v_x_4013_;
v_isShared_4020_ = v_isSharedCheck_4057_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_tail_4017_);
lean_inc(v_value_4016_);
lean_dec(v_x_4013_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4057_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
lean_object* v_fst_4021_; lean_object* v_fst_4022_; lean_object* v_snd_4023_; lean_object* v___x_4024_; uint64_t v___x_4025_; uint64_t v___y_4027_; uint64_t v___y_4049_; 
v_fst_4021_ = lean_ctor_get(v_key_4014_, 0);
v_fst_4022_ = lean_ctor_get(v_snd_4015_, 0);
v_snd_4023_ = lean_ctor_get(v_snd_4015_, 1);
v___x_4024_ = lean_array_get_size(v_x_4012_);
v___x_4025_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4021_);
if (lean_obj_tag(v_fst_4022_) == 0)
{
uint64_t v___x_4052_; 
v___x_4052_ = 11ULL;
v___y_4027_ = v___x_4052_;
goto v___jp_4026_;
}
else
{
lean_object* v_val_4053_; uint8_t v___x_4054_; 
v_val_4053_ = lean_ctor_get(v_fst_4022_, 0);
v___x_4054_ = lean_unbox(v_val_4053_);
if (v___x_4054_ == 0)
{
uint64_t v___x_4055_; 
v___x_4055_ = 13ULL;
v___y_4049_ = v___x_4055_;
goto v___jp_4048_;
}
else
{
uint64_t v___x_4056_; 
v___x_4056_ = 11ULL;
v___y_4049_ = v___x_4056_;
goto v___jp_4048_;
}
}
v___jp_4026_:
{
uint64_t v___x_4028_; uint64_t v___x_4029_; uint64_t v___x_4030_; uint64_t v___x_4031_; uint64_t v___x_4032_; uint64_t v_fold_4033_; uint64_t v___x_4034_; uint64_t v___x_4035_; uint64_t v___x_4036_; size_t v___x_4037_; size_t v___x_4038_; size_t v___x_4039_; size_t v___x_4040_; size_t v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4044_; 
v___x_4028_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4023_);
v___x_4029_ = lean_uint64_mix_hash(v___y_4027_, v___x_4028_);
v___x_4030_ = lean_uint64_mix_hash(v___x_4025_, v___x_4029_);
v___x_4031_ = 32ULL;
v___x_4032_ = lean_uint64_shift_right(v___x_4030_, v___x_4031_);
v_fold_4033_ = lean_uint64_xor(v___x_4030_, v___x_4032_);
v___x_4034_ = 16ULL;
v___x_4035_ = lean_uint64_shift_right(v_fold_4033_, v___x_4034_);
v___x_4036_ = lean_uint64_xor(v_fold_4033_, v___x_4035_);
v___x_4037_ = lean_uint64_to_usize(v___x_4036_);
v___x_4038_ = lean_usize_of_nat(v___x_4024_);
v___x_4039_ = ((size_t)1ULL);
v___x_4040_ = lean_usize_sub(v___x_4038_, v___x_4039_);
v___x_4041_ = lean_usize_land(v___x_4037_, v___x_4040_);
v___x_4042_ = lean_array_uget_borrowed(v_x_4012_, v___x_4041_);
lean_inc(v___x_4042_);
if (v_isShared_4020_ == 0)
{
lean_ctor_set(v___x_4019_, 2, v___x_4042_);
v___x_4044_ = v___x_4019_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v_key_4014_);
lean_ctor_set(v_reuseFailAlloc_4047_, 1, v_value_4016_);
lean_ctor_set(v_reuseFailAlloc_4047_, 2, v___x_4042_);
v___x_4044_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
lean_object* v___x_4045_; 
v___x_4045_ = lean_array_uset(v_x_4012_, v___x_4041_, v___x_4044_);
v_x_4012_ = v___x_4045_;
v_x_4013_ = v_tail_4017_;
goto _start;
}
}
v___jp_4048_:
{
uint64_t v___x_4050_; uint64_t v___x_4051_; 
v___x_4050_ = 13ULL;
v___x_4051_ = lean_uint64_mix_hash(v___y_4049_, v___x_4050_);
v___y_4027_ = v___x_4051_;
goto v___jp_4026_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object* v_i_4059_, lean_object* v_source_4060_, lean_object* v_target_4061_){
_start:
{
lean_object* v___x_4062_; uint8_t v___x_4063_; 
v___x_4062_ = lean_array_get_size(v_source_4060_);
v___x_4063_ = lean_nat_dec_lt(v_i_4059_, v___x_4062_);
if (v___x_4063_ == 0)
{
lean_dec_ref(v_source_4060_);
lean_dec(v_i_4059_);
return v_target_4061_;
}
else
{
lean_object* v_es_4064_; lean_object* v___x_4065_; lean_object* v_source_4066_; lean_object* v_target_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
v_es_4064_ = lean_array_fget(v_source_4060_, v_i_4059_);
v___x_4065_ = lean_box(0);
v_source_4066_ = lean_array_fset(v_source_4060_, v_i_4059_, v___x_4065_);
v_target_4067_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_target_4061_, v_es_4064_);
v___x_4068_ = lean_unsigned_to_nat(1u);
v___x_4069_ = lean_nat_add(v_i_4059_, v___x_4068_);
lean_dec(v_i_4059_);
v_i_4059_ = v___x_4069_;
v_source_4060_ = v_source_4066_;
v_target_4061_ = v_target_4067_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object* v_data_4071_){
_start:
{
lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v_nbuckets_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; 
v___x_4072_ = lean_array_get_size(v_data_4071_);
v___x_4073_ = lean_unsigned_to_nat(2u);
v_nbuckets_4074_ = lean_nat_mul(v___x_4072_, v___x_4073_);
v___x_4075_ = lean_unsigned_to_nat(0u);
v___x_4076_ = lean_box(0);
v___x_4077_ = lean_mk_array(v_nbuckets_4074_, v___x_4076_);
v___x_4078_ = lean_array_propagate_mark(v_data_4071_, v___x_4077_);
v___x_4079_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v___x_4075_, v_data_4071_, v___x_4078_);
return v___x_4079_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object* v_x_4080_, lean_object* v_x_4081_){
_start:
{
if (lean_obj_tag(v_x_4080_) == 0)
{
if (lean_obj_tag(v_x_4081_) == 0)
{
uint8_t v___x_4082_; 
v___x_4082_ = 1;
return v___x_4082_;
}
else
{
uint8_t v___x_4083_; 
v___x_4083_ = 0;
return v___x_4083_;
}
}
else
{
if (lean_obj_tag(v_x_4081_) == 0)
{
uint8_t v___x_4084_; 
v___x_4084_ = 0;
return v___x_4084_;
}
else
{
lean_object* v_val_4085_; uint8_t v___x_4086_; 
v_val_4085_ = lean_ctor_get(v_x_4081_, 0);
v___x_4086_ = lean_unbox(v_val_4085_);
if (v___x_4086_ == 0)
{
lean_object* v_val_4087_; uint8_t v___x_4088_; 
v_val_4087_ = lean_ctor_get(v_x_4080_, 0);
v___x_4088_ = lean_unbox(v_val_4087_);
if (v___x_4088_ == 0)
{
uint8_t v___x_4089_; 
v___x_4089_ = 1;
return v___x_4089_;
}
else
{
uint8_t v___x_4090_; 
v___x_4090_ = lean_unbox(v_val_4085_);
return v___x_4090_;
}
}
else
{
lean_object* v_val_4091_; uint8_t v___x_4092_; 
v_val_4091_ = lean_ctor_get(v_x_4080_, 0);
v___x_4092_ = lean_unbox(v_val_4091_);
return v___x_4092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object* v_x_4093_, lean_object* v_x_4094_){
_start:
{
uint8_t v_res_4095_; lean_object* v_r_4096_; 
v_res_4095_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_x_4093_, v_x_4094_);
lean_dec(v_x_4094_);
lean_dec(v_x_4093_);
v_r_4096_ = lean_box(v_res_4095_);
return v_r_4096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object* v_a_4097_, lean_object* v_x_4098_){
_start:
{
if (lean_obj_tag(v_x_4098_) == 0)
{
lean_object* v___x_4099_; 
v___x_4099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4099_, 0, v_a_4097_);
return v___x_4099_;
}
else
{
lean_object* v_val_4100_; lean_object* v___x_4102_; uint8_t v_isShared_4103_; uint8_t v_isSharedCheck_4128_; 
v_val_4100_ = lean_ctor_get(v_x_4098_, 0);
v_isSharedCheck_4128_ = !lean_is_exclusive(v_x_4098_);
if (v_isSharedCheck_4128_ == 0)
{
v___x_4102_ = v_x_4098_;
v_isShared_4103_ = v_isSharedCheck_4128_;
goto v_resetjp_4101_;
}
else
{
lean_inc(v_val_4100_);
lean_dec(v_x_4098_);
v___x_4102_ = lean_box(0);
v_isShared_4103_ = v_isSharedCheck_4128_;
goto v_resetjp_4101_;
}
v_resetjp_4101_:
{
lean_object* v_ident_4104_; lean_object* v_aliases_4105_; lean_object* v_range_4106_; lean_object* v_stx_4107_; lean_object* v_ci_4108_; lean_object* v_info_4109_; uint8_t v_isBinder_4110_; lean_object* v_aliases_4111_; lean_object* v___x_4113_; uint8_t v_isShared_4114_; uint8_t v_isSharedCheck_4122_; 
v_ident_4104_ = lean_ctor_get(v_val_4100_, 0);
lean_inc_ref(v_ident_4104_);
v_aliases_4105_ = lean_ctor_get(v_val_4100_, 1);
lean_inc_ref(v_aliases_4105_);
v_range_4106_ = lean_ctor_get(v_val_4100_, 2);
lean_inc_ref(v_range_4106_);
v_stx_4107_ = lean_ctor_get(v_val_4100_, 3);
lean_inc(v_stx_4107_);
v_ci_4108_ = lean_ctor_get(v_val_4100_, 4);
lean_inc_ref(v_ci_4108_);
v_info_4109_ = lean_ctor_get(v_val_4100_, 5);
lean_inc_ref(v_info_4109_);
v_isBinder_4110_ = lean_ctor_get_uint8(v_val_4100_, sizeof(void*)*6);
lean_dec(v_val_4100_);
v_aliases_4111_ = lean_ctor_get(v_a_4097_, 1);
v_isSharedCheck_4122_ = !lean_is_exclusive(v_a_4097_);
if (v_isSharedCheck_4122_ == 0)
{
lean_object* v_unused_4123_; lean_object* v_unused_4124_; lean_object* v_unused_4125_; lean_object* v_unused_4126_; lean_object* v_unused_4127_; 
v_unused_4123_ = lean_ctor_get(v_a_4097_, 5);
lean_dec(v_unused_4123_);
v_unused_4124_ = lean_ctor_get(v_a_4097_, 4);
lean_dec(v_unused_4124_);
v_unused_4125_ = lean_ctor_get(v_a_4097_, 3);
lean_dec(v_unused_4125_);
v_unused_4126_ = lean_ctor_get(v_a_4097_, 2);
lean_dec(v_unused_4126_);
v_unused_4127_ = lean_ctor_get(v_a_4097_, 0);
lean_dec(v_unused_4127_);
v___x_4113_ = v_a_4097_;
v_isShared_4114_ = v_isSharedCheck_4122_;
goto v_resetjp_4112_;
}
else
{
lean_inc(v_aliases_4111_);
lean_dec(v_a_4097_);
v___x_4113_ = lean_box(0);
v_isShared_4114_ = v_isSharedCheck_4122_;
goto v_resetjp_4112_;
}
v_resetjp_4112_:
{
lean_object* v___x_4115_; lean_object* v___x_4117_; 
v___x_4115_ = l_Array_append___redArg(v_aliases_4105_, v_aliases_4111_);
lean_dec_ref(v_aliases_4111_);
if (v_isShared_4114_ == 0)
{
lean_ctor_set(v___x_4113_, 5, v_info_4109_);
lean_ctor_set(v___x_4113_, 4, v_ci_4108_);
lean_ctor_set(v___x_4113_, 3, v_stx_4107_);
lean_ctor_set(v___x_4113_, 2, v_range_4106_);
lean_ctor_set(v___x_4113_, 1, v___x_4115_);
lean_ctor_set(v___x_4113_, 0, v_ident_4104_);
v___x_4117_ = v___x_4113_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v_ident_4104_);
lean_ctor_set(v_reuseFailAlloc_4121_, 1, v___x_4115_);
lean_ctor_set(v_reuseFailAlloc_4121_, 2, v_range_4106_);
lean_ctor_set(v_reuseFailAlloc_4121_, 3, v_stx_4107_);
lean_ctor_set(v_reuseFailAlloc_4121_, 4, v_ci_4108_);
lean_ctor_set(v_reuseFailAlloc_4121_, 5, v_info_4109_);
v___x_4117_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
lean_object* v___x_4119_; 
lean_ctor_set_uint8(v___x_4117_, sizeof(void*)*6, v_isBinder_4110_);
if (v_isShared_4103_ == 0)
{
lean_ctor_set(v___x_4102_, 0, v___x_4117_);
v___x_4119_ = v___x_4102_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4120_; 
v_reuseFailAlloc_4120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4120_, 0, v___x_4117_);
v___x_4119_ = v_reuseFailAlloc_4120_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
return v___x_4119_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object* v_a_4129_, lean_object* v_a_4130_, lean_object* v_x_4131_){
_start:
{
if (lean_obj_tag(v_x_4131_) == 0)
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v_val_4134_; lean_object* v___x_4135_; 
v___x_4132_ = lean_box(0);
v___x_4133_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4129_, v___x_4132_);
v_val_4134_ = lean_ctor_get(v___x_4133_, 0);
lean_inc(v_val_4134_);
lean_dec(v___x_4133_);
v___x_4135_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4135_, 0, v_a_4130_);
lean_ctor_set(v___x_4135_, 1, v_val_4134_);
lean_ctor_set(v___x_4135_, 2, v_x_4131_);
return v___x_4135_;
}
else
{
lean_object* v_key_4136_; lean_object* v_value_4137_; lean_object* v_tail_4138_; lean_object* v___x_4140_; uint8_t v_isShared_4141_; uint8_t v_isSharedCheck_4162_; 
v_key_4136_ = lean_ctor_get(v_x_4131_, 0);
v_value_4137_ = lean_ctor_get(v_x_4131_, 1);
v_tail_4138_ = lean_ctor_get(v_x_4131_, 2);
v_isSharedCheck_4162_ = !lean_is_exclusive(v_x_4131_);
if (v_isSharedCheck_4162_ == 0)
{
v___x_4140_ = v_x_4131_;
v_isShared_4141_ = v_isSharedCheck_4162_;
goto v_resetjp_4139_;
}
else
{
lean_inc(v_tail_4138_);
lean_inc(v_value_4137_);
lean_inc(v_key_4136_);
lean_dec(v_x_4131_);
v___x_4140_ = lean_box(0);
v_isShared_4141_ = v_isSharedCheck_4162_;
goto v_resetjp_4139_;
}
v_resetjp_4139_:
{
lean_object* v_fst_4147_; lean_object* v_snd_4148_; lean_object* v_fst_4149_; lean_object* v_snd_4150_; uint8_t v___x_4151_; 
v_fst_4147_ = lean_ctor_get(v_key_4136_, 0);
v_snd_4148_ = lean_ctor_get(v_key_4136_, 1);
v_fst_4149_ = lean_ctor_get(v_a_4130_, 0);
v_snd_4150_ = lean_ctor_get(v_a_4130_, 1);
v___x_4151_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4147_, v_fst_4149_);
if (v___x_4151_ == 0)
{
goto v___jp_4142_;
}
else
{
lean_object* v_fst_4152_; lean_object* v_snd_4153_; lean_object* v_fst_4154_; lean_object* v_snd_4155_; uint8_t v___x_4156_; 
v_fst_4152_ = lean_ctor_get(v_snd_4148_, 0);
v_snd_4153_ = lean_ctor_get(v_snd_4148_, 1);
v_fst_4154_ = lean_ctor_get(v_snd_4150_, 0);
v_snd_4155_ = lean_ctor_get(v_snd_4150_, 1);
v___x_4156_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4152_, v_fst_4154_);
if (v___x_4156_ == 0)
{
goto v___jp_4142_;
}
else
{
uint8_t v___x_4157_; 
v___x_4157_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4153_, v_snd_4155_);
if (v___x_4157_ == 0)
{
goto v___jp_4142_;
}
else
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v_val_4160_; lean_object* v___x_4161_; 
lean_del_object(v___x_4140_);
lean_dec(v_key_4136_);
v___x_4158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4158_, 0, v_value_4137_);
v___x_4159_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_4129_, v___x_4158_);
v_val_4160_ = lean_ctor_get(v___x_4159_, 0);
lean_inc(v_val_4160_);
lean_dec(v___x_4159_);
v___x_4161_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4161_, 0, v_a_4130_);
lean_ctor_set(v___x_4161_, 1, v_val_4160_);
lean_ctor_set(v___x_4161_, 2, v_tail_4138_);
return v___x_4161_;
}
}
}
v___jp_4142_:
{
lean_object* v_tail_4143_; lean_object* v___x_4145_; 
v_tail_4143_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4129_, v_a_4130_, v_tail_4138_);
if (v_isShared_4141_ == 0)
{
lean_ctor_set(v___x_4140_, 2, v_tail_4143_);
v___x_4145_ = v___x_4140_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_key_4136_);
lean_ctor_set(v_reuseFailAlloc_4146_, 1, v_value_4137_);
lean_ctor_set(v_reuseFailAlloc_4146_, 2, v_tail_4143_);
v___x_4145_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
return v___x_4145_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_a_4163_, lean_object* v_x_4164_){
_start:
{
if (lean_obj_tag(v_x_4164_) == 0)
{
uint8_t v___x_4165_; 
v___x_4165_ = 0;
return v___x_4165_;
}
else
{
lean_object* v_key_4166_; lean_object* v_tail_4167_; lean_object* v_fst_4168_; lean_object* v_snd_4169_; lean_object* v_fst_4170_; lean_object* v_snd_4171_; uint8_t v___x_4172_; 
v_key_4166_ = lean_ctor_get(v_x_4164_, 0);
v_tail_4167_ = lean_ctor_get(v_x_4164_, 2);
v_fst_4168_ = lean_ctor_get(v_key_4166_, 0);
v_snd_4169_ = lean_ctor_get(v_key_4166_, 1);
v_fst_4170_ = lean_ctor_get(v_a_4163_, 0);
v_snd_4171_ = lean_ctor_get(v_a_4163_, 1);
v___x_4172_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_4168_, v_fst_4170_);
if (v___x_4172_ == 0)
{
v_x_4164_ = v_tail_4167_;
goto _start;
}
else
{
lean_object* v_fst_4174_; lean_object* v_snd_4175_; lean_object* v_fst_4176_; lean_object* v_snd_4177_; uint8_t v___x_4178_; 
v_fst_4174_ = lean_ctor_get(v_snd_4169_, 0);
v_snd_4175_ = lean_ctor_get(v_snd_4169_, 1);
v_fst_4176_ = lean_ctor_get(v_snd_4171_, 0);
v_snd_4177_ = lean_ctor_get(v_snd_4171_, 1);
v___x_4178_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_4174_, v_fst_4176_);
if (v___x_4178_ == 0)
{
v_x_4164_ = v_tail_4167_;
goto _start;
}
else
{
uint8_t v___x_4180_; 
v___x_4180_ = l_Lean_Lsp_instBEqRange_beq(v_snd_4175_, v_snd_4177_);
if (v___x_4180_ == 0)
{
v_x_4164_ = v_tail_4167_;
goto _start;
}
else
{
return v___x_4180_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object* v_a_4182_, lean_object* v_x_4183_){
_start:
{
uint8_t v_res_4184_; lean_object* v_r_4185_; 
v_res_4184_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4182_, v_x_4183_);
lean_dec(v_x_4183_);
lean_dec_ref(v_a_4182_);
v_r_4185_ = lean_box(v_res_4184_);
return v_r_4185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_4186_, lean_object* v_m_4187_, lean_object* v_a_4188_){
_start:
{
lean_object* v___y_4190_; size_t v___y_4191_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v_snd_4196_; lean_object* v_size_4197_; lean_object* v_buckets_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4257_; 
v_snd_4196_ = lean_ctor_get(v_a_4188_, 1);
v_size_4197_ = lean_ctor_get(v_m_4187_, 0);
v_buckets_4198_ = lean_ctor_get(v_m_4187_, 1);
v_isSharedCheck_4257_ = !lean_is_exclusive(v_m_4187_);
if (v_isSharedCheck_4257_ == 0)
{
v___x_4200_ = v_m_4187_;
v_isShared_4201_ = v_isSharedCheck_4257_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_buckets_4198_);
lean_inc(v_size_4197_);
lean_dec(v_m_4187_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4257_;
goto v_resetjp_4199_;
}
v___jp_4189_:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; 
v___x_4194_ = lean_array_uset(v___y_4192_, v___y_4191_, v___y_4190_);
v___x_4195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4195_, 0, v___y_4193_);
lean_ctor_set(v___x_4195_, 1, v___x_4194_);
return v___x_4195_;
}
v_resetjp_4199_:
{
lean_object* v_fst_4202_; lean_object* v_fst_4203_; lean_object* v_snd_4204_; lean_object* v___x_4205_; uint64_t v___x_4206_; uint64_t v___y_4208_; uint64_t v___y_4249_; 
v_fst_4202_ = lean_ctor_get(v_a_4188_, 0);
v_fst_4203_ = lean_ctor_get(v_snd_4196_, 0);
v_snd_4204_ = lean_ctor_get(v_snd_4196_, 1);
v___x_4205_ = lean_array_get_size(v_buckets_4198_);
v___x_4206_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_4202_);
if (lean_obj_tag(v_fst_4203_) == 0)
{
uint64_t v___x_4252_; 
v___x_4252_ = 11ULL;
v___y_4208_ = v___x_4252_;
goto v___jp_4207_;
}
else
{
lean_object* v_val_4253_; uint8_t v___x_4254_; 
v_val_4253_ = lean_ctor_get(v_fst_4203_, 0);
v___x_4254_ = lean_unbox(v_val_4253_);
if (v___x_4254_ == 0)
{
uint64_t v___x_4255_; 
v___x_4255_ = 13ULL;
v___y_4249_ = v___x_4255_;
goto v___jp_4248_;
}
else
{
uint64_t v___x_4256_; 
v___x_4256_ = 11ULL;
v___y_4249_ = v___x_4256_;
goto v___jp_4248_;
}
}
v___jp_4207_:
{
uint64_t v___x_4209_; uint64_t v___x_4210_; uint64_t v___x_4211_; uint64_t v___x_4212_; uint64_t v___x_4213_; uint64_t v_fold_4214_; uint64_t v___x_4215_; uint64_t v___x_4216_; uint64_t v___x_4217_; size_t v___x_4218_; size_t v___x_4219_; size_t v___x_4220_; size_t v___x_4221_; size_t v___x_4222_; lean_object* v_bkt_4223_; uint8_t v___x_4224_; 
v___x_4209_ = l_Lean_Lsp_instHashableRange_hash(v_snd_4204_);
v___x_4210_ = lean_uint64_mix_hash(v___y_4208_, v___x_4209_);
v___x_4211_ = lean_uint64_mix_hash(v___x_4206_, v___x_4210_);
v___x_4212_ = 32ULL;
v___x_4213_ = lean_uint64_shift_right(v___x_4211_, v___x_4212_);
v_fold_4214_ = lean_uint64_xor(v___x_4211_, v___x_4213_);
v___x_4215_ = 16ULL;
v___x_4216_ = lean_uint64_shift_right(v_fold_4214_, v___x_4215_);
v___x_4217_ = lean_uint64_xor(v_fold_4214_, v___x_4216_);
v___x_4218_ = lean_uint64_to_usize(v___x_4217_);
v___x_4219_ = lean_usize_of_nat(v___x_4205_);
v___x_4220_ = ((size_t)1ULL);
v___x_4221_ = lean_usize_sub(v___x_4219_, v___x_4220_);
v___x_4222_ = lean_usize_land(v___x_4218_, v___x_4221_);
v_bkt_4223_ = lean_array_uget_borrowed(v_buckets_4198_, v___x_4222_);
v___x_4224_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4188_, v_bkt_4223_);
if (v___x_4224_ == 0)
{
lean_object* v___x_4225_; lean_object* v_size_x27_4226_; lean_object* v___x_4227_; lean_object* v_buckets_x27_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; uint8_t v___x_4234_; 
v___x_4225_ = lean_unsigned_to_nat(1u);
v_size_x27_4226_ = lean_nat_add(v_size_4197_, v___x_4225_);
lean_dec(v_size_4197_);
lean_inc(v_bkt_4223_);
v___x_4227_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4227_, 0, v_a_4188_);
lean_ctor_set(v___x_4227_, 1, v_a_4186_);
lean_ctor_set(v___x_4227_, 2, v_bkt_4223_);
v_buckets_x27_4228_ = lean_array_uset(v_buckets_4198_, v___x_4222_, v___x_4227_);
v___x_4229_ = lean_unsigned_to_nat(4u);
v___x_4230_ = lean_nat_mul(v_size_x27_4226_, v___x_4229_);
v___x_4231_ = lean_unsigned_to_nat(3u);
v___x_4232_ = lean_nat_div(v___x_4230_, v___x_4231_);
lean_dec(v___x_4230_);
v___x_4233_ = lean_array_get_size(v_buckets_x27_4228_);
v___x_4234_ = lean_nat_dec_le(v___x_4232_, v___x_4233_);
lean_dec(v___x_4232_);
if (v___x_4234_ == 0)
{
lean_object* v_val_4235_; lean_object* v___x_4237_; 
v_val_4235_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_buckets_x27_4228_);
if (v_isShared_4201_ == 0)
{
lean_ctor_set(v___x_4200_, 1, v_val_4235_);
lean_ctor_set(v___x_4200_, 0, v_size_x27_4226_);
v___x_4237_ = v___x_4200_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_size_x27_4226_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_val_4235_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
return v___x_4237_;
}
}
else
{
lean_object* v___x_4240_; 
if (v_isShared_4201_ == 0)
{
lean_ctor_set(v___x_4200_, 1, v_buckets_x27_4228_);
lean_ctor_set(v___x_4200_, 0, v_size_x27_4226_);
v___x_4240_ = v___x_4200_;
goto v_reusejp_4239_;
}
else
{
lean_object* v_reuseFailAlloc_4241_; 
v_reuseFailAlloc_4241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4241_, 0, v_size_x27_4226_);
lean_ctor_set(v_reuseFailAlloc_4241_, 1, v_buckets_x27_4228_);
v___x_4240_ = v_reuseFailAlloc_4241_;
goto v_reusejp_4239_;
}
v_reusejp_4239_:
{
return v___x_4240_;
}
}
}
else
{
lean_object* v___x_4242_; lean_object* v_buckets_x27_4243_; lean_object* v_bkt_x27_4244_; uint8_t v___x_4245_; 
lean_inc(v_bkt_4223_);
lean_del_object(v___x_4200_);
v___x_4242_ = lean_box(0);
v_buckets_x27_4243_ = lean_array_uset(v_buckets_4198_, v___x_4222_, v___x_4242_);
lean_inc_ref(v_a_4188_);
v_bkt_x27_4244_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_4186_, v_a_4188_, v_bkt_4223_);
v___x_4245_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4188_, v_bkt_x27_4244_);
lean_dec_ref(v_a_4188_);
if (v___x_4245_ == 0)
{
lean_object* v___x_4246_; lean_object* v___x_4247_; 
v___x_4246_ = lean_unsigned_to_nat(1u);
v___x_4247_ = lean_nat_sub(v_size_4197_, v___x_4246_);
lean_dec(v_size_4197_);
v___y_4190_ = v_bkt_x27_4244_;
v___y_4191_ = v___x_4222_;
v___y_4192_ = v_buckets_x27_4243_;
v___y_4193_ = v___x_4247_;
goto v___jp_4189_;
}
else
{
v___y_4190_ = v_bkt_x27_4244_;
v___y_4191_ = v___x_4222_;
v___y_4192_ = v_buckets_x27_4243_;
v___y_4193_ = v_size_4197_;
goto v___jp_4189_;
}
}
}
v___jp_4248_:
{
uint64_t v___x_4250_; uint64_t v___x_4251_; 
v___x_4250_ = 13ULL;
v___x_4251_ = lean_uint64_mix_hash(v___y_4249_, v___x_4250_);
v___y_4208_ = v___x_4251_;
goto v___jp_4207_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_4258_, lean_object* v_as_4259_, size_t v_sz_4260_, size_t v_i_4261_, lean_object* v_b_4262_){
_start:
{
uint8_t v___x_4263_; 
v___x_4263_ = lean_usize_dec_lt(v_i_4261_, v_sz_4260_);
if (v___x_4263_ == 0)
{
return v_b_4262_;
}
else
{
lean_object* v_a_4264_; lean_object* v___y_4266_; 
v_a_4264_ = lean_array_uget_borrowed(v_as_4259_, v_i_4261_);
if (v_allowSimultaneousBinderUse_4258_ == 0)
{
lean_object* v___x_4275_; 
v___x_4275_ = lean_box(0);
v___y_4266_ = v___x_4275_;
goto v___jp_4265_;
}
else
{
uint8_t v_isBinder_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; 
v_isBinder_4276_ = lean_ctor_get_uint8(v_a_4264_, sizeof(void*)*6);
v___x_4277_ = lean_box(v_isBinder_4276_);
v___x_4278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4277_);
v___y_4266_ = v___x_4278_;
goto v___jp_4265_;
}
v___jp_4265_:
{
lean_object* v_ident_4267_; lean_object* v_range_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; size_t v___x_4272_; size_t v___x_4273_; 
v_ident_4267_ = lean_ctor_get(v_a_4264_, 0);
v_range_4268_ = lean_ctor_get(v_a_4264_, 2);
lean_inc_ref(v_range_4268_);
v___x_4269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4269_, 0, v___y_4266_);
lean_ctor_set(v___x_4269_, 1, v_range_4268_);
lean_inc_ref(v_ident_4267_);
v___x_4270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4270_, 0, v_ident_4267_);
lean_ctor_set(v___x_4270_, 1, v___x_4269_);
lean_inc(v_a_4264_);
v___x_4271_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_4264_, v_b_4262_, v___x_4270_);
v___x_4272_ = ((size_t)1ULL);
v___x_4273_ = lean_usize_add(v_i_4261_, v___x_4272_);
v_i_4261_ = v___x_4273_;
v_b_4262_ = v___x_4271_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_4279_, lean_object* v_as_4280_, lean_object* v_sz_4281_, lean_object* v_i_4282_, lean_object* v_b_4283_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4284_; size_t v_sz_boxed_4285_; size_t v_i_boxed_4286_; lean_object* v_res_4287_; 
v_allowSimultaneousBinderUse_boxed_4284_ = lean_unbox(v_allowSimultaneousBinderUse_4279_);
v_sz_boxed_4285_ = lean_unbox_usize(v_sz_4281_);
lean_dec(v_sz_4281_);
v_i_boxed_4286_ = lean_unbox_usize(v_i_4282_);
lean_dec(v_i_4282_);
v_res_4287_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_4284_, v_as_4280_, v_sz_boxed_4285_, v_i_boxed_4286_, v_b_4283_);
lean_dec_ref(v_as_4280_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_4288_, lean_object* v_x_4289_){
_start:
{
if (lean_obj_tag(v_x_4289_) == 0)
{
return v_x_4288_;
}
else
{
lean_object* v_value_4290_; lean_object* v_tail_4291_; lean_object* v___x_4292_; 
v_value_4290_ = lean_ctor_get(v_x_4289_, 1);
lean_inc(v_value_4290_);
v_tail_4291_ = lean_ctor_get(v_x_4289_, 2);
lean_inc(v_tail_4291_);
lean_dec_ref_known(v_x_4289_, 3);
v___x_4292_ = lean_array_push(v_x_4288_, v_value_4290_);
v_x_4288_ = v___x_4292_;
v_x_4289_ = v_tail_4291_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_4294_, size_t v_i_4295_, size_t v_stop_4296_, lean_object* v_b_4297_){
_start:
{
uint8_t v___x_4298_; 
v___x_4298_ = lean_usize_dec_eq(v_i_4295_, v_stop_4296_);
if (v___x_4298_ == 0)
{
lean_object* v___x_4299_; lean_object* v___x_4300_; size_t v___x_4301_; size_t v___x_4302_; 
v___x_4299_ = lean_array_uget_borrowed(v_as_4294_, v_i_4295_);
lean_inc(v___x_4299_);
v___x_4300_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_4297_, v___x_4299_);
v___x_4301_ = ((size_t)1ULL);
v___x_4302_ = lean_usize_add(v_i_4295_, v___x_4301_);
v_i_4295_ = v___x_4302_;
v_b_4297_ = v___x_4300_;
goto _start;
}
else
{
return v_b_4297_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_4304_, lean_object* v_i_4305_, lean_object* v_stop_4306_, lean_object* v_b_4307_){
_start:
{
size_t v_i_boxed_4308_; size_t v_stop_boxed_4309_; lean_object* v_res_4310_; 
v_i_boxed_4308_ = lean_unbox_usize(v_i_4305_);
lean_dec(v_i_4305_);
v_stop_boxed_4309_ = lean_unbox_usize(v_stop_4306_);
lean_dec(v_stop_4306_);
v_res_4310_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_4304_, v_i_boxed_4308_, v_stop_boxed_4309_, v_b_4307_);
lean_dec_ref(v_as_4304_);
return v_res_4310_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; 
v___x_4311_ = lean_box(0);
v___x_4312_ = lean_unsigned_to_nat(16u);
v___x_4313_ = lean_mk_array(v___x_4312_, v___x_4311_);
return v___x_4313_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v_refsByIdAndRange_4316_; 
v___x_4314_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_4315_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_4316_, 0, v___x_4315_);
lean_ctor_set(v_refsByIdAndRange_4316_, 1, v___x_4314_);
return v_refsByIdAndRange_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_4317_, uint8_t v_allowSimultaneousBinderUse_4318_){
_start:
{
lean_object* v___y_4320_; lean_object* v___y_4321_; lean_object* v___y_4322_; lean_object* v___y_4323_; lean_object* v___y_4328_; lean_object* v___x_4335_; lean_object* v_refsByIdAndRange_4336_; size_t v_sz_4337_; size_t v___x_4338_; lean_object* v___x_4339_; lean_object* v_buckets_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; uint8_t v___x_4343_; 
v___x_4335_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_4336_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_4337_ = lean_array_size(v_refs_4317_);
v___x_4338_ = ((size_t)0ULL);
v___x_4339_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_4318_, v_refs_4317_, v_sz_4337_, v___x_4338_, v_refsByIdAndRange_4336_);
v_buckets_4340_ = lean_ctor_get(v___x_4339_, 1);
lean_inc_ref(v_buckets_4340_);
lean_dec_ref(v___x_4339_);
v___x_4341_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4342_ = lean_array_get_size(v_buckets_4340_);
v___x_4343_ = lean_nat_dec_lt(v___x_4335_, v___x_4342_);
if (v___x_4343_ == 0)
{
lean_dec_ref(v_buckets_4340_);
v___y_4328_ = v___x_4341_;
goto v___jp_4327_;
}
else
{
size_t v___x_4344_; lean_object* v___x_4345_; 
v___x_4344_ = lean_usize_of_nat(v___x_4342_);
v___x_4345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_4340_, v___x_4338_, v___x_4344_, v___x_4341_);
lean_dec_ref(v_buckets_4340_);
v___y_4328_ = v___x_4345_;
goto v___jp_4327_;
}
v___jp_4319_:
{
uint8_t v___x_4324_; 
v___x_4324_ = lean_nat_dec_le(v___y_4323_, v___y_4321_);
if (v___x_4324_ == 0)
{
lean_object* v___x_4325_; 
lean_dec(v___y_4321_);
lean_inc(v___y_4323_);
v___x_4325_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4320_, v___y_4322_, v___y_4323_, v___y_4323_);
lean_dec(v___y_4323_);
lean_dec(v___y_4320_);
return v___x_4325_;
}
else
{
lean_object* v___x_4326_; 
v___x_4326_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_4320_, v___y_4322_, v___y_4323_, v___y_4321_);
lean_dec(v___y_4321_);
lean_dec(v___y_4320_);
return v___x_4326_;
}
}
v___jp_4327_:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; uint8_t v___x_4331_; 
v___x_4329_ = lean_array_get_size(v___y_4328_);
v___x_4330_ = lean_unsigned_to_nat(0u);
v___x_4331_ = lean_nat_dec_eq(v___x_4329_, v___x_4330_);
if (v___x_4331_ == 0)
{
lean_object* v___x_4332_; lean_object* v___x_4333_; uint8_t v___x_4334_; 
v___x_4332_ = lean_unsigned_to_nat(1u);
v___x_4333_ = lean_nat_sub(v___x_4329_, v___x_4332_);
v___x_4334_ = lean_nat_dec_le(v___x_4330_, v___x_4333_);
if (v___x_4334_ == 0)
{
lean_inc(v___x_4333_);
v___y_4320_ = v___x_4329_;
v___y_4321_ = v___x_4333_;
v___y_4322_ = v___y_4328_;
v___y_4323_ = v___x_4333_;
goto v___jp_4319_;
}
else
{
v___y_4320_ = v___x_4329_;
v___y_4321_ = v___x_4333_;
v___y_4322_ = v___y_4328_;
v___y_4323_ = v___x_4330_;
goto v___jp_4319_;
}
}
else
{
return v___y_4328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_4346_, lean_object* v_allowSimultaneousBinderUse_4347_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_4348_; lean_object* v_res_4349_; 
v_allowSimultaneousBinderUse_boxed_4348_ = lean_unbox(v_allowSimultaneousBinderUse_4347_);
v_res_4349_ = l_Lean_Server_dedupReferences(v_refs_4346_, v_allowSimultaneousBinderUse_boxed_4348_);
lean_dec_ref(v_refs_4346_);
return v_res_4349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_4350_, lean_object* v_as_4351_, lean_object* v_lo_4352_, lean_object* v_hi_4353_, lean_object* v_w_4354_, lean_object* v_hlo_4355_, lean_object* v_hhi_4356_){
_start:
{
lean_object* v___x_4357_; 
v___x_4357_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_4350_, v_as_4351_, v_lo_4352_, v_hi_4353_);
return v___x_4357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_4358_, lean_object* v_as_4359_, lean_object* v_lo_4360_, lean_object* v_hi_4361_, lean_object* v_w_4362_, lean_object* v_hlo_4363_, lean_object* v_hhi_4364_){
_start:
{
lean_object* v_res_4365_; 
v_res_4365_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_4358_, v_as_4359_, v_lo_4360_, v_hi_4361_, v_w_4362_, v_hlo_4363_, v_hhi_4364_);
lean_dec(v_hi_4361_);
lean_dec(v_n_4358_);
return v_res_4365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object* v_n_4366_, lean_object* v_lo_4367_, lean_object* v_hi_4368_, lean_object* v_hhi_4369_, lean_object* v_pivot_4370_, lean_object* v_as_4371_, lean_object* v_i_4372_, lean_object* v_k_4373_, lean_object* v_ilo_4374_, lean_object* v_ik_4375_, lean_object* v_w_4376_){
_start:
{
lean_object* v___x_4377_; 
v___x_4377_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_4368_, v_pivot_4370_, v_as_4371_, v_i_4372_, v_k_4373_);
return v___x_4377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object* v_n_4378_, lean_object* v_lo_4379_, lean_object* v_hi_4380_, lean_object* v_hhi_4381_, lean_object* v_pivot_4382_, lean_object* v_as_4383_, lean_object* v_i_4384_, lean_object* v_k_4385_, lean_object* v_ilo_4386_, lean_object* v_ik_4387_, lean_object* v_w_4388_){
_start:
{
lean_object* v_res_4389_; 
v_res_4389_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(v_n_4378_, v_lo_4379_, v_hi_4380_, v_hhi_4381_, v_pivot_4382_, v_as_4383_, v_i_4384_, v_k_4385_, v_ilo_4386_, v_ik_4387_, v_w_4388_);
lean_dec_ref(v_pivot_4382_);
lean_dec(v_hi_4380_);
lean_dec(v_lo_4379_);
lean_dec(v_n_4378_);
return v_res_4389_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_4390_, lean_object* v_a_4391_, lean_object* v_x_4392_){
_start:
{
uint8_t v___x_4393_; 
v___x_4393_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_4391_, v_x_4392_);
return v___x_4393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4394_, lean_object* v_a_4395_, lean_object* v_x_4396_){
_start:
{
uint8_t v_res_4397_; lean_object* v_r_4398_; 
v_res_4397_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(v_00_u03b2_4394_, v_a_4395_, v_x_4396_);
lean_dec(v_x_4396_);
lean_dec_ref(v_a_4395_);
v_r_4398_ = lean_box(v_res_4397_);
return v_r_4398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_00_u03b2_4399_, lean_object* v_data_4400_){
_start:
{
lean_object* v___x_4401_; 
v___x_4401_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_data_4400_);
return v___x_4401_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4402_, lean_object* v_i_4403_, lean_object* v_source_4404_, lean_object* v_target_4405_){
_start:
{
lean_object* v___x_4406_; 
v___x_4406_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v_i_4403_, v_source_4404_, v_target_4405_);
return v___x_4406_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_4407_, lean_object* v_x_4408_, lean_object* v_x_4409_){
_start:
{
lean_object* v___x_4410_; 
v___x_4410_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_x_4408_, v_x_4409_);
return v___x_4410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_4411_, size_t v_i_4412_, size_t v_stop_4413_, lean_object* v_b_4414_){
_start:
{
uint8_t v___x_4415_; 
v___x_4415_ = lean_usize_dec_eq(v_i_4412_, v_stop_4413_);
if (v___x_4415_ == 0)
{
lean_object* v___x_4416_; lean_object* v___x_4417_; size_t v___x_4418_; size_t v___x_4419_; 
v___x_4416_ = lean_array_uget_borrowed(v_as_4411_, v_i_4412_);
lean_inc(v___x_4416_);
v___x_4417_ = l_Lean_Server_ModuleRefs_addRef(v_b_4414_, v___x_4416_);
v___x_4418_ = ((size_t)1ULL);
v___x_4419_ = lean_usize_add(v_i_4412_, v___x_4418_);
v_i_4412_ = v___x_4419_;
v_b_4414_ = v___x_4417_;
goto _start;
}
else
{
return v_b_4414_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_4421_, lean_object* v_i_4422_, lean_object* v_stop_4423_, lean_object* v_b_4424_){
_start:
{
size_t v_i_boxed_4425_; size_t v_stop_boxed_4426_; lean_object* v_res_4427_; 
v_i_boxed_4425_ = lean_unbox_usize(v_i_4422_);
lean_dec(v_i_4422_);
v_stop_boxed_4426_ = lean_unbox_usize(v_stop_4423_);
lean_dec(v_stop_4423_);
v_res_4427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_4421_, v_i_boxed_4425_, v_stop_boxed_4426_, v_b_4424_);
lean_dec_ref(v_as_4421_);
return v_res_4427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_4428_, size_t v_i_4429_, size_t v_stop_4430_, lean_object* v_b_4431_){
_start:
{
lean_object* v___y_4433_; uint8_t v___x_4437_; 
v___x_4437_ = lean_usize_dec_eq(v_i_4429_, v_stop_4430_);
if (v___x_4437_ == 0)
{
lean_object* v___x_4438_; lean_object* v_ident_4439_; 
v___x_4438_ = lean_array_uget_borrowed(v_as_4428_, v_i_4429_);
v_ident_4439_ = lean_ctor_get(v___x_4438_, 0);
if (lean_obj_tag(v_ident_4439_) == 0)
{
lean_object* v___x_4440_; 
lean_inc(v___x_4438_);
v___x_4440_ = lean_array_push(v_b_4431_, v___x_4438_);
v___y_4433_ = v___x_4440_;
goto v___jp_4432_;
}
else
{
v___y_4433_ = v_b_4431_;
goto v___jp_4432_;
}
}
else
{
return v_b_4431_;
}
v___jp_4432_:
{
size_t v___x_4434_; size_t v___x_4435_; 
v___x_4434_ = ((size_t)1ULL);
v___x_4435_ = lean_usize_add(v_i_4429_, v___x_4434_);
v_i_4429_ = v___x_4435_;
v_b_4431_ = v___y_4433_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_4441_, lean_object* v_i_4442_, lean_object* v_stop_4443_, lean_object* v_b_4444_){
_start:
{
size_t v_i_boxed_4445_; size_t v_stop_boxed_4446_; lean_object* v_res_4447_; 
v_i_boxed_4445_ = lean_unbox_usize(v_i_4442_);
lean_dec(v_i_4442_);
v_stop_boxed_4446_ = lean_unbox_usize(v_stop_4443_);
lean_dec(v_stop_4443_);
v_res_4447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_4441_, v_i_boxed_4445_, v_stop_boxed_4446_, v_b_4444_);
lean_dec_ref(v_as_4441_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_4448_, lean_object* v_trees_4449_, uint8_t v_localVars_4450_, uint8_t v_allowSimultaneousBinderUse_4451_){
_start:
{
lean_object* v_refs_4453_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v_refs_4463_; 
v___x_4461_ = l_Lean_Server_findReferences(v_text_4448_, v_trees_4449_);
v___x_4462_ = l_Lean_Server_combineIdents(v_trees_4449_, v___x_4461_);
lean_dec_ref(v___x_4461_);
v_refs_4463_ = l_Lean_Server_dedupReferences(v___x_4462_, v_allowSimultaneousBinderUse_4451_);
lean_dec_ref(v___x_4462_);
if (v_localVars_4450_ == 0)
{
lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; uint8_t v___x_4467_; 
v___x_4464_ = lean_unsigned_to_nat(0u);
v___x_4465_ = lean_array_get_size(v_refs_4463_);
v___x_4466_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_4467_ = lean_nat_dec_lt(v___x_4464_, v___x_4465_);
if (v___x_4467_ == 0)
{
lean_dec_ref(v_refs_4463_);
v_refs_4453_ = v___x_4466_;
goto v___jp_4452_;
}
else
{
size_t v___x_4468_; size_t v___x_4469_; lean_object* v___x_4470_; 
v___x_4468_ = ((size_t)0ULL);
v___x_4469_ = lean_usize_of_nat(v___x_4465_);
v___x_4470_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_4463_, v___x_4468_, v___x_4469_, v___x_4466_);
lean_dec_ref(v_refs_4463_);
v_refs_4453_ = v___x_4470_;
goto v___jp_4452_;
}
}
else
{
v_refs_4453_ = v_refs_4463_;
goto v___jp_4452_;
}
v___jp_4452_:
{
lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4454_ = lean_box(1);
v___x_4455_ = lean_unsigned_to_nat(0u);
v___x_4456_ = lean_array_get_size(v_refs_4453_);
v___x_4457_ = lean_nat_dec_lt(v___x_4455_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_dec_ref(v_refs_4453_);
return v___x_4454_;
}
else
{
size_t v___x_4458_; size_t v___x_4459_; lean_object* v___x_4460_; 
v___x_4458_ = ((size_t)0ULL);
v___x_4459_ = lean_usize_of_nat(v___x_4456_);
v___x_4460_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_4453_, v___x_4458_, v___x_4459_, v___x_4454_);
lean_dec_ref(v_refs_4453_);
return v___x_4460_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_4471_, lean_object* v_trees_4472_, lean_object* v_localVars_4473_, lean_object* v_allowSimultaneousBinderUse_4474_){
_start:
{
uint8_t v_localVars_boxed_4475_; uint8_t v_allowSimultaneousBinderUse_boxed_4476_; lean_object* v_res_4477_; 
v_localVars_boxed_4475_ = lean_unbox(v_localVars_4473_);
v_allowSimultaneousBinderUse_boxed_4476_ = lean_unbox(v_allowSimultaneousBinderUse_4474_);
v_res_4477_ = l_Lean_Server_findModuleRefs(v_text_4471_, v_trees_4472_, v_localVars_boxed_4475_, v_allowSimultaneousBinderUse_boxed_4476_);
lean_dec_ref(v_trees_4472_);
return v_res_4477_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_4485_, uint8_t v_a_4486_){
_start:
{
switch(v_a_4485_)
{
case 0:
{
if (v_a_4486_ == 1)
{
uint8_t v___x_4487_; 
v___x_4487_ = 2;
return v___x_4487_;
}
else
{
return v_a_4486_;
}
}
case 1:
{
if (v_a_4486_ == 0)
{
uint8_t v___x_4488_; 
v___x_4488_ = 2;
return v___x_4488_;
}
else
{
return v_a_4486_;
}
}
default: 
{
return v_a_4485_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
uint8_t v_a_46__boxed_4491_; uint8_t v_a_47__boxed_4492_; uint8_t v_res_4493_; lean_object* v_r_4494_; 
v_a_46__boxed_4491_ = lean_unbox(v_a_4489_);
v_a_47__boxed_4492_ = lean_unbox(v_a_4490_);
v_res_4493_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_4491_, v_a_47__boxed_4492_);
v_r_4494_ = lean_box(v_res_4493_);
return v_r_4494_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_4495_, lean_object* v_identicalImports_4496_, lean_object* v_a_4497_, lean_object* v_b_4498_){
_start:
{
uint8_t v___x_4499_; 
v___x_4499_ = lean_nat_dec_lt(v_a_4497_, v_upperBound_4495_);
if (v___x_4499_ == 0)
{
lean_object* v___x_4500_; 
lean_dec(v_a_4497_);
v___x_4500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4500_, 0, v_b_4498_);
return v___x_4500_;
}
else
{
lean_object* v_module_4501_; lean_object* v_uri_4502_; uint8_t v_isAll_4503_; uint8_t v_isPrivate_4504_; uint8_t v_metaKind_4505_; lean_object* v___x_4506_; lean_object* v_module_4507_; lean_object* v_uri_4508_; uint8_t v_isAll_4509_; uint8_t v_isPrivate_4510_; uint8_t v_metaKind_4511_; lean_object* v___x_4513_; uint8_t v_isShared_4514_; uint8_t v_isSharedCheck_4531_; 
v_module_4501_ = lean_ctor_get(v_b_4498_, 0);
lean_inc(v_module_4501_);
v_uri_4502_ = lean_ctor_get(v_b_4498_, 1);
lean_inc_ref(v_uri_4502_);
v_isAll_4503_ = lean_ctor_get_uint8(v_b_4498_, sizeof(void*)*2);
v_isPrivate_4504_ = lean_ctor_get_uint8(v_b_4498_, sizeof(void*)*2 + 1);
v_metaKind_4505_ = lean_ctor_get_uint8(v_b_4498_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_4498_);
v___x_4506_ = lean_array_fget(v_identicalImports_4496_, v_a_4497_);
v_module_4507_ = lean_ctor_get(v___x_4506_, 0);
v_uri_4508_ = lean_ctor_get(v___x_4506_, 1);
v_isAll_4509_ = lean_ctor_get_uint8(v___x_4506_, sizeof(void*)*2);
v_isPrivate_4510_ = lean_ctor_get_uint8(v___x_4506_, sizeof(void*)*2 + 1);
v_metaKind_4511_ = lean_ctor_get_uint8(v___x_4506_, sizeof(void*)*2 + 2);
v_isSharedCheck_4531_ = !lean_is_exclusive(v___x_4506_);
if (v_isSharedCheck_4531_ == 0)
{
v___x_4513_ = v___x_4506_;
v_isShared_4514_ = v_isSharedCheck_4531_;
goto v_resetjp_4512_;
}
else
{
lean_inc(v_uri_4508_);
lean_inc(v_module_4507_);
lean_dec(v___x_4506_);
v___x_4513_ = lean_box(0);
v_isShared_4514_ = v_isSharedCheck_4531_;
goto v_resetjp_4512_;
}
v_resetjp_4512_:
{
uint8_t v___y_4516_; uint8_t v___y_4517_; uint8_t v___y_4526_; uint8_t v___x_4527_; 
v___x_4527_ = lean_name_eq(v_module_4501_, v_module_4507_);
lean_dec(v_module_4507_);
if (v___x_4527_ == 0)
{
lean_object* v___x_4528_; 
lean_del_object(v___x_4513_);
lean_dec_ref(v_uri_4508_);
lean_dec_ref(v_uri_4502_);
lean_dec(v_module_4501_);
lean_dec(v_a_4497_);
v___x_4528_ = lean_box(0);
return v___x_4528_;
}
else
{
uint8_t v___x_4529_; 
v___x_4529_ = lean_string_dec_eq(v_uri_4502_, v_uri_4508_);
lean_dec_ref(v_uri_4508_);
if (v___x_4529_ == 0)
{
lean_object* v___x_4530_; 
lean_del_object(v___x_4513_);
lean_dec_ref(v_uri_4502_);
lean_dec(v_module_4501_);
lean_dec(v_a_4497_);
v___x_4530_ = lean_box(0);
return v___x_4530_;
}
else
{
if (v_isAll_4503_ == 0)
{
v___y_4526_ = v_isAll_4509_;
goto v___jp_4525_;
}
else
{
v___y_4526_ = v___x_4499_;
goto v___jp_4525_;
}
}
}
v___jp_4515_:
{
uint8_t v___x_4518_; lean_object* v___x_4520_; 
v___x_4518_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_4505_, v_metaKind_4511_);
if (v_isShared_4514_ == 0)
{
lean_ctor_set(v___x_4513_, 1, v_uri_4502_);
lean_ctor_set(v___x_4513_, 0, v_module_4501_);
v___x_4520_ = v___x_4513_;
goto v_reusejp_4519_;
}
else
{
lean_object* v_reuseFailAlloc_4524_; 
v_reuseFailAlloc_4524_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4524_, 0, v_module_4501_);
lean_ctor_set(v_reuseFailAlloc_4524_, 1, v_uri_4502_);
v___x_4520_ = v_reuseFailAlloc_4524_;
goto v_reusejp_4519_;
}
v_reusejp_4519_:
{
lean_object* v___x_4521_; lean_object* v___x_4522_; 
lean_ctor_set_uint8(v___x_4520_, sizeof(void*)*2, v___y_4516_);
lean_ctor_set_uint8(v___x_4520_, sizeof(void*)*2 + 1, v___y_4517_);
lean_ctor_set_uint8(v___x_4520_, sizeof(void*)*2 + 2, v___x_4518_);
v___x_4521_ = lean_unsigned_to_nat(1u);
v___x_4522_ = lean_nat_add(v_a_4497_, v___x_4521_);
lean_dec(v_a_4497_);
v_a_4497_ = v___x_4522_;
v_b_4498_ = v___x_4520_;
goto _start;
}
}
v___jp_4525_:
{
if (v_isPrivate_4504_ == 0)
{
v___y_4516_ = v___y_4526_;
v___y_4517_ = v_isPrivate_4504_;
goto v___jp_4515_;
}
else
{
v___y_4516_ = v___y_4526_;
v___y_4517_ = v_isPrivate_4510_;
goto v___jp_4515_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_4532_, lean_object* v_identicalImports_4533_, lean_object* v_a_4534_, lean_object* v_b_4535_){
_start:
{
lean_object* v_res_4536_; 
v_res_4536_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4532_, v_identicalImports_4533_, v_a_4534_, v_b_4535_);
lean_dec_ref(v_identicalImports_4533_);
lean_dec(v_upperBound_4532_);
return v_res_4536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_4537_){
_start:
{
lean_object* v___x_4538_; lean_object* v___x_4539_; uint8_t v___x_4540_; 
v___x_4538_ = lean_unsigned_to_nat(0u);
v___x_4539_ = lean_array_get_size(v_identicalImports_4537_);
v___x_4540_ = lean_nat_dec_lt(v___x_4538_, v___x_4539_);
if (v___x_4540_ == 0)
{
lean_object* v___x_4541_; 
v___x_4541_ = lean_box(0);
return v___x_4541_;
}
else
{
lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; 
v___x_4542_ = lean_unsigned_to_nat(1u);
v___x_4543_ = lean_array_fget_borrowed(v_identicalImports_4537_, v___x_4538_);
lean_inc(v___x_4543_);
v___x_4544_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_4539_, v_identicalImports_4537_, v___x_4542_, v___x_4543_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_4545_){
_start:
{
lean_object* v_res_4546_; 
v_res_4546_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_4545_);
lean_dec_ref(v_identicalImports_4545_);
return v_res_4546_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_4547_, lean_object* v_identicalImports_4548_, lean_object* v_inst_4549_, lean_object* v_R_4550_, lean_object* v_a_4551_, lean_object* v_b_4552_, lean_object* v_c_4553_){
_start:
{
lean_object* v___x_4554_; 
v___x_4554_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_4547_, v_identicalImports_4548_, v_a_4551_, v_b_4552_);
return v___x_4554_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_4555_, lean_object* v_identicalImports_4556_, lean_object* v_inst_4557_, lean_object* v_R_4558_, lean_object* v_a_4559_, lean_object* v_b_4560_, lean_object* v_c_4561_){
_start:
{
lean_object* v_res_4562_; 
v_res_4562_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_4555_, v_identicalImports_4556_, v_inst_4557_, v_R_4558_, v_a_4559_, v_b_4560_, v_c_4561_);
lean_dec_ref(v_identicalImports_4556_);
lean_dec(v_upperBound_4555_);
return v_res_4562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_4569_){
_start:
{
lean_object* v_module_4570_; 
v_module_4570_ = lean_ctor_get(v_x_4569_, 0);
lean_inc(v_module_4570_);
return v_module_4570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_4571_){
_start:
{
lean_object* v_res_4572_; 
v_res_4572_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_4571_);
lean_dec_ref(v_x_4571_);
return v_res_4572_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_4573_, lean_object* v_x_4574_){
_start:
{
if (lean_obj_tag(v_x_4574_) == 0)
{
return v_x_4573_;
}
else
{
lean_object* v_key_4575_; lean_object* v_value_4576_; lean_object* v_tail_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; 
v_key_4575_ = lean_ctor_get(v_x_4574_, 0);
v_value_4576_ = lean_ctor_get(v_x_4574_, 1);
v_tail_4577_ = lean_ctor_get(v_x_4574_, 2);
lean_inc(v_value_4576_);
lean_inc(v_key_4575_);
v___x_4578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4578_, 0, v_key_4575_);
lean_ctor_set(v___x_4578_, 1, v_value_4576_);
v___x_4579_ = lean_array_push(v_x_4573_, v___x_4578_);
v_x_4573_ = v___x_4579_;
v_x_4574_ = v_tail_4577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_4581_, lean_object* v_x_4582_){
_start:
{
lean_object* v_res_4583_; 
v_res_4583_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_4581_, v_x_4582_);
lean_dec(v_x_4582_);
return v_res_4583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_4584_, size_t v_i_4585_, size_t v_stop_4586_, lean_object* v_b_4587_){
_start:
{
uint8_t v___x_4588_; 
v___x_4588_ = lean_usize_dec_eq(v_i_4585_, v_stop_4586_);
if (v___x_4588_ == 0)
{
lean_object* v___x_4589_; lean_object* v___x_4590_; size_t v___x_4591_; size_t v___x_4592_; 
v___x_4589_ = lean_array_uget_borrowed(v_as_4584_, v_i_4585_);
v___x_4590_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_4587_, v___x_4589_);
v___x_4591_ = ((size_t)1ULL);
v___x_4592_ = lean_usize_add(v_i_4585_, v___x_4591_);
v_i_4585_ = v___x_4592_;
v_b_4587_ = v___x_4590_;
goto _start;
}
else
{
return v_b_4587_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_4594_, lean_object* v_i_4595_, lean_object* v_stop_4596_, lean_object* v_b_4597_){
_start:
{
size_t v_i_boxed_4598_; size_t v_stop_boxed_4599_; lean_object* v_res_4600_; 
v_i_boxed_4598_ = lean_unbox_usize(v_i_4595_);
lean_dec(v_i_4595_);
v_stop_boxed_4599_ = lean_unbox_usize(v_stop_4596_);
lean_dec(v_stop_4596_);
v_res_4600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_4594_, v_i_boxed_4598_, v_stop_boxed_4599_, v_b_4597_);
lean_dec_ref(v_as_4594_);
return v_res_4600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_4601_, size_t v_i_4602_, size_t v_stop_4603_, lean_object* v_b_4604_){
_start:
{
lean_object* v_a_4607_; uint8_t v___x_4611_; 
v___x_4611_ = lean_usize_dec_eq(v_i_4602_, v_stop_4603_);
if (v___x_4611_ == 0)
{
lean_object* v___x_4612_; lean_object* v_module_4613_; uint8_t v_isPrivate_4614_; uint8_t v_isAll_4615_; uint8_t v_isMeta_4616_; lean_object* v_module_4617_; lean_object* v___x_4618_; 
v___x_4612_ = lean_array_uget_borrowed(v_as_4601_, v_i_4602_);
v_module_4613_ = lean_ctor_get(v___x_4612_, 0);
v_isPrivate_4614_ = lean_ctor_get_uint8(v___x_4612_, sizeof(void*)*1);
v_isAll_4615_ = lean_ctor_get_uint8(v___x_4612_, sizeof(void*)*1 + 1);
v_isMeta_4616_ = lean_ctor_get_uint8(v___x_4612_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_4613_);
v_module_4617_ = l_String_toName(v_module_4613_);
lean_inc(v_module_4617_);
v___x_4618_ = l_Lean_Server_documentUriFromModule_x3f(v_module_4617_);
if (lean_obj_tag(v___x_4618_) == 0)
{
lean_object* v_a_4619_; 
v_a_4619_ = lean_ctor_get(v___x_4618_, 0);
lean_inc(v_a_4619_);
lean_dec_ref_known(v___x_4618_, 1);
if (lean_obj_tag(v_a_4619_) == 0)
{
lean_dec(v_module_4617_);
v_a_4607_ = v_b_4604_;
goto v___jp_4606_;
}
else
{
lean_object* v_val_4620_; uint8_t v___y_4622_; 
v_val_4620_ = lean_ctor_get(v_a_4619_, 0);
lean_inc(v_val_4620_);
lean_dec_ref_known(v_a_4619_, 1);
if (v_isMeta_4616_ == 0)
{
uint8_t v___x_4625_; 
v___x_4625_ = 0;
v___y_4622_ = v___x_4625_;
goto v___jp_4621_;
}
else
{
uint8_t v___x_4626_; 
v___x_4626_ = 1;
v___y_4622_ = v___x_4626_;
goto v___jp_4621_;
}
v___jp_4621_:
{
lean_object* v___x_4623_; lean_object* v___x_4624_; 
v___x_4623_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4623_, 0, v_module_4617_);
lean_ctor_set(v___x_4623_, 1, v_val_4620_);
lean_ctor_set_uint8(v___x_4623_, sizeof(void*)*2, v_isAll_4615_);
lean_ctor_set_uint8(v___x_4623_, sizeof(void*)*2 + 1, v_isPrivate_4614_);
lean_ctor_set_uint8(v___x_4623_, sizeof(void*)*2 + 2, v___y_4622_);
v___x_4624_ = lean_array_push(v_b_4604_, v___x_4623_);
v_a_4607_ = v___x_4624_;
goto v___jp_4606_;
}
}
}
else
{
lean_object* v_a_4627_; lean_object* v___x_4629_; uint8_t v_isShared_4630_; uint8_t v_isSharedCheck_4634_; 
lean_dec(v_module_4617_);
lean_dec_ref(v_b_4604_);
v_a_4627_ = lean_ctor_get(v___x_4618_, 0);
v_isSharedCheck_4634_ = !lean_is_exclusive(v___x_4618_);
if (v_isSharedCheck_4634_ == 0)
{
v___x_4629_ = v___x_4618_;
v_isShared_4630_ = v_isSharedCheck_4634_;
goto v_resetjp_4628_;
}
else
{
lean_inc(v_a_4627_);
lean_dec(v___x_4618_);
v___x_4629_ = lean_box(0);
v_isShared_4630_ = v_isSharedCheck_4634_;
goto v_resetjp_4628_;
}
v_resetjp_4628_:
{
lean_object* v___x_4632_; 
if (v_isShared_4630_ == 0)
{
v___x_4632_ = v___x_4629_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4633_; 
v_reuseFailAlloc_4633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4633_, 0, v_a_4627_);
v___x_4632_ = v_reuseFailAlloc_4633_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
return v___x_4632_;
}
}
}
}
else
{
lean_object* v___x_4635_; 
v___x_4635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4635_, 0, v_b_4604_);
return v___x_4635_;
}
v___jp_4606_:
{
size_t v___x_4608_; size_t v___x_4609_; 
v___x_4608_ = ((size_t)1ULL);
v___x_4609_ = lean_usize_add(v_i_4602_, v___x_4608_);
v_i_4602_ = v___x_4609_;
v_b_4604_ = v_a_4607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_4636_, lean_object* v_i_4637_, lean_object* v_stop_4638_, lean_object* v_b_4639_, lean_object* v___y_4640_){
_start:
{
size_t v_i_boxed_4641_; size_t v_stop_boxed_4642_; lean_object* v_res_4643_; 
v_i_boxed_4641_ = lean_unbox_usize(v_i_4637_);
lean_dec(v_i_4637_);
v_stop_boxed_4642_ = lean_unbox_usize(v_stop_4638_);
lean_dec(v_stop_4638_);
v_res_4643_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4636_, v_i_boxed_4641_, v_stop_boxed_4642_, v_b_4639_);
lean_dec_ref(v_as_4636_);
return v_res_4643_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_4644_, lean_object* v_start_4645_, lean_object* v_stop_4646_){
_start:
{
lean_object* v___x_4648_; uint8_t v___x_4649_; 
v___x_4648_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_4649_ = lean_nat_dec_lt(v_start_4645_, v_stop_4646_);
if (v___x_4649_ == 0)
{
lean_object* v___x_4650_; 
v___x_4650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4650_, 0, v___x_4648_);
return v___x_4650_;
}
else
{
lean_object* v___x_4651_; uint8_t v___x_4652_; 
v___x_4651_ = lean_array_get_size(v_as_4644_);
v___x_4652_ = lean_nat_dec_le(v_stop_4646_, v___x_4651_);
if (v___x_4652_ == 0)
{
uint8_t v___x_4653_; 
v___x_4653_ = lean_nat_dec_lt(v_start_4645_, v___x_4651_);
if (v___x_4653_ == 0)
{
lean_object* v___x_4654_; 
v___x_4654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4654_, 0, v___x_4648_);
return v___x_4654_;
}
else
{
size_t v___x_4655_; size_t v___x_4656_; lean_object* v___x_4657_; 
v___x_4655_ = lean_usize_of_nat(v_start_4645_);
v___x_4656_ = lean_usize_of_nat(v___x_4651_);
v___x_4657_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4644_, v___x_4655_, v___x_4656_, v___x_4648_);
return v___x_4657_;
}
}
else
{
size_t v___x_4658_; size_t v___x_4659_; lean_object* v___x_4660_; 
v___x_4658_ = lean_usize_of_nat(v_start_4645_);
v___x_4659_ = lean_usize_of_nat(v_stop_4646_);
v___x_4660_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_4644_, v___x_4658_, v___x_4659_, v___x_4648_);
return v___x_4660_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_4661_, lean_object* v_start_4662_, lean_object* v_stop_4663_, lean_object* v___y_4664_){
_start:
{
lean_object* v_res_4665_; 
v_res_4665_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_4661_, v_start_4662_, v_stop_4663_);
lean_dec(v_stop_4663_);
lean_dec(v_start_4662_);
lean_dec_ref(v_as_4661_);
return v_res_4665_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_4666_, lean_object* v_v_4667_, lean_object* v_t_4668_){
_start:
{
if (lean_obj_tag(v_t_4668_) == 0)
{
lean_object* v_size_4669_; lean_object* v_k_4670_; lean_object* v_v_4671_; lean_object* v_l_4672_; lean_object* v_r_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4953_; 
v_size_4669_ = lean_ctor_get(v_t_4668_, 0);
v_k_4670_ = lean_ctor_get(v_t_4668_, 1);
v_v_4671_ = lean_ctor_get(v_t_4668_, 2);
v_l_4672_ = lean_ctor_get(v_t_4668_, 3);
v_r_4673_ = lean_ctor_get(v_t_4668_, 4);
v_isSharedCheck_4953_ = !lean_is_exclusive(v_t_4668_);
if (v_isSharedCheck_4953_ == 0)
{
v___x_4675_ = v_t_4668_;
v_isShared_4676_ = v_isSharedCheck_4953_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_r_4673_);
lean_inc(v_l_4672_);
lean_inc(v_v_4671_);
lean_inc(v_k_4670_);
lean_inc(v_size_4669_);
lean_dec(v_t_4668_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4953_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
uint8_t v___x_4677_; 
v___x_4677_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4666_, v_k_4670_);
switch(v___x_4677_)
{
case 0:
{
lean_object* v_impl_4678_; lean_object* v___x_4679_; 
lean_dec(v_size_4669_);
v_impl_4678_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4666_, v_v_4667_, v_l_4672_);
v___x_4679_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4673_) == 0)
{
lean_object* v_size_4680_; lean_object* v_size_4681_; lean_object* v_k_4682_; lean_object* v_v_4683_; lean_object* v_l_4684_; lean_object* v_r_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; uint8_t v___x_4688_; 
v_size_4680_ = lean_ctor_get(v_r_4673_, 0);
v_size_4681_ = lean_ctor_get(v_impl_4678_, 0);
v_k_4682_ = lean_ctor_get(v_impl_4678_, 1);
v_v_4683_ = lean_ctor_get(v_impl_4678_, 2);
v_l_4684_ = lean_ctor_get(v_impl_4678_, 3);
v_r_4685_ = lean_ctor_get(v_impl_4678_, 4);
lean_inc(v_r_4685_);
v___x_4686_ = lean_unsigned_to_nat(3u);
v___x_4687_ = lean_nat_mul(v___x_4686_, v_size_4680_);
v___x_4688_ = lean_nat_dec_lt(v___x_4687_, v_size_4681_);
lean_dec(v___x_4687_);
if (v___x_4688_ == 0)
{
lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4692_; 
lean_dec(v_r_4685_);
v___x_4689_ = lean_nat_add(v___x_4679_, v_size_4681_);
v___x_4690_ = lean_nat_add(v___x_4689_, v_size_4680_);
lean_dec(v___x_4689_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 3, v_impl_4678_);
lean_ctor_set(v___x_4675_, 0, v___x_4690_);
v___x_4692_ = v___x_4675_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v___x_4690_);
lean_ctor_set(v_reuseFailAlloc_4693_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4693_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4693_, 3, v_impl_4678_);
lean_ctor_set(v_reuseFailAlloc_4693_, 4, v_r_4673_);
v___x_4692_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
return v___x_4692_;
}
}
else
{
lean_object* v___x_4695_; uint8_t v_isShared_4696_; uint8_t v_isSharedCheck_4759_; 
lean_inc(v_l_4684_);
lean_inc(v_v_4683_);
lean_inc(v_k_4682_);
lean_inc(v_size_4681_);
v_isSharedCheck_4759_ = !lean_is_exclusive(v_impl_4678_);
if (v_isSharedCheck_4759_ == 0)
{
lean_object* v_unused_4760_; lean_object* v_unused_4761_; lean_object* v_unused_4762_; lean_object* v_unused_4763_; lean_object* v_unused_4764_; 
v_unused_4760_ = lean_ctor_get(v_impl_4678_, 4);
lean_dec(v_unused_4760_);
v_unused_4761_ = lean_ctor_get(v_impl_4678_, 3);
lean_dec(v_unused_4761_);
v_unused_4762_ = lean_ctor_get(v_impl_4678_, 2);
lean_dec(v_unused_4762_);
v_unused_4763_ = lean_ctor_get(v_impl_4678_, 1);
lean_dec(v_unused_4763_);
v_unused_4764_ = lean_ctor_get(v_impl_4678_, 0);
lean_dec(v_unused_4764_);
v___x_4695_ = v_impl_4678_;
v_isShared_4696_ = v_isSharedCheck_4759_;
goto v_resetjp_4694_;
}
else
{
lean_dec(v_impl_4678_);
v___x_4695_ = lean_box(0);
v_isShared_4696_ = v_isSharedCheck_4759_;
goto v_resetjp_4694_;
}
v_resetjp_4694_:
{
lean_object* v_size_4697_; lean_object* v_size_4698_; lean_object* v_k_4699_; lean_object* v_v_4700_; lean_object* v_l_4701_; lean_object* v_r_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; uint8_t v___x_4705_; 
v_size_4697_ = lean_ctor_get(v_l_4684_, 0);
v_size_4698_ = lean_ctor_get(v_r_4685_, 0);
v_k_4699_ = lean_ctor_get(v_r_4685_, 1);
v_v_4700_ = lean_ctor_get(v_r_4685_, 2);
v_l_4701_ = lean_ctor_get(v_r_4685_, 3);
v_r_4702_ = lean_ctor_get(v_r_4685_, 4);
v___x_4703_ = lean_unsigned_to_nat(2u);
v___x_4704_ = lean_nat_mul(v___x_4703_, v_size_4697_);
v___x_4705_ = lean_nat_dec_lt(v_size_4698_, v___x_4704_);
lean_dec(v___x_4704_);
if (v___x_4705_ == 0)
{
lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4734_; 
lean_inc(v_r_4702_);
lean_inc(v_l_4701_);
lean_inc(v_v_4700_);
lean_inc(v_k_4699_);
v_isSharedCheck_4734_ = !lean_is_exclusive(v_r_4685_);
if (v_isSharedCheck_4734_ == 0)
{
lean_object* v_unused_4735_; lean_object* v_unused_4736_; lean_object* v_unused_4737_; lean_object* v_unused_4738_; lean_object* v_unused_4739_; 
v_unused_4735_ = lean_ctor_get(v_r_4685_, 4);
lean_dec(v_unused_4735_);
v_unused_4736_ = lean_ctor_get(v_r_4685_, 3);
lean_dec(v_unused_4736_);
v_unused_4737_ = lean_ctor_get(v_r_4685_, 2);
lean_dec(v_unused_4737_);
v_unused_4738_ = lean_ctor_get(v_r_4685_, 1);
lean_dec(v_unused_4738_);
v_unused_4739_ = lean_ctor_get(v_r_4685_, 0);
lean_dec(v_unused_4739_);
v___x_4707_ = v_r_4685_;
v_isShared_4708_ = v_isSharedCheck_4734_;
goto v_resetjp_4706_;
}
else
{
lean_dec(v_r_4685_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4734_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___y_4712_; lean_object* v___y_4713_; lean_object* v___y_4714_; lean_object* v___x_4722_; lean_object* v___y_4724_; 
v___x_4709_ = lean_nat_add(v___x_4679_, v_size_4681_);
lean_dec(v_size_4681_);
v___x_4710_ = lean_nat_add(v___x_4709_, v_size_4680_);
lean_dec(v___x_4709_);
v___x_4722_ = lean_nat_add(v___x_4679_, v_size_4697_);
if (lean_obj_tag(v_l_4701_) == 0)
{
lean_object* v_size_4732_; 
v_size_4732_ = lean_ctor_get(v_l_4701_, 0);
lean_inc(v_size_4732_);
v___y_4724_ = v_size_4732_;
goto v___jp_4723_;
}
else
{
lean_object* v___x_4733_; 
v___x_4733_ = lean_unsigned_to_nat(0u);
v___y_4724_ = v___x_4733_;
goto v___jp_4723_;
}
v___jp_4711_:
{
lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4715_ = lean_nat_add(v___y_4713_, v___y_4714_);
lean_dec(v___y_4714_);
lean_dec(v___y_4713_);
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 4, v_r_4673_);
lean_ctor_set(v___x_4707_, 3, v_r_4702_);
lean_ctor_set(v___x_4707_, 2, v_v_4671_);
lean_ctor_set(v___x_4707_, 1, v_k_4670_);
lean_ctor_set(v___x_4707_, 0, v___x_4715_);
v___x_4717_ = v___x_4707_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v_r_4702_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_r_4673_);
v___x_4717_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4719_; 
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 4, v___x_4717_);
lean_ctor_set(v___x_4695_, 3, v___y_4712_);
lean_ctor_set(v___x_4695_, 2, v_v_4700_);
lean_ctor_set(v___x_4695_, 1, v_k_4699_);
lean_ctor_set(v___x_4695_, 0, v___x_4710_);
v___x_4719_ = v___x_4695_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4710_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_k_4699_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_v_4700_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v___y_4712_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v___x_4717_);
v___x_4719_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
return v___x_4719_;
}
}
}
v___jp_4723_:
{
lean_object* v___x_4725_; lean_object* v___x_4727_; 
v___x_4725_ = lean_nat_add(v___x_4722_, v___y_4724_);
lean_dec(v___y_4724_);
lean_dec(v___x_4722_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_l_4701_);
lean_ctor_set(v___x_4675_, 3, v_l_4684_);
lean_ctor_set(v___x_4675_, 2, v_v_4683_);
lean_ctor_set(v___x_4675_, 1, v_k_4682_);
lean_ctor_set(v___x_4675_, 0, v___x_4725_);
v___x_4727_ = v___x_4675_;
goto v_reusejp_4726_;
}
else
{
lean_object* v_reuseFailAlloc_4731_; 
v_reuseFailAlloc_4731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4731_, 0, v___x_4725_);
lean_ctor_set(v_reuseFailAlloc_4731_, 1, v_k_4682_);
lean_ctor_set(v_reuseFailAlloc_4731_, 2, v_v_4683_);
lean_ctor_set(v_reuseFailAlloc_4731_, 3, v_l_4684_);
lean_ctor_set(v_reuseFailAlloc_4731_, 4, v_l_4701_);
v___x_4727_ = v_reuseFailAlloc_4731_;
goto v_reusejp_4726_;
}
v_reusejp_4726_:
{
lean_object* v___x_4728_; 
v___x_4728_ = lean_nat_add(v___x_4679_, v_size_4680_);
if (lean_obj_tag(v_r_4702_) == 0)
{
lean_object* v_size_4729_; 
v_size_4729_ = lean_ctor_get(v_r_4702_, 0);
lean_inc(v_size_4729_);
v___y_4712_ = v___x_4727_;
v___y_4713_ = v___x_4728_;
v___y_4714_ = v_size_4729_;
goto v___jp_4711_;
}
else
{
lean_object* v___x_4730_; 
v___x_4730_ = lean_unsigned_to_nat(0u);
v___y_4712_ = v___x_4727_;
v___y_4713_ = v___x_4728_;
v___y_4714_ = v___x_4730_;
goto v___jp_4711_;
}
}
}
}
}
else
{
lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; lean_object* v___x_4745_; 
lean_del_object(v___x_4675_);
v___x_4740_ = lean_nat_add(v___x_4679_, v_size_4681_);
lean_dec(v_size_4681_);
v___x_4741_ = lean_nat_add(v___x_4740_, v_size_4680_);
lean_dec(v___x_4740_);
v___x_4742_ = lean_nat_add(v___x_4679_, v_size_4680_);
v___x_4743_ = lean_nat_add(v___x_4742_, v_size_4698_);
lean_dec(v___x_4742_);
lean_inc_ref(v_r_4673_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 4, v_r_4673_);
lean_ctor_set(v___x_4695_, 3, v_r_4685_);
lean_ctor_set(v___x_4695_, 2, v_v_4671_);
lean_ctor_set(v___x_4695_, 1, v_k_4670_);
lean_ctor_set(v___x_4695_, 0, v___x_4743_);
v___x_4745_ = v___x_4695_;
goto v_reusejp_4744_;
}
else
{
lean_object* v_reuseFailAlloc_4758_; 
v_reuseFailAlloc_4758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4758_, 0, v___x_4743_);
lean_ctor_set(v_reuseFailAlloc_4758_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4758_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4758_, 3, v_r_4685_);
lean_ctor_set(v_reuseFailAlloc_4758_, 4, v_r_4673_);
v___x_4745_ = v_reuseFailAlloc_4758_;
goto v_reusejp_4744_;
}
v_reusejp_4744_:
{
lean_object* v___x_4747_; uint8_t v_isShared_4748_; uint8_t v_isSharedCheck_4752_; 
v_isSharedCheck_4752_ = !lean_is_exclusive(v_r_4673_);
if (v_isSharedCheck_4752_ == 0)
{
lean_object* v_unused_4753_; lean_object* v_unused_4754_; lean_object* v_unused_4755_; lean_object* v_unused_4756_; lean_object* v_unused_4757_; 
v_unused_4753_ = lean_ctor_get(v_r_4673_, 4);
lean_dec(v_unused_4753_);
v_unused_4754_ = lean_ctor_get(v_r_4673_, 3);
lean_dec(v_unused_4754_);
v_unused_4755_ = lean_ctor_get(v_r_4673_, 2);
lean_dec(v_unused_4755_);
v_unused_4756_ = lean_ctor_get(v_r_4673_, 1);
lean_dec(v_unused_4756_);
v_unused_4757_ = lean_ctor_get(v_r_4673_, 0);
lean_dec(v_unused_4757_);
v___x_4747_ = v_r_4673_;
v_isShared_4748_ = v_isSharedCheck_4752_;
goto v_resetjp_4746_;
}
else
{
lean_dec(v_r_4673_);
v___x_4747_ = lean_box(0);
v_isShared_4748_ = v_isSharedCheck_4752_;
goto v_resetjp_4746_;
}
v_resetjp_4746_:
{
lean_object* v___x_4750_; 
if (v_isShared_4748_ == 0)
{
lean_ctor_set(v___x_4747_, 4, v___x_4745_);
lean_ctor_set(v___x_4747_, 3, v_l_4684_);
lean_ctor_set(v___x_4747_, 2, v_v_4683_);
lean_ctor_set(v___x_4747_, 1, v_k_4682_);
lean_ctor_set(v___x_4747_, 0, v___x_4741_);
v___x_4750_ = v___x_4747_;
goto v_reusejp_4749_;
}
else
{
lean_object* v_reuseFailAlloc_4751_; 
v_reuseFailAlloc_4751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4751_, 0, v___x_4741_);
lean_ctor_set(v_reuseFailAlloc_4751_, 1, v_k_4682_);
lean_ctor_set(v_reuseFailAlloc_4751_, 2, v_v_4683_);
lean_ctor_set(v_reuseFailAlloc_4751_, 3, v_l_4684_);
lean_ctor_set(v_reuseFailAlloc_4751_, 4, v___x_4745_);
v___x_4750_ = v_reuseFailAlloc_4751_;
goto v_reusejp_4749_;
}
v_reusejp_4749_:
{
return v___x_4750_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4765_; 
v_l_4765_ = lean_ctor_get(v_impl_4678_, 3);
if (lean_obj_tag(v_l_4765_) == 0)
{
lean_object* v_r_4766_; lean_object* v_k_4767_; lean_object* v_v_4768_; lean_object* v___x_4770_; uint8_t v_isShared_4771_; uint8_t v_isSharedCheck_4779_; 
lean_inc_ref(v_l_4765_);
v_r_4766_ = lean_ctor_get(v_impl_4678_, 4);
v_k_4767_ = lean_ctor_get(v_impl_4678_, 1);
v_v_4768_ = lean_ctor_get(v_impl_4678_, 2);
v_isSharedCheck_4779_ = !lean_is_exclusive(v_impl_4678_);
if (v_isSharedCheck_4779_ == 0)
{
lean_object* v_unused_4780_; lean_object* v_unused_4781_; 
v_unused_4780_ = lean_ctor_get(v_impl_4678_, 3);
lean_dec(v_unused_4780_);
v_unused_4781_ = lean_ctor_get(v_impl_4678_, 0);
lean_dec(v_unused_4781_);
v___x_4770_ = v_impl_4678_;
v_isShared_4771_ = v_isSharedCheck_4779_;
goto v_resetjp_4769_;
}
else
{
lean_inc(v_r_4766_);
lean_inc(v_v_4768_);
lean_inc(v_k_4767_);
lean_dec(v_impl_4678_);
v___x_4770_ = lean_box(0);
v_isShared_4771_ = v_isSharedCheck_4779_;
goto v_resetjp_4769_;
}
v_resetjp_4769_:
{
lean_object* v___x_4772_; lean_object* v___x_4774_; 
v___x_4772_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4766_);
if (v_isShared_4771_ == 0)
{
lean_ctor_set(v___x_4770_, 3, v_r_4766_);
lean_ctor_set(v___x_4770_, 2, v_v_4671_);
lean_ctor_set(v___x_4770_, 1, v_k_4670_);
lean_ctor_set(v___x_4770_, 0, v___x_4679_);
v___x_4774_ = v___x_4770_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4778_; 
v_reuseFailAlloc_4778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4778_, 0, v___x_4679_);
lean_ctor_set(v_reuseFailAlloc_4778_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4778_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4778_, 3, v_r_4766_);
lean_ctor_set(v_reuseFailAlloc_4778_, 4, v_r_4766_);
v___x_4774_ = v_reuseFailAlloc_4778_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
lean_object* v___x_4776_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v___x_4774_);
lean_ctor_set(v___x_4675_, 3, v_l_4765_);
lean_ctor_set(v___x_4675_, 2, v_v_4768_);
lean_ctor_set(v___x_4675_, 1, v_k_4767_);
lean_ctor_set(v___x_4675_, 0, v___x_4772_);
v___x_4776_ = v___x_4675_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4772_);
lean_ctor_set(v_reuseFailAlloc_4777_, 1, v_k_4767_);
lean_ctor_set(v_reuseFailAlloc_4777_, 2, v_v_4768_);
lean_ctor_set(v_reuseFailAlloc_4777_, 3, v_l_4765_);
lean_ctor_set(v_reuseFailAlloc_4777_, 4, v___x_4774_);
v___x_4776_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
return v___x_4776_;
}
}
}
}
else
{
lean_object* v_r_4782_; 
v_r_4782_ = lean_ctor_get(v_impl_4678_, 4);
lean_inc(v_r_4782_);
if (lean_obj_tag(v_r_4782_) == 0)
{
lean_object* v_k_4783_; lean_object* v_v_4784_; lean_object* v___x_4786_; uint8_t v_isShared_4787_; uint8_t v_isSharedCheck_4807_; 
lean_inc(v_l_4765_);
v_k_4783_ = lean_ctor_get(v_impl_4678_, 1);
v_v_4784_ = lean_ctor_get(v_impl_4678_, 2);
v_isSharedCheck_4807_ = !lean_is_exclusive(v_impl_4678_);
if (v_isSharedCheck_4807_ == 0)
{
lean_object* v_unused_4808_; lean_object* v_unused_4809_; lean_object* v_unused_4810_; 
v_unused_4808_ = lean_ctor_get(v_impl_4678_, 4);
lean_dec(v_unused_4808_);
v_unused_4809_ = lean_ctor_get(v_impl_4678_, 3);
lean_dec(v_unused_4809_);
v_unused_4810_ = lean_ctor_get(v_impl_4678_, 0);
lean_dec(v_unused_4810_);
v___x_4786_ = v_impl_4678_;
v_isShared_4787_ = v_isSharedCheck_4807_;
goto v_resetjp_4785_;
}
else
{
lean_inc(v_v_4784_);
lean_inc(v_k_4783_);
lean_dec(v_impl_4678_);
v___x_4786_ = lean_box(0);
v_isShared_4787_ = v_isSharedCheck_4807_;
goto v_resetjp_4785_;
}
v_resetjp_4785_:
{
lean_object* v_k_4788_; lean_object* v_v_4789_; lean_object* v___x_4791_; uint8_t v_isShared_4792_; uint8_t v_isSharedCheck_4803_; 
v_k_4788_ = lean_ctor_get(v_r_4782_, 1);
v_v_4789_ = lean_ctor_get(v_r_4782_, 2);
v_isSharedCheck_4803_ = !lean_is_exclusive(v_r_4782_);
if (v_isSharedCheck_4803_ == 0)
{
lean_object* v_unused_4804_; lean_object* v_unused_4805_; lean_object* v_unused_4806_; 
v_unused_4804_ = lean_ctor_get(v_r_4782_, 4);
lean_dec(v_unused_4804_);
v_unused_4805_ = lean_ctor_get(v_r_4782_, 3);
lean_dec(v_unused_4805_);
v_unused_4806_ = lean_ctor_get(v_r_4782_, 0);
lean_dec(v_unused_4806_);
v___x_4791_ = v_r_4782_;
v_isShared_4792_ = v_isSharedCheck_4803_;
goto v_resetjp_4790_;
}
else
{
lean_inc(v_v_4789_);
lean_inc(v_k_4788_);
lean_dec(v_r_4782_);
v___x_4791_ = lean_box(0);
v_isShared_4792_ = v_isSharedCheck_4803_;
goto v_resetjp_4790_;
}
v_resetjp_4790_:
{
lean_object* v___x_4793_; lean_object* v___x_4795_; 
v___x_4793_ = lean_unsigned_to_nat(3u);
if (v_isShared_4792_ == 0)
{
lean_ctor_set(v___x_4791_, 4, v_l_4765_);
lean_ctor_set(v___x_4791_, 3, v_l_4765_);
lean_ctor_set(v___x_4791_, 2, v_v_4784_);
lean_ctor_set(v___x_4791_, 1, v_k_4783_);
lean_ctor_set(v___x_4791_, 0, v___x_4679_);
v___x_4795_ = v___x_4791_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4802_; 
v_reuseFailAlloc_4802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4802_, 0, v___x_4679_);
lean_ctor_set(v_reuseFailAlloc_4802_, 1, v_k_4783_);
lean_ctor_set(v_reuseFailAlloc_4802_, 2, v_v_4784_);
lean_ctor_set(v_reuseFailAlloc_4802_, 3, v_l_4765_);
lean_ctor_set(v_reuseFailAlloc_4802_, 4, v_l_4765_);
v___x_4795_ = v_reuseFailAlloc_4802_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
lean_object* v___x_4797_; 
if (v_isShared_4787_ == 0)
{
lean_ctor_set(v___x_4786_, 4, v_l_4765_);
lean_ctor_set(v___x_4786_, 2, v_v_4671_);
lean_ctor_set(v___x_4786_, 1, v_k_4670_);
lean_ctor_set(v___x_4786_, 0, v___x_4679_);
v___x_4797_ = v___x_4786_;
goto v_reusejp_4796_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v___x_4679_);
lean_ctor_set(v_reuseFailAlloc_4801_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4801_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4801_, 3, v_l_4765_);
lean_ctor_set(v_reuseFailAlloc_4801_, 4, v_l_4765_);
v___x_4797_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4796_;
}
v_reusejp_4796_:
{
lean_object* v___x_4799_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v___x_4797_);
lean_ctor_set(v___x_4675_, 3, v___x_4795_);
lean_ctor_set(v___x_4675_, 2, v_v_4789_);
lean_ctor_set(v___x_4675_, 1, v_k_4788_);
lean_ctor_set(v___x_4675_, 0, v___x_4793_);
v___x_4799_ = v___x_4675_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v___x_4793_);
lean_ctor_set(v_reuseFailAlloc_4800_, 1, v_k_4788_);
lean_ctor_set(v_reuseFailAlloc_4800_, 2, v_v_4789_);
lean_ctor_set(v_reuseFailAlloc_4800_, 3, v___x_4795_);
lean_ctor_set(v_reuseFailAlloc_4800_, 4, v___x_4797_);
v___x_4799_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
return v___x_4799_;
}
}
}
}
}
}
else
{
lean_object* v___x_4811_; lean_object* v___x_4813_; 
v___x_4811_ = lean_unsigned_to_nat(2u);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_r_4782_);
lean_ctor_set(v___x_4675_, 3, v_impl_4678_);
lean_ctor_set(v___x_4675_, 0, v___x_4811_);
v___x_4813_ = v___x_4675_;
goto v_reusejp_4812_;
}
else
{
lean_object* v_reuseFailAlloc_4814_; 
v_reuseFailAlloc_4814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4814_, 0, v___x_4811_);
lean_ctor_set(v_reuseFailAlloc_4814_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4814_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4814_, 3, v_impl_4678_);
lean_ctor_set(v_reuseFailAlloc_4814_, 4, v_r_4782_);
v___x_4813_ = v_reuseFailAlloc_4814_;
goto v_reusejp_4812_;
}
v_reusejp_4812_:
{
return v___x_4813_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4816_; 
lean_dec(v_v_4671_);
lean_dec(v_k_4670_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 2, v_v_4667_);
lean_ctor_set(v___x_4675_, 1, v_k_4666_);
v___x_4816_ = v___x_4675_;
goto v_reusejp_4815_;
}
else
{
lean_object* v_reuseFailAlloc_4817_; 
v_reuseFailAlloc_4817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4817_, 0, v_size_4669_);
lean_ctor_set(v_reuseFailAlloc_4817_, 1, v_k_4666_);
lean_ctor_set(v_reuseFailAlloc_4817_, 2, v_v_4667_);
lean_ctor_set(v_reuseFailAlloc_4817_, 3, v_l_4672_);
lean_ctor_set(v_reuseFailAlloc_4817_, 4, v_r_4673_);
v___x_4816_ = v_reuseFailAlloc_4817_;
goto v_reusejp_4815_;
}
v_reusejp_4815_:
{
return v___x_4816_;
}
}
default: 
{
lean_object* v_impl_4818_; lean_object* v___x_4819_; 
lean_dec(v_size_4669_);
v_impl_4818_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4666_, v_v_4667_, v_r_4673_);
v___x_4819_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4672_) == 0)
{
lean_object* v_size_4820_; lean_object* v_size_4821_; lean_object* v_k_4822_; lean_object* v_v_4823_; lean_object* v_l_4824_; lean_object* v_r_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; uint8_t v___x_4828_; 
v_size_4820_ = lean_ctor_get(v_l_4672_, 0);
v_size_4821_ = lean_ctor_get(v_impl_4818_, 0);
v_k_4822_ = lean_ctor_get(v_impl_4818_, 1);
v_v_4823_ = lean_ctor_get(v_impl_4818_, 2);
v_l_4824_ = lean_ctor_get(v_impl_4818_, 3);
lean_inc(v_l_4824_);
v_r_4825_ = lean_ctor_get(v_impl_4818_, 4);
v___x_4826_ = lean_unsigned_to_nat(3u);
v___x_4827_ = lean_nat_mul(v___x_4826_, v_size_4820_);
v___x_4828_ = lean_nat_dec_lt(v___x_4827_, v_size_4821_);
lean_dec(v___x_4827_);
if (v___x_4828_ == 0)
{
lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4832_; 
lean_dec(v_l_4824_);
v___x_4829_ = lean_nat_add(v___x_4819_, v_size_4820_);
v___x_4830_ = lean_nat_add(v___x_4829_, v_size_4821_);
lean_dec(v___x_4829_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_impl_4818_);
lean_ctor_set(v___x_4675_, 0, v___x_4830_);
v___x_4832_ = v___x_4675_;
goto v_reusejp_4831_;
}
else
{
lean_object* v_reuseFailAlloc_4833_; 
v_reuseFailAlloc_4833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4833_, 0, v___x_4830_);
lean_ctor_set(v_reuseFailAlloc_4833_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4833_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4833_, 3, v_l_4672_);
lean_ctor_set(v_reuseFailAlloc_4833_, 4, v_impl_4818_);
v___x_4832_ = v_reuseFailAlloc_4833_;
goto v_reusejp_4831_;
}
v_reusejp_4831_:
{
return v___x_4832_;
}
}
else
{
lean_object* v___x_4835_; uint8_t v_isShared_4836_; uint8_t v_isSharedCheck_4897_; 
lean_inc(v_r_4825_);
lean_inc(v_v_4823_);
lean_inc(v_k_4822_);
lean_inc(v_size_4821_);
v_isSharedCheck_4897_ = !lean_is_exclusive(v_impl_4818_);
if (v_isSharedCheck_4897_ == 0)
{
lean_object* v_unused_4898_; lean_object* v_unused_4899_; lean_object* v_unused_4900_; lean_object* v_unused_4901_; lean_object* v_unused_4902_; 
v_unused_4898_ = lean_ctor_get(v_impl_4818_, 4);
lean_dec(v_unused_4898_);
v_unused_4899_ = lean_ctor_get(v_impl_4818_, 3);
lean_dec(v_unused_4899_);
v_unused_4900_ = lean_ctor_get(v_impl_4818_, 2);
lean_dec(v_unused_4900_);
v_unused_4901_ = lean_ctor_get(v_impl_4818_, 1);
lean_dec(v_unused_4901_);
v_unused_4902_ = lean_ctor_get(v_impl_4818_, 0);
lean_dec(v_unused_4902_);
v___x_4835_ = v_impl_4818_;
v_isShared_4836_ = v_isSharedCheck_4897_;
goto v_resetjp_4834_;
}
else
{
lean_dec(v_impl_4818_);
v___x_4835_ = lean_box(0);
v_isShared_4836_ = v_isSharedCheck_4897_;
goto v_resetjp_4834_;
}
v_resetjp_4834_:
{
lean_object* v_size_4837_; lean_object* v_k_4838_; lean_object* v_v_4839_; lean_object* v_l_4840_; lean_object* v_r_4841_; lean_object* v_size_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; uint8_t v___x_4845_; 
v_size_4837_ = lean_ctor_get(v_l_4824_, 0);
v_k_4838_ = lean_ctor_get(v_l_4824_, 1);
v_v_4839_ = lean_ctor_get(v_l_4824_, 2);
v_l_4840_ = lean_ctor_get(v_l_4824_, 3);
v_r_4841_ = lean_ctor_get(v_l_4824_, 4);
v_size_4842_ = lean_ctor_get(v_r_4825_, 0);
v___x_4843_ = lean_unsigned_to_nat(2u);
v___x_4844_ = lean_nat_mul(v___x_4843_, v_size_4842_);
v___x_4845_ = lean_nat_dec_lt(v_size_4837_, v___x_4844_);
lean_dec(v___x_4844_);
if (v___x_4845_ == 0)
{
lean_object* v___x_4847_; uint8_t v_isShared_4848_; uint8_t v_isSharedCheck_4873_; 
lean_inc(v_r_4841_);
lean_inc(v_l_4840_);
lean_inc(v_v_4839_);
lean_inc(v_k_4838_);
v_isSharedCheck_4873_ = !lean_is_exclusive(v_l_4824_);
if (v_isSharedCheck_4873_ == 0)
{
lean_object* v_unused_4874_; lean_object* v_unused_4875_; lean_object* v_unused_4876_; lean_object* v_unused_4877_; lean_object* v_unused_4878_; 
v_unused_4874_ = lean_ctor_get(v_l_4824_, 4);
lean_dec(v_unused_4874_);
v_unused_4875_ = lean_ctor_get(v_l_4824_, 3);
lean_dec(v_unused_4875_);
v_unused_4876_ = lean_ctor_get(v_l_4824_, 2);
lean_dec(v_unused_4876_);
v_unused_4877_ = lean_ctor_get(v_l_4824_, 1);
lean_dec(v_unused_4877_);
v_unused_4878_ = lean_ctor_get(v_l_4824_, 0);
lean_dec(v_unused_4878_);
v___x_4847_ = v_l_4824_;
v_isShared_4848_ = v_isSharedCheck_4873_;
goto v_resetjp_4846_;
}
else
{
lean_dec(v_l_4824_);
v___x_4847_ = lean_box(0);
v_isShared_4848_ = v_isSharedCheck_4873_;
goto v_resetjp_4846_;
}
v_resetjp_4846_:
{
lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___y_4852_; lean_object* v___y_4853_; lean_object* v___y_4854_; lean_object* v___y_4863_; 
v___x_4849_ = lean_nat_add(v___x_4819_, v_size_4820_);
v___x_4850_ = lean_nat_add(v___x_4849_, v_size_4821_);
lean_dec(v_size_4821_);
if (lean_obj_tag(v_l_4840_) == 0)
{
lean_object* v_size_4871_; 
v_size_4871_ = lean_ctor_get(v_l_4840_, 0);
lean_inc(v_size_4871_);
v___y_4863_ = v_size_4871_;
goto v___jp_4862_;
}
else
{
lean_object* v___x_4872_; 
v___x_4872_ = lean_unsigned_to_nat(0u);
v___y_4863_ = v___x_4872_;
goto v___jp_4862_;
}
v___jp_4851_:
{
lean_object* v___x_4855_; lean_object* v___x_4857_; 
v___x_4855_ = lean_nat_add(v___y_4853_, v___y_4854_);
lean_dec(v___y_4854_);
lean_dec(v___y_4853_);
if (v_isShared_4848_ == 0)
{
lean_ctor_set(v___x_4847_, 4, v_r_4825_);
lean_ctor_set(v___x_4847_, 3, v_r_4841_);
lean_ctor_set(v___x_4847_, 2, v_v_4823_);
lean_ctor_set(v___x_4847_, 1, v_k_4822_);
lean_ctor_set(v___x_4847_, 0, v___x_4855_);
v___x_4857_ = v___x_4847_;
goto v_reusejp_4856_;
}
else
{
lean_object* v_reuseFailAlloc_4861_; 
v_reuseFailAlloc_4861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4861_, 0, v___x_4855_);
lean_ctor_set(v_reuseFailAlloc_4861_, 1, v_k_4822_);
lean_ctor_set(v_reuseFailAlloc_4861_, 2, v_v_4823_);
lean_ctor_set(v_reuseFailAlloc_4861_, 3, v_r_4841_);
lean_ctor_set(v_reuseFailAlloc_4861_, 4, v_r_4825_);
v___x_4857_ = v_reuseFailAlloc_4861_;
goto v_reusejp_4856_;
}
v_reusejp_4856_:
{
lean_object* v___x_4859_; 
if (v_isShared_4836_ == 0)
{
lean_ctor_set(v___x_4835_, 4, v___x_4857_);
lean_ctor_set(v___x_4835_, 3, v___y_4852_);
lean_ctor_set(v___x_4835_, 2, v_v_4839_);
lean_ctor_set(v___x_4835_, 1, v_k_4838_);
lean_ctor_set(v___x_4835_, 0, v___x_4850_);
v___x_4859_ = v___x_4835_;
goto v_reusejp_4858_;
}
else
{
lean_object* v_reuseFailAlloc_4860_; 
v_reuseFailAlloc_4860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4860_, 0, v___x_4850_);
lean_ctor_set(v_reuseFailAlloc_4860_, 1, v_k_4838_);
lean_ctor_set(v_reuseFailAlloc_4860_, 2, v_v_4839_);
lean_ctor_set(v_reuseFailAlloc_4860_, 3, v___y_4852_);
lean_ctor_set(v_reuseFailAlloc_4860_, 4, v___x_4857_);
v___x_4859_ = v_reuseFailAlloc_4860_;
goto v_reusejp_4858_;
}
v_reusejp_4858_:
{
return v___x_4859_;
}
}
}
v___jp_4862_:
{
lean_object* v___x_4864_; lean_object* v___x_4866_; 
v___x_4864_ = lean_nat_add(v___x_4849_, v___y_4863_);
lean_dec(v___y_4863_);
lean_dec(v___x_4849_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_l_4840_);
lean_ctor_set(v___x_4675_, 0, v___x_4864_);
v___x_4866_ = v___x_4675_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v___x_4864_);
lean_ctor_set(v_reuseFailAlloc_4870_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4870_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4870_, 3, v_l_4672_);
lean_ctor_set(v_reuseFailAlloc_4870_, 4, v_l_4840_);
v___x_4866_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
lean_object* v___x_4867_; 
v___x_4867_ = lean_nat_add(v___x_4819_, v_size_4842_);
if (lean_obj_tag(v_r_4841_) == 0)
{
lean_object* v_size_4868_; 
v_size_4868_ = lean_ctor_get(v_r_4841_, 0);
lean_inc(v_size_4868_);
v___y_4852_ = v___x_4866_;
v___y_4853_ = v___x_4867_;
v___y_4854_ = v_size_4868_;
goto v___jp_4851_;
}
else
{
lean_object* v___x_4869_; 
v___x_4869_ = lean_unsigned_to_nat(0u);
v___y_4852_ = v___x_4866_;
v___y_4853_ = v___x_4867_;
v___y_4854_ = v___x_4869_;
goto v___jp_4851_;
}
}
}
}
}
else
{
lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4883_; 
lean_del_object(v___x_4675_);
v___x_4879_ = lean_nat_add(v___x_4819_, v_size_4820_);
v___x_4880_ = lean_nat_add(v___x_4879_, v_size_4821_);
lean_dec(v_size_4821_);
v___x_4881_ = lean_nat_add(v___x_4879_, v_size_4837_);
lean_dec(v___x_4879_);
lean_inc_ref(v_l_4672_);
if (v_isShared_4836_ == 0)
{
lean_ctor_set(v___x_4835_, 4, v_l_4824_);
lean_ctor_set(v___x_4835_, 3, v_l_4672_);
lean_ctor_set(v___x_4835_, 2, v_v_4671_);
lean_ctor_set(v___x_4835_, 1, v_k_4670_);
lean_ctor_set(v___x_4835_, 0, v___x_4881_);
v___x_4883_ = v___x_4835_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4896_; 
v_reuseFailAlloc_4896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4896_, 0, v___x_4881_);
lean_ctor_set(v_reuseFailAlloc_4896_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4896_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4896_, 3, v_l_4672_);
lean_ctor_set(v_reuseFailAlloc_4896_, 4, v_l_4824_);
v___x_4883_ = v_reuseFailAlloc_4896_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
lean_object* v___x_4885_; uint8_t v_isShared_4886_; uint8_t v_isSharedCheck_4890_; 
v_isSharedCheck_4890_ = !lean_is_exclusive(v_l_4672_);
if (v_isSharedCheck_4890_ == 0)
{
lean_object* v_unused_4891_; lean_object* v_unused_4892_; lean_object* v_unused_4893_; lean_object* v_unused_4894_; lean_object* v_unused_4895_; 
v_unused_4891_ = lean_ctor_get(v_l_4672_, 4);
lean_dec(v_unused_4891_);
v_unused_4892_ = lean_ctor_get(v_l_4672_, 3);
lean_dec(v_unused_4892_);
v_unused_4893_ = lean_ctor_get(v_l_4672_, 2);
lean_dec(v_unused_4893_);
v_unused_4894_ = lean_ctor_get(v_l_4672_, 1);
lean_dec(v_unused_4894_);
v_unused_4895_ = lean_ctor_get(v_l_4672_, 0);
lean_dec(v_unused_4895_);
v___x_4885_ = v_l_4672_;
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
else
{
lean_dec(v_l_4672_);
v___x_4885_ = lean_box(0);
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
v_resetjp_4884_:
{
lean_object* v___x_4888_; 
if (v_isShared_4886_ == 0)
{
lean_ctor_set(v___x_4885_, 4, v_r_4825_);
lean_ctor_set(v___x_4885_, 3, v___x_4883_);
lean_ctor_set(v___x_4885_, 2, v_v_4823_);
lean_ctor_set(v___x_4885_, 1, v_k_4822_);
lean_ctor_set(v___x_4885_, 0, v___x_4880_);
v___x_4888_ = v___x_4885_;
goto v_reusejp_4887_;
}
else
{
lean_object* v_reuseFailAlloc_4889_; 
v_reuseFailAlloc_4889_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4889_, 0, v___x_4880_);
lean_ctor_set(v_reuseFailAlloc_4889_, 1, v_k_4822_);
lean_ctor_set(v_reuseFailAlloc_4889_, 2, v_v_4823_);
lean_ctor_set(v_reuseFailAlloc_4889_, 3, v___x_4883_);
lean_ctor_set(v_reuseFailAlloc_4889_, 4, v_r_4825_);
v___x_4888_ = v_reuseFailAlloc_4889_;
goto v_reusejp_4887_;
}
v_reusejp_4887_:
{
return v___x_4888_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4903_; 
v_l_4903_ = lean_ctor_get(v_impl_4818_, 3);
lean_inc(v_l_4903_);
if (lean_obj_tag(v_l_4903_) == 0)
{
lean_object* v_r_4904_; lean_object* v_k_4905_; lean_object* v_v_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4929_; 
v_r_4904_ = lean_ctor_get(v_impl_4818_, 4);
v_k_4905_ = lean_ctor_get(v_impl_4818_, 1);
v_v_4906_ = lean_ctor_get(v_impl_4818_, 2);
v_isSharedCheck_4929_ = !lean_is_exclusive(v_impl_4818_);
if (v_isSharedCheck_4929_ == 0)
{
lean_object* v_unused_4930_; lean_object* v_unused_4931_; 
v_unused_4930_ = lean_ctor_get(v_impl_4818_, 3);
lean_dec(v_unused_4930_);
v_unused_4931_ = lean_ctor_get(v_impl_4818_, 0);
lean_dec(v_unused_4931_);
v___x_4908_ = v_impl_4818_;
v_isShared_4909_ = v_isSharedCheck_4929_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_r_4904_);
lean_inc(v_v_4906_);
lean_inc(v_k_4905_);
lean_dec(v_impl_4818_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4929_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v_k_4910_; lean_object* v_v_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4925_; 
v_k_4910_ = lean_ctor_get(v_l_4903_, 1);
v_v_4911_ = lean_ctor_get(v_l_4903_, 2);
v_isSharedCheck_4925_ = !lean_is_exclusive(v_l_4903_);
if (v_isSharedCheck_4925_ == 0)
{
lean_object* v_unused_4926_; lean_object* v_unused_4927_; lean_object* v_unused_4928_; 
v_unused_4926_ = lean_ctor_get(v_l_4903_, 4);
lean_dec(v_unused_4926_);
v_unused_4927_ = lean_ctor_get(v_l_4903_, 3);
lean_dec(v_unused_4927_);
v_unused_4928_ = lean_ctor_get(v_l_4903_, 0);
lean_dec(v_unused_4928_);
v___x_4913_ = v_l_4903_;
v_isShared_4914_ = v_isSharedCheck_4925_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_v_4911_);
lean_inc(v_k_4910_);
lean_dec(v_l_4903_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4925_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4915_; lean_object* v___x_4917_; 
v___x_4915_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4904_, 2);
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 4, v_r_4904_);
lean_ctor_set(v___x_4913_, 3, v_r_4904_);
lean_ctor_set(v___x_4913_, 2, v_v_4671_);
lean_ctor_set(v___x_4913_, 1, v_k_4670_);
lean_ctor_set(v___x_4913_, 0, v___x_4819_);
v___x_4917_ = v___x_4913_;
goto v_reusejp_4916_;
}
else
{
lean_object* v_reuseFailAlloc_4924_; 
v_reuseFailAlloc_4924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4924_, 0, v___x_4819_);
lean_ctor_set(v_reuseFailAlloc_4924_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4924_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4924_, 3, v_r_4904_);
lean_ctor_set(v_reuseFailAlloc_4924_, 4, v_r_4904_);
v___x_4917_ = v_reuseFailAlloc_4924_;
goto v_reusejp_4916_;
}
v_reusejp_4916_:
{
lean_object* v___x_4919_; 
lean_inc(v_r_4904_);
if (v_isShared_4909_ == 0)
{
lean_ctor_set(v___x_4908_, 3, v_r_4904_);
lean_ctor_set(v___x_4908_, 0, v___x_4819_);
v___x_4919_ = v___x_4908_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_4923_; 
v_reuseFailAlloc_4923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4923_, 0, v___x_4819_);
lean_ctor_set(v_reuseFailAlloc_4923_, 1, v_k_4905_);
lean_ctor_set(v_reuseFailAlloc_4923_, 2, v_v_4906_);
lean_ctor_set(v_reuseFailAlloc_4923_, 3, v_r_4904_);
lean_ctor_set(v_reuseFailAlloc_4923_, 4, v_r_4904_);
v___x_4919_ = v_reuseFailAlloc_4923_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
lean_object* v___x_4921_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v___x_4919_);
lean_ctor_set(v___x_4675_, 3, v___x_4917_);
lean_ctor_set(v___x_4675_, 2, v_v_4911_);
lean_ctor_set(v___x_4675_, 1, v_k_4910_);
lean_ctor_set(v___x_4675_, 0, v___x_4915_);
v___x_4921_ = v___x_4675_;
goto v_reusejp_4920_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v___x_4915_);
lean_ctor_set(v_reuseFailAlloc_4922_, 1, v_k_4910_);
lean_ctor_set(v_reuseFailAlloc_4922_, 2, v_v_4911_);
lean_ctor_set(v_reuseFailAlloc_4922_, 3, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_4922_, 4, v___x_4919_);
v___x_4921_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4920_;
}
v_reusejp_4920_:
{
return v___x_4921_;
}
}
}
}
}
}
else
{
lean_object* v_r_4932_; 
v_r_4932_ = lean_ctor_get(v_impl_4818_, 4);
lean_inc(v_r_4932_);
if (lean_obj_tag(v_r_4932_) == 0)
{
lean_object* v_k_4933_; lean_object* v_v_4934_; lean_object* v___x_4936_; uint8_t v_isShared_4937_; uint8_t v_isSharedCheck_4945_; 
v_k_4933_ = lean_ctor_get(v_impl_4818_, 1);
v_v_4934_ = lean_ctor_get(v_impl_4818_, 2);
v_isSharedCheck_4945_ = !lean_is_exclusive(v_impl_4818_);
if (v_isSharedCheck_4945_ == 0)
{
lean_object* v_unused_4946_; lean_object* v_unused_4947_; lean_object* v_unused_4948_; 
v_unused_4946_ = lean_ctor_get(v_impl_4818_, 4);
lean_dec(v_unused_4946_);
v_unused_4947_ = lean_ctor_get(v_impl_4818_, 3);
lean_dec(v_unused_4947_);
v_unused_4948_ = lean_ctor_get(v_impl_4818_, 0);
lean_dec(v_unused_4948_);
v___x_4936_ = v_impl_4818_;
v_isShared_4937_ = v_isSharedCheck_4945_;
goto v_resetjp_4935_;
}
else
{
lean_inc(v_v_4934_);
lean_inc(v_k_4933_);
lean_dec(v_impl_4818_);
v___x_4936_ = lean_box(0);
v_isShared_4937_ = v_isSharedCheck_4945_;
goto v_resetjp_4935_;
}
v_resetjp_4935_:
{
lean_object* v___x_4938_; lean_object* v___x_4940_; 
v___x_4938_ = lean_unsigned_to_nat(3u);
if (v_isShared_4937_ == 0)
{
lean_ctor_set(v___x_4936_, 4, v_l_4903_);
lean_ctor_set(v___x_4936_, 2, v_v_4671_);
lean_ctor_set(v___x_4936_, 1, v_k_4670_);
lean_ctor_set(v___x_4936_, 0, v___x_4819_);
v___x_4940_ = v___x_4936_;
goto v_reusejp_4939_;
}
else
{
lean_object* v_reuseFailAlloc_4944_; 
v_reuseFailAlloc_4944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4944_, 0, v___x_4819_);
lean_ctor_set(v_reuseFailAlloc_4944_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4944_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4944_, 3, v_l_4903_);
lean_ctor_set(v_reuseFailAlloc_4944_, 4, v_l_4903_);
v___x_4940_ = v_reuseFailAlloc_4944_;
goto v_reusejp_4939_;
}
v_reusejp_4939_:
{
lean_object* v___x_4942_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_r_4932_);
lean_ctor_set(v___x_4675_, 3, v___x_4940_);
lean_ctor_set(v___x_4675_, 2, v_v_4934_);
lean_ctor_set(v___x_4675_, 1, v_k_4933_);
lean_ctor_set(v___x_4675_, 0, v___x_4938_);
v___x_4942_ = v___x_4675_;
goto v_reusejp_4941_;
}
else
{
lean_object* v_reuseFailAlloc_4943_; 
v_reuseFailAlloc_4943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4943_, 0, v___x_4938_);
lean_ctor_set(v_reuseFailAlloc_4943_, 1, v_k_4933_);
lean_ctor_set(v_reuseFailAlloc_4943_, 2, v_v_4934_);
lean_ctor_set(v_reuseFailAlloc_4943_, 3, v___x_4940_);
lean_ctor_set(v_reuseFailAlloc_4943_, 4, v_r_4932_);
v___x_4942_ = v_reuseFailAlloc_4943_;
goto v_reusejp_4941_;
}
v_reusejp_4941_:
{
return v___x_4942_;
}
}
}
}
else
{
lean_object* v___x_4949_; lean_object* v___x_4951_; 
v___x_4949_ = lean_unsigned_to_nat(2u);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v_impl_4818_);
lean_ctor_set(v___x_4675_, 3, v_r_4932_);
lean_ctor_set(v___x_4675_, 0, v___x_4949_);
v___x_4951_ = v___x_4675_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v___x_4949_);
lean_ctor_set(v_reuseFailAlloc_4952_, 1, v_k_4670_);
lean_ctor_set(v_reuseFailAlloc_4952_, 2, v_v_4671_);
lean_ctor_set(v_reuseFailAlloc_4952_, 3, v_r_4932_);
lean_ctor_set(v_reuseFailAlloc_4952_, 4, v_impl_4818_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
return v___x_4951_;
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
lean_object* v___x_4954_; lean_object* v___x_4955_; 
v___x_4954_ = lean_unsigned_to_nat(1u);
v___x_4955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4954_);
lean_ctor_set(v___x_4955_, 1, v_k_4666_);
lean_ctor_set(v___x_4955_, 2, v_v_4667_);
lean_ctor_set(v___x_4955_, 3, v_t_4668_);
lean_ctor_set(v___x_4955_, 4, v_t_4668_);
return v___x_4955_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_4956_, size_t v_sz_4957_, size_t v_i_4958_, lean_object* v_b_4959_){
_start:
{
uint8_t v___x_4960_; 
v___x_4960_ = lean_usize_dec_lt(v_i_4958_, v_sz_4957_);
if (v___x_4960_ == 0)
{
return v_b_4959_;
}
else
{
lean_object* v_a_4961_; lean_object* v_fst_4962_; lean_object* v_snd_4963_; lean_object* v_r_4964_; size_t v___x_4965_; size_t v___x_4966_; 
v_a_4961_ = lean_array_uget_borrowed(v_as_4956_, v_i_4958_);
v_fst_4962_ = lean_ctor_get(v_a_4961_, 0);
v_snd_4963_ = lean_ctor_get(v_a_4961_, 1);
lean_inc(v_snd_4963_);
lean_inc(v_fst_4962_);
v_r_4964_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_4962_, v_snd_4963_, v_b_4959_);
v___x_4965_ = ((size_t)1ULL);
v___x_4966_ = lean_usize_add(v_i_4958_, v___x_4965_);
v_i_4958_ = v___x_4966_;
v_b_4959_ = v_r_4964_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_4968_, lean_object* v_sz_4969_, lean_object* v_i_4970_, lean_object* v_b_4971_){
_start:
{
size_t v_sz_boxed_4972_; size_t v_i_boxed_4973_; lean_object* v_res_4974_; 
v_sz_boxed_4972_ = lean_unbox_usize(v_sz_4969_);
lean_dec(v_sz_4969_);
v_i_boxed_4973_ = lean_unbox_usize(v_i_4970_);
lean_dec(v_i_4970_);
v_res_4974_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_4968_, v_sz_boxed_4972_, v_i_boxed_4973_, v_b_4971_);
lean_dec_ref(v_as_4968_);
return v_res_4974_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_4977_, lean_object* v_x_4978_){
_start:
{
lean_object* v___y_4980_; 
if (lean_obj_tag(v_x_4978_) == 0)
{
lean_object* v___x_4983_; 
v___x_4983_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_4980_ = v___x_4983_;
goto v___jp_4979_;
}
else
{
lean_object* v_val_4984_; 
v_val_4984_ = lean_ctor_get(v_x_4978_, 0);
lean_inc(v_val_4984_);
lean_dec_ref_known(v_x_4978_, 1);
v___y_4980_ = v_val_4984_;
goto v___jp_4979_;
}
v___jp_4979_:
{
lean_object* v___x_4981_; lean_object* v___x_4982_; 
v___x_4981_ = lean_array_push(v___y_4980_, v_a_4977_);
v___x_4982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4982_, 0, v___x_4981_);
return v___x_4982_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_4985_, lean_object* v_a_4986_, lean_object* v_x_4987_){
_start:
{
if (lean_obj_tag(v_x_4987_) == 0)
{
lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v_val_4990_; lean_object* v___x_4991_; 
v___x_4988_ = lean_box(0);
v___x_4989_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4985_, v___x_4988_);
v_val_4990_ = lean_ctor_get(v___x_4989_, 0);
lean_inc(v_val_4990_);
lean_dec(v___x_4989_);
v___x_4991_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4991_, 0, v_a_4986_);
lean_ctor_set(v___x_4991_, 1, v_val_4990_);
lean_ctor_set(v___x_4991_, 2, v_x_4987_);
return v___x_4991_;
}
else
{
lean_object* v_key_4992_; lean_object* v_value_4993_; lean_object* v_tail_4994_; lean_object* v___x_4996_; uint8_t v_isShared_4997_; uint8_t v_isSharedCheck_5009_; 
v_key_4992_ = lean_ctor_get(v_x_4987_, 0);
v_value_4993_ = lean_ctor_get(v_x_4987_, 1);
v_tail_4994_ = lean_ctor_get(v_x_4987_, 2);
v_isSharedCheck_5009_ = !lean_is_exclusive(v_x_4987_);
if (v_isSharedCheck_5009_ == 0)
{
v___x_4996_ = v_x_4987_;
v_isShared_4997_ = v_isSharedCheck_5009_;
goto v_resetjp_4995_;
}
else
{
lean_inc(v_tail_4994_);
lean_inc(v_value_4993_);
lean_inc(v_key_4992_);
lean_dec(v_x_4987_);
v___x_4996_ = lean_box(0);
v_isShared_4997_ = v_isSharedCheck_5009_;
goto v_resetjp_4995_;
}
v_resetjp_4995_:
{
uint8_t v___x_4998_; 
v___x_4998_ = lean_name_eq(v_key_4992_, v_a_4986_);
if (v___x_4998_ == 0)
{
lean_object* v_tail_4999_; lean_object* v___x_5001_; 
v_tail_4999_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4985_, v_a_4986_, v_tail_4994_);
if (v_isShared_4997_ == 0)
{
lean_ctor_set(v___x_4996_, 2, v_tail_4999_);
v___x_5001_ = v___x_4996_;
goto v_reusejp_5000_;
}
else
{
lean_object* v_reuseFailAlloc_5002_; 
v_reuseFailAlloc_5002_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5002_, 0, v_key_4992_);
lean_ctor_set(v_reuseFailAlloc_5002_, 1, v_value_4993_);
lean_ctor_set(v_reuseFailAlloc_5002_, 2, v_tail_4999_);
v___x_5001_ = v_reuseFailAlloc_5002_;
goto v_reusejp_5000_;
}
v_reusejp_5000_:
{
return v___x_5001_;
}
}
else
{
lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v_val_5005_; lean_object* v___x_5007_; 
lean_dec(v_key_4992_);
v___x_5003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5003_, 0, v_value_4993_);
v___x_5004_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_4985_, v___x_5003_);
v_val_5005_ = lean_ctor_get(v___x_5004_, 0);
lean_inc(v_val_5005_);
lean_dec(v___x_5004_);
if (v_isShared_4997_ == 0)
{
lean_ctor_set(v___x_4996_, 1, v_val_5005_);
lean_ctor_set(v___x_4996_, 0, v_a_4986_);
v___x_5007_ = v___x_4996_;
goto v_reusejp_5006_;
}
else
{
lean_object* v_reuseFailAlloc_5008_; 
v_reuseFailAlloc_5008_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5008_, 0, v_a_4986_);
lean_ctor_set(v_reuseFailAlloc_5008_, 1, v_val_5005_);
lean_ctor_set(v_reuseFailAlloc_5008_, 2, v_tail_4994_);
v___x_5007_ = v_reuseFailAlloc_5008_;
goto v_reusejp_5006_;
}
v_reusejp_5006_:
{
return v___x_5007_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_5010_, lean_object* v_x_5011_){
_start:
{
if (lean_obj_tag(v_x_5011_) == 0)
{
return v_x_5010_;
}
else
{
lean_object* v_key_5012_; lean_object* v_value_5013_; lean_object* v_tail_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5040_; 
v_key_5012_ = lean_ctor_get(v_x_5011_, 0);
v_value_5013_ = lean_ctor_get(v_x_5011_, 1);
v_tail_5014_ = lean_ctor_get(v_x_5011_, 2);
v_isSharedCheck_5040_ = !lean_is_exclusive(v_x_5011_);
if (v_isSharedCheck_5040_ == 0)
{
v___x_5016_ = v_x_5011_;
v_isShared_5017_ = v_isSharedCheck_5040_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_tail_5014_);
lean_inc(v_value_5013_);
lean_inc(v_key_5012_);
lean_dec(v_x_5011_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5040_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5018_; uint64_t v___y_5020_; 
v___x_5018_ = lean_array_get_size(v_x_5010_);
if (lean_obj_tag(v_key_5012_) == 0)
{
uint64_t v___x_5038_; 
v___x_5038_ = 1723ULL;
v___y_5020_ = v___x_5038_;
goto v___jp_5019_;
}
else
{
uint64_t v_hash_5039_; 
v_hash_5039_ = lean_ctor_get_uint64(v_key_5012_, sizeof(void*)*2);
v___y_5020_ = v_hash_5039_;
goto v___jp_5019_;
}
v___jp_5019_:
{
uint64_t v___x_5021_; uint64_t v___x_5022_; uint64_t v_fold_5023_; uint64_t v___x_5024_; uint64_t v___x_5025_; uint64_t v___x_5026_; size_t v___x_5027_; size_t v___x_5028_; size_t v___x_5029_; size_t v___x_5030_; size_t v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5034_; 
v___x_5021_ = 32ULL;
v___x_5022_ = lean_uint64_shift_right(v___y_5020_, v___x_5021_);
v_fold_5023_ = lean_uint64_xor(v___y_5020_, v___x_5022_);
v___x_5024_ = 16ULL;
v___x_5025_ = lean_uint64_shift_right(v_fold_5023_, v___x_5024_);
v___x_5026_ = lean_uint64_xor(v_fold_5023_, v___x_5025_);
v___x_5027_ = lean_uint64_to_usize(v___x_5026_);
v___x_5028_ = lean_usize_of_nat(v___x_5018_);
v___x_5029_ = ((size_t)1ULL);
v___x_5030_ = lean_usize_sub(v___x_5028_, v___x_5029_);
v___x_5031_ = lean_usize_land(v___x_5027_, v___x_5030_);
v___x_5032_ = lean_array_uget_borrowed(v_x_5010_, v___x_5031_);
lean_inc(v___x_5032_);
if (v_isShared_5017_ == 0)
{
lean_ctor_set(v___x_5016_, 2, v___x_5032_);
v___x_5034_ = v___x_5016_;
goto v_reusejp_5033_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_key_5012_);
lean_ctor_set(v_reuseFailAlloc_5037_, 1, v_value_5013_);
lean_ctor_set(v_reuseFailAlloc_5037_, 2, v___x_5032_);
v___x_5034_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5033_;
}
v_reusejp_5033_:
{
lean_object* v___x_5035_; 
v___x_5035_ = lean_array_uset(v_x_5010_, v___x_5031_, v___x_5034_);
v_x_5010_ = v___x_5035_;
v_x_5011_ = v_tail_5014_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_5041_, lean_object* v_source_5042_, lean_object* v_target_5043_){
_start:
{
lean_object* v___x_5044_; uint8_t v___x_5045_; 
v___x_5044_ = lean_array_get_size(v_source_5042_);
v___x_5045_ = lean_nat_dec_lt(v_i_5041_, v___x_5044_);
if (v___x_5045_ == 0)
{
lean_dec_ref(v_source_5042_);
lean_dec(v_i_5041_);
return v_target_5043_;
}
else
{
lean_object* v_es_5046_; lean_object* v___x_5047_; lean_object* v_source_5048_; lean_object* v_target_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
v_es_5046_ = lean_array_fget(v_source_5042_, v_i_5041_);
v___x_5047_ = lean_box(0);
v_source_5048_ = lean_array_fset(v_source_5042_, v_i_5041_, v___x_5047_);
v_target_5049_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_5043_, v_es_5046_);
v___x_5050_ = lean_unsigned_to_nat(1u);
v___x_5051_ = lean_nat_add(v_i_5041_, v___x_5050_);
lean_dec(v_i_5041_);
v_i_5041_ = v___x_5051_;
v_source_5042_ = v_source_5048_;
v_target_5043_ = v_target_5049_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_5053_){
_start:
{
lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v_nbuckets_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; 
v___x_5054_ = lean_array_get_size(v_data_5053_);
v___x_5055_ = lean_unsigned_to_nat(2u);
v_nbuckets_5056_ = lean_nat_mul(v___x_5054_, v___x_5055_);
v___x_5057_ = lean_unsigned_to_nat(0u);
v___x_5058_ = lean_box(0);
v___x_5059_ = lean_mk_array(v_nbuckets_5056_, v___x_5058_);
v___x_5060_ = lean_array_propagate_mark(v_data_5053_, v___x_5059_);
v___x_5061_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_5057_, v_data_5053_, v___x_5060_);
return v___x_5061_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_5062_, lean_object* v_x_5063_){
_start:
{
if (lean_obj_tag(v_x_5063_) == 0)
{
uint8_t v___x_5064_; 
v___x_5064_ = 0;
return v___x_5064_;
}
else
{
lean_object* v_key_5065_; lean_object* v_tail_5066_; uint8_t v___x_5067_; 
v_key_5065_ = lean_ctor_get(v_x_5063_, 0);
v_tail_5066_ = lean_ctor_get(v_x_5063_, 2);
v___x_5067_ = lean_name_eq(v_key_5065_, v_a_5062_);
if (v___x_5067_ == 0)
{
v_x_5063_ = v_tail_5066_;
goto _start;
}
else
{
return v___x_5067_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_5069_, lean_object* v_x_5070_){
_start:
{
uint8_t v_res_5071_; lean_object* v_r_5072_; 
v_res_5071_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5069_, v_x_5070_);
lean_dec(v_x_5070_);
lean_dec(v_a_5069_);
v_r_5072_ = lean_box(v_res_5071_);
return v_r_5072_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_5073_, lean_object* v_m_5074_, lean_object* v_a_5075_){
_start:
{
size_t v___y_5077_; lean_object* v___y_5078_; lean_object* v___y_5079_; lean_object* v___y_5080_; lean_object* v_size_5083_; lean_object* v_buckets_5084_; lean_object* v___x_5086_; uint8_t v_isShared_5087_; uint8_t v_isSharedCheck_5131_; 
v_size_5083_ = lean_ctor_get(v_m_5074_, 0);
v_buckets_5084_ = lean_ctor_get(v_m_5074_, 1);
v_isSharedCheck_5131_ = !lean_is_exclusive(v_m_5074_);
if (v_isSharedCheck_5131_ == 0)
{
v___x_5086_ = v_m_5074_;
v_isShared_5087_ = v_isSharedCheck_5131_;
goto v_resetjp_5085_;
}
else
{
lean_inc(v_buckets_5084_);
lean_inc(v_size_5083_);
lean_dec(v_m_5074_);
v___x_5086_ = lean_box(0);
v_isShared_5087_ = v_isSharedCheck_5131_;
goto v_resetjp_5085_;
}
v___jp_5076_:
{
lean_object* v___x_5081_; lean_object* v___x_5082_; 
v___x_5081_ = lean_array_uset(v___y_5079_, v___y_5077_, v___y_5078_);
v___x_5082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5082_, 0, v___y_5080_);
lean_ctor_set(v___x_5082_, 1, v___x_5081_);
return v___x_5082_;
}
v_resetjp_5085_:
{
lean_object* v___x_5088_; uint64_t v___y_5090_; 
v___x_5088_ = lean_array_get_size(v_buckets_5084_);
if (lean_obj_tag(v_a_5075_) == 0)
{
uint64_t v___x_5129_; 
v___x_5129_ = 1723ULL;
v___y_5090_ = v___x_5129_;
goto v___jp_5089_;
}
else
{
uint64_t v_hash_5130_; 
v_hash_5130_ = lean_ctor_get_uint64(v_a_5075_, sizeof(void*)*2);
v___y_5090_ = v_hash_5130_;
goto v___jp_5089_;
}
v___jp_5089_:
{
uint64_t v___x_5091_; uint64_t v___x_5092_; uint64_t v_fold_5093_; uint64_t v___x_5094_; uint64_t v___x_5095_; uint64_t v___x_5096_; size_t v___x_5097_; size_t v___x_5098_; size_t v___x_5099_; size_t v___x_5100_; size_t v___x_5101_; lean_object* v_bkt_5102_; uint8_t v___x_5103_; 
v___x_5091_ = 32ULL;
v___x_5092_ = lean_uint64_shift_right(v___y_5090_, v___x_5091_);
v_fold_5093_ = lean_uint64_xor(v___y_5090_, v___x_5092_);
v___x_5094_ = 16ULL;
v___x_5095_ = lean_uint64_shift_right(v_fold_5093_, v___x_5094_);
v___x_5096_ = lean_uint64_xor(v_fold_5093_, v___x_5095_);
v___x_5097_ = lean_uint64_to_usize(v___x_5096_);
v___x_5098_ = lean_usize_of_nat(v___x_5088_);
v___x_5099_ = ((size_t)1ULL);
v___x_5100_ = lean_usize_sub(v___x_5098_, v___x_5099_);
v___x_5101_ = lean_usize_land(v___x_5097_, v___x_5100_);
v_bkt_5102_ = lean_array_uget_borrowed(v_buckets_5084_, v___x_5101_);
v___x_5103_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5075_, v_bkt_5102_);
if (v___x_5103_ == 0)
{
lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v_size_x27_5107_; lean_object* v___x_5108_; lean_object* v_buckets_x27_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; uint8_t v___x_5115_; 
v___x_5104_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_5105_ = lean_array_push(v___x_5104_, v_a_5073_);
v___x_5106_ = lean_unsigned_to_nat(1u);
v_size_x27_5107_ = lean_nat_add(v_size_5083_, v___x_5106_);
lean_dec(v_size_5083_);
lean_inc(v_bkt_5102_);
v___x_5108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5108_, 0, v_a_5075_);
lean_ctor_set(v___x_5108_, 1, v___x_5105_);
lean_ctor_set(v___x_5108_, 2, v_bkt_5102_);
v_buckets_x27_5109_ = lean_array_uset(v_buckets_5084_, v___x_5101_, v___x_5108_);
v___x_5110_ = lean_unsigned_to_nat(4u);
v___x_5111_ = lean_nat_mul(v_size_x27_5107_, v___x_5110_);
v___x_5112_ = lean_unsigned_to_nat(3u);
v___x_5113_ = lean_nat_div(v___x_5111_, v___x_5112_);
lean_dec(v___x_5111_);
v___x_5114_ = lean_array_get_size(v_buckets_x27_5109_);
v___x_5115_ = lean_nat_dec_le(v___x_5113_, v___x_5114_);
lean_dec(v___x_5113_);
if (v___x_5115_ == 0)
{
lean_object* v_val_5116_; lean_object* v___x_5118_; 
v_val_5116_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_5109_);
if (v_isShared_5087_ == 0)
{
lean_ctor_set(v___x_5086_, 1, v_val_5116_);
lean_ctor_set(v___x_5086_, 0, v_size_x27_5107_);
v___x_5118_ = v___x_5086_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v_size_x27_5107_);
lean_ctor_set(v_reuseFailAlloc_5119_, 1, v_val_5116_);
v___x_5118_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
return v___x_5118_;
}
}
else
{
lean_object* v___x_5121_; 
if (v_isShared_5087_ == 0)
{
lean_ctor_set(v___x_5086_, 1, v_buckets_x27_5109_);
lean_ctor_set(v___x_5086_, 0, v_size_x27_5107_);
v___x_5121_ = v___x_5086_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_size_x27_5107_);
lean_ctor_set(v_reuseFailAlloc_5122_, 1, v_buckets_x27_5109_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
return v___x_5121_;
}
}
}
else
{
lean_object* v___x_5123_; lean_object* v_buckets_x27_5124_; lean_object* v_bkt_x27_5125_; uint8_t v___x_5126_; 
lean_inc(v_bkt_5102_);
lean_del_object(v___x_5086_);
v___x_5123_ = lean_box(0);
v_buckets_x27_5124_ = lean_array_uset(v_buckets_5084_, v___x_5101_, v___x_5123_);
lean_inc(v_a_5075_);
v_bkt_x27_5125_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5073_, v_a_5075_, v_bkt_5102_);
v___x_5126_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5075_, v_bkt_x27_5125_);
lean_dec(v_a_5075_);
if (v___x_5126_ == 0)
{
lean_object* v___x_5127_; lean_object* v___x_5128_; 
v___x_5127_ = lean_unsigned_to_nat(1u);
v___x_5128_ = lean_nat_sub(v_size_5083_, v___x_5127_);
lean_dec(v_size_5083_);
v___y_5077_ = v___x_5101_;
v___y_5078_ = v_bkt_x27_5125_;
v___y_5079_ = v_buckets_x27_5124_;
v___y_5080_ = v___x_5128_;
goto v___jp_5076_;
}
else
{
v___y_5077_ = v___x_5101_;
v___y_5078_ = v_bkt_x27_5125_;
v___y_5079_ = v_buckets_x27_5124_;
v___y_5080_ = v_size_5083_;
goto v___jp_5076_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_5132_, lean_object* v_as_5133_, size_t v_sz_5134_, size_t v_i_5135_, lean_object* v_b_5136_){
_start:
{
uint8_t v___x_5137_; 
v___x_5137_ = lean_usize_dec_lt(v_i_5135_, v_sz_5134_);
if (v___x_5137_ == 0)
{
lean_dec_ref(v_key_5132_);
return v_b_5136_;
}
else
{
lean_object* v_a_5138_; lean_object* v___x_5139_; lean_object* v___x_5140_; size_t v___x_5141_; size_t v___x_5142_; 
v_a_5138_ = lean_array_uget_borrowed(v_as_5133_, v_i_5135_);
lean_inc_ref(v_key_5132_);
lean_inc_n(v_a_5138_, 2);
v___x_5139_ = lean_apply_1(v_key_5132_, v_a_5138_);
v___x_5140_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5138_, v_b_5136_, v___x_5139_);
v___x_5141_ = ((size_t)1ULL);
v___x_5142_ = lean_usize_add(v_i_5135_, v___x_5141_);
v_i_5135_ = v___x_5142_;
v_b_5136_ = v___x_5140_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_5144_, lean_object* v_as_5145_, lean_object* v_sz_5146_, lean_object* v_i_5147_, lean_object* v_b_5148_){
_start:
{
size_t v_sz_boxed_5149_; size_t v_i_boxed_5150_; lean_object* v_res_5151_; 
v_sz_boxed_5149_ = lean_unbox_usize(v_sz_5146_);
lean_dec(v_sz_5146_);
v_i_boxed_5150_ = lean_unbox_usize(v_i_5147_);
lean_dec(v_i_5147_);
v_res_5151_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5144_, v_as_5145_, v_sz_boxed_5149_, v_i_boxed_5150_, v_b_5148_);
lean_dec_ref(v_as_5145_);
return v_res_5151_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_5152_; lean_object* v___x_5153_; lean_object* v___x_5154_; 
v___x_5152_ = lean_box(0);
v___x_5153_ = lean_unsigned_to_nat(16u);
v___x_5154_ = lean_mk_array(v___x_5153_, v___x_5152_);
return v___x_5154_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v_groups_5157_; 
v___x_5155_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_5156_ = lean_unsigned_to_nat(0u);
v_groups_5157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5157_, 0, v___x_5156_);
lean_ctor_set(v_groups_5157_, 1, v___x_5155_);
return v_groups_5157_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_5158_, lean_object* v_xs_5159_){
_start:
{
lean_object* v_groups_5160_; size_t v_sz_5161_; size_t v___x_5162_; lean_object* v___x_5163_; 
v_groups_5160_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_5161_ = lean_array_size(v_xs_5159_);
v___x_5162_ = ((size_t)0ULL);
v___x_5163_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5158_, v_xs_5159_, v_sz_5161_, v___x_5162_, v_groups_5160_);
return v___x_5163_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_5164_, lean_object* v_xs_5165_){
_start:
{
lean_object* v_res_5166_; 
v_res_5166_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5164_, v_xs_5165_);
lean_dec_ref(v_xs_5165_);
return v_res_5166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_5168_){
_start:
{
lean_object* v___f_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; 
v___f_5170_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_5171_ = lean_unsigned_to_nat(0u);
v___x_5172_ = lean_array_get_size(v_infos_5168_);
v___x_5173_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_5168_, v___x_5171_, v___x_5172_);
if (lean_obj_tag(v___x_5173_) == 0)
{
lean_object* v_a_5174_; lean_object* v___x_5176_; uint8_t v_isShared_5177_; uint8_t v_isSharedCheck_5197_; 
v_a_5174_ = lean_ctor_get(v___x_5173_, 0);
v_isSharedCheck_5197_ = !lean_is_exclusive(v___x_5173_);
if (v_isSharedCheck_5197_ == 0)
{
v___x_5176_ = v___x_5173_;
v_isShared_5177_ = v_isSharedCheck_5197_;
goto v_resetjp_5175_;
}
else
{
lean_inc(v_a_5174_);
lean_dec(v___x_5173_);
v___x_5176_ = lean_box(0);
v_isShared_5177_ = v_isSharedCheck_5197_;
goto v_resetjp_5175_;
}
v_resetjp_5175_:
{
lean_object* v___y_5179_; lean_object* v___x_5188_; lean_object* v_size_5189_; lean_object* v_buckets_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; uint8_t v___x_5193_; 
v___x_5188_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_5170_, v_a_5174_);
v_size_5189_ = lean_ctor_get(v___x_5188_, 0);
lean_inc(v_size_5189_);
v_buckets_5190_ = lean_ctor_get(v___x_5188_, 1);
lean_inc_ref(v_buckets_5190_);
lean_dec_ref(v___x_5188_);
v___x_5191_ = lean_mk_empty_array_with_capacity(v_size_5189_);
lean_dec(v_size_5189_);
v___x_5192_ = lean_array_get_size(v_buckets_5190_);
v___x_5193_ = lean_nat_dec_lt(v___x_5171_, v___x_5192_);
if (v___x_5193_ == 0)
{
lean_dec_ref(v_buckets_5190_);
v___y_5179_ = v___x_5191_;
goto v___jp_5178_;
}
else
{
size_t v___x_5194_; size_t v___x_5195_; lean_object* v___x_5196_; 
v___x_5194_ = ((size_t)0ULL);
v___x_5195_ = lean_usize_of_nat(v___x_5192_);
v___x_5196_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_5190_, v___x_5194_, v___x_5195_, v___x_5191_);
lean_dec_ref(v_buckets_5190_);
v___y_5179_ = v___x_5196_;
goto v___jp_5178_;
}
v___jp_5178_:
{
lean_object* v_r_5180_; size_t v_sz_5181_; size_t v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5186_; 
v_r_5180_ = lean_box(1);
v_sz_5181_ = lean_array_size(v___y_5179_);
v___x_5182_ = ((size_t)0ULL);
v___x_5183_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_5179_, v_sz_5181_, v___x_5182_, v_r_5180_);
lean_dec_ref(v___y_5179_);
v___x_5184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5184_, 0, v_a_5174_);
lean_ctor_set(v___x_5184_, 1, v___x_5183_);
if (v_isShared_5177_ == 0)
{
lean_ctor_set(v___x_5176_, 0, v___x_5184_);
v___x_5186_ = v___x_5176_;
goto v_reusejp_5185_;
}
else
{
lean_object* v_reuseFailAlloc_5187_; 
v_reuseFailAlloc_5187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5187_, 0, v___x_5184_);
v___x_5186_ = v_reuseFailAlloc_5187_;
goto v_reusejp_5185_;
}
v_reusejp_5185_:
{
return v___x_5186_;
}
}
}
}
else
{
lean_object* v_a_5198_; lean_object* v___x_5200_; uint8_t v_isShared_5201_; uint8_t v_isSharedCheck_5205_; 
v_a_5198_ = lean_ctor_get(v___x_5173_, 0);
v_isSharedCheck_5205_ = !lean_is_exclusive(v___x_5173_);
if (v_isSharedCheck_5205_ == 0)
{
v___x_5200_ = v___x_5173_;
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
else
{
lean_inc(v_a_5198_);
lean_dec(v___x_5173_);
v___x_5200_ = lean_box(0);
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
v_resetjp_5199_:
{
lean_object* v___x_5203_; 
if (v_isShared_5201_ == 0)
{
v___x_5203_ = v___x_5200_;
goto v_reusejp_5202_;
}
else
{
lean_object* v_reuseFailAlloc_5204_; 
v_reuseFailAlloc_5204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5204_, 0, v_a_5198_);
v___x_5203_ = v_reuseFailAlloc_5204_;
goto v_reusejp_5202_;
}
v_reusejp_5202_:
{
return v___x_5203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_5206_, lean_object* v_a_5207_){
_start:
{
lean_object* v_res_5208_; 
v_res_5208_ = l_Lean_Server_DirectImports_convertImportInfos(v_infos_5206_);
lean_dec_ref(v_infos_5206_);
return v_res_5208_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_5209_, lean_object* v_k_5210_, lean_object* v_v_5211_, lean_object* v_t_5212_, lean_object* v_hl_5213_){
_start:
{
lean_object* v___x_5214_; 
v___x_5214_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5210_, v_v_5211_, v_t_5212_);
return v___x_5214_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_5215_, lean_object* v_key_5216_, lean_object* v_xs_5217_){
_start:
{
lean_object* v___x_5218_; 
v___x_5218_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_5216_, v_xs_5217_);
return v___x_5218_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_5219_, lean_object* v_key_5220_, lean_object* v_xs_5221_){
_start:
{
lean_object* v_res_5222_; 
v_res_5222_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_5219_, v_key_5220_, v_xs_5221_);
lean_dec_ref(v_xs_5221_);
return v_res_5222_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_5223_, lean_object* v_a_5224_, lean_object* v_m_5225_, lean_object* v_a_5226_){
_start:
{
lean_object* v___x_5227_; 
v___x_5227_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_5224_, v_m_5225_, v_a_5226_);
return v___x_5227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_5228_, lean_object* v_key_5229_, lean_object* v_as_5230_, size_t v_sz_5231_, size_t v_i_5232_, lean_object* v_b_5233_){
_start:
{
lean_object* v___x_5234_; 
v___x_5234_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_5229_, v_as_5230_, v_sz_5231_, v_i_5232_, v_b_5233_);
return v___x_5234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_5235_, lean_object* v_key_5236_, lean_object* v_as_5237_, lean_object* v_sz_5238_, lean_object* v_i_5239_, lean_object* v_b_5240_){
_start:
{
size_t v_sz_boxed_5241_; size_t v_i_boxed_5242_; lean_object* v_res_5243_; 
v_sz_boxed_5241_ = lean_unbox_usize(v_sz_5238_);
lean_dec(v_sz_5238_);
v_i_boxed_5242_ = lean_unbox_usize(v_i_5239_);
lean_dec(v_i_5239_);
v_res_5243_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_5235_, v_key_5236_, v_as_5237_, v_sz_boxed_5241_, v_i_boxed_5242_, v_b_5240_);
lean_dec_ref(v_as_5237_);
return v_res_5243_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_5244_, lean_object* v_a_5245_, lean_object* v_x_5246_){
_start:
{
uint8_t v___x_5247_; 
v___x_5247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_5245_, v_x_5246_);
return v___x_5247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_5248_, lean_object* v_a_5249_, lean_object* v_x_5250_){
_start:
{
uint8_t v_res_5251_; lean_object* v_r_5252_; 
v_res_5251_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_5248_, v_a_5249_, v_x_5250_);
lean_dec(v_x_5250_);
lean_dec(v_a_5249_);
v_r_5252_ = lean_box(v_res_5251_);
return v_r_5252_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_5253_, lean_object* v_data_5254_){
_start:
{
lean_object* v___x_5255_; 
v___x_5255_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_5254_);
return v___x_5255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_, lean_object* v_x_5259_){
_start:
{
lean_object* v___x_5260_; 
v___x_5260_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_5257_, v_a_5258_, v_x_5259_);
return v___x_5260_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_5261_, lean_object* v_i_5262_, lean_object* v_source_5263_, lean_object* v_target_5264_){
_start:
{
lean_object* v___x_5265_; 
v___x_5265_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_5262_, v_source_5263_, v_target_5264_);
return v___x_5265_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_5266_, lean_object* v_x_5267_, lean_object* v_x_5268_){
_start:
{
lean_object* v___x_5269_; 
v___x_5269_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_5267_, v_x_5268_);
return v___x_5269_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_5270_){
_start:
{
lean_object* v_isSetupFailure_x3f_5271_; 
v_isSetupFailure_x3f_5271_ = lean_ctor_get(v_i_5270_, 3);
if (lean_obj_tag(v_isSetupFailure_x3f_5271_) == 0)
{
uint8_t v___x_5272_; 
v___x_5272_ = 0;
return v___x_5272_;
}
else
{
lean_object* v_val_5273_; uint8_t v___x_5274_; 
v_val_5273_ = lean_ctor_get(v_isSetupFailure_x3f_5271_, 0);
v___x_5274_ = lean_unbox(v_val_5273_);
if (v___x_5274_ == 0)
{
uint8_t v___x_5275_; 
v___x_5275_ = 1;
return v___x_5275_;
}
else
{
uint8_t v___x_5276_; 
v___x_5276_ = 0;
return v___x_5276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_5277_){
_start:
{
uint8_t v_res_5278_; lean_object* v_r_5279_; 
v_res_5278_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_5277_);
lean_dec_ref(v_i_5277_);
v_r_5279_ = lean_box(v_res_5278_);
return v_r_5279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object* v_self_5285_, lean_object* v_path_5286_, lean_object* v_ilean_5287_){
_start:
{
lean_object* v_module_5289_; lean_object* v_directImports_5290_; lean_object* v_references_5291_; lean_object* v_decls_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5344_; 
v_module_5289_ = lean_ctor_get(v_ilean_5287_, 1);
v_directImports_5290_ = lean_ctor_get(v_ilean_5287_, 2);
v_references_5291_ = lean_ctor_get(v_ilean_5287_, 3);
v_decls_5292_ = lean_ctor_get(v_ilean_5287_, 4);
v_isSharedCheck_5344_ = !lean_is_exclusive(v_ilean_5287_);
if (v_isSharedCheck_5344_ == 0)
{
lean_object* v_unused_5345_; 
v_unused_5345_ = lean_ctor_get(v_ilean_5287_, 0);
lean_dec(v_unused_5345_);
v___x_5294_ = v_ilean_5287_;
v_isShared_5295_ = v_isSharedCheck_5344_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_decls_5292_);
lean_inc(v_references_5291_);
lean_inc(v_directImports_5290_);
lean_inc(v_module_5289_);
lean_dec(v_ilean_5287_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5344_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
lean_object* v___x_5296_; 
lean_inc(v_module_5289_);
v___x_5296_ = l_Lean_Server_documentUriFromModule_x3f(v_module_5289_);
if (lean_obj_tag(v___x_5296_) == 0)
{
lean_object* v_a_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5335_; 
v_a_5297_ = lean_ctor_get(v___x_5296_, 0);
v_isSharedCheck_5335_ = !lean_is_exclusive(v___x_5296_);
if (v_isSharedCheck_5335_ == 0)
{
v___x_5299_ = v___x_5296_;
v_isShared_5300_ = v_isSharedCheck_5335_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_a_5297_);
lean_dec(v___x_5296_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5335_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
if (lean_obj_tag(v_a_5297_) == 0)
{
lean_object* v___x_5302_; 
lean_del_object(v___x_5294_);
lean_dec(v_decls_5292_);
lean_dec(v_references_5291_);
lean_dec_ref(v_directImports_5290_);
lean_dec(v_module_5289_);
lean_dec_ref(v_path_5286_);
if (v_isShared_5300_ == 0)
{
lean_ctor_set(v___x_5299_, 0, v_self_5285_);
v___x_5302_ = v___x_5299_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5303_; 
v_reuseFailAlloc_5303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5303_, 0, v_self_5285_);
v___x_5302_ = v_reuseFailAlloc_5303_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
return v___x_5302_;
}
}
else
{
lean_object* v_val_5304_; lean_object* v___x_5305_; 
lean_del_object(v___x_5299_);
v_val_5304_ = lean_ctor_get(v_a_5297_, 0);
lean_inc(v_val_5304_);
lean_dec_ref_known(v_a_5297_, 1);
v___x_5305_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_5290_);
lean_dec_ref(v_directImports_5290_);
if (lean_obj_tag(v___x_5305_) == 0)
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
v_ileans_5310_ = lean_ctor_get(v_self_5285_, 0);
v_workers_5311_ = lean_ctor_get(v_self_5285_, 1);
v_isSharedCheck_5325_ = !lean_is_exclusive(v_self_5285_);
if (v_isSharedCheck_5325_ == 0)
{
v___x_5313_ = v_self_5285_;
v_isShared_5314_ = v_isSharedCheck_5325_;
goto v_resetjp_5312_;
}
else
{
lean_inc(v_workers_5311_);
lean_inc(v_ileans_5310_);
lean_dec(v_self_5285_);
v___x_5313_ = lean_box(0);
v_isShared_5314_ = v_isSharedCheck_5325_;
goto v_resetjp_5312_;
}
v_resetjp_5312_:
{
lean_object* v___x_5316_; 
if (v_isShared_5295_ == 0)
{
lean_ctor_set(v___x_5294_, 2, v_a_5306_);
lean_ctor_set(v___x_5294_, 1, v_path_5286_);
lean_ctor_set(v___x_5294_, 0, v_val_5304_);
v___x_5316_ = v___x_5294_;
goto v_reusejp_5315_;
}
else
{
lean_object* v_reuseFailAlloc_5324_; 
v_reuseFailAlloc_5324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5324_, 0, v_val_5304_);
lean_ctor_set(v_reuseFailAlloc_5324_, 1, v_path_5286_);
lean_ctor_set(v_reuseFailAlloc_5324_, 2, v_a_5306_);
lean_ctor_set(v_reuseFailAlloc_5324_, 3, v_references_5291_);
lean_ctor_set(v_reuseFailAlloc_5324_, 4, v_decls_5292_);
v___x_5316_ = v_reuseFailAlloc_5324_;
goto v_reusejp_5315_;
}
v_reusejp_5315_:
{
lean_object* v___x_5317_; lean_object* v___x_5319_; 
v___x_5317_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_5289_, v___x_5316_, v_ileans_5310_);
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
lean_del_object(v___x_5294_);
lean_dec(v_decls_5292_);
lean_dec(v_references_5291_);
lean_dec(v_module_5289_);
lean_dec_ref(v_path_5286_);
lean_dec_ref(v_self_5285_);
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
}
}
else
{
lean_object* v_a_5336_; lean_object* v___x_5338_; uint8_t v_isShared_5339_; uint8_t v_isSharedCheck_5343_; 
lean_del_object(v___x_5294_);
lean_dec(v_decls_5292_);
lean_dec(v_references_5291_);
lean_dec_ref(v_directImports_5290_);
lean_dec(v_module_5289_);
lean_dec_ref(v_path_5286_);
lean_dec_ref(v_self_5285_);
v_a_5336_ = lean_ctor_get(v___x_5296_, 0);
v_isSharedCheck_5343_ = !lean_is_exclusive(v___x_5296_);
if (v_isSharedCheck_5343_ == 0)
{
v___x_5338_ = v___x_5296_;
v_isShared_5339_ = v_isSharedCheck_5343_;
goto v_resetjp_5337_;
}
else
{
lean_inc(v_a_5336_);
lean_dec(v___x_5296_);
v___x_5338_ = lean_box(0);
v_isShared_5339_ = v_isSharedCheck_5343_;
goto v_resetjp_5337_;
}
v_resetjp_5337_:
{
lean_object* v___x_5341_; 
if (v_isShared_5339_ == 0)
{
v___x_5341_ = v___x_5338_;
goto v_reusejp_5340_;
}
else
{
lean_object* v_reuseFailAlloc_5342_; 
v_reuseFailAlloc_5342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5342_, 0, v_a_5336_);
v___x_5341_ = v_reuseFailAlloc_5342_;
goto v_reusejp_5340_;
}
v_reusejp_5340_:
{
return v___x_5341_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_5346_, lean_object* v_path_5347_, lean_object* v_ilean_5348_, lean_object* v_a_5349_){
_start:
{
lean_object* v_res_5350_; 
v_res_5350_ = l_Lean_Server_References_addIlean(v_self_5346_, v_path_5347_, v_ilean_5348_);
return v_res_5350_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_5351_, lean_object* v_t_5352_){
_start:
{
if (lean_obj_tag(v_t_5352_) == 0)
{
lean_object* v_v_5353_; lean_object* v_k_5354_; lean_object* v_l_5355_; lean_object* v_r_5356_; lean_object* v_ileanPath_5357_; uint8_t v___x_5358_; 
v_v_5353_ = lean_ctor_get(v_t_5352_, 2);
lean_inc(v_v_5353_);
v_k_5354_ = lean_ctor_get(v_t_5352_, 1);
lean_inc(v_k_5354_);
v_l_5355_ = lean_ctor_get(v_t_5352_, 3);
lean_inc(v_l_5355_);
v_r_5356_ = lean_ctor_get(v_t_5352_, 4);
lean_inc(v_r_5356_);
lean_dec_ref_known(v_t_5352_, 5);
v_ileanPath_5357_ = lean_ctor_get(v_v_5353_, 1);
v___x_5358_ = lean_string_dec_eq(v_ileanPath_5357_, v_path_5351_);
if (v___x_5358_ == 0)
{
lean_object* v_impl_5359_; lean_object* v_impl_5360_; lean_object* v___x_5361_; 
lean_dec(v_k_5354_);
lean_dec(v_v_5353_);
v_impl_5359_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5351_, v_l_5355_);
v_impl_5360_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5351_, v_r_5356_);
v___x_5361_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_5359_, v_impl_5360_);
return v___x_5361_;
}
else
{
lean_object* v_impl_5362_; lean_object* v_impl_5363_; lean_object* v___x_5364_; 
v_impl_5362_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5351_, v_l_5355_);
v_impl_5363_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5351_, v_r_5356_);
v___x_5364_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_5354_, v_v_5353_, v_impl_5362_, v_impl_5363_);
return v___x_5364_;
}
}
else
{
return v_t_5352_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_5365_, lean_object* v_t_5366_){
_start:
{
lean_object* v_res_5367_; 
v_res_5367_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_5365_, v_t_5366_);
lean_dec_ref(v_path_5365_);
return v_res_5367_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_5368_, lean_object* v_t_5369_){
_start:
{
if (lean_obj_tag(v_t_5369_) == 0)
{
lean_object* v_k_5370_; lean_object* v_v_5371_; lean_object* v_l_5372_; lean_object* v_r_5373_; lean_object* v___x_5375_; uint8_t v_isShared_5376_; uint8_t v_isSharedCheck_6027_; 
v_k_5370_ = lean_ctor_get(v_t_5369_, 1);
v_v_5371_ = lean_ctor_get(v_t_5369_, 2);
v_l_5372_ = lean_ctor_get(v_t_5369_, 3);
v_r_5373_ = lean_ctor_get(v_t_5369_, 4);
v_isSharedCheck_6027_ = !lean_is_exclusive(v_t_5369_);
if (v_isSharedCheck_6027_ == 0)
{
lean_object* v_unused_6028_; 
v_unused_6028_ = lean_ctor_get(v_t_5369_, 0);
lean_dec(v_unused_6028_);
v___x_5375_ = v_t_5369_;
v_isShared_5376_ = v_isSharedCheck_6027_;
goto v_resetjp_5374_;
}
else
{
lean_inc(v_r_5373_);
lean_inc(v_l_5372_);
lean_inc(v_v_5371_);
lean_inc(v_k_5370_);
lean_dec(v_t_5369_);
v___x_5375_ = lean_box(0);
v_isShared_5376_ = v_isSharedCheck_6027_;
goto v_resetjp_5374_;
}
v_resetjp_5374_:
{
uint8_t v___x_5377_; 
v___x_5377_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5368_, v_k_5370_);
switch(v___x_5377_)
{
case 0:
{
lean_object* v_impl_5378_; lean_object* v___x_5379_; 
v_impl_5378_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5368_, v_l_5372_);
v___x_5379_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_5378_) == 0)
{
if (lean_obj_tag(v_r_5373_) == 0)
{
lean_object* v_size_5380_; lean_object* v_size_5381_; lean_object* v_k_5382_; lean_object* v_v_5383_; lean_object* v_l_5384_; lean_object* v_r_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; uint8_t v___x_5388_; 
v_size_5380_ = lean_ctor_get(v_impl_5378_, 0);
v_size_5381_ = lean_ctor_get(v_r_5373_, 0);
v_k_5382_ = lean_ctor_get(v_r_5373_, 1);
v_v_5383_ = lean_ctor_get(v_r_5373_, 2);
v_l_5384_ = lean_ctor_get(v_r_5373_, 3);
lean_inc(v_l_5384_);
v_r_5385_ = lean_ctor_get(v_r_5373_, 4);
v___x_5386_ = lean_unsigned_to_nat(3u);
v___x_5387_ = lean_nat_mul(v___x_5386_, v_size_5380_);
v___x_5388_ = lean_nat_dec_lt(v___x_5387_, v_size_5381_);
lean_dec(v___x_5387_);
if (v___x_5388_ == 0)
{
lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5392_; 
lean_dec(v_l_5384_);
v___x_5389_ = lean_nat_add(v___x_5379_, v_size_5380_);
v___x_5390_ = lean_nat_add(v___x_5389_, v_size_5381_);
lean_dec(v___x_5389_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 3, v_impl_5378_);
lean_ctor_set(v___x_5375_, 0, v___x_5390_);
v___x_5392_ = v___x_5375_;
goto v_reusejp_5391_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v___x_5390_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5393_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5393_, 3, v_impl_5378_);
lean_ctor_set(v_reuseFailAlloc_5393_, 4, v_r_5373_);
v___x_5392_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5391_;
}
v_reusejp_5391_:
{
return v___x_5392_;
}
}
else
{
lean_object* v___x_5395_; uint8_t v_isShared_5396_; uint8_t v_isSharedCheck_5457_; 
lean_inc(v_r_5385_);
lean_inc(v_v_5383_);
lean_inc(v_k_5382_);
lean_inc(v_size_5381_);
v_isSharedCheck_5457_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5457_ == 0)
{
lean_object* v_unused_5458_; lean_object* v_unused_5459_; lean_object* v_unused_5460_; lean_object* v_unused_5461_; lean_object* v_unused_5462_; 
v_unused_5458_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5458_);
v_unused_5459_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5459_);
v_unused_5460_ = lean_ctor_get(v_r_5373_, 2);
lean_dec(v_unused_5460_);
v_unused_5461_ = lean_ctor_get(v_r_5373_, 1);
lean_dec(v_unused_5461_);
v_unused_5462_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5462_);
v___x_5395_ = v_r_5373_;
v_isShared_5396_ = v_isSharedCheck_5457_;
goto v_resetjp_5394_;
}
else
{
lean_dec(v_r_5373_);
v___x_5395_ = lean_box(0);
v_isShared_5396_ = v_isSharedCheck_5457_;
goto v_resetjp_5394_;
}
v_resetjp_5394_:
{
lean_object* v_size_5397_; lean_object* v_k_5398_; lean_object* v_v_5399_; lean_object* v_l_5400_; lean_object* v_r_5401_; lean_object* v_size_5402_; lean_object* v___x_5403_; lean_object* v___x_5404_; uint8_t v___x_5405_; 
v_size_5397_ = lean_ctor_get(v_l_5384_, 0);
v_k_5398_ = lean_ctor_get(v_l_5384_, 1);
v_v_5399_ = lean_ctor_get(v_l_5384_, 2);
v_l_5400_ = lean_ctor_get(v_l_5384_, 3);
v_r_5401_ = lean_ctor_get(v_l_5384_, 4);
v_size_5402_ = lean_ctor_get(v_r_5385_, 0);
v___x_5403_ = lean_unsigned_to_nat(2u);
v___x_5404_ = lean_nat_mul(v___x_5403_, v_size_5402_);
v___x_5405_ = lean_nat_dec_lt(v_size_5397_, v___x_5404_);
lean_dec(v___x_5404_);
if (v___x_5405_ == 0)
{
lean_object* v___x_5407_; uint8_t v_isShared_5408_; uint8_t v_isSharedCheck_5433_; 
lean_inc(v_r_5401_);
lean_inc(v_l_5400_);
lean_inc(v_v_5399_);
lean_inc(v_k_5398_);
v_isSharedCheck_5433_ = !lean_is_exclusive(v_l_5384_);
if (v_isSharedCheck_5433_ == 0)
{
lean_object* v_unused_5434_; lean_object* v_unused_5435_; lean_object* v_unused_5436_; lean_object* v_unused_5437_; lean_object* v_unused_5438_; 
v_unused_5434_ = lean_ctor_get(v_l_5384_, 4);
lean_dec(v_unused_5434_);
v_unused_5435_ = lean_ctor_get(v_l_5384_, 3);
lean_dec(v_unused_5435_);
v_unused_5436_ = lean_ctor_get(v_l_5384_, 2);
lean_dec(v_unused_5436_);
v_unused_5437_ = lean_ctor_get(v_l_5384_, 1);
lean_dec(v_unused_5437_);
v_unused_5438_ = lean_ctor_get(v_l_5384_, 0);
lean_dec(v_unused_5438_);
v___x_5407_ = v_l_5384_;
v_isShared_5408_ = v_isSharedCheck_5433_;
goto v_resetjp_5406_;
}
else
{
lean_dec(v_l_5384_);
v___x_5407_ = lean_box(0);
v_isShared_5408_ = v_isSharedCheck_5433_;
goto v_resetjp_5406_;
}
v_resetjp_5406_:
{
lean_object* v___x_5409_; lean_object* v___x_5410_; lean_object* v___y_5412_; lean_object* v___y_5413_; lean_object* v___y_5414_; lean_object* v___y_5423_; 
v___x_5409_ = lean_nat_add(v___x_5379_, v_size_5380_);
v___x_5410_ = lean_nat_add(v___x_5409_, v_size_5381_);
lean_dec(v_size_5381_);
if (lean_obj_tag(v_l_5400_) == 0)
{
lean_object* v_size_5431_; 
v_size_5431_ = lean_ctor_get(v_l_5400_, 0);
lean_inc(v_size_5431_);
v___y_5423_ = v_size_5431_;
goto v___jp_5422_;
}
else
{
lean_object* v___x_5432_; 
v___x_5432_ = lean_unsigned_to_nat(0u);
v___y_5423_ = v___x_5432_;
goto v___jp_5422_;
}
v___jp_5411_:
{
lean_object* v___x_5415_; lean_object* v___x_5417_; 
v___x_5415_ = lean_nat_add(v___y_5412_, v___y_5414_);
lean_dec(v___y_5414_);
lean_dec(v___y_5412_);
if (v_isShared_5408_ == 0)
{
lean_ctor_set(v___x_5407_, 4, v_r_5385_);
lean_ctor_set(v___x_5407_, 3, v_r_5401_);
lean_ctor_set(v___x_5407_, 2, v_v_5383_);
lean_ctor_set(v___x_5407_, 1, v_k_5382_);
lean_ctor_set(v___x_5407_, 0, v___x_5415_);
v___x_5417_ = v___x_5407_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5421_; 
v_reuseFailAlloc_5421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5421_, 0, v___x_5415_);
lean_ctor_set(v_reuseFailAlloc_5421_, 1, v_k_5382_);
lean_ctor_set(v_reuseFailAlloc_5421_, 2, v_v_5383_);
lean_ctor_set(v_reuseFailAlloc_5421_, 3, v_r_5401_);
lean_ctor_set(v_reuseFailAlloc_5421_, 4, v_r_5385_);
v___x_5417_ = v_reuseFailAlloc_5421_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
lean_object* v___x_5419_; 
if (v_isShared_5396_ == 0)
{
lean_ctor_set(v___x_5395_, 4, v___x_5417_);
lean_ctor_set(v___x_5395_, 3, v___y_5413_);
lean_ctor_set(v___x_5395_, 2, v_v_5399_);
lean_ctor_set(v___x_5395_, 1, v_k_5398_);
lean_ctor_set(v___x_5395_, 0, v___x_5410_);
v___x_5419_ = v___x_5395_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5420_; 
v_reuseFailAlloc_5420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5420_, 0, v___x_5410_);
lean_ctor_set(v_reuseFailAlloc_5420_, 1, v_k_5398_);
lean_ctor_set(v_reuseFailAlloc_5420_, 2, v_v_5399_);
lean_ctor_set(v_reuseFailAlloc_5420_, 3, v___y_5413_);
lean_ctor_set(v_reuseFailAlloc_5420_, 4, v___x_5417_);
v___x_5419_ = v_reuseFailAlloc_5420_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
return v___x_5419_;
}
}
}
v___jp_5422_:
{
lean_object* v___x_5424_; lean_object* v___x_5426_; 
v___x_5424_ = lean_nat_add(v___x_5409_, v___y_5423_);
lean_dec(v___y_5423_);
lean_dec(v___x_5409_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_l_5400_);
lean_ctor_set(v___x_5375_, 3, v_impl_5378_);
lean_ctor_set(v___x_5375_, 0, v___x_5424_);
v___x_5426_ = v___x_5375_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5430_; 
v_reuseFailAlloc_5430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5430_, 0, v___x_5424_);
lean_ctor_set(v_reuseFailAlloc_5430_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5430_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5430_, 3, v_impl_5378_);
lean_ctor_set(v_reuseFailAlloc_5430_, 4, v_l_5400_);
v___x_5426_ = v_reuseFailAlloc_5430_;
goto v_reusejp_5425_;
}
v_reusejp_5425_:
{
lean_object* v___x_5427_; 
v___x_5427_ = lean_nat_add(v___x_5379_, v_size_5402_);
if (lean_obj_tag(v_r_5401_) == 0)
{
lean_object* v_size_5428_; 
v_size_5428_ = lean_ctor_get(v_r_5401_, 0);
lean_inc(v_size_5428_);
v___y_5412_ = v___x_5427_;
v___y_5413_ = v___x_5426_;
v___y_5414_ = v_size_5428_;
goto v___jp_5411_;
}
else
{
lean_object* v___x_5429_; 
v___x_5429_ = lean_unsigned_to_nat(0u);
v___y_5412_ = v___x_5427_;
v___y_5413_ = v___x_5426_;
v___y_5414_ = v___x_5429_;
goto v___jp_5411_;
}
}
}
}
}
else
{
lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5443_; 
lean_del_object(v___x_5375_);
v___x_5439_ = lean_nat_add(v___x_5379_, v_size_5380_);
v___x_5440_ = lean_nat_add(v___x_5439_, v_size_5381_);
lean_dec(v_size_5381_);
v___x_5441_ = lean_nat_add(v___x_5439_, v_size_5397_);
lean_dec(v___x_5439_);
lean_inc_ref(v_impl_5378_);
if (v_isShared_5396_ == 0)
{
lean_ctor_set(v___x_5395_, 4, v_l_5384_);
lean_ctor_set(v___x_5395_, 3, v_impl_5378_);
lean_ctor_set(v___x_5395_, 2, v_v_5371_);
lean_ctor_set(v___x_5395_, 1, v_k_5370_);
lean_ctor_set(v___x_5395_, 0, v___x_5441_);
v___x_5443_ = v___x_5395_;
goto v_reusejp_5442_;
}
else
{
lean_object* v_reuseFailAlloc_5456_; 
v_reuseFailAlloc_5456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5456_, 0, v___x_5441_);
lean_ctor_set(v_reuseFailAlloc_5456_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5456_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5456_, 3, v_impl_5378_);
lean_ctor_set(v_reuseFailAlloc_5456_, 4, v_l_5384_);
v___x_5443_ = v_reuseFailAlloc_5456_;
goto v_reusejp_5442_;
}
v_reusejp_5442_:
{
lean_object* v___x_5445_; uint8_t v_isShared_5446_; uint8_t v_isSharedCheck_5450_; 
v_isSharedCheck_5450_ = !lean_is_exclusive(v_impl_5378_);
if (v_isSharedCheck_5450_ == 0)
{
lean_object* v_unused_5451_; lean_object* v_unused_5452_; lean_object* v_unused_5453_; lean_object* v_unused_5454_; lean_object* v_unused_5455_; 
v_unused_5451_ = lean_ctor_get(v_impl_5378_, 4);
lean_dec(v_unused_5451_);
v_unused_5452_ = lean_ctor_get(v_impl_5378_, 3);
lean_dec(v_unused_5452_);
v_unused_5453_ = lean_ctor_get(v_impl_5378_, 2);
lean_dec(v_unused_5453_);
v_unused_5454_ = lean_ctor_get(v_impl_5378_, 1);
lean_dec(v_unused_5454_);
v_unused_5455_ = lean_ctor_get(v_impl_5378_, 0);
lean_dec(v_unused_5455_);
v___x_5445_ = v_impl_5378_;
v_isShared_5446_ = v_isSharedCheck_5450_;
goto v_resetjp_5444_;
}
else
{
lean_dec(v_impl_5378_);
v___x_5445_ = lean_box(0);
v_isShared_5446_ = v_isSharedCheck_5450_;
goto v_resetjp_5444_;
}
v_resetjp_5444_:
{
lean_object* v___x_5448_; 
if (v_isShared_5446_ == 0)
{
lean_ctor_set(v___x_5445_, 4, v_r_5385_);
lean_ctor_set(v___x_5445_, 3, v___x_5443_);
lean_ctor_set(v___x_5445_, 2, v_v_5383_);
lean_ctor_set(v___x_5445_, 1, v_k_5382_);
lean_ctor_set(v___x_5445_, 0, v___x_5440_);
v___x_5448_ = v___x_5445_;
goto v_reusejp_5447_;
}
else
{
lean_object* v_reuseFailAlloc_5449_; 
v_reuseFailAlloc_5449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5449_, 0, v___x_5440_);
lean_ctor_set(v_reuseFailAlloc_5449_, 1, v_k_5382_);
lean_ctor_set(v_reuseFailAlloc_5449_, 2, v_v_5383_);
lean_ctor_set(v_reuseFailAlloc_5449_, 3, v___x_5443_);
lean_ctor_set(v_reuseFailAlloc_5449_, 4, v_r_5385_);
v___x_5448_ = v_reuseFailAlloc_5449_;
goto v_reusejp_5447_;
}
v_reusejp_5447_:
{
return v___x_5448_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5463_; lean_object* v___x_5464_; lean_object* v___x_5466_; 
v_size_5463_ = lean_ctor_get(v_impl_5378_, 0);
v___x_5464_ = lean_nat_add(v___x_5379_, v_size_5463_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 3, v_impl_5378_);
lean_ctor_set(v___x_5375_, 0, v___x_5464_);
v___x_5466_ = v___x_5375_;
goto v_reusejp_5465_;
}
else
{
lean_object* v_reuseFailAlloc_5467_; 
v_reuseFailAlloc_5467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5467_, 0, v___x_5464_);
lean_ctor_set(v_reuseFailAlloc_5467_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5467_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5467_, 3, v_impl_5378_);
lean_ctor_set(v_reuseFailAlloc_5467_, 4, v_r_5373_);
v___x_5466_ = v_reuseFailAlloc_5467_;
goto v_reusejp_5465_;
}
v_reusejp_5465_:
{
return v___x_5466_;
}
}
}
else
{
if (lean_obj_tag(v_r_5373_) == 0)
{
lean_object* v_l_5468_; 
v_l_5468_ = lean_ctor_get(v_r_5373_, 3);
lean_inc(v_l_5468_);
if (lean_obj_tag(v_l_5468_) == 0)
{
lean_object* v_r_5469_; 
v_r_5469_ = lean_ctor_get(v_r_5373_, 4);
lean_inc(v_r_5469_);
if (lean_obj_tag(v_r_5469_) == 0)
{
lean_object* v_size_5470_; lean_object* v_k_5471_; lean_object* v_v_5472_; lean_object* v___x_5474_; uint8_t v_isShared_5475_; uint8_t v_isSharedCheck_5485_; 
v_size_5470_ = lean_ctor_get(v_r_5373_, 0);
v_k_5471_ = lean_ctor_get(v_r_5373_, 1);
v_v_5472_ = lean_ctor_get(v_r_5373_, 2);
v_isSharedCheck_5485_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5485_ == 0)
{
lean_object* v_unused_5486_; lean_object* v_unused_5487_; 
v_unused_5486_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5486_);
v_unused_5487_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5487_);
v___x_5474_ = v_r_5373_;
v_isShared_5475_ = v_isSharedCheck_5485_;
goto v_resetjp_5473_;
}
else
{
lean_inc(v_v_5472_);
lean_inc(v_k_5471_);
lean_inc(v_size_5470_);
lean_dec(v_r_5373_);
v___x_5474_ = lean_box(0);
v_isShared_5475_ = v_isSharedCheck_5485_;
goto v_resetjp_5473_;
}
v_resetjp_5473_:
{
lean_object* v_size_5476_; lean_object* v___x_5477_; lean_object* v___x_5478_; lean_object* v___x_5480_; 
v_size_5476_ = lean_ctor_get(v_l_5468_, 0);
v___x_5477_ = lean_nat_add(v___x_5379_, v_size_5470_);
lean_dec(v_size_5470_);
v___x_5478_ = lean_nat_add(v___x_5379_, v_size_5476_);
if (v_isShared_5475_ == 0)
{
lean_ctor_set(v___x_5474_, 4, v_l_5468_);
lean_ctor_set(v___x_5474_, 3, v_impl_5378_);
lean_ctor_set(v___x_5474_, 2, v_v_5371_);
lean_ctor_set(v___x_5474_, 1, v_k_5370_);
lean_ctor_set(v___x_5474_, 0, v___x_5478_);
v___x_5480_ = v___x_5474_;
goto v_reusejp_5479_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v___x_5478_);
lean_ctor_set(v_reuseFailAlloc_5484_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5484_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5484_, 3, v_impl_5378_);
lean_ctor_set(v_reuseFailAlloc_5484_, 4, v_l_5468_);
v___x_5480_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5479_;
}
v_reusejp_5479_:
{
lean_object* v___x_5482_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_r_5469_);
lean_ctor_set(v___x_5375_, 3, v___x_5480_);
lean_ctor_set(v___x_5375_, 2, v_v_5472_);
lean_ctor_set(v___x_5375_, 1, v_k_5471_);
lean_ctor_set(v___x_5375_, 0, v___x_5477_);
v___x_5482_ = v___x_5375_;
goto v_reusejp_5481_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v___x_5477_);
lean_ctor_set(v_reuseFailAlloc_5483_, 1, v_k_5471_);
lean_ctor_set(v_reuseFailAlloc_5483_, 2, v_v_5472_);
lean_ctor_set(v_reuseFailAlloc_5483_, 3, v___x_5480_);
lean_ctor_set(v_reuseFailAlloc_5483_, 4, v_r_5469_);
v___x_5482_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5481_;
}
v_reusejp_5481_:
{
return v___x_5482_;
}
}
}
}
else
{
lean_object* v_k_5488_; lean_object* v_v_5489_; lean_object* v___x_5491_; uint8_t v_isShared_5492_; uint8_t v_isSharedCheck_5512_; 
v_k_5488_ = lean_ctor_get(v_r_5373_, 1);
v_v_5489_ = lean_ctor_get(v_r_5373_, 2);
v_isSharedCheck_5512_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5512_ == 0)
{
lean_object* v_unused_5513_; lean_object* v_unused_5514_; lean_object* v_unused_5515_; 
v_unused_5513_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5513_);
v_unused_5514_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5514_);
v_unused_5515_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5515_);
v___x_5491_ = v_r_5373_;
v_isShared_5492_ = v_isSharedCheck_5512_;
goto v_resetjp_5490_;
}
else
{
lean_inc(v_v_5489_);
lean_inc(v_k_5488_);
lean_dec(v_r_5373_);
v___x_5491_ = lean_box(0);
v_isShared_5492_ = v_isSharedCheck_5512_;
goto v_resetjp_5490_;
}
v_resetjp_5490_:
{
lean_object* v_k_5493_; lean_object* v_v_5494_; lean_object* v___x_5496_; uint8_t v_isShared_5497_; uint8_t v_isSharedCheck_5508_; 
v_k_5493_ = lean_ctor_get(v_l_5468_, 1);
v_v_5494_ = lean_ctor_get(v_l_5468_, 2);
v_isSharedCheck_5508_ = !lean_is_exclusive(v_l_5468_);
if (v_isSharedCheck_5508_ == 0)
{
lean_object* v_unused_5509_; lean_object* v_unused_5510_; lean_object* v_unused_5511_; 
v_unused_5509_ = lean_ctor_get(v_l_5468_, 4);
lean_dec(v_unused_5509_);
v_unused_5510_ = lean_ctor_get(v_l_5468_, 3);
lean_dec(v_unused_5510_);
v_unused_5511_ = lean_ctor_get(v_l_5468_, 0);
lean_dec(v_unused_5511_);
v___x_5496_ = v_l_5468_;
v_isShared_5497_ = v_isSharedCheck_5508_;
goto v_resetjp_5495_;
}
else
{
lean_inc(v_v_5494_);
lean_inc(v_k_5493_);
lean_dec(v_l_5468_);
v___x_5496_ = lean_box(0);
v_isShared_5497_ = v_isSharedCheck_5508_;
goto v_resetjp_5495_;
}
v_resetjp_5495_:
{
lean_object* v___x_5498_; lean_object* v___x_5500_; 
v___x_5498_ = lean_unsigned_to_nat(3u);
if (v_isShared_5497_ == 0)
{
lean_ctor_set(v___x_5496_, 4, v_r_5469_);
lean_ctor_set(v___x_5496_, 3, v_r_5469_);
lean_ctor_set(v___x_5496_, 2, v_v_5371_);
lean_ctor_set(v___x_5496_, 1, v_k_5370_);
lean_ctor_set(v___x_5496_, 0, v___x_5379_);
v___x_5500_ = v___x_5496_;
goto v_reusejp_5499_;
}
else
{
lean_object* v_reuseFailAlloc_5507_; 
v_reuseFailAlloc_5507_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5507_, 0, v___x_5379_);
lean_ctor_set(v_reuseFailAlloc_5507_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5507_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5507_, 3, v_r_5469_);
lean_ctor_set(v_reuseFailAlloc_5507_, 4, v_r_5469_);
v___x_5500_ = v_reuseFailAlloc_5507_;
goto v_reusejp_5499_;
}
v_reusejp_5499_:
{
lean_object* v___x_5502_; 
if (v_isShared_5492_ == 0)
{
lean_ctor_set(v___x_5491_, 3, v_r_5469_);
lean_ctor_set(v___x_5491_, 0, v___x_5379_);
v___x_5502_ = v___x_5491_;
goto v_reusejp_5501_;
}
else
{
lean_object* v_reuseFailAlloc_5506_; 
v_reuseFailAlloc_5506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5506_, 0, v___x_5379_);
lean_ctor_set(v_reuseFailAlloc_5506_, 1, v_k_5488_);
lean_ctor_set(v_reuseFailAlloc_5506_, 2, v_v_5489_);
lean_ctor_set(v_reuseFailAlloc_5506_, 3, v_r_5469_);
lean_ctor_set(v_reuseFailAlloc_5506_, 4, v_r_5469_);
v___x_5502_ = v_reuseFailAlloc_5506_;
goto v_reusejp_5501_;
}
v_reusejp_5501_:
{
lean_object* v___x_5504_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v___x_5502_);
lean_ctor_set(v___x_5375_, 3, v___x_5500_);
lean_ctor_set(v___x_5375_, 2, v_v_5494_);
lean_ctor_set(v___x_5375_, 1, v_k_5493_);
lean_ctor_set(v___x_5375_, 0, v___x_5498_);
v___x_5504_ = v___x_5375_;
goto v_reusejp_5503_;
}
else
{
lean_object* v_reuseFailAlloc_5505_; 
v_reuseFailAlloc_5505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5505_, 0, v___x_5498_);
lean_ctor_set(v_reuseFailAlloc_5505_, 1, v_k_5493_);
lean_ctor_set(v_reuseFailAlloc_5505_, 2, v_v_5494_);
lean_ctor_set(v_reuseFailAlloc_5505_, 3, v___x_5500_);
lean_ctor_set(v_reuseFailAlloc_5505_, 4, v___x_5502_);
v___x_5504_ = v_reuseFailAlloc_5505_;
goto v_reusejp_5503_;
}
v_reusejp_5503_:
{
return v___x_5504_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_5516_; 
v_r_5516_ = lean_ctor_get(v_r_5373_, 4);
lean_inc(v_r_5516_);
if (lean_obj_tag(v_r_5516_) == 0)
{
lean_object* v_k_5517_; lean_object* v_v_5518_; lean_object* v___x_5520_; uint8_t v_isShared_5521_; uint8_t v_isSharedCheck_5529_; 
v_k_5517_ = lean_ctor_get(v_r_5373_, 1);
v_v_5518_ = lean_ctor_get(v_r_5373_, 2);
v_isSharedCheck_5529_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5529_ == 0)
{
lean_object* v_unused_5530_; lean_object* v_unused_5531_; lean_object* v_unused_5532_; 
v_unused_5530_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5530_);
v_unused_5531_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5531_);
v_unused_5532_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5532_);
v___x_5520_ = v_r_5373_;
v_isShared_5521_ = v_isSharedCheck_5529_;
goto v_resetjp_5519_;
}
else
{
lean_inc(v_v_5518_);
lean_inc(v_k_5517_);
lean_dec(v_r_5373_);
v___x_5520_ = lean_box(0);
v_isShared_5521_ = v_isSharedCheck_5529_;
goto v_resetjp_5519_;
}
v_resetjp_5519_:
{
lean_object* v___x_5522_; lean_object* v___x_5524_; 
v___x_5522_ = lean_unsigned_to_nat(3u);
if (v_isShared_5521_ == 0)
{
lean_ctor_set(v___x_5520_, 4, v_l_5468_);
lean_ctor_set(v___x_5520_, 2, v_v_5371_);
lean_ctor_set(v___x_5520_, 1, v_k_5370_);
lean_ctor_set(v___x_5520_, 0, v___x_5379_);
v___x_5524_ = v___x_5520_;
goto v_reusejp_5523_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v___x_5379_);
lean_ctor_set(v_reuseFailAlloc_5528_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5528_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5528_, 3, v_l_5468_);
lean_ctor_set(v_reuseFailAlloc_5528_, 4, v_l_5468_);
v___x_5524_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5523_;
}
v_reusejp_5523_:
{
lean_object* v___x_5526_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_r_5516_);
lean_ctor_set(v___x_5375_, 3, v___x_5524_);
lean_ctor_set(v___x_5375_, 2, v_v_5518_);
lean_ctor_set(v___x_5375_, 1, v_k_5517_);
lean_ctor_set(v___x_5375_, 0, v___x_5522_);
v___x_5526_ = v___x_5375_;
goto v_reusejp_5525_;
}
else
{
lean_object* v_reuseFailAlloc_5527_; 
v_reuseFailAlloc_5527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5527_, 0, v___x_5522_);
lean_ctor_set(v_reuseFailAlloc_5527_, 1, v_k_5517_);
lean_ctor_set(v_reuseFailAlloc_5527_, 2, v_v_5518_);
lean_ctor_set(v_reuseFailAlloc_5527_, 3, v___x_5524_);
lean_ctor_set(v_reuseFailAlloc_5527_, 4, v_r_5516_);
v___x_5526_ = v_reuseFailAlloc_5527_;
goto v_reusejp_5525_;
}
v_reusejp_5525_:
{
return v___x_5526_;
}
}
}
}
else
{
lean_object* v_size_5533_; lean_object* v_k_5534_; lean_object* v_v_5535_; lean_object* v___x_5537_; uint8_t v_isShared_5538_; uint8_t v_isSharedCheck_5546_; 
v_size_5533_ = lean_ctor_get(v_r_5373_, 0);
v_k_5534_ = lean_ctor_get(v_r_5373_, 1);
v_v_5535_ = lean_ctor_get(v_r_5373_, 2);
v_isSharedCheck_5546_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5546_ == 0)
{
lean_object* v_unused_5547_; lean_object* v_unused_5548_; 
v_unused_5547_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5547_);
v_unused_5548_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5548_);
v___x_5537_ = v_r_5373_;
v_isShared_5538_ = v_isSharedCheck_5546_;
goto v_resetjp_5536_;
}
else
{
lean_inc(v_v_5535_);
lean_inc(v_k_5534_);
lean_inc(v_size_5533_);
lean_dec(v_r_5373_);
v___x_5537_ = lean_box(0);
v_isShared_5538_ = v_isSharedCheck_5546_;
goto v_resetjp_5536_;
}
v_resetjp_5536_:
{
lean_object* v___x_5540_; 
if (v_isShared_5538_ == 0)
{
lean_ctor_set(v___x_5537_, 3, v_r_5516_);
v___x_5540_ = v___x_5537_;
goto v_reusejp_5539_;
}
else
{
lean_object* v_reuseFailAlloc_5545_; 
v_reuseFailAlloc_5545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5545_, 0, v_size_5533_);
lean_ctor_set(v_reuseFailAlloc_5545_, 1, v_k_5534_);
lean_ctor_set(v_reuseFailAlloc_5545_, 2, v_v_5535_);
lean_ctor_set(v_reuseFailAlloc_5545_, 3, v_r_5516_);
lean_ctor_set(v_reuseFailAlloc_5545_, 4, v_r_5516_);
v___x_5540_ = v_reuseFailAlloc_5545_;
goto v_reusejp_5539_;
}
v_reusejp_5539_:
{
lean_object* v___x_5541_; lean_object* v___x_5543_; 
v___x_5541_ = lean_unsigned_to_nat(2u);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v___x_5540_);
lean_ctor_set(v___x_5375_, 3, v_r_5516_);
lean_ctor_set(v___x_5375_, 0, v___x_5541_);
v___x_5543_ = v___x_5375_;
goto v_reusejp_5542_;
}
else
{
lean_object* v_reuseFailAlloc_5544_; 
v_reuseFailAlloc_5544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5544_, 0, v___x_5541_);
lean_ctor_set(v_reuseFailAlloc_5544_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5544_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5544_, 3, v_r_5516_);
lean_ctor_set(v_reuseFailAlloc_5544_, 4, v___x_5540_);
v___x_5543_ = v_reuseFailAlloc_5544_;
goto v_reusejp_5542_;
}
v_reusejp_5542_:
{
return v___x_5543_;
}
}
}
}
}
}
else
{
lean_object* v___x_5550_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 3, v_r_5373_);
lean_ctor_set(v___x_5375_, 0, v___x_5379_);
v___x_5550_ = v___x_5375_;
goto v_reusejp_5549_;
}
else
{
lean_object* v_reuseFailAlloc_5551_; 
v_reuseFailAlloc_5551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5551_, 0, v___x_5379_);
lean_ctor_set(v_reuseFailAlloc_5551_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5551_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5551_, 3, v_r_5373_);
lean_ctor_set(v_reuseFailAlloc_5551_, 4, v_r_5373_);
v___x_5550_ = v_reuseFailAlloc_5551_;
goto v_reusejp_5549_;
}
v_reusejp_5549_:
{
return v___x_5550_;
}
}
}
}
case 1:
{
lean_del_object(v___x_5375_);
lean_dec(v_v_5371_);
lean_dec(v_k_5370_);
if (lean_obj_tag(v_l_5372_) == 0)
{
if (lean_obj_tag(v_r_5373_) == 0)
{
lean_object* v_size_5552_; lean_object* v_k_5553_; lean_object* v_v_5554_; lean_object* v_l_5555_; lean_object* v_r_5556_; lean_object* v_size_5557_; lean_object* v_k_5558_; lean_object* v_v_5559_; lean_object* v_l_5560_; lean_object* v_r_5561_; lean_object* v___x_5562_; uint8_t v___x_5563_; 
v_size_5552_ = lean_ctor_get(v_l_5372_, 0);
v_k_5553_ = lean_ctor_get(v_l_5372_, 1);
v_v_5554_ = lean_ctor_get(v_l_5372_, 2);
v_l_5555_ = lean_ctor_get(v_l_5372_, 3);
v_r_5556_ = lean_ctor_get(v_l_5372_, 4);
lean_inc(v_r_5556_);
v_size_5557_ = lean_ctor_get(v_r_5373_, 0);
v_k_5558_ = lean_ctor_get(v_r_5373_, 1);
v_v_5559_ = lean_ctor_get(v_r_5373_, 2);
v_l_5560_ = lean_ctor_get(v_r_5373_, 3);
lean_inc(v_l_5560_);
v_r_5561_ = lean_ctor_get(v_r_5373_, 4);
v___x_5562_ = lean_unsigned_to_nat(1u);
v___x_5563_ = lean_nat_dec_lt(v_size_5552_, v_size_5557_);
if (v___x_5563_ == 0)
{
lean_object* v___x_5565_; uint8_t v_isShared_5566_; uint8_t v_isSharedCheck_5699_; 
lean_inc(v_l_5555_);
lean_inc(v_v_5554_);
lean_inc(v_k_5553_);
v_isSharedCheck_5699_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5699_ == 0)
{
lean_object* v_unused_5700_; lean_object* v_unused_5701_; lean_object* v_unused_5702_; lean_object* v_unused_5703_; lean_object* v_unused_5704_; 
v_unused_5700_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5700_);
v_unused_5701_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5701_);
v_unused_5702_ = lean_ctor_get(v_l_5372_, 2);
lean_dec(v_unused_5702_);
v_unused_5703_ = lean_ctor_get(v_l_5372_, 1);
lean_dec(v_unused_5703_);
v_unused_5704_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5704_);
v___x_5565_ = v_l_5372_;
v_isShared_5566_ = v_isSharedCheck_5699_;
goto v_resetjp_5564_;
}
else
{
lean_dec(v_l_5372_);
v___x_5565_ = lean_box(0);
v_isShared_5566_ = v_isSharedCheck_5699_;
goto v_resetjp_5564_;
}
v_resetjp_5564_:
{
lean_object* v___x_5567_; lean_object* v_tree_5568_; 
v___x_5567_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_5553_, v_v_5554_, v_l_5555_, v_r_5556_);
v_tree_5568_ = lean_ctor_get(v___x_5567_, 2);
if (lean_obj_tag(v_tree_5568_) == 0)
{
lean_object* v_k_5569_; lean_object* v_v_5570_; lean_object* v_size_5571_; lean_object* v___x_5572_; lean_object* v___x_5573_; uint8_t v___x_5574_; 
lean_inc_ref(v_tree_5568_);
v_k_5569_ = lean_ctor_get(v___x_5567_, 0);
lean_inc(v_k_5569_);
v_v_5570_ = lean_ctor_get(v___x_5567_, 1);
lean_inc(v_v_5570_);
lean_dec_ref(v___x_5567_);
v_size_5571_ = lean_ctor_get(v_tree_5568_, 0);
v___x_5572_ = lean_unsigned_to_nat(3u);
v___x_5573_ = lean_nat_mul(v___x_5572_, v_size_5571_);
v___x_5574_ = lean_nat_dec_lt(v___x_5573_, v_size_5557_);
lean_dec(v___x_5573_);
if (v___x_5574_ == 0)
{
lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5578_; 
lean_dec(v_l_5560_);
v___x_5575_ = lean_nat_add(v___x_5562_, v_size_5571_);
v___x_5576_ = lean_nat_add(v___x_5575_, v_size_5557_);
lean_dec(v___x_5575_);
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v_r_5373_);
lean_ctor_set(v___x_5565_, 3, v_tree_5568_);
lean_ctor_set(v___x_5565_, 2, v_v_5570_);
lean_ctor_set(v___x_5565_, 1, v_k_5569_);
lean_ctor_set(v___x_5565_, 0, v___x_5576_);
v___x_5578_ = v___x_5565_;
goto v_reusejp_5577_;
}
else
{
lean_object* v_reuseFailAlloc_5579_; 
v_reuseFailAlloc_5579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5579_, 0, v___x_5576_);
lean_ctor_set(v_reuseFailAlloc_5579_, 1, v_k_5569_);
lean_ctor_set(v_reuseFailAlloc_5579_, 2, v_v_5570_);
lean_ctor_set(v_reuseFailAlloc_5579_, 3, v_tree_5568_);
lean_ctor_set(v_reuseFailAlloc_5579_, 4, v_r_5373_);
v___x_5578_ = v_reuseFailAlloc_5579_;
goto v_reusejp_5577_;
}
v_reusejp_5577_:
{
return v___x_5578_;
}
}
else
{
lean_object* v___x_5581_; uint8_t v_isShared_5582_; uint8_t v_isSharedCheck_5634_; 
lean_inc(v_r_5561_);
lean_inc(v_v_5559_);
lean_inc(v_k_5558_);
lean_inc(v_size_5557_);
v_isSharedCheck_5634_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5634_ == 0)
{
lean_object* v_unused_5635_; lean_object* v_unused_5636_; lean_object* v_unused_5637_; lean_object* v_unused_5638_; lean_object* v_unused_5639_; 
v_unused_5635_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5635_);
v_unused_5636_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5636_);
v_unused_5637_ = lean_ctor_get(v_r_5373_, 2);
lean_dec(v_unused_5637_);
v_unused_5638_ = lean_ctor_get(v_r_5373_, 1);
lean_dec(v_unused_5638_);
v_unused_5639_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5639_);
v___x_5581_ = v_r_5373_;
v_isShared_5582_ = v_isSharedCheck_5634_;
goto v_resetjp_5580_;
}
else
{
lean_dec(v_r_5373_);
v___x_5581_ = lean_box(0);
v_isShared_5582_ = v_isSharedCheck_5634_;
goto v_resetjp_5580_;
}
v_resetjp_5580_:
{
lean_object* v_size_5583_; lean_object* v_k_5584_; lean_object* v_v_5585_; lean_object* v_l_5586_; lean_object* v_r_5587_; lean_object* v_size_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; uint8_t v___x_5591_; 
v_size_5583_ = lean_ctor_get(v_l_5560_, 0);
v_k_5584_ = lean_ctor_get(v_l_5560_, 1);
v_v_5585_ = lean_ctor_get(v_l_5560_, 2);
v_l_5586_ = lean_ctor_get(v_l_5560_, 3);
v_r_5587_ = lean_ctor_get(v_l_5560_, 4);
v_size_5588_ = lean_ctor_get(v_r_5561_, 0);
v___x_5589_ = lean_unsigned_to_nat(2u);
v___x_5590_ = lean_nat_mul(v___x_5589_, v_size_5588_);
v___x_5591_ = lean_nat_dec_lt(v_size_5583_, v___x_5590_);
lean_dec(v___x_5590_);
if (v___x_5591_ == 0)
{
lean_object* v___x_5593_; uint8_t v_isShared_5594_; uint8_t v_isSharedCheck_5619_; 
lean_inc(v_r_5587_);
lean_inc(v_l_5586_);
lean_inc(v_v_5585_);
lean_inc(v_k_5584_);
v_isSharedCheck_5619_ = !lean_is_exclusive(v_l_5560_);
if (v_isSharedCheck_5619_ == 0)
{
lean_object* v_unused_5620_; lean_object* v_unused_5621_; lean_object* v_unused_5622_; lean_object* v_unused_5623_; lean_object* v_unused_5624_; 
v_unused_5620_ = lean_ctor_get(v_l_5560_, 4);
lean_dec(v_unused_5620_);
v_unused_5621_ = lean_ctor_get(v_l_5560_, 3);
lean_dec(v_unused_5621_);
v_unused_5622_ = lean_ctor_get(v_l_5560_, 2);
lean_dec(v_unused_5622_);
v_unused_5623_ = lean_ctor_get(v_l_5560_, 1);
lean_dec(v_unused_5623_);
v_unused_5624_ = lean_ctor_get(v_l_5560_, 0);
lean_dec(v_unused_5624_);
v___x_5593_ = v_l_5560_;
v_isShared_5594_ = v_isSharedCheck_5619_;
goto v_resetjp_5592_;
}
else
{
lean_dec(v_l_5560_);
v___x_5593_ = lean_box(0);
v_isShared_5594_ = v_isSharedCheck_5619_;
goto v_resetjp_5592_;
}
v_resetjp_5592_:
{
lean_object* v___x_5595_; lean_object* v___x_5596_; lean_object* v___y_5598_; lean_object* v___y_5599_; lean_object* v___y_5600_; lean_object* v___y_5609_; 
v___x_5595_ = lean_nat_add(v___x_5562_, v_size_5571_);
v___x_5596_ = lean_nat_add(v___x_5595_, v_size_5557_);
lean_dec(v_size_5557_);
if (lean_obj_tag(v_l_5586_) == 0)
{
lean_object* v_size_5617_; 
v_size_5617_ = lean_ctor_get(v_l_5586_, 0);
lean_inc(v_size_5617_);
v___y_5609_ = v_size_5617_;
goto v___jp_5608_;
}
else
{
lean_object* v___x_5618_; 
v___x_5618_ = lean_unsigned_to_nat(0u);
v___y_5609_ = v___x_5618_;
goto v___jp_5608_;
}
v___jp_5597_:
{
lean_object* v___x_5601_; lean_object* v___x_5603_; 
v___x_5601_ = lean_nat_add(v___y_5598_, v___y_5600_);
lean_dec(v___y_5600_);
lean_dec(v___y_5598_);
if (v_isShared_5594_ == 0)
{
lean_ctor_set(v___x_5593_, 4, v_r_5561_);
lean_ctor_set(v___x_5593_, 3, v_r_5587_);
lean_ctor_set(v___x_5593_, 2, v_v_5559_);
lean_ctor_set(v___x_5593_, 1, v_k_5558_);
lean_ctor_set(v___x_5593_, 0, v___x_5601_);
v___x_5603_ = v___x_5593_;
goto v_reusejp_5602_;
}
else
{
lean_object* v_reuseFailAlloc_5607_; 
v_reuseFailAlloc_5607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5607_, 0, v___x_5601_);
lean_ctor_set(v_reuseFailAlloc_5607_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5607_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5607_, 3, v_r_5587_);
lean_ctor_set(v_reuseFailAlloc_5607_, 4, v_r_5561_);
v___x_5603_ = v_reuseFailAlloc_5607_;
goto v_reusejp_5602_;
}
v_reusejp_5602_:
{
lean_object* v___x_5605_; 
if (v_isShared_5582_ == 0)
{
lean_ctor_set(v___x_5581_, 4, v___x_5603_);
lean_ctor_set(v___x_5581_, 3, v___y_5599_);
lean_ctor_set(v___x_5581_, 2, v_v_5585_);
lean_ctor_set(v___x_5581_, 1, v_k_5584_);
lean_ctor_set(v___x_5581_, 0, v___x_5596_);
v___x_5605_ = v___x_5581_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5606_; 
v_reuseFailAlloc_5606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5606_, 0, v___x_5596_);
lean_ctor_set(v_reuseFailAlloc_5606_, 1, v_k_5584_);
lean_ctor_set(v_reuseFailAlloc_5606_, 2, v_v_5585_);
lean_ctor_set(v_reuseFailAlloc_5606_, 3, v___y_5599_);
lean_ctor_set(v_reuseFailAlloc_5606_, 4, v___x_5603_);
v___x_5605_ = v_reuseFailAlloc_5606_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
return v___x_5605_;
}
}
}
v___jp_5608_:
{
lean_object* v___x_5610_; lean_object* v___x_5612_; 
v___x_5610_ = lean_nat_add(v___x_5595_, v___y_5609_);
lean_dec(v___y_5609_);
lean_dec(v___x_5595_);
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v_l_5586_);
lean_ctor_set(v___x_5565_, 3, v_tree_5568_);
lean_ctor_set(v___x_5565_, 2, v_v_5570_);
lean_ctor_set(v___x_5565_, 1, v_k_5569_);
lean_ctor_set(v___x_5565_, 0, v___x_5610_);
v___x_5612_ = v___x_5565_;
goto v_reusejp_5611_;
}
else
{
lean_object* v_reuseFailAlloc_5616_; 
v_reuseFailAlloc_5616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5616_, 0, v___x_5610_);
lean_ctor_set(v_reuseFailAlloc_5616_, 1, v_k_5569_);
lean_ctor_set(v_reuseFailAlloc_5616_, 2, v_v_5570_);
lean_ctor_set(v_reuseFailAlloc_5616_, 3, v_tree_5568_);
lean_ctor_set(v_reuseFailAlloc_5616_, 4, v_l_5586_);
v___x_5612_ = v_reuseFailAlloc_5616_;
goto v_reusejp_5611_;
}
v_reusejp_5611_:
{
lean_object* v___x_5613_; 
v___x_5613_ = lean_nat_add(v___x_5562_, v_size_5588_);
if (lean_obj_tag(v_r_5587_) == 0)
{
lean_object* v_size_5614_; 
v_size_5614_ = lean_ctor_get(v_r_5587_, 0);
lean_inc(v_size_5614_);
v___y_5598_ = v___x_5613_;
v___y_5599_ = v___x_5612_;
v___y_5600_ = v_size_5614_;
goto v___jp_5597_;
}
else
{
lean_object* v___x_5615_; 
v___x_5615_ = lean_unsigned_to_nat(0u);
v___y_5598_ = v___x_5613_;
v___y_5599_ = v___x_5612_;
v___y_5600_ = v___x_5615_;
goto v___jp_5597_;
}
}
}
}
}
else
{
lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; lean_object* v___x_5629_; 
v___x_5625_ = lean_nat_add(v___x_5562_, v_size_5571_);
v___x_5626_ = lean_nat_add(v___x_5625_, v_size_5557_);
lean_dec(v_size_5557_);
v___x_5627_ = lean_nat_add(v___x_5625_, v_size_5583_);
lean_dec(v___x_5625_);
if (v_isShared_5582_ == 0)
{
lean_ctor_set(v___x_5581_, 4, v_l_5560_);
lean_ctor_set(v___x_5581_, 3, v_tree_5568_);
lean_ctor_set(v___x_5581_, 2, v_v_5570_);
lean_ctor_set(v___x_5581_, 1, v_k_5569_);
lean_ctor_set(v___x_5581_, 0, v___x_5627_);
v___x_5629_ = v___x_5581_;
goto v_reusejp_5628_;
}
else
{
lean_object* v_reuseFailAlloc_5633_; 
v_reuseFailAlloc_5633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5633_, 0, v___x_5627_);
lean_ctor_set(v_reuseFailAlloc_5633_, 1, v_k_5569_);
lean_ctor_set(v_reuseFailAlloc_5633_, 2, v_v_5570_);
lean_ctor_set(v_reuseFailAlloc_5633_, 3, v_tree_5568_);
lean_ctor_set(v_reuseFailAlloc_5633_, 4, v_l_5560_);
v___x_5629_ = v_reuseFailAlloc_5633_;
goto v_reusejp_5628_;
}
v_reusejp_5628_:
{
lean_object* v___x_5631_; 
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v_r_5561_);
lean_ctor_set(v___x_5565_, 3, v___x_5629_);
lean_ctor_set(v___x_5565_, 2, v_v_5559_);
lean_ctor_set(v___x_5565_, 1, v_k_5558_);
lean_ctor_set(v___x_5565_, 0, v___x_5626_);
v___x_5631_ = v___x_5565_;
goto v_reusejp_5630_;
}
else
{
lean_object* v_reuseFailAlloc_5632_; 
v_reuseFailAlloc_5632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5632_, 0, v___x_5626_);
lean_ctor_set(v_reuseFailAlloc_5632_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5632_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5632_, 3, v___x_5629_);
lean_ctor_set(v_reuseFailAlloc_5632_, 4, v_r_5561_);
v___x_5631_ = v_reuseFailAlloc_5632_;
goto v_reusejp_5630_;
}
v_reusejp_5630_:
{
return v___x_5631_;
}
}
}
}
}
}
else
{
lean_object* v___x_5641_; uint8_t v_isShared_5642_; uint8_t v_isSharedCheck_5693_; 
lean_inc(v_r_5561_);
lean_inc(v_v_5559_);
lean_inc(v_k_5558_);
lean_inc(v_size_5557_);
v_isSharedCheck_5693_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5693_ == 0)
{
lean_object* v_unused_5694_; lean_object* v_unused_5695_; lean_object* v_unused_5696_; lean_object* v_unused_5697_; lean_object* v_unused_5698_; 
v_unused_5694_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5694_);
v_unused_5695_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5695_);
v_unused_5696_ = lean_ctor_get(v_r_5373_, 2);
lean_dec(v_unused_5696_);
v_unused_5697_ = lean_ctor_get(v_r_5373_, 1);
lean_dec(v_unused_5697_);
v_unused_5698_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5698_);
v___x_5641_ = v_r_5373_;
v_isShared_5642_ = v_isSharedCheck_5693_;
goto v_resetjp_5640_;
}
else
{
lean_dec(v_r_5373_);
v___x_5641_ = lean_box(0);
v_isShared_5642_ = v_isSharedCheck_5693_;
goto v_resetjp_5640_;
}
v_resetjp_5640_:
{
if (lean_obj_tag(v_l_5560_) == 0)
{
if (lean_obj_tag(v_r_5561_) == 0)
{
lean_object* v_k_5643_; lean_object* v_v_5644_; lean_object* v_size_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5649_; 
lean_inc(v_tree_5568_);
v_k_5643_ = lean_ctor_get(v___x_5567_, 0);
lean_inc(v_k_5643_);
v_v_5644_ = lean_ctor_get(v___x_5567_, 1);
lean_inc(v_v_5644_);
lean_dec_ref(v___x_5567_);
v_size_5645_ = lean_ctor_get(v_l_5560_, 0);
v___x_5646_ = lean_nat_add(v___x_5562_, v_size_5557_);
lean_dec(v_size_5557_);
v___x_5647_ = lean_nat_add(v___x_5562_, v_size_5645_);
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 4, v_l_5560_);
lean_ctor_set(v___x_5641_, 3, v_tree_5568_);
lean_ctor_set(v___x_5641_, 2, v_v_5644_);
lean_ctor_set(v___x_5641_, 1, v_k_5643_);
lean_ctor_set(v___x_5641_, 0, v___x_5647_);
v___x_5649_ = v___x_5641_;
goto v_reusejp_5648_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v___x_5647_);
lean_ctor_set(v_reuseFailAlloc_5653_, 1, v_k_5643_);
lean_ctor_set(v_reuseFailAlloc_5653_, 2, v_v_5644_);
lean_ctor_set(v_reuseFailAlloc_5653_, 3, v_tree_5568_);
lean_ctor_set(v_reuseFailAlloc_5653_, 4, v_l_5560_);
v___x_5649_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5648_;
}
v_reusejp_5648_:
{
lean_object* v___x_5651_; 
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v_r_5561_);
lean_ctor_set(v___x_5565_, 3, v___x_5649_);
lean_ctor_set(v___x_5565_, 2, v_v_5559_);
lean_ctor_set(v___x_5565_, 1, v_k_5558_);
lean_ctor_set(v___x_5565_, 0, v___x_5646_);
v___x_5651_ = v___x_5565_;
goto v_reusejp_5650_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5646_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5652_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5652_, 3, v___x_5649_);
lean_ctor_set(v_reuseFailAlloc_5652_, 4, v_r_5561_);
v___x_5651_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5650_;
}
v_reusejp_5650_:
{
return v___x_5651_;
}
}
}
else
{
lean_object* v_k_5654_; lean_object* v_v_5655_; lean_object* v_k_5656_; lean_object* v_v_5657_; lean_object* v___x_5659_; uint8_t v_isShared_5660_; uint8_t v_isSharedCheck_5671_; 
lean_dec(v_size_5557_);
v_k_5654_ = lean_ctor_get(v___x_5567_, 0);
lean_inc(v_k_5654_);
v_v_5655_ = lean_ctor_get(v___x_5567_, 1);
lean_inc(v_v_5655_);
lean_dec_ref(v___x_5567_);
v_k_5656_ = lean_ctor_get(v_l_5560_, 1);
v_v_5657_ = lean_ctor_get(v_l_5560_, 2);
v_isSharedCheck_5671_ = !lean_is_exclusive(v_l_5560_);
if (v_isSharedCheck_5671_ == 0)
{
lean_object* v_unused_5672_; lean_object* v_unused_5673_; lean_object* v_unused_5674_; 
v_unused_5672_ = lean_ctor_get(v_l_5560_, 4);
lean_dec(v_unused_5672_);
v_unused_5673_ = lean_ctor_get(v_l_5560_, 3);
lean_dec(v_unused_5673_);
v_unused_5674_ = lean_ctor_get(v_l_5560_, 0);
lean_dec(v_unused_5674_);
v___x_5659_ = v_l_5560_;
v_isShared_5660_ = v_isSharedCheck_5671_;
goto v_resetjp_5658_;
}
else
{
lean_inc(v_v_5657_);
lean_inc(v_k_5656_);
lean_dec(v_l_5560_);
v___x_5659_ = lean_box(0);
v_isShared_5660_ = v_isSharedCheck_5671_;
goto v_resetjp_5658_;
}
v_resetjp_5658_:
{
lean_object* v___x_5661_; lean_object* v___x_5663_; 
v___x_5661_ = lean_unsigned_to_nat(3u);
if (v_isShared_5660_ == 0)
{
lean_ctor_set(v___x_5659_, 4, v_r_5561_);
lean_ctor_set(v___x_5659_, 3, v_r_5561_);
lean_ctor_set(v___x_5659_, 2, v_v_5655_);
lean_ctor_set(v___x_5659_, 1, v_k_5654_);
lean_ctor_set(v___x_5659_, 0, v___x_5562_);
v___x_5663_ = v___x_5659_;
goto v_reusejp_5662_;
}
else
{
lean_object* v_reuseFailAlloc_5670_; 
v_reuseFailAlloc_5670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5670_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5670_, 1, v_k_5654_);
lean_ctor_set(v_reuseFailAlloc_5670_, 2, v_v_5655_);
lean_ctor_set(v_reuseFailAlloc_5670_, 3, v_r_5561_);
lean_ctor_set(v_reuseFailAlloc_5670_, 4, v_r_5561_);
v___x_5663_ = v_reuseFailAlloc_5670_;
goto v_reusejp_5662_;
}
v_reusejp_5662_:
{
lean_object* v___x_5665_; 
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 3, v_r_5561_);
lean_ctor_set(v___x_5641_, 0, v___x_5562_);
v___x_5665_ = v___x_5641_;
goto v_reusejp_5664_;
}
else
{
lean_object* v_reuseFailAlloc_5669_; 
v_reuseFailAlloc_5669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5669_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5669_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5669_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5669_, 3, v_r_5561_);
lean_ctor_set(v_reuseFailAlloc_5669_, 4, v_r_5561_);
v___x_5665_ = v_reuseFailAlloc_5669_;
goto v_reusejp_5664_;
}
v_reusejp_5664_:
{
lean_object* v___x_5667_; 
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v___x_5665_);
lean_ctor_set(v___x_5565_, 3, v___x_5663_);
lean_ctor_set(v___x_5565_, 2, v_v_5657_);
lean_ctor_set(v___x_5565_, 1, v_k_5656_);
lean_ctor_set(v___x_5565_, 0, v___x_5661_);
v___x_5667_ = v___x_5565_;
goto v_reusejp_5666_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v___x_5661_);
lean_ctor_set(v_reuseFailAlloc_5668_, 1, v_k_5656_);
lean_ctor_set(v_reuseFailAlloc_5668_, 2, v_v_5657_);
lean_ctor_set(v_reuseFailAlloc_5668_, 3, v___x_5663_);
lean_ctor_set(v_reuseFailAlloc_5668_, 4, v___x_5665_);
v___x_5667_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5666_;
}
v_reusejp_5666_:
{
return v___x_5667_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_5561_) == 0)
{
lean_object* v_k_5675_; lean_object* v_v_5676_; lean_object* v___x_5677_; lean_object* v___x_5679_; 
lean_dec(v_size_5557_);
v_k_5675_ = lean_ctor_get(v___x_5567_, 0);
lean_inc(v_k_5675_);
v_v_5676_ = lean_ctor_get(v___x_5567_, 1);
lean_inc(v_v_5676_);
lean_dec_ref(v___x_5567_);
v___x_5677_ = lean_unsigned_to_nat(3u);
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 4, v_l_5560_);
lean_ctor_set(v___x_5641_, 2, v_v_5676_);
lean_ctor_set(v___x_5641_, 1, v_k_5675_);
lean_ctor_set(v___x_5641_, 0, v___x_5562_);
v___x_5679_ = v___x_5641_;
goto v_reusejp_5678_;
}
else
{
lean_object* v_reuseFailAlloc_5683_; 
v_reuseFailAlloc_5683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5683_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5683_, 1, v_k_5675_);
lean_ctor_set(v_reuseFailAlloc_5683_, 2, v_v_5676_);
lean_ctor_set(v_reuseFailAlloc_5683_, 3, v_l_5560_);
lean_ctor_set(v_reuseFailAlloc_5683_, 4, v_l_5560_);
v___x_5679_ = v_reuseFailAlloc_5683_;
goto v_reusejp_5678_;
}
v_reusejp_5678_:
{
lean_object* v___x_5681_; 
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v_r_5561_);
lean_ctor_set(v___x_5565_, 3, v___x_5679_);
lean_ctor_set(v___x_5565_, 2, v_v_5559_);
lean_ctor_set(v___x_5565_, 1, v_k_5558_);
lean_ctor_set(v___x_5565_, 0, v___x_5677_);
v___x_5681_ = v___x_5565_;
goto v_reusejp_5680_;
}
else
{
lean_object* v_reuseFailAlloc_5682_; 
v_reuseFailAlloc_5682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5682_, 0, v___x_5677_);
lean_ctor_set(v_reuseFailAlloc_5682_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5682_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5682_, 3, v___x_5679_);
lean_ctor_set(v_reuseFailAlloc_5682_, 4, v_r_5561_);
v___x_5681_ = v_reuseFailAlloc_5682_;
goto v_reusejp_5680_;
}
v_reusejp_5680_:
{
return v___x_5681_;
}
}
}
else
{
lean_object* v_k_5684_; lean_object* v_v_5685_; lean_object* v___x_5687_; 
v_k_5684_ = lean_ctor_get(v___x_5567_, 0);
lean_inc(v_k_5684_);
v_v_5685_ = lean_ctor_get(v___x_5567_, 1);
lean_inc(v_v_5685_);
lean_dec_ref(v___x_5567_);
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 3, v_r_5561_);
v___x_5687_ = v___x_5641_;
goto v_reusejp_5686_;
}
else
{
lean_object* v_reuseFailAlloc_5692_; 
v_reuseFailAlloc_5692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5692_, 0, v_size_5557_);
lean_ctor_set(v_reuseFailAlloc_5692_, 1, v_k_5558_);
lean_ctor_set(v_reuseFailAlloc_5692_, 2, v_v_5559_);
lean_ctor_set(v_reuseFailAlloc_5692_, 3, v_r_5561_);
lean_ctor_set(v_reuseFailAlloc_5692_, 4, v_r_5561_);
v___x_5687_ = v_reuseFailAlloc_5692_;
goto v_reusejp_5686_;
}
v_reusejp_5686_:
{
lean_object* v___x_5688_; lean_object* v___x_5690_; 
v___x_5688_ = lean_unsigned_to_nat(2u);
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 4, v___x_5687_);
lean_ctor_set(v___x_5565_, 3, v_r_5561_);
lean_ctor_set(v___x_5565_, 2, v_v_5685_);
lean_ctor_set(v___x_5565_, 1, v_k_5684_);
lean_ctor_set(v___x_5565_, 0, v___x_5688_);
v___x_5690_ = v___x_5565_;
goto v_reusejp_5689_;
}
else
{
lean_object* v_reuseFailAlloc_5691_; 
v_reuseFailAlloc_5691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5691_, 0, v___x_5688_);
lean_ctor_set(v_reuseFailAlloc_5691_, 1, v_k_5684_);
lean_ctor_set(v_reuseFailAlloc_5691_, 2, v_v_5685_);
lean_ctor_set(v_reuseFailAlloc_5691_, 3, v_r_5561_);
lean_ctor_set(v_reuseFailAlloc_5691_, 4, v___x_5687_);
v___x_5690_ = v_reuseFailAlloc_5691_;
goto v_reusejp_5689_;
}
v_reusejp_5689_:
{
return v___x_5690_;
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
lean_object* v___x_5706_; uint8_t v_isShared_5707_; uint8_t v_isSharedCheck_5857_; 
lean_inc(v_r_5561_);
lean_inc(v_v_5559_);
lean_inc(v_k_5558_);
v_isSharedCheck_5857_ = !lean_is_exclusive(v_r_5373_);
if (v_isSharedCheck_5857_ == 0)
{
lean_object* v_unused_5858_; lean_object* v_unused_5859_; lean_object* v_unused_5860_; lean_object* v_unused_5861_; lean_object* v_unused_5862_; 
v_unused_5858_ = lean_ctor_get(v_r_5373_, 4);
lean_dec(v_unused_5858_);
v_unused_5859_ = lean_ctor_get(v_r_5373_, 3);
lean_dec(v_unused_5859_);
v_unused_5860_ = lean_ctor_get(v_r_5373_, 2);
lean_dec(v_unused_5860_);
v_unused_5861_ = lean_ctor_get(v_r_5373_, 1);
lean_dec(v_unused_5861_);
v_unused_5862_ = lean_ctor_get(v_r_5373_, 0);
lean_dec(v_unused_5862_);
v___x_5706_ = v_r_5373_;
v_isShared_5707_ = v_isSharedCheck_5857_;
goto v_resetjp_5705_;
}
else
{
lean_dec(v_r_5373_);
v___x_5706_ = lean_box(0);
v_isShared_5707_ = v_isSharedCheck_5857_;
goto v_resetjp_5705_;
}
v_resetjp_5705_:
{
lean_object* v___x_5708_; lean_object* v_tree_5709_; 
v___x_5708_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_5558_, v_v_5559_, v_l_5560_, v_r_5561_);
v_tree_5709_ = lean_ctor_get(v___x_5708_, 2);
lean_inc(v_tree_5709_);
if (lean_obj_tag(v_tree_5709_) == 0)
{
lean_object* v_k_5710_; lean_object* v_v_5711_; lean_object* v_size_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; uint8_t v___x_5715_; 
v_k_5710_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_k_5710_);
v_v_5711_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_v_5711_);
lean_dec_ref(v___x_5708_);
v_size_5712_ = lean_ctor_get(v_tree_5709_, 0);
v___x_5713_ = lean_unsigned_to_nat(3u);
v___x_5714_ = lean_nat_mul(v___x_5713_, v_size_5712_);
v___x_5715_ = lean_nat_dec_lt(v___x_5714_, v_size_5552_);
lean_dec(v___x_5714_);
if (v___x_5715_ == 0)
{
lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5719_; 
lean_dec(v_r_5556_);
v___x_5716_ = lean_nat_add(v___x_5562_, v_size_5552_);
v___x_5717_ = lean_nat_add(v___x_5716_, v_size_5712_);
lean_dec(v___x_5716_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_tree_5709_);
lean_ctor_set(v___x_5706_, 3, v_l_5372_);
lean_ctor_set(v___x_5706_, 2, v_v_5711_);
lean_ctor_set(v___x_5706_, 1, v_k_5710_);
lean_ctor_set(v___x_5706_, 0, v___x_5717_);
v___x_5719_ = v___x_5706_;
goto v_reusejp_5718_;
}
else
{
lean_object* v_reuseFailAlloc_5720_; 
v_reuseFailAlloc_5720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5720_, 0, v___x_5717_);
lean_ctor_set(v_reuseFailAlloc_5720_, 1, v_k_5710_);
lean_ctor_set(v_reuseFailAlloc_5720_, 2, v_v_5711_);
lean_ctor_set(v_reuseFailAlloc_5720_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_5720_, 4, v_tree_5709_);
v___x_5719_ = v_reuseFailAlloc_5720_;
goto v_reusejp_5718_;
}
v_reusejp_5718_:
{
return v___x_5719_;
}
}
else
{
lean_object* v___x_5722_; uint8_t v_isShared_5723_; uint8_t v_isSharedCheck_5786_; 
lean_inc(v_l_5555_);
lean_inc(v_v_5554_);
lean_inc(v_k_5553_);
lean_inc(v_size_5552_);
v_isSharedCheck_5786_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5786_ == 0)
{
lean_object* v_unused_5787_; lean_object* v_unused_5788_; lean_object* v_unused_5789_; lean_object* v_unused_5790_; lean_object* v_unused_5791_; 
v_unused_5787_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5787_);
v_unused_5788_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5788_);
v_unused_5789_ = lean_ctor_get(v_l_5372_, 2);
lean_dec(v_unused_5789_);
v_unused_5790_ = lean_ctor_get(v_l_5372_, 1);
lean_dec(v_unused_5790_);
v_unused_5791_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5791_);
v___x_5722_ = v_l_5372_;
v_isShared_5723_ = v_isSharedCheck_5786_;
goto v_resetjp_5721_;
}
else
{
lean_dec(v_l_5372_);
v___x_5722_ = lean_box(0);
v_isShared_5723_ = v_isSharedCheck_5786_;
goto v_resetjp_5721_;
}
v_resetjp_5721_:
{
lean_object* v_size_5724_; lean_object* v_size_5725_; lean_object* v_k_5726_; lean_object* v_v_5727_; lean_object* v_l_5728_; lean_object* v_r_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; uint8_t v___x_5732_; 
v_size_5724_ = lean_ctor_get(v_l_5555_, 0);
v_size_5725_ = lean_ctor_get(v_r_5556_, 0);
v_k_5726_ = lean_ctor_get(v_r_5556_, 1);
v_v_5727_ = lean_ctor_get(v_r_5556_, 2);
v_l_5728_ = lean_ctor_get(v_r_5556_, 3);
v_r_5729_ = lean_ctor_get(v_r_5556_, 4);
v___x_5730_ = lean_unsigned_to_nat(2u);
v___x_5731_ = lean_nat_mul(v___x_5730_, v_size_5724_);
v___x_5732_ = lean_nat_dec_lt(v_size_5725_, v___x_5731_);
lean_dec(v___x_5731_);
if (v___x_5732_ == 0)
{
lean_object* v___x_5734_; uint8_t v_isShared_5735_; uint8_t v_isSharedCheck_5770_; 
lean_inc(v_r_5729_);
lean_inc(v_l_5728_);
lean_inc(v_v_5727_);
lean_inc(v_k_5726_);
lean_del_object(v___x_5722_);
v_isSharedCheck_5770_ = !lean_is_exclusive(v_r_5556_);
if (v_isSharedCheck_5770_ == 0)
{
lean_object* v_unused_5771_; lean_object* v_unused_5772_; lean_object* v_unused_5773_; lean_object* v_unused_5774_; lean_object* v_unused_5775_; 
v_unused_5771_ = lean_ctor_get(v_r_5556_, 4);
lean_dec(v_unused_5771_);
v_unused_5772_ = lean_ctor_get(v_r_5556_, 3);
lean_dec(v_unused_5772_);
v_unused_5773_ = lean_ctor_get(v_r_5556_, 2);
lean_dec(v_unused_5773_);
v_unused_5774_ = lean_ctor_get(v_r_5556_, 1);
lean_dec(v_unused_5774_);
v_unused_5775_ = lean_ctor_get(v_r_5556_, 0);
lean_dec(v_unused_5775_);
v___x_5734_ = v_r_5556_;
v_isShared_5735_ = v_isSharedCheck_5770_;
goto v_resetjp_5733_;
}
else
{
lean_dec(v_r_5556_);
v___x_5734_ = lean_box(0);
v_isShared_5735_ = v_isSharedCheck_5770_;
goto v_resetjp_5733_;
}
v_resetjp_5733_:
{
lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v___y_5741_; lean_object* v___x_5758_; lean_object* v___y_5760_; 
v___x_5736_ = lean_nat_add(v___x_5562_, v_size_5552_);
lean_dec(v_size_5552_);
v___x_5737_ = lean_nat_add(v___x_5736_, v_size_5712_);
lean_dec(v___x_5736_);
v___x_5758_ = lean_nat_add(v___x_5562_, v_size_5724_);
if (lean_obj_tag(v_l_5728_) == 0)
{
lean_object* v_size_5768_; 
v_size_5768_ = lean_ctor_get(v_l_5728_, 0);
lean_inc(v_size_5768_);
v___y_5760_ = v_size_5768_;
goto v___jp_5759_;
}
else
{
lean_object* v___x_5769_; 
v___x_5769_ = lean_unsigned_to_nat(0u);
v___y_5760_ = v___x_5769_;
goto v___jp_5759_;
}
v___jp_5738_:
{
lean_object* v___x_5742_; lean_object* v___x_5744_; 
v___x_5742_ = lean_nat_add(v___y_5739_, v___y_5741_);
lean_dec(v___y_5741_);
lean_dec(v___y_5739_);
lean_inc_ref(v_tree_5709_);
if (v_isShared_5735_ == 0)
{
lean_ctor_set(v___x_5734_, 4, v_tree_5709_);
lean_ctor_set(v___x_5734_, 3, v_r_5729_);
lean_ctor_set(v___x_5734_, 2, v_v_5711_);
lean_ctor_set(v___x_5734_, 1, v_k_5710_);
lean_ctor_set(v___x_5734_, 0, v___x_5742_);
v___x_5744_ = v___x_5734_;
goto v_reusejp_5743_;
}
else
{
lean_object* v_reuseFailAlloc_5757_; 
v_reuseFailAlloc_5757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5757_, 0, v___x_5742_);
lean_ctor_set(v_reuseFailAlloc_5757_, 1, v_k_5710_);
lean_ctor_set(v_reuseFailAlloc_5757_, 2, v_v_5711_);
lean_ctor_set(v_reuseFailAlloc_5757_, 3, v_r_5729_);
lean_ctor_set(v_reuseFailAlloc_5757_, 4, v_tree_5709_);
v___x_5744_ = v_reuseFailAlloc_5757_;
goto v_reusejp_5743_;
}
v_reusejp_5743_:
{
lean_object* v___x_5746_; uint8_t v_isShared_5747_; uint8_t v_isSharedCheck_5751_; 
v_isSharedCheck_5751_ = !lean_is_exclusive(v_tree_5709_);
if (v_isSharedCheck_5751_ == 0)
{
lean_object* v_unused_5752_; lean_object* v_unused_5753_; lean_object* v_unused_5754_; lean_object* v_unused_5755_; lean_object* v_unused_5756_; 
v_unused_5752_ = lean_ctor_get(v_tree_5709_, 4);
lean_dec(v_unused_5752_);
v_unused_5753_ = lean_ctor_get(v_tree_5709_, 3);
lean_dec(v_unused_5753_);
v_unused_5754_ = lean_ctor_get(v_tree_5709_, 2);
lean_dec(v_unused_5754_);
v_unused_5755_ = lean_ctor_get(v_tree_5709_, 1);
lean_dec(v_unused_5755_);
v_unused_5756_ = lean_ctor_get(v_tree_5709_, 0);
lean_dec(v_unused_5756_);
v___x_5746_ = v_tree_5709_;
v_isShared_5747_ = v_isSharedCheck_5751_;
goto v_resetjp_5745_;
}
else
{
lean_dec(v_tree_5709_);
v___x_5746_ = lean_box(0);
v_isShared_5747_ = v_isSharedCheck_5751_;
goto v_resetjp_5745_;
}
v_resetjp_5745_:
{
lean_object* v___x_5749_; 
if (v_isShared_5747_ == 0)
{
lean_ctor_set(v___x_5746_, 4, v___x_5744_);
lean_ctor_set(v___x_5746_, 3, v___y_5740_);
lean_ctor_set(v___x_5746_, 2, v_v_5727_);
lean_ctor_set(v___x_5746_, 1, v_k_5726_);
lean_ctor_set(v___x_5746_, 0, v___x_5737_);
v___x_5749_ = v___x_5746_;
goto v_reusejp_5748_;
}
else
{
lean_object* v_reuseFailAlloc_5750_; 
v_reuseFailAlloc_5750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5750_, 0, v___x_5737_);
lean_ctor_set(v_reuseFailAlloc_5750_, 1, v_k_5726_);
lean_ctor_set(v_reuseFailAlloc_5750_, 2, v_v_5727_);
lean_ctor_set(v_reuseFailAlloc_5750_, 3, v___y_5740_);
lean_ctor_set(v_reuseFailAlloc_5750_, 4, v___x_5744_);
v___x_5749_ = v_reuseFailAlloc_5750_;
goto v_reusejp_5748_;
}
v_reusejp_5748_:
{
return v___x_5749_;
}
}
}
}
v___jp_5759_:
{
lean_object* v___x_5761_; lean_object* v___x_5763_; 
v___x_5761_ = lean_nat_add(v___x_5758_, v___y_5760_);
lean_dec(v___y_5760_);
lean_dec(v___x_5758_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_l_5728_);
lean_ctor_set(v___x_5706_, 3, v_l_5555_);
lean_ctor_set(v___x_5706_, 2, v_v_5554_);
lean_ctor_set(v___x_5706_, 1, v_k_5553_);
lean_ctor_set(v___x_5706_, 0, v___x_5761_);
v___x_5763_ = v___x_5706_;
goto v_reusejp_5762_;
}
else
{
lean_object* v_reuseFailAlloc_5767_; 
v_reuseFailAlloc_5767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5767_, 0, v___x_5761_);
lean_ctor_set(v_reuseFailAlloc_5767_, 1, v_k_5553_);
lean_ctor_set(v_reuseFailAlloc_5767_, 2, v_v_5554_);
lean_ctor_set(v_reuseFailAlloc_5767_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5767_, 4, v_l_5728_);
v___x_5763_ = v_reuseFailAlloc_5767_;
goto v_reusejp_5762_;
}
v_reusejp_5762_:
{
lean_object* v___x_5764_; 
v___x_5764_ = lean_nat_add(v___x_5562_, v_size_5712_);
if (lean_obj_tag(v_r_5729_) == 0)
{
lean_object* v_size_5765_; 
v_size_5765_ = lean_ctor_get(v_r_5729_, 0);
lean_inc(v_size_5765_);
v___y_5739_ = v___x_5764_;
v___y_5740_ = v___x_5763_;
v___y_5741_ = v_size_5765_;
goto v___jp_5738_;
}
else
{
lean_object* v___x_5766_; 
v___x_5766_ = lean_unsigned_to_nat(0u);
v___y_5739_ = v___x_5764_;
v___y_5740_ = v___x_5763_;
v___y_5741_ = v___x_5766_;
goto v___jp_5738_;
}
}
}
}
}
else
{
lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5781_; 
v___x_5776_ = lean_nat_add(v___x_5562_, v_size_5552_);
lean_dec(v_size_5552_);
v___x_5777_ = lean_nat_add(v___x_5776_, v_size_5712_);
lean_dec(v___x_5776_);
v___x_5778_ = lean_nat_add(v___x_5562_, v_size_5712_);
v___x_5779_ = lean_nat_add(v___x_5778_, v_size_5725_);
lean_dec(v___x_5778_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_tree_5709_);
lean_ctor_set(v___x_5706_, 3, v_r_5556_);
lean_ctor_set(v___x_5706_, 2, v_v_5711_);
lean_ctor_set(v___x_5706_, 1, v_k_5710_);
lean_ctor_set(v___x_5706_, 0, v___x_5779_);
v___x_5781_ = v___x_5706_;
goto v_reusejp_5780_;
}
else
{
lean_object* v_reuseFailAlloc_5785_; 
v_reuseFailAlloc_5785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5785_, 0, v___x_5779_);
lean_ctor_set(v_reuseFailAlloc_5785_, 1, v_k_5710_);
lean_ctor_set(v_reuseFailAlloc_5785_, 2, v_v_5711_);
lean_ctor_set(v_reuseFailAlloc_5785_, 3, v_r_5556_);
lean_ctor_set(v_reuseFailAlloc_5785_, 4, v_tree_5709_);
v___x_5781_ = v_reuseFailAlloc_5785_;
goto v_reusejp_5780_;
}
v_reusejp_5780_:
{
lean_object* v___x_5783_; 
if (v_isShared_5723_ == 0)
{
lean_ctor_set(v___x_5722_, 4, v___x_5781_);
lean_ctor_set(v___x_5722_, 0, v___x_5777_);
v___x_5783_ = v___x_5722_;
goto v_reusejp_5782_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v___x_5777_);
lean_ctor_set(v_reuseFailAlloc_5784_, 1, v_k_5553_);
lean_ctor_set(v_reuseFailAlloc_5784_, 2, v_v_5554_);
lean_ctor_set(v_reuseFailAlloc_5784_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5784_, 4, v___x_5781_);
v___x_5783_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5782_;
}
v_reusejp_5782_:
{
return v___x_5783_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_5555_) == 0)
{
lean_object* v___x_5793_; uint8_t v_isShared_5794_; uint8_t v_isSharedCheck_5815_; 
lean_inc_ref(v_l_5555_);
lean_inc(v_v_5554_);
lean_inc(v_k_5553_);
lean_inc(v_size_5552_);
v_isSharedCheck_5815_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5815_ == 0)
{
lean_object* v_unused_5816_; lean_object* v_unused_5817_; lean_object* v_unused_5818_; lean_object* v_unused_5819_; lean_object* v_unused_5820_; 
v_unused_5816_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5816_);
v_unused_5817_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5817_);
v_unused_5818_ = lean_ctor_get(v_l_5372_, 2);
lean_dec(v_unused_5818_);
v_unused_5819_ = lean_ctor_get(v_l_5372_, 1);
lean_dec(v_unused_5819_);
v_unused_5820_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5820_);
v___x_5793_ = v_l_5372_;
v_isShared_5794_ = v_isSharedCheck_5815_;
goto v_resetjp_5792_;
}
else
{
lean_dec(v_l_5372_);
v___x_5793_ = lean_box(0);
v_isShared_5794_ = v_isSharedCheck_5815_;
goto v_resetjp_5792_;
}
v_resetjp_5792_:
{
if (lean_obj_tag(v_r_5556_) == 0)
{
lean_object* v_k_5795_; lean_object* v_v_5796_; lean_object* v_size_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5801_; 
v_k_5795_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_k_5795_);
v_v_5796_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_v_5796_);
lean_dec_ref(v___x_5708_);
v_size_5797_ = lean_ctor_get(v_r_5556_, 0);
v___x_5798_ = lean_nat_add(v___x_5562_, v_size_5552_);
lean_dec(v_size_5552_);
v___x_5799_ = lean_nat_add(v___x_5562_, v_size_5797_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_tree_5709_);
lean_ctor_set(v___x_5706_, 3, v_r_5556_);
lean_ctor_set(v___x_5706_, 2, v_v_5796_);
lean_ctor_set(v___x_5706_, 1, v_k_5795_);
lean_ctor_set(v___x_5706_, 0, v___x_5799_);
v___x_5801_ = v___x_5706_;
goto v_reusejp_5800_;
}
else
{
lean_object* v_reuseFailAlloc_5805_; 
v_reuseFailAlloc_5805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5805_, 0, v___x_5799_);
lean_ctor_set(v_reuseFailAlloc_5805_, 1, v_k_5795_);
lean_ctor_set(v_reuseFailAlloc_5805_, 2, v_v_5796_);
lean_ctor_set(v_reuseFailAlloc_5805_, 3, v_r_5556_);
lean_ctor_set(v_reuseFailAlloc_5805_, 4, v_tree_5709_);
v___x_5801_ = v_reuseFailAlloc_5805_;
goto v_reusejp_5800_;
}
v_reusejp_5800_:
{
lean_object* v___x_5803_; 
if (v_isShared_5794_ == 0)
{
lean_ctor_set(v___x_5793_, 4, v___x_5801_);
lean_ctor_set(v___x_5793_, 0, v___x_5798_);
v___x_5803_ = v___x_5793_;
goto v_reusejp_5802_;
}
else
{
lean_object* v_reuseFailAlloc_5804_; 
v_reuseFailAlloc_5804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5804_, 0, v___x_5798_);
lean_ctor_set(v_reuseFailAlloc_5804_, 1, v_k_5553_);
lean_ctor_set(v_reuseFailAlloc_5804_, 2, v_v_5554_);
lean_ctor_set(v_reuseFailAlloc_5804_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5804_, 4, v___x_5801_);
v___x_5803_ = v_reuseFailAlloc_5804_;
goto v_reusejp_5802_;
}
v_reusejp_5802_:
{
return v___x_5803_;
}
}
}
else
{
lean_object* v_k_5806_; lean_object* v_v_5807_; lean_object* v___x_5808_; lean_object* v___x_5810_; 
lean_dec(v_size_5552_);
v_k_5806_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_k_5806_);
v_v_5807_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_v_5807_);
lean_dec_ref(v___x_5708_);
v___x_5808_ = lean_unsigned_to_nat(3u);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_r_5556_);
lean_ctor_set(v___x_5706_, 3, v_r_5556_);
lean_ctor_set(v___x_5706_, 2, v_v_5807_);
lean_ctor_set(v___x_5706_, 1, v_k_5806_);
lean_ctor_set(v___x_5706_, 0, v___x_5562_);
v___x_5810_ = v___x_5706_;
goto v_reusejp_5809_;
}
else
{
lean_object* v_reuseFailAlloc_5814_; 
v_reuseFailAlloc_5814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5814_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5814_, 1, v_k_5806_);
lean_ctor_set(v_reuseFailAlloc_5814_, 2, v_v_5807_);
lean_ctor_set(v_reuseFailAlloc_5814_, 3, v_r_5556_);
lean_ctor_set(v_reuseFailAlloc_5814_, 4, v_r_5556_);
v___x_5810_ = v_reuseFailAlloc_5814_;
goto v_reusejp_5809_;
}
v_reusejp_5809_:
{
lean_object* v___x_5812_; 
if (v_isShared_5794_ == 0)
{
lean_ctor_set(v___x_5793_, 4, v___x_5810_);
lean_ctor_set(v___x_5793_, 0, v___x_5808_);
v___x_5812_ = v___x_5793_;
goto v_reusejp_5811_;
}
else
{
lean_object* v_reuseFailAlloc_5813_; 
v_reuseFailAlloc_5813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5813_, 0, v___x_5808_);
lean_ctor_set(v_reuseFailAlloc_5813_, 1, v_k_5553_);
lean_ctor_set(v_reuseFailAlloc_5813_, 2, v_v_5554_);
lean_ctor_set(v_reuseFailAlloc_5813_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5813_, 4, v___x_5810_);
v___x_5812_ = v_reuseFailAlloc_5813_;
goto v_reusejp_5811_;
}
v_reusejp_5811_:
{
return v___x_5812_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_5556_) == 0)
{
lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5845_; 
lean_inc(v_l_5555_);
lean_inc(v_v_5554_);
lean_inc(v_k_5553_);
v_isSharedCheck_5845_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5845_ == 0)
{
lean_object* v_unused_5846_; lean_object* v_unused_5847_; lean_object* v_unused_5848_; lean_object* v_unused_5849_; lean_object* v_unused_5850_; 
v_unused_5846_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5846_);
v_unused_5847_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5847_);
v_unused_5848_ = lean_ctor_get(v_l_5372_, 2);
lean_dec(v_unused_5848_);
v_unused_5849_ = lean_ctor_get(v_l_5372_, 1);
lean_dec(v_unused_5849_);
v_unused_5850_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5850_);
v___x_5822_ = v_l_5372_;
v_isShared_5823_ = v_isSharedCheck_5845_;
goto v_resetjp_5821_;
}
else
{
lean_dec(v_l_5372_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5845_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v_k_5824_; lean_object* v_v_5825_; lean_object* v_k_5826_; lean_object* v_v_5827_; lean_object* v___x_5829_; uint8_t v_isShared_5830_; uint8_t v_isSharedCheck_5841_; 
v_k_5824_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_k_5824_);
v_v_5825_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_v_5825_);
lean_dec_ref(v___x_5708_);
v_k_5826_ = lean_ctor_get(v_r_5556_, 1);
v_v_5827_ = lean_ctor_get(v_r_5556_, 2);
v_isSharedCheck_5841_ = !lean_is_exclusive(v_r_5556_);
if (v_isSharedCheck_5841_ == 0)
{
lean_object* v_unused_5842_; lean_object* v_unused_5843_; lean_object* v_unused_5844_; 
v_unused_5842_ = lean_ctor_get(v_r_5556_, 4);
lean_dec(v_unused_5842_);
v_unused_5843_ = lean_ctor_get(v_r_5556_, 3);
lean_dec(v_unused_5843_);
v_unused_5844_ = lean_ctor_get(v_r_5556_, 0);
lean_dec(v_unused_5844_);
v___x_5829_ = v_r_5556_;
v_isShared_5830_ = v_isSharedCheck_5841_;
goto v_resetjp_5828_;
}
else
{
lean_inc(v_v_5827_);
lean_inc(v_k_5826_);
lean_dec(v_r_5556_);
v___x_5829_ = lean_box(0);
v_isShared_5830_ = v_isSharedCheck_5841_;
goto v_resetjp_5828_;
}
v_resetjp_5828_:
{
lean_object* v___x_5831_; lean_object* v___x_5833_; 
v___x_5831_ = lean_unsigned_to_nat(3u);
if (v_isShared_5830_ == 0)
{
lean_ctor_set(v___x_5829_, 4, v_l_5555_);
lean_ctor_set(v___x_5829_, 3, v_l_5555_);
lean_ctor_set(v___x_5829_, 2, v_v_5554_);
lean_ctor_set(v___x_5829_, 1, v_k_5553_);
lean_ctor_set(v___x_5829_, 0, v___x_5562_);
v___x_5833_ = v___x_5829_;
goto v_reusejp_5832_;
}
else
{
lean_object* v_reuseFailAlloc_5840_; 
v_reuseFailAlloc_5840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5840_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5840_, 1, v_k_5553_);
lean_ctor_set(v_reuseFailAlloc_5840_, 2, v_v_5554_);
lean_ctor_set(v_reuseFailAlloc_5840_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5840_, 4, v_l_5555_);
v___x_5833_ = v_reuseFailAlloc_5840_;
goto v_reusejp_5832_;
}
v_reusejp_5832_:
{
lean_object* v___x_5835_; 
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_l_5555_);
lean_ctor_set(v___x_5706_, 3, v_l_5555_);
lean_ctor_set(v___x_5706_, 2, v_v_5825_);
lean_ctor_set(v___x_5706_, 1, v_k_5824_);
lean_ctor_set(v___x_5706_, 0, v___x_5562_);
v___x_5835_ = v___x_5706_;
goto v_reusejp_5834_;
}
else
{
lean_object* v_reuseFailAlloc_5839_; 
v_reuseFailAlloc_5839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5839_, 0, v___x_5562_);
lean_ctor_set(v_reuseFailAlloc_5839_, 1, v_k_5824_);
lean_ctor_set(v_reuseFailAlloc_5839_, 2, v_v_5825_);
lean_ctor_set(v_reuseFailAlloc_5839_, 3, v_l_5555_);
lean_ctor_set(v_reuseFailAlloc_5839_, 4, v_l_5555_);
v___x_5835_ = v_reuseFailAlloc_5839_;
goto v_reusejp_5834_;
}
v_reusejp_5834_:
{
lean_object* v___x_5837_; 
if (v_isShared_5823_ == 0)
{
lean_ctor_set(v___x_5822_, 4, v___x_5835_);
lean_ctor_set(v___x_5822_, 3, v___x_5833_);
lean_ctor_set(v___x_5822_, 2, v_v_5827_);
lean_ctor_set(v___x_5822_, 1, v_k_5826_);
lean_ctor_set(v___x_5822_, 0, v___x_5831_);
v___x_5837_ = v___x_5822_;
goto v_reusejp_5836_;
}
else
{
lean_object* v_reuseFailAlloc_5838_; 
v_reuseFailAlloc_5838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5838_, 0, v___x_5831_);
lean_ctor_set(v_reuseFailAlloc_5838_, 1, v_k_5826_);
lean_ctor_set(v_reuseFailAlloc_5838_, 2, v_v_5827_);
lean_ctor_set(v_reuseFailAlloc_5838_, 3, v___x_5833_);
lean_ctor_set(v_reuseFailAlloc_5838_, 4, v___x_5835_);
v___x_5837_ = v_reuseFailAlloc_5838_;
goto v_reusejp_5836_;
}
v_reusejp_5836_:
{
return v___x_5837_;
}
}
}
}
}
}
else
{
lean_object* v_k_5851_; lean_object* v_v_5852_; lean_object* v___x_5853_; lean_object* v___x_5855_; 
v_k_5851_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_k_5851_);
v_v_5852_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_v_5852_);
lean_dec_ref(v___x_5708_);
v___x_5853_ = lean_unsigned_to_nat(2u);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 4, v_r_5556_);
lean_ctor_set(v___x_5706_, 3, v_l_5372_);
lean_ctor_set(v___x_5706_, 2, v_v_5852_);
lean_ctor_set(v___x_5706_, 1, v_k_5851_);
lean_ctor_set(v___x_5706_, 0, v___x_5853_);
v___x_5855_ = v___x_5706_;
goto v_reusejp_5854_;
}
else
{
lean_object* v_reuseFailAlloc_5856_; 
v_reuseFailAlloc_5856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5856_, 0, v___x_5853_);
lean_ctor_set(v_reuseFailAlloc_5856_, 1, v_k_5851_);
lean_ctor_set(v_reuseFailAlloc_5856_, 2, v_v_5852_);
lean_ctor_set(v_reuseFailAlloc_5856_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_5856_, 4, v_r_5556_);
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
}
}
}
else
{
return v_l_5372_;
}
}
else
{
return v_r_5373_;
}
}
default: 
{
lean_object* v_impl_5863_; lean_object* v___x_5864_; 
v_impl_5863_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_5368_, v_r_5373_);
v___x_5864_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_5863_) == 0)
{
if (lean_obj_tag(v_l_5372_) == 0)
{
lean_object* v_size_5865_; lean_object* v_size_5866_; lean_object* v_k_5867_; lean_object* v_v_5868_; lean_object* v_l_5869_; lean_object* v_r_5870_; lean_object* v___x_5871_; lean_object* v___x_5872_; uint8_t v___x_5873_; 
v_size_5865_ = lean_ctor_get(v_impl_5863_, 0);
v_size_5866_ = lean_ctor_get(v_l_5372_, 0);
v_k_5867_ = lean_ctor_get(v_l_5372_, 1);
v_v_5868_ = lean_ctor_get(v_l_5372_, 2);
v_l_5869_ = lean_ctor_get(v_l_5372_, 3);
v_r_5870_ = lean_ctor_get(v_l_5372_, 4);
lean_inc(v_r_5870_);
v___x_5871_ = lean_unsigned_to_nat(3u);
v___x_5872_ = lean_nat_mul(v___x_5871_, v_size_5865_);
v___x_5873_ = lean_nat_dec_lt(v___x_5872_, v_size_5866_);
lean_dec(v___x_5872_);
if (v___x_5873_ == 0)
{
lean_object* v___x_5874_; lean_object* v___x_5875_; lean_object* v___x_5877_; 
lean_dec(v_r_5870_);
v___x_5874_ = lean_nat_add(v___x_5864_, v_size_5866_);
v___x_5875_ = lean_nat_add(v___x_5874_, v_size_5865_);
lean_dec(v___x_5874_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_impl_5863_);
lean_ctor_set(v___x_5375_, 0, v___x_5875_);
v___x_5877_ = v___x_5375_;
goto v_reusejp_5876_;
}
else
{
lean_object* v_reuseFailAlloc_5878_; 
v_reuseFailAlloc_5878_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5878_, 0, v___x_5875_);
lean_ctor_set(v_reuseFailAlloc_5878_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5878_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5878_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_5878_, 4, v_impl_5863_);
v___x_5877_ = v_reuseFailAlloc_5878_;
goto v_reusejp_5876_;
}
v_reusejp_5876_:
{
return v___x_5877_;
}
}
else
{
lean_object* v___x_5880_; uint8_t v_isShared_5881_; uint8_t v_isSharedCheck_5944_; 
lean_inc(v_l_5869_);
lean_inc(v_v_5868_);
lean_inc(v_k_5867_);
lean_inc(v_size_5866_);
v_isSharedCheck_5944_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5944_ == 0)
{
lean_object* v_unused_5945_; lean_object* v_unused_5946_; lean_object* v_unused_5947_; lean_object* v_unused_5948_; lean_object* v_unused_5949_; 
v_unused_5945_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5945_);
v_unused_5946_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5946_);
v_unused_5947_ = lean_ctor_get(v_l_5372_, 2);
lean_dec(v_unused_5947_);
v_unused_5948_ = lean_ctor_get(v_l_5372_, 1);
lean_dec(v_unused_5948_);
v_unused_5949_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5949_);
v___x_5880_ = v_l_5372_;
v_isShared_5881_ = v_isSharedCheck_5944_;
goto v_resetjp_5879_;
}
else
{
lean_dec(v_l_5372_);
v___x_5880_ = lean_box(0);
v_isShared_5881_ = v_isSharedCheck_5944_;
goto v_resetjp_5879_;
}
v_resetjp_5879_:
{
lean_object* v_size_5882_; lean_object* v_size_5883_; lean_object* v_k_5884_; lean_object* v_v_5885_; lean_object* v_l_5886_; lean_object* v_r_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; uint8_t v___x_5890_; 
v_size_5882_ = lean_ctor_get(v_l_5869_, 0);
v_size_5883_ = lean_ctor_get(v_r_5870_, 0);
v_k_5884_ = lean_ctor_get(v_r_5870_, 1);
v_v_5885_ = lean_ctor_get(v_r_5870_, 2);
v_l_5886_ = lean_ctor_get(v_r_5870_, 3);
v_r_5887_ = lean_ctor_get(v_r_5870_, 4);
v___x_5888_ = lean_unsigned_to_nat(2u);
v___x_5889_ = lean_nat_mul(v___x_5888_, v_size_5882_);
v___x_5890_ = lean_nat_dec_lt(v_size_5883_, v___x_5889_);
lean_dec(v___x_5889_);
if (v___x_5890_ == 0)
{
lean_object* v___x_5892_; uint8_t v_isShared_5893_; uint8_t v_isSharedCheck_5919_; 
lean_inc(v_r_5887_);
lean_inc(v_l_5886_);
lean_inc(v_v_5885_);
lean_inc(v_k_5884_);
v_isSharedCheck_5919_ = !lean_is_exclusive(v_r_5870_);
if (v_isSharedCheck_5919_ == 0)
{
lean_object* v_unused_5920_; lean_object* v_unused_5921_; lean_object* v_unused_5922_; lean_object* v_unused_5923_; lean_object* v_unused_5924_; 
v_unused_5920_ = lean_ctor_get(v_r_5870_, 4);
lean_dec(v_unused_5920_);
v_unused_5921_ = lean_ctor_get(v_r_5870_, 3);
lean_dec(v_unused_5921_);
v_unused_5922_ = lean_ctor_get(v_r_5870_, 2);
lean_dec(v_unused_5922_);
v_unused_5923_ = lean_ctor_get(v_r_5870_, 1);
lean_dec(v_unused_5923_);
v_unused_5924_ = lean_ctor_get(v_r_5870_, 0);
lean_dec(v_unused_5924_);
v___x_5892_ = v_r_5870_;
v_isShared_5893_ = v_isSharedCheck_5919_;
goto v_resetjp_5891_;
}
else
{
lean_dec(v_r_5870_);
v___x_5892_ = lean_box(0);
v_isShared_5893_ = v_isSharedCheck_5919_;
goto v_resetjp_5891_;
}
v_resetjp_5891_:
{
lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___y_5897_; lean_object* v___y_5898_; lean_object* v___y_5899_; lean_object* v___x_5907_; lean_object* v___y_5909_; 
v___x_5894_ = lean_nat_add(v___x_5864_, v_size_5866_);
lean_dec(v_size_5866_);
v___x_5895_ = lean_nat_add(v___x_5894_, v_size_5865_);
lean_dec(v___x_5894_);
v___x_5907_ = lean_nat_add(v___x_5864_, v_size_5882_);
if (lean_obj_tag(v_l_5886_) == 0)
{
lean_object* v_size_5917_; 
v_size_5917_ = lean_ctor_get(v_l_5886_, 0);
lean_inc(v_size_5917_);
v___y_5909_ = v_size_5917_;
goto v___jp_5908_;
}
else
{
lean_object* v___x_5918_; 
v___x_5918_ = lean_unsigned_to_nat(0u);
v___y_5909_ = v___x_5918_;
goto v___jp_5908_;
}
v___jp_5896_:
{
lean_object* v___x_5900_; lean_object* v___x_5902_; 
v___x_5900_ = lean_nat_add(v___y_5898_, v___y_5899_);
lean_dec(v___y_5899_);
lean_dec(v___y_5898_);
if (v_isShared_5893_ == 0)
{
lean_ctor_set(v___x_5892_, 4, v_impl_5863_);
lean_ctor_set(v___x_5892_, 3, v_r_5887_);
lean_ctor_set(v___x_5892_, 2, v_v_5371_);
lean_ctor_set(v___x_5892_, 1, v_k_5370_);
lean_ctor_set(v___x_5892_, 0, v___x_5900_);
v___x_5902_ = v___x_5892_;
goto v_reusejp_5901_;
}
else
{
lean_object* v_reuseFailAlloc_5906_; 
v_reuseFailAlloc_5906_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5906_, 0, v___x_5900_);
lean_ctor_set(v_reuseFailAlloc_5906_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5906_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5906_, 3, v_r_5887_);
lean_ctor_set(v_reuseFailAlloc_5906_, 4, v_impl_5863_);
v___x_5902_ = v_reuseFailAlloc_5906_;
goto v_reusejp_5901_;
}
v_reusejp_5901_:
{
lean_object* v___x_5904_; 
if (v_isShared_5881_ == 0)
{
lean_ctor_set(v___x_5880_, 4, v___x_5902_);
lean_ctor_set(v___x_5880_, 3, v___y_5897_);
lean_ctor_set(v___x_5880_, 2, v_v_5885_);
lean_ctor_set(v___x_5880_, 1, v_k_5884_);
lean_ctor_set(v___x_5880_, 0, v___x_5895_);
v___x_5904_ = v___x_5880_;
goto v_reusejp_5903_;
}
else
{
lean_object* v_reuseFailAlloc_5905_; 
v_reuseFailAlloc_5905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5905_, 0, v___x_5895_);
lean_ctor_set(v_reuseFailAlloc_5905_, 1, v_k_5884_);
lean_ctor_set(v_reuseFailAlloc_5905_, 2, v_v_5885_);
lean_ctor_set(v_reuseFailAlloc_5905_, 3, v___y_5897_);
lean_ctor_set(v_reuseFailAlloc_5905_, 4, v___x_5902_);
v___x_5904_ = v_reuseFailAlloc_5905_;
goto v_reusejp_5903_;
}
v_reusejp_5903_:
{
return v___x_5904_;
}
}
}
v___jp_5908_:
{
lean_object* v___x_5910_; lean_object* v___x_5912_; 
v___x_5910_ = lean_nat_add(v___x_5907_, v___y_5909_);
lean_dec(v___y_5909_);
lean_dec(v___x_5907_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_l_5886_);
lean_ctor_set(v___x_5375_, 3, v_l_5869_);
lean_ctor_set(v___x_5375_, 2, v_v_5868_);
lean_ctor_set(v___x_5375_, 1, v_k_5867_);
lean_ctor_set(v___x_5375_, 0, v___x_5910_);
v___x_5912_ = v___x_5375_;
goto v_reusejp_5911_;
}
else
{
lean_object* v_reuseFailAlloc_5916_; 
v_reuseFailAlloc_5916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5916_, 0, v___x_5910_);
lean_ctor_set(v_reuseFailAlloc_5916_, 1, v_k_5867_);
lean_ctor_set(v_reuseFailAlloc_5916_, 2, v_v_5868_);
lean_ctor_set(v_reuseFailAlloc_5916_, 3, v_l_5869_);
lean_ctor_set(v_reuseFailAlloc_5916_, 4, v_l_5886_);
v___x_5912_ = v_reuseFailAlloc_5916_;
goto v_reusejp_5911_;
}
v_reusejp_5911_:
{
lean_object* v___x_5913_; 
v___x_5913_ = lean_nat_add(v___x_5864_, v_size_5865_);
if (lean_obj_tag(v_r_5887_) == 0)
{
lean_object* v_size_5914_; 
v_size_5914_ = lean_ctor_get(v_r_5887_, 0);
lean_inc(v_size_5914_);
v___y_5897_ = v___x_5912_;
v___y_5898_ = v___x_5913_;
v___y_5899_ = v_size_5914_;
goto v___jp_5896_;
}
else
{
lean_object* v___x_5915_; 
v___x_5915_ = lean_unsigned_to_nat(0u);
v___y_5897_ = v___x_5912_;
v___y_5898_ = v___x_5913_;
v___y_5899_ = v___x_5915_;
goto v___jp_5896_;
}
}
}
}
}
else
{
lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v___x_5930_; 
lean_del_object(v___x_5375_);
v___x_5925_ = lean_nat_add(v___x_5864_, v_size_5866_);
lean_dec(v_size_5866_);
v___x_5926_ = lean_nat_add(v___x_5925_, v_size_5865_);
lean_dec(v___x_5925_);
v___x_5927_ = lean_nat_add(v___x_5864_, v_size_5865_);
v___x_5928_ = lean_nat_add(v___x_5927_, v_size_5883_);
lean_dec(v___x_5927_);
lean_inc_ref(v_impl_5863_);
if (v_isShared_5881_ == 0)
{
lean_ctor_set(v___x_5880_, 4, v_impl_5863_);
lean_ctor_set(v___x_5880_, 3, v_r_5870_);
lean_ctor_set(v___x_5880_, 2, v_v_5371_);
lean_ctor_set(v___x_5880_, 1, v_k_5370_);
lean_ctor_set(v___x_5880_, 0, v___x_5928_);
v___x_5930_ = v___x_5880_;
goto v_reusejp_5929_;
}
else
{
lean_object* v_reuseFailAlloc_5943_; 
v_reuseFailAlloc_5943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5943_, 0, v___x_5928_);
lean_ctor_set(v_reuseFailAlloc_5943_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5943_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5943_, 3, v_r_5870_);
lean_ctor_set(v_reuseFailAlloc_5943_, 4, v_impl_5863_);
v___x_5930_ = v_reuseFailAlloc_5943_;
goto v_reusejp_5929_;
}
v_reusejp_5929_:
{
lean_object* v___x_5932_; uint8_t v_isShared_5933_; uint8_t v_isSharedCheck_5937_; 
v_isSharedCheck_5937_ = !lean_is_exclusive(v_impl_5863_);
if (v_isSharedCheck_5937_ == 0)
{
lean_object* v_unused_5938_; lean_object* v_unused_5939_; lean_object* v_unused_5940_; lean_object* v_unused_5941_; lean_object* v_unused_5942_; 
v_unused_5938_ = lean_ctor_get(v_impl_5863_, 4);
lean_dec(v_unused_5938_);
v_unused_5939_ = lean_ctor_get(v_impl_5863_, 3);
lean_dec(v_unused_5939_);
v_unused_5940_ = lean_ctor_get(v_impl_5863_, 2);
lean_dec(v_unused_5940_);
v_unused_5941_ = lean_ctor_get(v_impl_5863_, 1);
lean_dec(v_unused_5941_);
v_unused_5942_ = lean_ctor_get(v_impl_5863_, 0);
lean_dec(v_unused_5942_);
v___x_5932_ = v_impl_5863_;
v_isShared_5933_ = v_isSharedCheck_5937_;
goto v_resetjp_5931_;
}
else
{
lean_dec(v_impl_5863_);
v___x_5932_ = lean_box(0);
v_isShared_5933_ = v_isSharedCheck_5937_;
goto v_resetjp_5931_;
}
v_resetjp_5931_:
{
lean_object* v___x_5935_; 
if (v_isShared_5933_ == 0)
{
lean_ctor_set(v___x_5932_, 4, v___x_5930_);
lean_ctor_set(v___x_5932_, 3, v_l_5869_);
lean_ctor_set(v___x_5932_, 2, v_v_5868_);
lean_ctor_set(v___x_5932_, 1, v_k_5867_);
lean_ctor_set(v___x_5932_, 0, v___x_5926_);
v___x_5935_ = v___x_5932_;
goto v_reusejp_5934_;
}
else
{
lean_object* v_reuseFailAlloc_5936_; 
v_reuseFailAlloc_5936_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5936_, 0, v___x_5926_);
lean_ctor_set(v_reuseFailAlloc_5936_, 1, v_k_5867_);
lean_ctor_set(v_reuseFailAlloc_5936_, 2, v_v_5868_);
lean_ctor_set(v_reuseFailAlloc_5936_, 3, v_l_5869_);
lean_ctor_set(v_reuseFailAlloc_5936_, 4, v___x_5930_);
v___x_5935_ = v_reuseFailAlloc_5936_;
goto v_reusejp_5934_;
}
v_reusejp_5934_:
{
return v___x_5935_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_5950_; lean_object* v___x_5951_; lean_object* v___x_5953_; 
v_size_5950_ = lean_ctor_get(v_impl_5863_, 0);
v___x_5951_ = lean_nat_add(v___x_5864_, v_size_5950_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_impl_5863_);
lean_ctor_set(v___x_5375_, 0, v___x_5951_);
v___x_5953_ = v___x_5375_;
goto v_reusejp_5952_;
}
else
{
lean_object* v_reuseFailAlloc_5954_; 
v_reuseFailAlloc_5954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5954_, 0, v___x_5951_);
lean_ctor_set(v_reuseFailAlloc_5954_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5954_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5954_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_5954_, 4, v_impl_5863_);
v___x_5953_ = v_reuseFailAlloc_5954_;
goto v_reusejp_5952_;
}
v_reusejp_5952_:
{
return v___x_5953_;
}
}
}
else
{
if (lean_obj_tag(v_l_5372_) == 0)
{
lean_object* v_l_5955_; 
v_l_5955_ = lean_ctor_get(v_l_5372_, 3);
if (lean_obj_tag(v_l_5955_) == 0)
{
lean_object* v_r_5956_; 
lean_inc_ref(v_l_5955_);
v_r_5956_ = lean_ctor_get(v_l_5372_, 4);
lean_inc(v_r_5956_);
if (lean_obj_tag(v_r_5956_) == 0)
{
lean_object* v_size_5957_; lean_object* v_k_5958_; lean_object* v_v_5959_; lean_object* v___x_5961_; uint8_t v_isShared_5962_; uint8_t v_isSharedCheck_5972_; 
v_size_5957_ = lean_ctor_get(v_l_5372_, 0);
v_k_5958_ = lean_ctor_get(v_l_5372_, 1);
v_v_5959_ = lean_ctor_get(v_l_5372_, 2);
v_isSharedCheck_5972_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5972_ == 0)
{
lean_object* v_unused_5973_; lean_object* v_unused_5974_; 
v_unused_5973_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5973_);
v_unused_5974_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5974_);
v___x_5961_ = v_l_5372_;
v_isShared_5962_ = v_isSharedCheck_5972_;
goto v_resetjp_5960_;
}
else
{
lean_inc(v_v_5959_);
lean_inc(v_k_5958_);
lean_inc(v_size_5957_);
lean_dec(v_l_5372_);
v___x_5961_ = lean_box(0);
v_isShared_5962_ = v_isSharedCheck_5972_;
goto v_resetjp_5960_;
}
v_resetjp_5960_:
{
lean_object* v_size_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5967_; 
v_size_5963_ = lean_ctor_get(v_r_5956_, 0);
v___x_5964_ = lean_nat_add(v___x_5864_, v_size_5957_);
lean_dec(v_size_5957_);
v___x_5965_ = lean_nat_add(v___x_5864_, v_size_5963_);
if (v_isShared_5962_ == 0)
{
lean_ctor_set(v___x_5961_, 4, v_impl_5863_);
lean_ctor_set(v___x_5961_, 3, v_r_5956_);
lean_ctor_set(v___x_5961_, 2, v_v_5371_);
lean_ctor_set(v___x_5961_, 1, v_k_5370_);
lean_ctor_set(v___x_5961_, 0, v___x_5965_);
v___x_5967_ = v___x_5961_;
goto v_reusejp_5966_;
}
else
{
lean_object* v_reuseFailAlloc_5971_; 
v_reuseFailAlloc_5971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5971_, 0, v___x_5965_);
lean_ctor_set(v_reuseFailAlloc_5971_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5971_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5971_, 3, v_r_5956_);
lean_ctor_set(v_reuseFailAlloc_5971_, 4, v_impl_5863_);
v___x_5967_ = v_reuseFailAlloc_5971_;
goto v_reusejp_5966_;
}
v_reusejp_5966_:
{
lean_object* v___x_5969_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v___x_5967_);
lean_ctor_set(v___x_5375_, 3, v_l_5955_);
lean_ctor_set(v___x_5375_, 2, v_v_5959_);
lean_ctor_set(v___x_5375_, 1, v_k_5958_);
lean_ctor_set(v___x_5375_, 0, v___x_5964_);
v___x_5969_ = v___x_5375_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v___x_5964_);
lean_ctor_set(v_reuseFailAlloc_5970_, 1, v_k_5958_);
lean_ctor_set(v_reuseFailAlloc_5970_, 2, v_v_5959_);
lean_ctor_set(v_reuseFailAlloc_5970_, 3, v_l_5955_);
lean_ctor_set(v_reuseFailAlloc_5970_, 4, v___x_5967_);
v___x_5969_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
return v___x_5969_;
}
}
}
}
else
{
lean_object* v_k_5975_; lean_object* v_v_5976_; lean_object* v___x_5978_; uint8_t v_isShared_5979_; uint8_t v_isSharedCheck_5987_; 
v_k_5975_ = lean_ctor_get(v_l_5372_, 1);
v_v_5976_ = lean_ctor_get(v_l_5372_, 2);
v_isSharedCheck_5987_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_5987_ == 0)
{
lean_object* v_unused_5988_; lean_object* v_unused_5989_; lean_object* v_unused_5990_; 
v_unused_5988_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_5988_);
v_unused_5989_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_5989_);
v_unused_5990_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_5990_);
v___x_5978_ = v_l_5372_;
v_isShared_5979_ = v_isSharedCheck_5987_;
goto v_resetjp_5977_;
}
else
{
lean_inc(v_v_5976_);
lean_inc(v_k_5975_);
lean_dec(v_l_5372_);
v___x_5978_ = lean_box(0);
v_isShared_5979_ = v_isSharedCheck_5987_;
goto v_resetjp_5977_;
}
v_resetjp_5977_:
{
lean_object* v___x_5980_; lean_object* v___x_5982_; 
v___x_5980_ = lean_unsigned_to_nat(3u);
if (v_isShared_5979_ == 0)
{
lean_ctor_set(v___x_5978_, 3, v_r_5956_);
lean_ctor_set(v___x_5978_, 2, v_v_5371_);
lean_ctor_set(v___x_5978_, 1, v_k_5370_);
lean_ctor_set(v___x_5978_, 0, v___x_5864_);
v___x_5982_ = v___x_5978_;
goto v_reusejp_5981_;
}
else
{
lean_object* v_reuseFailAlloc_5986_; 
v_reuseFailAlloc_5986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5986_, 0, v___x_5864_);
lean_ctor_set(v_reuseFailAlloc_5986_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_5986_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_5986_, 3, v_r_5956_);
lean_ctor_set(v_reuseFailAlloc_5986_, 4, v_r_5956_);
v___x_5982_ = v_reuseFailAlloc_5986_;
goto v_reusejp_5981_;
}
v_reusejp_5981_:
{
lean_object* v___x_5984_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v___x_5982_);
lean_ctor_set(v___x_5375_, 3, v_l_5955_);
lean_ctor_set(v___x_5375_, 2, v_v_5976_);
lean_ctor_set(v___x_5375_, 1, v_k_5975_);
lean_ctor_set(v___x_5375_, 0, v___x_5980_);
v___x_5984_ = v___x_5375_;
goto v_reusejp_5983_;
}
else
{
lean_object* v_reuseFailAlloc_5985_; 
v_reuseFailAlloc_5985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5985_, 0, v___x_5980_);
lean_ctor_set(v_reuseFailAlloc_5985_, 1, v_k_5975_);
lean_ctor_set(v_reuseFailAlloc_5985_, 2, v_v_5976_);
lean_ctor_set(v_reuseFailAlloc_5985_, 3, v_l_5955_);
lean_ctor_set(v_reuseFailAlloc_5985_, 4, v___x_5982_);
v___x_5984_ = v_reuseFailAlloc_5985_;
goto v_reusejp_5983_;
}
v_reusejp_5983_:
{
return v___x_5984_;
}
}
}
}
}
else
{
lean_object* v_r_5991_; 
v_r_5991_ = lean_ctor_get(v_l_5372_, 4);
lean_inc(v_r_5991_);
if (lean_obj_tag(v_r_5991_) == 0)
{
lean_object* v_k_5992_; lean_object* v_v_5993_; lean_object* v___x_5995_; uint8_t v_isShared_5996_; uint8_t v_isSharedCheck_6016_; 
lean_inc(v_l_5955_);
v_k_5992_ = lean_ctor_get(v_l_5372_, 1);
v_v_5993_ = lean_ctor_get(v_l_5372_, 2);
v_isSharedCheck_6016_ = !lean_is_exclusive(v_l_5372_);
if (v_isSharedCheck_6016_ == 0)
{
lean_object* v_unused_6017_; lean_object* v_unused_6018_; lean_object* v_unused_6019_; 
v_unused_6017_ = lean_ctor_get(v_l_5372_, 4);
lean_dec(v_unused_6017_);
v_unused_6018_ = lean_ctor_get(v_l_5372_, 3);
lean_dec(v_unused_6018_);
v_unused_6019_ = lean_ctor_get(v_l_5372_, 0);
lean_dec(v_unused_6019_);
v___x_5995_ = v_l_5372_;
v_isShared_5996_ = v_isSharedCheck_6016_;
goto v_resetjp_5994_;
}
else
{
lean_inc(v_v_5993_);
lean_inc(v_k_5992_);
lean_dec(v_l_5372_);
v___x_5995_ = lean_box(0);
v_isShared_5996_ = v_isSharedCheck_6016_;
goto v_resetjp_5994_;
}
v_resetjp_5994_:
{
lean_object* v_k_5997_; lean_object* v_v_5998_; lean_object* v___x_6000_; uint8_t v_isShared_6001_; uint8_t v_isSharedCheck_6012_; 
v_k_5997_ = lean_ctor_get(v_r_5991_, 1);
v_v_5998_ = lean_ctor_get(v_r_5991_, 2);
v_isSharedCheck_6012_ = !lean_is_exclusive(v_r_5991_);
if (v_isSharedCheck_6012_ == 0)
{
lean_object* v_unused_6013_; lean_object* v_unused_6014_; lean_object* v_unused_6015_; 
v_unused_6013_ = lean_ctor_get(v_r_5991_, 4);
lean_dec(v_unused_6013_);
v_unused_6014_ = lean_ctor_get(v_r_5991_, 3);
lean_dec(v_unused_6014_);
v_unused_6015_ = lean_ctor_get(v_r_5991_, 0);
lean_dec(v_unused_6015_);
v___x_6000_ = v_r_5991_;
v_isShared_6001_ = v_isSharedCheck_6012_;
goto v_resetjp_5999_;
}
else
{
lean_inc(v_v_5998_);
lean_inc(v_k_5997_);
lean_dec(v_r_5991_);
v___x_6000_ = lean_box(0);
v_isShared_6001_ = v_isSharedCheck_6012_;
goto v_resetjp_5999_;
}
v_resetjp_5999_:
{
lean_object* v___x_6002_; lean_object* v___x_6004_; 
v___x_6002_ = lean_unsigned_to_nat(3u);
if (v_isShared_6001_ == 0)
{
lean_ctor_set(v___x_6000_, 4, v_l_5955_);
lean_ctor_set(v___x_6000_, 3, v_l_5955_);
lean_ctor_set(v___x_6000_, 2, v_v_5993_);
lean_ctor_set(v___x_6000_, 1, v_k_5992_);
lean_ctor_set(v___x_6000_, 0, v___x_5864_);
v___x_6004_ = v___x_6000_;
goto v_reusejp_6003_;
}
else
{
lean_object* v_reuseFailAlloc_6011_; 
v_reuseFailAlloc_6011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6011_, 0, v___x_5864_);
lean_ctor_set(v_reuseFailAlloc_6011_, 1, v_k_5992_);
lean_ctor_set(v_reuseFailAlloc_6011_, 2, v_v_5993_);
lean_ctor_set(v_reuseFailAlloc_6011_, 3, v_l_5955_);
lean_ctor_set(v_reuseFailAlloc_6011_, 4, v_l_5955_);
v___x_6004_ = v_reuseFailAlloc_6011_;
goto v_reusejp_6003_;
}
v_reusejp_6003_:
{
lean_object* v___x_6006_; 
if (v_isShared_5996_ == 0)
{
lean_ctor_set(v___x_5995_, 4, v_l_5955_);
lean_ctor_set(v___x_5995_, 2, v_v_5371_);
lean_ctor_set(v___x_5995_, 1, v_k_5370_);
lean_ctor_set(v___x_5995_, 0, v___x_5864_);
v___x_6006_ = v___x_5995_;
goto v_reusejp_6005_;
}
else
{
lean_object* v_reuseFailAlloc_6010_; 
v_reuseFailAlloc_6010_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6010_, 0, v___x_5864_);
lean_ctor_set(v_reuseFailAlloc_6010_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_6010_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_6010_, 3, v_l_5955_);
lean_ctor_set(v_reuseFailAlloc_6010_, 4, v_l_5955_);
v___x_6006_ = v_reuseFailAlloc_6010_;
goto v_reusejp_6005_;
}
v_reusejp_6005_:
{
lean_object* v___x_6008_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v___x_6006_);
lean_ctor_set(v___x_5375_, 3, v___x_6004_);
lean_ctor_set(v___x_5375_, 2, v_v_5998_);
lean_ctor_set(v___x_5375_, 1, v_k_5997_);
lean_ctor_set(v___x_5375_, 0, v___x_6002_);
v___x_6008_ = v___x_5375_;
goto v_reusejp_6007_;
}
else
{
lean_object* v_reuseFailAlloc_6009_; 
v_reuseFailAlloc_6009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6009_, 0, v___x_6002_);
lean_ctor_set(v_reuseFailAlloc_6009_, 1, v_k_5997_);
lean_ctor_set(v_reuseFailAlloc_6009_, 2, v_v_5998_);
lean_ctor_set(v_reuseFailAlloc_6009_, 3, v___x_6004_);
lean_ctor_set(v_reuseFailAlloc_6009_, 4, v___x_6006_);
v___x_6008_ = v_reuseFailAlloc_6009_;
goto v_reusejp_6007_;
}
v_reusejp_6007_:
{
return v___x_6008_;
}
}
}
}
}
}
else
{
lean_object* v___x_6020_; lean_object* v___x_6022_; 
v___x_6020_ = lean_unsigned_to_nat(2u);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_r_5991_);
lean_ctor_set(v___x_5375_, 0, v___x_6020_);
v___x_6022_ = v___x_5375_;
goto v_reusejp_6021_;
}
else
{
lean_object* v_reuseFailAlloc_6023_; 
v_reuseFailAlloc_6023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6023_, 0, v___x_6020_);
lean_ctor_set(v_reuseFailAlloc_6023_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_6023_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_6023_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_6023_, 4, v_r_5991_);
v___x_6022_ = v_reuseFailAlloc_6023_;
goto v_reusejp_6021_;
}
v_reusejp_6021_:
{
return v___x_6022_;
}
}
}
}
else
{
lean_object* v___x_6025_; 
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 4, v_l_5372_);
lean_ctor_set(v___x_5375_, 0, v___x_5864_);
v___x_6025_ = v___x_5375_;
goto v_reusejp_6024_;
}
else
{
lean_object* v_reuseFailAlloc_6026_; 
v_reuseFailAlloc_6026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6026_, 0, v___x_5864_);
lean_ctor_set(v_reuseFailAlloc_6026_, 1, v_k_5370_);
lean_ctor_set(v_reuseFailAlloc_6026_, 2, v_v_5371_);
lean_ctor_set(v_reuseFailAlloc_6026_, 3, v_l_5372_);
lean_ctor_set(v_reuseFailAlloc_6026_, 4, v_l_5372_);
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
}
}
}
else
{
return v_t_5369_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_6029_, lean_object* v_t_6030_){
_start:
{
lean_object* v_res_6031_; 
v_res_6031_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6029_, v_t_6030_);
lean_dec(v_k_6029_);
return v_res_6031_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_6032_, lean_object* v_x_6033_){
_start:
{
if (lean_obj_tag(v_x_6033_) == 0)
{
lean_object* v_k_6034_; lean_object* v_l_6035_; lean_object* v_r_6036_; lean_object* v___x_6037_; lean_object* v_ileans_6038_; lean_object* v_workers_6039_; lean_object* v___x_6041_; uint8_t v_isShared_6042_; uint8_t v_isSharedCheck_6048_; 
v_k_6034_ = lean_ctor_get(v_x_6033_, 1);
v_l_6035_ = lean_ctor_get(v_x_6033_, 3);
v_r_6036_ = lean_ctor_get(v_x_6033_, 4);
v___x_6037_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6032_, v_l_6035_);
v_ileans_6038_ = lean_ctor_get(v___x_6037_, 0);
v_workers_6039_ = lean_ctor_get(v___x_6037_, 1);
v_isSharedCheck_6048_ = !lean_is_exclusive(v___x_6037_);
if (v_isSharedCheck_6048_ == 0)
{
v___x_6041_ = v___x_6037_;
v_isShared_6042_ = v_isSharedCheck_6048_;
goto v_resetjp_6040_;
}
else
{
lean_inc(v_workers_6039_);
lean_inc(v_ileans_6038_);
lean_dec(v___x_6037_);
v___x_6041_ = lean_box(0);
v_isShared_6042_ = v_isSharedCheck_6048_;
goto v_resetjp_6040_;
}
v_resetjp_6040_:
{
lean_object* v___x_6043_; lean_object* v___x_6045_; 
v___x_6043_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6034_, v_ileans_6038_);
if (v_isShared_6042_ == 0)
{
lean_ctor_set(v___x_6041_, 0, v___x_6043_);
v___x_6045_ = v___x_6041_;
goto v_reusejp_6044_;
}
else
{
lean_object* v_reuseFailAlloc_6047_; 
v_reuseFailAlloc_6047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6047_, 0, v___x_6043_);
lean_ctor_set(v_reuseFailAlloc_6047_, 1, v_workers_6039_);
v___x_6045_ = v_reuseFailAlloc_6047_;
goto v_reusejp_6044_;
}
v_reusejp_6044_:
{
v_init_6032_ = v___x_6045_;
v_x_6033_ = v_r_6036_;
goto _start;
}
}
}
else
{
return v_init_6032_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_6049_, lean_object* v_x_6050_){
_start:
{
lean_object* v_res_6051_; 
v_res_6051_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6049_, v_x_6050_);
lean_dec(v_x_6050_);
return v_res_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_6052_, lean_object* v_path_6053_){
_start:
{
lean_object* v_ileans_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; 
v_ileans_6054_ = lean_ctor_get(v_self_6052_, 0);
lean_inc(v_ileans_6054_);
v___x_6055_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6053_, v_ileans_6054_);
v___x_6056_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_6052_, v___x_6055_);
lean_dec(v___x_6055_);
return v___x_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_6057_, lean_object* v_path_6058_){
_start:
{
lean_object* v_res_6059_; 
v_res_6059_ = l_Lean_Server_References_removeIlean(v_self_6057_, v_path_6058_);
lean_dec_ref(v_path_6058_);
return v_res_6059_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_6060_, lean_object* v_k_6061_, lean_object* v_t_6062_, lean_object* v_h_6063_){
_start:
{
lean_object* v___x_6064_; 
v___x_6064_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_6061_, v_t_6062_);
return v___x_6064_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_6065_, lean_object* v_k_6066_, lean_object* v_t_6067_, lean_object* v_h_6068_){
_start:
{
lean_object* v_res_6069_; 
v_res_6069_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_6065_, v_k_6066_, v_t_6067_, v_h_6068_);
lean_dec(v_k_6066_);
return v_res_6069_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_6070_, lean_object* v_t_6071_, lean_object* v_hl_6072_){
_start:
{
lean_object* v___x_6073_; 
v___x_6073_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_6070_, v_t_6071_);
return v___x_6073_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_6074_, lean_object* v_t_6075_, lean_object* v_hl_6076_){
_start:
{
lean_object* v_res_6077_; 
v_res_6077_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_6074_, v_t_6075_, v_hl_6076_);
lean_dec_ref(v_path_6074_);
return v_res_6077_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_6078_, lean_object* v_t_6079_){
_start:
{
lean_object* v___x_6080_; 
v___x_6080_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_6078_, v_t_6079_);
return v___x_6080_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_6081_, lean_object* v_t_6082_){
_start:
{
lean_object* v_res_6083_; 
v_res_6083_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_6081_, v_t_6082_);
lean_dec(v_t_6082_);
return v_res_6083_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_6084_, lean_object* v_k_6085_){
_start:
{
if (lean_obj_tag(v_t_6084_) == 0)
{
lean_object* v_k_6086_; lean_object* v_v_6087_; lean_object* v_l_6088_; lean_object* v_r_6089_; uint8_t v___x_6090_; 
v_k_6086_ = lean_ctor_get(v_t_6084_, 1);
v_v_6087_ = lean_ctor_get(v_t_6084_, 2);
v_l_6088_ = lean_ctor_get(v_t_6084_, 3);
v_r_6089_ = lean_ctor_get(v_t_6084_, 4);
v___x_6090_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_6085_, v_k_6086_);
switch(v___x_6090_)
{
case 0:
{
v_t_6084_ = v_l_6088_;
goto _start;
}
case 1:
{
lean_object* v___x_6092_; 
lean_inc(v_v_6087_);
v___x_6092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6092_, 0, v_v_6087_);
return v___x_6092_;
}
default: 
{
v_t_6084_ = v_r_6089_;
goto _start;
}
}
}
else
{
lean_object* v___x_6094_; 
v___x_6094_ = lean_box(0);
return v___x_6094_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_6095_, lean_object* v_k_6096_){
_start:
{
lean_object* v_res_6097_; 
v_res_6097_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6095_, v_k_6096_);
lean_dec(v_k_6096_);
lean_dec(v_t_6095_);
return v_res_6097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_6098_, lean_object* v_name_6099_, lean_object* v_moduleUri_6100_, lean_object* v_version_6101_, lean_object* v_directImports_6102_, uint8_t v_isSetupFailure_6103_){
_start:
{
lean_object* v___x_6105_; lean_object* v___x_6106_; 
v___x_6105_ = lean_box(1);
v___x_6106_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_6102_);
if (lean_obj_tag(v___x_6106_) == 0)
{
lean_object* v_a_6107_; lean_object* v___x_6109_; uint8_t v_isShared_6110_; uint8_t v_isSharedCheck_6172_; 
v_a_6107_ = lean_ctor_get(v___x_6106_, 0);
v_isSharedCheck_6172_ = !lean_is_exclusive(v___x_6106_);
if (v_isSharedCheck_6172_ == 0)
{
v___x_6109_ = v___x_6106_;
v_isShared_6110_ = v_isSharedCheck_6172_;
goto v_resetjp_6108_;
}
else
{
lean_inc(v_a_6107_);
lean_dec(v___x_6106_);
v___x_6109_ = lean_box(0);
v_isShared_6110_ = v_isSharedCheck_6172_;
goto v_resetjp_6108_;
}
v_resetjp_6108_:
{
lean_object* v_ileans_6111_; lean_object* v_workers_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; 
v_ileans_6111_ = lean_ctor_get(v_self_6098_, 0);
v_workers_6112_ = lean_ctor_get(v_self_6098_, 1);
v___x_6113_ = lean_box(v_isSetupFailure_6103_);
v___x_6114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6114_, 0, v___x_6113_);
v___x_6115_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6112_, v_name_6099_);
if (lean_obj_tag(v___x_6115_) == 0)
{
lean_object* v___x_6117_; uint8_t v_isShared_6118_; uint8_t v_isSharedCheck_6127_; 
lean_inc(v_workers_6112_);
lean_inc(v_ileans_6111_);
v_isSharedCheck_6127_ = !lean_is_exclusive(v_self_6098_);
if (v_isSharedCheck_6127_ == 0)
{
lean_object* v_unused_6128_; lean_object* v_unused_6129_; 
v_unused_6128_ = lean_ctor_get(v_self_6098_, 1);
lean_dec(v_unused_6128_);
v_unused_6129_ = lean_ctor_get(v_self_6098_, 0);
lean_dec(v_unused_6129_);
v___x_6117_ = v_self_6098_;
v_isShared_6118_ = v_isSharedCheck_6127_;
goto v_resetjp_6116_;
}
else
{
lean_dec(v_self_6098_);
v___x_6117_ = lean_box(0);
v_isShared_6118_ = v_isSharedCheck_6127_;
goto v_resetjp_6116_;
}
v_resetjp_6116_:
{
lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6122_; 
v___x_6119_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6119_, 0, v_moduleUri_6100_);
lean_ctor_set(v___x_6119_, 1, v_version_6101_);
lean_ctor_set(v___x_6119_, 2, v_a_6107_);
lean_ctor_set(v___x_6119_, 3, v___x_6114_);
lean_ctor_set(v___x_6119_, 4, v___x_6105_);
lean_ctor_set(v___x_6119_, 5, v___x_6105_);
v___x_6120_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6099_, v___x_6119_, v_workers_6112_);
if (v_isShared_6118_ == 0)
{
lean_ctor_set(v___x_6117_, 1, v___x_6120_);
v___x_6122_ = v___x_6117_;
goto v_reusejp_6121_;
}
else
{
lean_object* v_reuseFailAlloc_6126_; 
v_reuseFailAlloc_6126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6126_, 0, v_ileans_6111_);
lean_ctor_set(v_reuseFailAlloc_6126_, 1, v___x_6120_);
v___x_6122_ = v_reuseFailAlloc_6126_;
goto v_reusejp_6121_;
}
v_reusejp_6121_:
{
lean_object* v___x_6124_; 
if (v_isShared_6110_ == 0)
{
lean_ctor_set(v___x_6109_, 0, v___x_6122_);
v___x_6124_ = v___x_6109_;
goto v_reusejp_6123_;
}
else
{
lean_object* v_reuseFailAlloc_6125_; 
v_reuseFailAlloc_6125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6125_, 0, v___x_6122_);
v___x_6124_ = v_reuseFailAlloc_6125_;
goto v_reusejp_6123_;
}
v_reusejp_6123_:
{
return v___x_6124_;
}
}
}
}
else
{
lean_object* v_val_6130_; lean_object* v_version_6131_; lean_object* v_refs_6132_; lean_object* v_decls_6133_; lean_object* v___x_6135_; uint8_t v_isShared_6136_; uint8_t v_isSharedCheck_6168_; 
v_val_6130_ = lean_ctor_get(v___x_6115_, 0);
lean_inc(v_val_6130_);
lean_dec_ref_known(v___x_6115_, 1);
v_version_6131_ = lean_ctor_get(v_val_6130_, 1);
v_refs_6132_ = lean_ctor_get(v_val_6130_, 4);
v_decls_6133_ = lean_ctor_get(v_val_6130_, 5);
v_isSharedCheck_6168_ = !lean_is_exclusive(v_val_6130_);
if (v_isSharedCheck_6168_ == 0)
{
lean_object* v_unused_6169_; lean_object* v_unused_6170_; lean_object* v_unused_6171_; 
v_unused_6169_ = lean_ctor_get(v_val_6130_, 3);
lean_dec(v_unused_6169_);
v_unused_6170_ = lean_ctor_get(v_val_6130_, 2);
lean_dec(v_unused_6170_);
v_unused_6171_ = lean_ctor_get(v_val_6130_, 0);
lean_dec(v_unused_6171_);
v___x_6135_ = v_val_6130_;
v_isShared_6136_ = v_isSharedCheck_6168_;
goto v_resetjp_6134_;
}
else
{
lean_inc(v_decls_6133_);
lean_inc(v_refs_6132_);
lean_inc(v_version_6131_);
lean_dec(v_val_6130_);
v___x_6135_ = lean_box(0);
v_isShared_6136_ = v_isSharedCheck_6168_;
goto v_resetjp_6134_;
}
v_resetjp_6134_:
{
uint8_t v___x_6137_; 
v___x_6137_ = lean_nat_dec_lt(v_version_6101_, v_version_6131_);
if (v___x_6137_ == 0)
{
lean_object* v___x_6139_; uint8_t v_isShared_6140_; uint8_t v_isSharedCheck_6162_; 
lean_inc(v_workers_6112_);
lean_inc(v_ileans_6111_);
v_isSharedCheck_6162_ = !lean_is_exclusive(v_self_6098_);
if (v_isSharedCheck_6162_ == 0)
{
lean_object* v_unused_6163_; lean_object* v_unused_6164_; 
v_unused_6163_ = lean_ctor_get(v_self_6098_, 1);
lean_dec(v_unused_6163_);
v_unused_6164_ = lean_ctor_get(v_self_6098_, 0);
lean_dec(v_unused_6164_);
v___x_6139_ = v_self_6098_;
v_isShared_6140_ = v_isSharedCheck_6162_;
goto v_resetjp_6138_;
}
else
{
lean_dec(v_self_6098_);
v___x_6139_ = lean_box(0);
v_isShared_6140_ = v_isSharedCheck_6162_;
goto v_resetjp_6138_;
}
v_resetjp_6138_:
{
uint8_t v___x_6141_; 
v___x_6141_ = lean_nat_dec_eq(v_version_6101_, v_version_6131_);
lean_dec(v_version_6131_);
if (v___x_6141_ == 0)
{
lean_object* v___x_6143_; 
lean_dec(v_decls_6133_);
lean_dec(v_refs_6132_);
if (v_isShared_6136_ == 0)
{
lean_ctor_set(v___x_6135_, 5, v___x_6105_);
lean_ctor_set(v___x_6135_, 4, v___x_6105_);
lean_ctor_set(v___x_6135_, 3, v___x_6114_);
lean_ctor_set(v___x_6135_, 2, v_a_6107_);
lean_ctor_set(v___x_6135_, 1, v_version_6101_);
lean_ctor_set(v___x_6135_, 0, v_moduleUri_6100_);
v___x_6143_ = v___x_6135_;
goto v_reusejp_6142_;
}
else
{
lean_object* v_reuseFailAlloc_6151_; 
v_reuseFailAlloc_6151_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6151_, 0, v_moduleUri_6100_);
lean_ctor_set(v_reuseFailAlloc_6151_, 1, v_version_6101_);
lean_ctor_set(v_reuseFailAlloc_6151_, 2, v_a_6107_);
lean_ctor_set(v_reuseFailAlloc_6151_, 3, v___x_6114_);
lean_ctor_set(v_reuseFailAlloc_6151_, 4, v___x_6105_);
lean_ctor_set(v_reuseFailAlloc_6151_, 5, v___x_6105_);
v___x_6143_ = v_reuseFailAlloc_6151_;
goto v_reusejp_6142_;
}
v_reusejp_6142_:
{
lean_object* v___x_6144_; lean_object* v___x_6146_; 
v___x_6144_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6099_, v___x_6143_, v_workers_6112_);
if (v_isShared_6140_ == 0)
{
lean_ctor_set(v___x_6139_, 1, v___x_6144_);
v___x_6146_ = v___x_6139_;
goto v_reusejp_6145_;
}
else
{
lean_object* v_reuseFailAlloc_6150_; 
v_reuseFailAlloc_6150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6150_, 0, v_ileans_6111_);
lean_ctor_set(v_reuseFailAlloc_6150_, 1, v___x_6144_);
v___x_6146_ = v_reuseFailAlloc_6150_;
goto v_reusejp_6145_;
}
v_reusejp_6145_:
{
lean_object* v___x_6148_; 
if (v_isShared_6110_ == 0)
{
lean_ctor_set(v___x_6109_, 0, v___x_6146_);
v___x_6148_ = v___x_6109_;
goto v_reusejp_6147_;
}
else
{
lean_object* v_reuseFailAlloc_6149_; 
v_reuseFailAlloc_6149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6149_, 0, v___x_6146_);
v___x_6148_ = v_reuseFailAlloc_6149_;
goto v_reusejp_6147_;
}
v_reusejp_6147_:
{
return v___x_6148_;
}
}
}
}
else
{
lean_object* v___x_6153_; 
if (v_isShared_6136_ == 0)
{
lean_ctor_set(v___x_6135_, 3, v___x_6114_);
lean_ctor_set(v___x_6135_, 2, v_a_6107_);
lean_ctor_set(v___x_6135_, 1, v_version_6101_);
lean_ctor_set(v___x_6135_, 0, v_moduleUri_6100_);
v___x_6153_ = v___x_6135_;
goto v_reusejp_6152_;
}
else
{
lean_object* v_reuseFailAlloc_6161_; 
v_reuseFailAlloc_6161_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6161_, 0, v_moduleUri_6100_);
lean_ctor_set(v_reuseFailAlloc_6161_, 1, v_version_6101_);
lean_ctor_set(v_reuseFailAlloc_6161_, 2, v_a_6107_);
lean_ctor_set(v_reuseFailAlloc_6161_, 3, v___x_6114_);
lean_ctor_set(v_reuseFailAlloc_6161_, 4, v_refs_6132_);
lean_ctor_set(v_reuseFailAlloc_6161_, 5, v_decls_6133_);
v___x_6153_ = v_reuseFailAlloc_6161_;
goto v_reusejp_6152_;
}
v_reusejp_6152_:
{
lean_object* v___x_6154_; lean_object* v___x_6156_; 
v___x_6154_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6099_, v___x_6153_, v_workers_6112_);
if (v_isShared_6140_ == 0)
{
lean_ctor_set(v___x_6139_, 1, v___x_6154_);
v___x_6156_ = v___x_6139_;
goto v_reusejp_6155_;
}
else
{
lean_object* v_reuseFailAlloc_6160_; 
v_reuseFailAlloc_6160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6160_, 0, v_ileans_6111_);
lean_ctor_set(v_reuseFailAlloc_6160_, 1, v___x_6154_);
v___x_6156_ = v_reuseFailAlloc_6160_;
goto v_reusejp_6155_;
}
v_reusejp_6155_:
{
lean_object* v___x_6158_; 
if (v_isShared_6110_ == 0)
{
lean_ctor_set(v___x_6109_, 0, v___x_6156_);
v___x_6158_ = v___x_6109_;
goto v_reusejp_6157_;
}
else
{
lean_object* v_reuseFailAlloc_6159_; 
v_reuseFailAlloc_6159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6159_, 0, v___x_6156_);
v___x_6158_ = v_reuseFailAlloc_6159_;
goto v_reusejp_6157_;
}
v_reusejp_6157_:
{
return v___x_6158_;
}
}
}
}
}
}
else
{
lean_object* v___x_6166_; 
lean_del_object(v___x_6135_);
lean_dec(v_decls_6133_);
lean_dec(v_refs_6132_);
lean_dec(v_version_6131_);
lean_dec_ref_known(v___x_6114_, 1);
lean_dec(v_a_6107_);
lean_dec(v_version_6101_);
lean_dec_ref(v_moduleUri_6100_);
lean_dec(v_name_6099_);
if (v_isShared_6110_ == 0)
{
lean_ctor_set(v___x_6109_, 0, v_self_6098_);
v___x_6166_ = v___x_6109_;
goto v_reusejp_6165_;
}
else
{
lean_object* v_reuseFailAlloc_6167_; 
v_reuseFailAlloc_6167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6167_, 0, v_self_6098_);
v___x_6166_ = v_reuseFailAlloc_6167_;
goto v_reusejp_6165_;
}
v_reusejp_6165_:
{
return v___x_6166_;
}
}
}
}
}
}
else
{
lean_object* v_a_6173_; lean_object* v___x_6175_; uint8_t v_isShared_6176_; uint8_t v_isSharedCheck_6180_; 
lean_dec(v_version_6101_);
lean_dec_ref(v_moduleUri_6100_);
lean_dec(v_name_6099_);
lean_dec_ref(v_self_6098_);
v_a_6173_ = lean_ctor_get(v___x_6106_, 0);
v_isSharedCheck_6180_ = !lean_is_exclusive(v___x_6106_);
if (v_isSharedCheck_6180_ == 0)
{
v___x_6175_ = v___x_6106_;
v_isShared_6176_ = v_isSharedCheck_6180_;
goto v_resetjp_6174_;
}
else
{
lean_inc(v_a_6173_);
lean_dec(v___x_6106_);
v___x_6175_ = lean_box(0);
v_isShared_6176_ = v_isSharedCheck_6180_;
goto v_resetjp_6174_;
}
v_resetjp_6174_:
{
lean_object* v___x_6178_; 
if (v_isShared_6176_ == 0)
{
v___x_6178_ = v___x_6175_;
goto v_reusejp_6177_;
}
else
{
lean_object* v_reuseFailAlloc_6179_; 
v_reuseFailAlloc_6179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6179_, 0, v_a_6173_);
v___x_6178_ = v_reuseFailAlloc_6179_;
goto v_reusejp_6177_;
}
v_reusejp_6177_:
{
return v___x_6178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_6181_, lean_object* v_name_6182_, lean_object* v_moduleUri_6183_, lean_object* v_version_6184_, lean_object* v_directImports_6185_, lean_object* v_isSetupFailure_6186_, lean_object* v_a_6187_){
_start:
{
uint8_t v_isSetupFailure_boxed_6188_; lean_object* v_res_6189_; 
v_isSetupFailure_boxed_6188_ = lean_unbox(v_isSetupFailure_6186_);
v_res_6189_ = l_Lean_Server_References_updateWorkerSetupInfo(v_self_6181_, v_name_6182_, v_moduleUri_6183_, v_version_6184_, v_directImports_6185_, v_isSetupFailure_boxed_6188_);
lean_dec_ref(v_directImports_6185_);
return v_res_6189_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_6190_, lean_object* v_t_6191_, lean_object* v_k_6192_){
_start:
{
lean_object* v___x_6193_; 
v___x_6193_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_6191_, v_k_6192_);
return v___x_6193_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_6194_, lean_object* v_t_6195_, lean_object* v_k_6196_){
_start:
{
lean_object* v_res_6197_; 
v_res_6197_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_6194_, v_t_6195_, v_k_6196_);
lean_dec(v_k_6196_);
lean_dec(v_t_6195_);
return v_res_6197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_6198_, lean_object* v_____s_6199_){
_start:
{
lean_object* v_fst_6200_; lean_object* v_snd_6201_; lean_object* v_r_6202_; lean_object* v___x_6203_; 
v_fst_6200_ = lean_ctor_get(v_x_6198_, 0);
lean_inc(v_fst_6200_);
v_snd_6201_ = lean_ctor_get(v_x_6198_, 1);
lean_inc(v_snd_6201_);
lean_dec_ref(v_x_6198_);
v_r_6202_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_6200_, v_snd_6201_, v_____s_6199_);
v___x_6203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6203_, 0, v_r_6202_);
return v___x_6203_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_6204_, lean_object* v_k_6205_, lean_object* v_fallback_6206_){
_start:
{
if (lean_obj_tag(v_t_6204_) == 0)
{
lean_object* v_k_6207_; lean_object* v_v_6208_; lean_object* v_l_6209_; lean_object* v_r_6210_; uint8_t v___x_6211_; 
v_k_6207_ = lean_ctor_get(v_t_6204_, 1);
v_v_6208_ = lean_ctor_get(v_t_6204_, 2);
v_l_6209_ = lean_ctor_get(v_t_6204_, 3);
v_r_6210_ = lean_ctor_get(v_t_6204_, 4);
v___x_6211_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6205_, v_k_6207_);
switch(v___x_6211_)
{
case 0:
{
v_t_6204_ = v_l_6209_;
goto _start;
}
case 1:
{
lean_inc(v_v_6208_);
return v_v_6208_;
}
default: 
{
v_t_6204_ = v_r_6210_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_6206_);
return v_fallback_6206_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_6214_, lean_object* v_k_6215_, lean_object* v_fallback_6216_){
_start:
{
lean_object* v_res_6217_; 
v_res_6217_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6214_, v_k_6215_, v_fallback_6216_);
lean_dec(v_fallback_6216_);
lean_dec_ref(v_k_6215_);
lean_dec(v_t_6214_);
return v_res_6217_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_6218_, lean_object* v_x_6219_){
_start:
{
if (lean_obj_tag(v_x_6219_) == 0)
{
lean_object* v_k_6220_; lean_object* v_v_6221_; lean_object* v_l_6222_; lean_object* v_r_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; 
v_k_6220_ = lean_ctor_get(v_x_6219_, 1);
lean_inc(v_k_6220_);
v_v_6221_ = lean_ctor_get(v_x_6219_, 2);
lean_inc(v_v_6221_);
v_l_6222_ = lean_ctor_get(v_x_6219_, 3);
lean_inc(v_l_6222_);
v_r_6223_ = lean_ctor_get(v_x_6219_, 4);
lean_inc(v_r_6223_);
lean_dec_ref_known(v_x_6219_, 5);
v___x_6224_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6218_, v_l_6222_);
v___x_6225_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_6226_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_6224_, v_k_6220_, v___x_6225_);
v___x_6227_ = l_Lean_Lsp_RefInfo_merge(v___x_6226_, v_v_6221_);
v___x_6228_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_6220_, v___x_6227_, v___x_6224_);
v_init_6218_ = v___x_6228_;
v_x_6219_ = v_r_6223_;
goto _start;
}
else
{
return v_init_6218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_6231_, lean_object* v_name_6232_, lean_object* v_moduleUri_6233_, lean_object* v_version_6234_, lean_object* v_refs_6235_, lean_object* v_decls_6236_){
_start:
{
lean_object* v_ileans_6238_; lean_object* v_workers_6239_; lean_object* v___x_6240_; 
v_ileans_6238_ = lean_ctor_get(v_self_6231_, 0);
v_workers_6239_ = lean_ctor_get(v_self_6231_, 1);
v___x_6240_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6239_, v_name_6232_);
if (lean_obj_tag(v___x_6240_) == 0)
{
lean_object* v___x_6242_; uint8_t v_isShared_6243_; uint8_t v_isSharedCheck_6252_; 
lean_inc(v_workers_6239_);
lean_inc(v_ileans_6238_);
v_isSharedCheck_6252_ = !lean_is_exclusive(v_self_6231_);
if (v_isSharedCheck_6252_ == 0)
{
lean_object* v_unused_6253_; lean_object* v_unused_6254_; 
v_unused_6253_ = lean_ctor_get(v_self_6231_, 1);
lean_dec(v_unused_6253_);
v_unused_6254_ = lean_ctor_get(v_self_6231_, 0);
lean_dec(v_unused_6254_);
v___x_6242_ = v_self_6231_;
v_isShared_6243_ = v_isSharedCheck_6252_;
goto v_resetjp_6241_;
}
else
{
lean_dec(v_self_6231_);
v___x_6242_ = lean_box(0);
v_isShared_6243_ = v_isSharedCheck_6252_;
goto v_resetjp_6241_;
}
v_resetjp_6241_:
{
lean_object* v___x_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; lean_object* v___x_6249_; 
v___x_6244_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6245_ = lean_box(0);
v___x_6246_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6246_, 0, v_moduleUri_6233_);
lean_ctor_set(v___x_6246_, 1, v_version_6234_);
lean_ctor_set(v___x_6246_, 2, v___x_6244_);
lean_ctor_set(v___x_6246_, 3, v___x_6245_);
lean_ctor_set(v___x_6246_, 4, v_refs_6235_);
lean_ctor_set(v___x_6246_, 5, v_decls_6236_);
v___x_6247_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6232_, v___x_6246_, v_workers_6239_);
if (v_isShared_6243_ == 0)
{
lean_ctor_set(v___x_6242_, 1, v___x_6247_);
v___x_6249_ = v___x_6242_;
goto v_reusejp_6248_;
}
else
{
lean_object* v_reuseFailAlloc_6251_; 
v_reuseFailAlloc_6251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6251_, 0, v_ileans_6238_);
lean_ctor_set(v_reuseFailAlloc_6251_, 1, v___x_6247_);
v___x_6249_ = v_reuseFailAlloc_6251_;
goto v_reusejp_6248_;
}
v_reusejp_6248_:
{
lean_object* v___x_6250_; 
v___x_6250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6250_, 0, v___x_6249_);
return v___x_6250_;
}
}
}
else
{
lean_object* v_val_6255_; lean_object* v___x_6257_; uint8_t v_isShared_6258_; uint8_t v_isSharedCheck_6303_; 
v_val_6255_ = lean_ctor_get(v___x_6240_, 0);
v_isSharedCheck_6303_ = !lean_is_exclusive(v___x_6240_);
if (v_isSharedCheck_6303_ == 0)
{
v___x_6257_ = v___x_6240_;
v_isShared_6258_ = v_isSharedCheck_6303_;
goto v_resetjp_6256_;
}
else
{
lean_inc(v_val_6255_);
lean_dec(v___x_6240_);
v___x_6257_ = lean_box(0);
v_isShared_6258_ = v_isSharedCheck_6303_;
goto v_resetjp_6256_;
}
v_resetjp_6256_:
{
lean_object* v_version_6259_; lean_object* v_directImports_6260_; lean_object* v_isSetupFailure_x3f_6261_; lean_object* v_refs_6262_; lean_object* v_decls_6263_; lean_object* v___x_6265_; uint8_t v_isShared_6266_; uint8_t v_isSharedCheck_6301_; 
v_version_6259_ = lean_ctor_get(v_val_6255_, 1);
v_directImports_6260_ = lean_ctor_get(v_val_6255_, 2);
v_isSetupFailure_x3f_6261_ = lean_ctor_get(v_val_6255_, 3);
v_refs_6262_ = lean_ctor_get(v_val_6255_, 4);
v_decls_6263_ = lean_ctor_get(v_val_6255_, 5);
v_isSharedCheck_6301_ = !lean_is_exclusive(v_val_6255_);
if (v_isSharedCheck_6301_ == 0)
{
lean_object* v_unused_6302_; 
v_unused_6302_ = lean_ctor_get(v_val_6255_, 0);
lean_dec(v_unused_6302_);
v___x_6265_ = v_val_6255_;
v_isShared_6266_ = v_isSharedCheck_6301_;
goto v_resetjp_6264_;
}
else
{
lean_inc(v_decls_6263_);
lean_inc(v_refs_6262_);
lean_inc(v_isSetupFailure_x3f_6261_);
lean_inc(v_directImports_6260_);
lean_inc(v_version_6259_);
lean_dec(v_val_6255_);
v___x_6265_ = lean_box(0);
v_isShared_6266_ = v_isSharedCheck_6301_;
goto v_resetjp_6264_;
}
v_resetjp_6264_:
{
uint8_t v___x_6267_; 
v___x_6267_ = lean_nat_dec_lt(v_version_6234_, v_version_6259_);
if (v___x_6267_ == 0)
{
lean_object* v___x_6269_; uint8_t v_isShared_6270_; uint8_t v_isSharedCheck_6295_; 
lean_inc(v_workers_6239_);
lean_inc(v_ileans_6238_);
v_isSharedCheck_6295_ = !lean_is_exclusive(v_self_6231_);
if (v_isSharedCheck_6295_ == 0)
{
lean_object* v_unused_6296_; lean_object* v_unused_6297_; 
v_unused_6296_ = lean_ctor_get(v_self_6231_, 1);
lean_dec(v_unused_6296_);
v_unused_6297_ = lean_ctor_get(v_self_6231_, 0);
lean_dec(v_unused_6297_);
v___x_6269_ = v_self_6231_;
v_isShared_6270_ = v_isSharedCheck_6295_;
goto v_resetjp_6268_;
}
else
{
lean_dec(v_self_6231_);
v___x_6269_ = lean_box(0);
v_isShared_6270_ = v_isSharedCheck_6295_;
goto v_resetjp_6268_;
}
v_resetjp_6268_:
{
uint8_t v___x_6271_; 
v___x_6271_ = lean_nat_dec_eq(v_version_6234_, v_version_6259_);
lean_dec(v_version_6259_);
if (v___x_6271_ == 0)
{
lean_object* v___x_6273_; 
lean_dec(v_decls_6263_);
lean_dec(v_refs_6262_);
if (v_isShared_6266_ == 0)
{
lean_ctor_set(v___x_6265_, 5, v_decls_6236_);
lean_ctor_set(v___x_6265_, 4, v_refs_6235_);
lean_ctor_set(v___x_6265_, 1, v_version_6234_);
lean_ctor_set(v___x_6265_, 0, v_moduleUri_6233_);
v___x_6273_ = v___x_6265_;
goto v_reusejp_6272_;
}
else
{
lean_object* v_reuseFailAlloc_6281_; 
v_reuseFailAlloc_6281_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6281_, 0, v_moduleUri_6233_);
lean_ctor_set(v_reuseFailAlloc_6281_, 1, v_version_6234_);
lean_ctor_set(v_reuseFailAlloc_6281_, 2, v_directImports_6260_);
lean_ctor_set(v_reuseFailAlloc_6281_, 3, v_isSetupFailure_x3f_6261_);
lean_ctor_set(v_reuseFailAlloc_6281_, 4, v_refs_6235_);
lean_ctor_set(v_reuseFailAlloc_6281_, 5, v_decls_6236_);
v___x_6273_ = v_reuseFailAlloc_6281_;
goto v_reusejp_6272_;
}
v_reusejp_6272_:
{
lean_object* v___x_6274_; lean_object* v___x_6276_; 
v___x_6274_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6232_, v___x_6273_, v_workers_6239_);
if (v_isShared_6270_ == 0)
{
lean_ctor_set(v___x_6269_, 1, v___x_6274_);
v___x_6276_ = v___x_6269_;
goto v_reusejp_6275_;
}
else
{
lean_object* v_reuseFailAlloc_6280_; 
v_reuseFailAlloc_6280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6280_, 0, v_ileans_6238_);
lean_ctor_set(v_reuseFailAlloc_6280_, 1, v___x_6274_);
v___x_6276_ = v_reuseFailAlloc_6280_;
goto v_reusejp_6275_;
}
v_reusejp_6275_:
{
lean_object* v___x_6278_; 
if (v_isShared_6258_ == 0)
{
lean_ctor_set_tag(v___x_6257_, 0);
lean_ctor_set(v___x_6257_, 0, v___x_6276_);
v___x_6278_ = v___x_6257_;
goto v_reusejp_6277_;
}
else
{
lean_object* v_reuseFailAlloc_6279_; 
v_reuseFailAlloc_6279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6279_, 0, v___x_6276_);
v___x_6278_ = v_reuseFailAlloc_6279_;
goto v_reusejp_6277_;
}
v_reusejp_6277_:
{
return v___x_6278_;
}
}
}
}
else
{
lean_object* v___f_6282_; lean_object* v_mergedRefs_6283_; lean_object* v_mergedDecls_6284_; lean_object* v___x_6286_; 
v___f_6282_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_6283_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_6262_, v_refs_6235_);
v_mergedDecls_6284_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_6236_, v_decls_6263_, v___f_6282_);
lean_dec(v_decls_6236_);
if (v_isShared_6266_ == 0)
{
lean_ctor_set(v___x_6265_, 5, v_mergedDecls_6284_);
lean_ctor_set(v___x_6265_, 4, v_mergedRefs_6283_);
lean_ctor_set(v___x_6265_, 1, v_version_6234_);
lean_ctor_set(v___x_6265_, 0, v_moduleUri_6233_);
v___x_6286_ = v___x_6265_;
goto v_reusejp_6285_;
}
else
{
lean_object* v_reuseFailAlloc_6294_; 
v_reuseFailAlloc_6294_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6294_, 0, v_moduleUri_6233_);
lean_ctor_set(v_reuseFailAlloc_6294_, 1, v_version_6234_);
lean_ctor_set(v_reuseFailAlloc_6294_, 2, v_directImports_6260_);
lean_ctor_set(v_reuseFailAlloc_6294_, 3, v_isSetupFailure_x3f_6261_);
lean_ctor_set(v_reuseFailAlloc_6294_, 4, v_mergedRefs_6283_);
lean_ctor_set(v_reuseFailAlloc_6294_, 5, v_mergedDecls_6284_);
v___x_6286_ = v_reuseFailAlloc_6294_;
goto v_reusejp_6285_;
}
v_reusejp_6285_:
{
lean_object* v___x_6287_; lean_object* v___x_6289_; 
v___x_6287_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6232_, v___x_6286_, v_workers_6239_);
if (v_isShared_6270_ == 0)
{
lean_ctor_set(v___x_6269_, 1, v___x_6287_);
v___x_6289_ = v___x_6269_;
goto v_reusejp_6288_;
}
else
{
lean_object* v_reuseFailAlloc_6293_; 
v_reuseFailAlloc_6293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6293_, 0, v_ileans_6238_);
lean_ctor_set(v_reuseFailAlloc_6293_, 1, v___x_6287_);
v___x_6289_ = v_reuseFailAlloc_6293_;
goto v_reusejp_6288_;
}
v_reusejp_6288_:
{
lean_object* v___x_6291_; 
if (v_isShared_6258_ == 0)
{
lean_ctor_set_tag(v___x_6257_, 0);
lean_ctor_set(v___x_6257_, 0, v___x_6289_);
v___x_6291_ = v___x_6257_;
goto v_reusejp_6290_;
}
else
{
lean_object* v_reuseFailAlloc_6292_; 
v_reuseFailAlloc_6292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6292_, 0, v___x_6289_);
v___x_6291_ = v_reuseFailAlloc_6292_;
goto v_reusejp_6290_;
}
v_reusejp_6290_:
{
return v___x_6291_;
}
}
}
}
}
}
else
{
lean_object* v___x_6299_; 
lean_del_object(v___x_6265_);
lean_dec(v_decls_6263_);
lean_dec(v_refs_6262_);
lean_dec(v_isSetupFailure_x3f_6261_);
lean_dec_ref(v_directImports_6260_);
lean_dec(v_version_6259_);
lean_dec(v_decls_6236_);
lean_dec(v_refs_6235_);
lean_dec(v_version_6234_);
lean_dec_ref(v_moduleUri_6233_);
lean_dec(v_name_6232_);
if (v_isShared_6258_ == 0)
{
lean_ctor_set_tag(v___x_6257_, 0);
lean_ctor_set(v___x_6257_, 0, v_self_6231_);
v___x_6299_ = v___x_6257_;
goto v_reusejp_6298_;
}
else
{
lean_object* v_reuseFailAlloc_6300_; 
v_reuseFailAlloc_6300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6300_, 0, v_self_6231_);
v___x_6299_ = v_reuseFailAlloc_6300_;
goto v_reusejp_6298_;
}
v_reusejp_6298_:
{
return v___x_6299_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_6304_, lean_object* v_name_6305_, lean_object* v_moduleUri_6306_, lean_object* v_version_6307_, lean_object* v_refs_6308_, lean_object* v_decls_6309_, lean_object* v_a_6310_){
_start:
{
lean_object* v_res_6311_; 
v_res_6311_ = l_Lean_Server_References_updateWorkerRefs(v_self_6304_, v_name_6305_, v_moduleUri_6306_, v_version_6307_, v_refs_6308_, v_decls_6309_);
return v_res_6311_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_6312_, lean_object* v_t_6313_, lean_object* v_k_6314_, lean_object* v_fallback_6315_){
_start:
{
lean_object* v___x_6316_; 
v___x_6316_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_6313_, v_k_6314_, v_fallback_6315_);
return v___x_6316_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_6317_, lean_object* v_t_6318_, lean_object* v_k_6319_, lean_object* v_fallback_6320_){
_start:
{
lean_object* v_res_6321_; 
v_res_6321_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_6317_, v_t_6318_, v_k_6319_, v_fallback_6320_);
lean_dec(v_fallback_6320_);
lean_dec_ref(v_k_6319_);
lean_dec(v_t_6318_);
return v_res_6321_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_6322_, lean_object* v_t_6323_){
_start:
{
lean_object* v___x_6324_; 
v___x_6324_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_6322_, v_t_6323_);
return v___x_6324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_6325_, lean_object* v_name_6326_, lean_object* v_moduleUri_6327_, lean_object* v_version_6328_, lean_object* v_refs_6329_, lean_object* v_decls_6330_){
_start:
{
lean_object* v_ileans_6332_; lean_object* v_workers_6333_; lean_object* v___x_6334_; 
v_ileans_6332_ = lean_ctor_get(v_self_6325_, 0);
v_workers_6333_ = lean_ctor_get(v_self_6325_, 1);
v___x_6334_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6333_, v_name_6326_);
if (lean_obj_tag(v___x_6334_) == 0)
{
lean_object* v___x_6336_; uint8_t v_isShared_6337_; uint8_t v_isSharedCheck_6346_; 
lean_inc(v_workers_6333_);
lean_inc(v_ileans_6332_);
v_isSharedCheck_6346_ = !lean_is_exclusive(v_self_6325_);
if (v_isSharedCheck_6346_ == 0)
{
lean_object* v_unused_6347_; lean_object* v_unused_6348_; 
v_unused_6347_ = lean_ctor_get(v_self_6325_, 1);
lean_dec(v_unused_6347_);
v_unused_6348_ = lean_ctor_get(v_self_6325_, 0);
lean_dec(v_unused_6348_);
v___x_6336_ = v_self_6325_;
v_isShared_6337_ = v_isSharedCheck_6346_;
goto v_resetjp_6335_;
}
else
{
lean_dec(v_self_6325_);
v___x_6336_ = lean_box(0);
v_isShared_6337_ = v_isSharedCheck_6346_;
goto v_resetjp_6335_;
}
v_resetjp_6335_:
{
lean_object* v___x_6338_; lean_object* v___x_6339_; lean_object* v___x_6340_; lean_object* v___x_6341_; lean_object* v___x_6343_; 
v___x_6338_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_6339_ = lean_box(0);
v___x_6340_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_6340_, 0, v_moduleUri_6327_);
lean_ctor_set(v___x_6340_, 1, v_version_6328_);
lean_ctor_set(v___x_6340_, 2, v___x_6338_);
lean_ctor_set(v___x_6340_, 3, v___x_6339_);
lean_ctor_set(v___x_6340_, 4, v_refs_6329_);
lean_ctor_set(v___x_6340_, 5, v_decls_6330_);
v___x_6341_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6326_, v___x_6340_, v_workers_6333_);
if (v_isShared_6337_ == 0)
{
lean_ctor_set(v___x_6336_, 1, v___x_6341_);
v___x_6343_ = v___x_6336_;
goto v_reusejp_6342_;
}
else
{
lean_object* v_reuseFailAlloc_6345_; 
v_reuseFailAlloc_6345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6345_, 0, v_ileans_6332_);
lean_ctor_set(v_reuseFailAlloc_6345_, 1, v___x_6341_);
v___x_6343_ = v_reuseFailAlloc_6345_;
goto v_reusejp_6342_;
}
v_reusejp_6342_:
{
lean_object* v___x_6344_; 
v___x_6344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6344_, 0, v___x_6343_);
return v___x_6344_;
}
}
}
else
{
lean_object* v_val_6349_; lean_object* v___x_6351_; uint8_t v_isShared_6352_; uint8_t v_isSharedCheck_6383_; 
v_val_6349_ = lean_ctor_get(v___x_6334_, 0);
v_isSharedCheck_6383_ = !lean_is_exclusive(v___x_6334_);
if (v_isSharedCheck_6383_ == 0)
{
v___x_6351_ = v___x_6334_;
v_isShared_6352_ = v_isSharedCheck_6383_;
goto v_resetjp_6350_;
}
else
{
lean_inc(v_val_6349_);
lean_dec(v___x_6334_);
v___x_6351_ = lean_box(0);
v_isShared_6352_ = v_isSharedCheck_6383_;
goto v_resetjp_6350_;
}
v_resetjp_6350_:
{
lean_object* v_version_6353_; lean_object* v_directImports_6354_; lean_object* v_isSetupFailure_x3f_6355_; lean_object* v___x_6357_; uint8_t v_isShared_6358_; uint8_t v_isSharedCheck_6379_; 
v_version_6353_ = lean_ctor_get(v_val_6349_, 1);
v_directImports_6354_ = lean_ctor_get(v_val_6349_, 2);
v_isSetupFailure_x3f_6355_ = lean_ctor_get(v_val_6349_, 3);
v_isSharedCheck_6379_ = !lean_is_exclusive(v_val_6349_);
if (v_isSharedCheck_6379_ == 0)
{
lean_object* v_unused_6380_; lean_object* v_unused_6381_; lean_object* v_unused_6382_; 
v_unused_6380_ = lean_ctor_get(v_val_6349_, 5);
lean_dec(v_unused_6380_);
v_unused_6381_ = lean_ctor_get(v_val_6349_, 4);
lean_dec(v_unused_6381_);
v_unused_6382_ = lean_ctor_get(v_val_6349_, 0);
lean_dec(v_unused_6382_);
v___x_6357_ = v_val_6349_;
v_isShared_6358_ = v_isSharedCheck_6379_;
goto v_resetjp_6356_;
}
else
{
lean_inc(v_isSetupFailure_x3f_6355_);
lean_inc(v_directImports_6354_);
lean_inc(v_version_6353_);
lean_dec(v_val_6349_);
v___x_6357_ = lean_box(0);
v_isShared_6358_ = v_isSharedCheck_6379_;
goto v_resetjp_6356_;
}
v_resetjp_6356_:
{
uint8_t v___x_6359_; 
v___x_6359_ = lean_nat_dec_lt(v_version_6328_, v_version_6353_);
lean_dec(v_version_6353_);
if (v___x_6359_ == 0)
{
lean_object* v___x_6361_; uint8_t v_isShared_6362_; uint8_t v_isSharedCheck_6373_; 
lean_inc(v_workers_6333_);
lean_inc(v_ileans_6332_);
v_isSharedCheck_6373_ = !lean_is_exclusive(v_self_6325_);
if (v_isSharedCheck_6373_ == 0)
{
lean_object* v_unused_6374_; lean_object* v_unused_6375_; 
v_unused_6374_ = lean_ctor_get(v_self_6325_, 1);
lean_dec(v_unused_6374_);
v_unused_6375_ = lean_ctor_get(v_self_6325_, 0);
lean_dec(v_unused_6375_);
v___x_6361_ = v_self_6325_;
v_isShared_6362_ = v_isSharedCheck_6373_;
goto v_resetjp_6360_;
}
else
{
lean_dec(v_self_6325_);
v___x_6361_ = lean_box(0);
v_isShared_6362_ = v_isSharedCheck_6373_;
goto v_resetjp_6360_;
}
v_resetjp_6360_:
{
lean_object* v___x_6364_; 
if (v_isShared_6358_ == 0)
{
lean_ctor_set(v___x_6357_, 5, v_decls_6330_);
lean_ctor_set(v___x_6357_, 4, v_refs_6329_);
lean_ctor_set(v___x_6357_, 1, v_version_6328_);
lean_ctor_set(v___x_6357_, 0, v_moduleUri_6327_);
v___x_6364_ = v___x_6357_;
goto v_reusejp_6363_;
}
else
{
lean_object* v_reuseFailAlloc_6372_; 
v_reuseFailAlloc_6372_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6372_, 0, v_moduleUri_6327_);
lean_ctor_set(v_reuseFailAlloc_6372_, 1, v_version_6328_);
lean_ctor_set(v_reuseFailAlloc_6372_, 2, v_directImports_6354_);
lean_ctor_set(v_reuseFailAlloc_6372_, 3, v_isSetupFailure_x3f_6355_);
lean_ctor_set(v_reuseFailAlloc_6372_, 4, v_refs_6329_);
lean_ctor_set(v_reuseFailAlloc_6372_, 5, v_decls_6330_);
v___x_6364_ = v_reuseFailAlloc_6372_;
goto v_reusejp_6363_;
}
v_reusejp_6363_:
{
lean_object* v___x_6365_; lean_object* v___x_6367_; 
v___x_6365_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_6326_, v___x_6364_, v_workers_6333_);
if (v_isShared_6362_ == 0)
{
lean_ctor_set(v___x_6361_, 1, v___x_6365_);
v___x_6367_ = v___x_6361_;
goto v_reusejp_6366_;
}
else
{
lean_object* v_reuseFailAlloc_6371_; 
v_reuseFailAlloc_6371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6371_, 0, v_ileans_6332_);
lean_ctor_set(v_reuseFailAlloc_6371_, 1, v___x_6365_);
v___x_6367_ = v_reuseFailAlloc_6371_;
goto v_reusejp_6366_;
}
v_reusejp_6366_:
{
lean_object* v___x_6369_; 
if (v_isShared_6352_ == 0)
{
lean_ctor_set_tag(v___x_6351_, 0);
lean_ctor_set(v___x_6351_, 0, v___x_6367_);
v___x_6369_ = v___x_6351_;
goto v_reusejp_6368_;
}
else
{
lean_object* v_reuseFailAlloc_6370_; 
v_reuseFailAlloc_6370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6370_, 0, v___x_6367_);
v___x_6369_ = v_reuseFailAlloc_6370_;
goto v_reusejp_6368_;
}
v_reusejp_6368_:
{
return v___x_6369_;
}
}
}
}
}
else
{
lean_object* v___x_6377_; 
lean_del_object(v___x_6357_);
lean_dec(v_isSetupFailure_x3f_6355_);
lean_dec_ref(v_directImports_6354_);
lean_dec(v_decls_6330_);
lean_dec(v_refs_6329_);
lean_dec(v_version_6328_);
lean_dec_ref(v_moduleUri_6327_);
lean_dec(v_name_6326_);
if (v_isShared_6352_ == 0)
{
lean_ctor_set_tag(v___x_6351_, 0);
lean_ctor_set(v___x_6351_, 0, v_self_6325_);
v___x_6377_ = v___x_6351_;
goto v_reusejp_6376_;
}
else
{
lean_object* v_reuseFailAlloc_6378_; 
v_reuseFailAlloc_6378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6378_, 0, v_self_6325_);
v___x_6377_ = v_reuseFailAlloc_6378_;
goto v_reusejp_6376_;
}
v_reusejp_6376_:
{
return v___x_6377_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_6384_, lean_object* v_name_6385_, lean_object* v_moduleUri_6386_, lean_object* v_version_6387_, lean_object* v_refs_6388_, lean_object* v_decls_6389_, lean_object* v_a_6390_){
_start:
{
lean_object* v_res_6391_; 
v_res_6391_ = l_Lean_Server_References_finalizeWorkerRefs(v_self_6384_, v_name_6385_, v_moduleUri_6386_, v_version_6387_, v_refs_6388_, v_decls_6389_);
return v_res_6391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_6392_, lean_object* v_name_6393_){
_start:
{
lean_object* v_ileans_6394_; lean_object* v_workers_6395_; lean_object* v___x_6397_; uint8_t v_isShared_6398_; uint8_t v_isSharedCheck_6403_; 
v_ileans_6394_ = lean_ctor_get(v_self_6392_, 0);
v_workers_6395_ = lean_ctor_get(v_self_6392_, 1);
v_isSharedCheck_6403_ = !lean_is_exclusive(v_self_6392_);
if (v_isSharedCheck_6403_ == 0)
{
v___x_6397_ = v_self_6392_;
v_isShared_6398_ = v_isSharedCheck_6403_;
goto v_resetjp_6396_;
}
else
{
lean_inc(v_workers_6395_);
lean_inc(v_ileans_6394_);
lean_dec(v_self_6392_);
v___x_6397_ = lean_box(0);
v_isShared_6398_ = v_isSharedCheck_6403_;
goto v_resetjp_6396_;
}
v_resetjp_6396_:
{
lean_object* v___x_6399_; lean_object* v___x_6401_; 
v___x_6399_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_6393_, v_workers_6395_);
if (v_isShared_6398_ == 0)
{
lean_ctor_set(v___x_6397_, 1, v___x_6399_);
v___x_6401_ = v___x_6397_;
goto v_reusejp_6400_;
}
else
{
lean_object* v_reuseFailAlloc_6402_; 
v_reuseFailAlloc_6402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6402_, 0, v_ileans_6394_);
lean_ctor_set(v_reuseFailAlloc_6402_, 1, v___x_6399_);
v___x_6401_ = v_reuseFailAlloc_6402_;
goto v_reusejp_6400_;
}
v_reusejp_6400_:
{
return v___x_6401_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_6404_, lean_object* v_name_6405_){
_start:
{
lean_object* v_res_6406_; 
v_res_6406_ = l_Lean_Server_References_removeWorkerRefs(v_self_6404_, v_name_6405_);
lean_dec(v_name_6405_);
return v_res_6406_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_6407_, lean_object* v_x_6408_){
_start:
{
if (lean_obj_tag(v_x_6408_) == 0)
{
lean_object* v_v_6409_; lean_object* v_k_6410_; lean_object* v_l_6411_; lean_object* v_r_6412_; lean_object* v_moduleUri_6413_; lean_object* v_refs_6414_; lean_object* v_decls_6415_; lean_object* v___x_6416_; lean_object* v___x_6417_; lean_object* v___x_6418_; lean_object* v___x_6419_; 
v_v_6409_ = lean_ctor_get(v_x_6408_, 2);
lean_inc(v_v_6409_);
v_k_6410_ = lean_ctor_get(v_x_6408_, 1);
lean_inc(v_k_6410_);
v_l_6411_ = lean_ctor_get(v_x_6408_, 3);
lean_inc(v_l_6411_);
v_r_6412_ = lean_ctor_get(v_x_6408_, 4);
lean_inc(v_r_6412_);
lean_dec_ref_known(v_x_6408_, 5);
v_moduleUri_6413_ = lean_ctor_get(v_v_6409_, 0);
lean_inc_ref(v_moduleUri_6413_);
v_refs_6414_ = lean_ctor_get(v_v_6409_, 3);
lean_inc(v_refs_6414_);
v_decls_6415_ = lean_ctor_get(v_v_6409_, 4);
lean_inc(v_decls_6415_);
lean_dec(v_v_6409_);
v___x_6416_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6407_, v_l_6411_);
v___x_6417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6417_, 0, v_refs_6414_);
lean_ctor_set(v___x_6417_, 1, v_decls_6415_);
v___x_6418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6418_, 0, v_moduleUri_6413_);
lean_ctor_set(v___x_6418_, 1, v___x_6417_);
v___x_6419_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6410_, v___x_6418_, v___x_6416_);
v_init_6407_ = v___x_6419_;
v_x_6408_ = v_r_6412_;
goto _start;
}
else
{
return v_init_6407_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_6421_, lean_object* v_x_6422_){
_start:
{
if (lean_obj_tag(v_x_6422_) == 0)
{
lean_object* v_v_6423_; lean_object* v_k_6424_; lean_object* v_l_6425_; lean_object* v_r_6426_; lean_object* v_moduleUri_6427_; lean_object* v_refs_6428_; lean_object* v_decls_6429_; lean_object* v___x_6430_; uint8_t v___x_6431_; 
v_v_6423_ = lean_ctor_get(v_x_6422_, 2);
lean_inc(v_v_6423_);
v_k_6424_ = lean_ctor_get(v_x_6422_, 1);
lean_inc(v_k_6424_);
v_l_6425_ = lean_ctor_get(v_x_6422_, 3);
lean_inc(v_l_6425_);
v_r_6426_ = lean_ctor_get(v_x_6422_, 4);
lean_inc(v_r_6426_);
lean_dec_ref_known(v_x_6422_, 5);
v_moduleUri_6427_ = lean_ctor_get(v_v_6423_, 0);
lean_inc_ref(v_moduleUri_6427_);
v_refs_6428_ = lean_ctor_get(v_v_6423_, 4);
lean_inc(v_refs_6428_);
v_decls_6429_ = lean_ctor_get(v_v_6423_, 5);
lean_inc(v_decls_6429_);
v___x_6430_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6421_, v_l_6425_);
v___x_6431_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6423_);
lean_dec(v_v_6423_);
if (v___x_6431_ == 0)
{
lean_dec(v_decls_6429_);
lean_dec(v_refs_6428_);
lean_dec_ref(v_moduleUri_6427_);
lean_dec(v_k_6424_);
v_init_6421_ = v___x_6430_;
v_x_6422_ = v_r_6426_;
goto _start;
}
else
{
lean_object* v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; 
v___x_6433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6433_, 0, v_refs_6428_);
lean_ctor_set(v___x_6433_, 1, v_decls_6429_);
v___x_6434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6434_, 0, v_moduleUri_6427_);
lean_ctor_set(v___x_6434_, 1, v___x_6433_);
v___x_6435_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6424_, v___x_6434_, v___x_6430_);
v_init_6421_ = v___x_6435_;
v_x_6422_ = v_r_6426_;
goto _start;
}
}
else
{
return v_init_6421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_6437_){
_start:
{
lean_object* v_ileans_6438_; lean_object* v_workers_6439_; lean_object* v___x_6440_; lean_object* v_ileanRefs_6441_; lean_object* v___x_6442_; 
v_ileans_6438_ = lean_ctor_get(v_self_6437_, 0);
lean_inc(v_ileans_6438_);
v_workers_6439_ = lean_ctor_get(v_self_6437_, 1);
lean_inc(v_workers_6439_);
lean_dec_ref(v_self_6437_);
v___x_6440_ = lean_box(1);
v_ileanRefs_6441_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_6440_, v_ileans_6438_);
v___x_6442_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_6441_, v_workers_6439_);
return v___x_6442_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_6443_, lean_object* v_t_6444_){
_start:
{
lean_object* v___x_6445_; 
v___x_6445_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_6443_, v_t_6444_);
return v___x_6445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_6446_, lean_object* v_t_6447_){
_start:
{
lean_object* v___x_6448_; 
v___x_6448_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_6446_, v_t_6447_);
return v___x_6448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_6449_, lean_object* v_x_6450_){
_start:
{
if (lean_obj_tag(v_x_6450_) == 0)
{
lean_object* v_k_6451_; lean_object* v_v_6452_; lean_object* v_l_6453_; lean_object* v_r_6454_; lean_object* v___x_6455_; lean_object* v_a_6456_; uint8_t v___x_6457_; 
v_k_6451_ = lean_ctor_get(v_x_6450_, 1);
lean_inc(v_k_6451_);
v_v_6452_ = lean_ctor_get(v_x_6450_, 2);
lean_inc(v_v_6452_);
v_l_6453_ = lean_ctor_get(v_x_6450_, 3);
lean_inc(v_l_6453_);
v_r_6454_ = lean_ctor_get(v_x_6450_, 4);
lean_inc(v_r_6454_);
lean_dec_ref_known(v_x_6450_, 5);
v___x_6455_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_6449_, v_l_6453_);
v_a_6456_ = lean_ctor_get(v___x_6455_, 0);
lean_inc(v_a_6456_);
lean_dec_ref(v___x_6455_);
v___x_6457_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_6452_);
if (v___x_6457_ == 0)
{
lean_dec(v_v_6452_);
lean_dec(v_k_6451_);
v_init_6449_ = v_a_6456_;
v_x_6450_ = v_r_6454_;
goto _start;
}
else
{
lean_object* v_moduleUri_6459_; lean_object* v_directImports_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; 
v_moduleUri_6459_ = lean_ctor_get(v_v_6452_, 0);
lean_inc_ref(v_moduleUri_6459_);
v_directImports_6460_ = lean_ctor_get(v_v_6452_, 2);
lean_inc_ref(v_directImports_6460_);
lean_dec(v_v_6452_);
v___x_6461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6461_, 0, v_moduleUri_6459_);
lean_ctor_set(v___x_6461_, 1, v_directImports_6460_);
v___x_6462_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6451_, v___x_6461_, v_a_6456_);
v_init_6449_ = v___x_6462_;
v_x_6450_ = v_r_6454_;
goto _start;
}
}
else
{
lean_object* v___x_6464_; 
v___x_6464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6464_, 0, v_init_6449_);
return v___x_6464_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_6465_, lean_object* v_x_6466_){
_start:
{
if (lean_obj_tag(v_x_6466_) == 0)
{
lean_object* v_k_6467_; lean_object* v_v_6468_; lean_object* v_l_6469_; lean_object* v_r_6470_; lean_object* v___x_6471_; lean_object* v_a_6472_; lean_object* v_moduleUri_6473_; lean_object* v_directImports_6474_; lean_object* v___x_6475_; lean_object* v___x_6476_; 
v_k_6467_ = lean_ctor_get(v_x_6466_, 1);
lean_inc(v_k_6467_);
v_v_6468_ = lean_ctor_get(v_x_6466_, 2);
lean_inc(v_v_6468_);
v_l_6469_ = lean_ctor_get(v_x_6466_, 3);
lean_inc(v_l_6469_);
v_r_6470_ = lean_ctor_get(v_x_6466_, 4);
lean_inc(v_r_6470_);
lean_dec_ref_known(v_x_6466_, 5);
v___x_6471_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_6465_, v_l_6469_);
v_a_6472_ = lean_ctor_get(v___x_6471_, 0);
lean_inc(v_a_6472_);
lean_dec_ref(v___x_6471_);
v_moduleUri_6473_ = lean_ctor_get(v_v_6468_, 0);
lean_inc_ref(v_moduleUri_6473_);
v_directImports_6474_ = lean_ctor_get(v_v_6468_, 2);
lean_inc_ref(v_directImports_6474_);
lean_dec(v_v_6468_);
v___x_6475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6475_, 0, v_moduleUri_6473_);
lean_ctor_set(v___x_6475_, 1, v_directImports_6474_);
v___x_6476_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_6467_, v___x_6475_, v_a_6472_);
v_init_6465_ = v___x_6476_;
v_x_6466_ = v_r_6470_;
goto _start;
}
else
{
lean_object* v___x_6478_; 
v___x_6478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6478_, 0, v_init_6465_);
return v___x_6478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_6479_){
_start:
{
lean_object* v_ileans_6480_; lean_object* v_workers_6481_; lean_object* v___y_6483_; lean_object* v_allDirectImports_6486_; lean_object* v___x_6487_; lean_object* v_a_6488_; 
v_ileans_6480_ = lean_ctor_get(v_self_6479_, 0);
lean_inc(v_ileans_6480_);
v_workers_6481_ = lean_ctor_get(v_self_6479_, 1);
lean_inc(v_workers_6481_);
lean_dec_ref(v_self_6479_);
v_allDirectImports_6486_ = lean_box(1);
v___x_6487_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_6486_, v_ileans_6480_);
v_a_6488_ = lean_ctor_get(v___x_6487_, 0);
lean_inc(v_a_6488_);
lean_dec_ref(v___x_6487_);
v___y_6483_ = v_a_6488_;
goto v___jp_6482_;
v___jp_6482_:
{
lean_object* v___x_6484_; lean_object* v_a_6485_; 
v___x_6484_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_6483_, v_workers_6481_);
v_a_6485_ = lean_ctor_get(v___x_6484_, 0);
lean_inc(v_a_6485_);
lean_dec_ref(v___x_6484_);
return v_a_6485_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_6489_, lean_object* v_mod_6490_){
_start:
{
lean_object* v_ileans_6491_; lean_object* v_workers_6492_; lean_object* v___x_6494_; uint8_t v_isShared_6495_; uint8_t v_isSharedCheck_6529_; 
v_ileans_6491_ = lean_ctor_get(v_self_6489_, 0);
v_workers_6492_ = lean_ctor_get(v_self_6489_, 1);
v_isSharedCheck_6529_ = !lean_is_exclusive(v_self_6489_);
if (v_isSharedCheck_6529_ == 0)
{
v___x_6494_ = v_self_6489_;
v_isShared_6495_ = v_isSharedCheck_6529_;
goto v_resetjp_6493_;
}
else
{
lean_inc(v_workers_6492_);
lean_inc(v_ileans_6491_);
lean_dec(v_self_6489_);
v___x_6494_ = lean_box(0);
v_isShared_6495_ = v_isSharedCheck_6529_;
goto v_resetjp_6493_;
}
v_resetjp_6493_:
{
lean_object* v___x_6514_; 
v___x_6514_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6492_, v_mod_6490_);
lean_dec(v_workers_6492_);
if (lean_obj_tag(v___x_6514_) == 0)
{
goto v___jp_6496_;
}
else
{
lean_object* v_val_6515_; lean_object* v___x_6517_; uint8_t v_isShared_6518_; uint8_t v_isSharedCheck_6528_; 
v_val_6515_ = lean_ctor_get(v___x_6514_, 0);
v_isSharedCheck_6528_ = !lean_is_exclusive(v___x_6514_);
if (v_isSharedCheck_6528_ == 0)
{
v___x_6517_ = v___x_6514_;
v_isShared_6518_ = v_isSharedCheck_6528_;
goto v_resetjp_6516_;
}
else
{
lean_inc(v_val_6515_);
lean_dec(v___x_6514_);
v___x_6517_ = lean_box(0);
v_isShared_6518_ = v_isSharedCheck_6528_;
goto v_resetjp_6516_;
}
v_resetjp_6516_:
{
uint8_t v___x_6519_; 
v___x_6519_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6515_);
if (v___x_6519_ == 0)
{
lean_del_object(v___x_6517_);
lean_dec(v_val_6515_);
goto v___jp_6496_;
}
else
{
lean_object* v_moduleUri_6520_; lean_object* v_refs_6521_; lean_object* v_decls_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; lean_object* v___x_6526_; 
lean_del_object(v___x_6494_);
lean_dec(v_ileans_6491_);
v_moduleUri_6520_ = lean_ctor_get(v_val_6515_, 0);
lean_inc_ref(v_moduleUri_6520_);
v_refs_6521_ = lean_ctor_get(v_val_6515_, 4);
lean_inc(v_refs_6521_);
v_decls_6522_ = lean_ctor_get(v_val_6515_, 5);
lean_inc(v_decls_6522_);
lean_dec(v_val_6515_);
v___x_6523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6523_, 0, v_refs_6521_);
lean_ctor_set(v___x_6523_, 1, v_decls_6522_);
v___x_6524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6524_, 0, v_moduleUri_6520_);
lean_ctor_set(v___x_6524_, 1, v___x_6523_);
if (v_isShared_6518_ == 0)
{
lean_ctor_set(v___x_6517_, 0, v___x_6524_);
v___x_6526_ = v___x_6517_;
goto v_reusejp_6525_;
}
else
{
lean_object* v_reuseFailAlloc_6527_; 
v_reuseFailAlloc_6527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6527_, 0, v___x_6524_);
v___x_6526_ = v_reuseFailAlloc_6527_;
goto v_reusejp_6525_;
}
v_reusejp_6525_:
{
return v___x_6526_;
}
}
}
}
v___jp_6496_:
{
lean_object* v___x_6497_; 
v___x_6497_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6491_, v_mod_6490_);
lean_dec(v_ileans_6491_);
if (lean_obj_tag(v___x_6497_) == 0)
{
lean_object* v___x_6498_; 
lean_del_object(v___x_6494_);
v___x_6498_ = lean_box(0);
return v___x_6498_;
}
else
{
lean_object* v_val_6499_; lean_object* v___x_6501_; uint8_t v_isShared_6502_; uint8_t v_isSharedCheck_6513_; 
v_val_6499_ = lean_ctor_get(v___x_6497_, 0);
v_isSharedCheck_6513_ = !lean_is_exclusive(v___x_6497_);
if (v_isSharedCheck_6513_ == 0)
{
v___x_6501_ = v___x_6497_;
v_isShared_6502_ = v_isSharedCheck_6513_;
goto v_resetjp_6500_;
}
else
{
lean_inc(v_val_6499_);
lean_dec(v___x_6497_);
v___x_6501_ = lean_box(0);
v_isShared_6502_ = v_isSharedCheck_6513_;
goto v_resetjp_6500_;
}
v_resetjp_6500_:
{
lean_object* v_moduleUri_6503_; lean_object* v_refs_6504_; lean_object* v_decls_6505_; lean_object* v___x_6507_; 
v_moduleUri_6503_ = lean_ctor_get(v_val_6499_, 0);
lean_inc_ref(v_moduleUri_6503_);
v_refs_6504_ = lean_ctor_get(v_val_6499_, 3);
lean_inc(v_refs_6504_);
v_decls_6505_ = lean_ctor_get(v_val_6499_, 4);
lean_inc(v_decls_6505_);
lean_dec(v_val_6499_);
if (v_isShared_6495_ == 0)
{
lean_ctor_set(v___x_6494_, 1, v_decls_6505_);
lean_ctor_set(v___x_6494_, 0, v_refs_6504_);
v___x_6507_ = v___x_6494_;
goto v_reusejp_6506_;
}
else
{
lean_object* v_reuseFailAlloc_6512_; 
v_reuseFailAlloc_6512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6512_, 0, v_refs_6504_);
lean_ctor_set(v_reuseFailAlloc_6512_, 1, v_decls_6505_);
v___x_6507_ = v_reuseFailAlloc_6512_;
goto v_reusejp_6506_;
}
v_reusejp_6506_:
{
lean_object* v___x_6508_; lean_object* v___x_6510_; 
v___x_6508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6508_, 0, v_moduleUri_6503_);
lean_ctor_set(v___x_6508_, 1, v___x_6507_);
if (v_isShared_6502_ == 0)
{
lean_ctor_set(v___x_6501_, 0, v___x_6508_);
v___x_6510_ = v___x_6501_;
goto v_reusejp_6509_;
}
else
{
lean_object* v_reuseFailAlloc_6511_; 
v_reuseFailAlloc_6511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6511_, 0, v___x_6508_);
v___x_6510_ = v_reuseFailAlloc_6511_;
goto v_reusejp_6509_;
}
v_reusejp_6509_:
{
return v___x_6510_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_6530_, lean_object* v_mod_6531_){
_start:
{
lean_object* v_res_6532_; 
v_res_6532_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6530_, v_mod_6531_);
lean_dec(v_mod_6531_);
return v_res_6532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_6533_, lean_object* v_mod_6534_){
_start:
{
lean_object* v_ileans_6535_; lean_object* v_workers_6536_; lean_object* v___x_6549_; 
v_ileans_6535_ = lean_ctor_get(v_self_6533_, 0);
v_workers_6536_ = lean_ctor_get(v_self_6533_, 1);
v___x_6549_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6536_, v_mod_6534_);
if (lean_obj_tag(v___x_6549_) == 0)
{
goto v___jp_6537_;
}
else
{
lean_object* v_val_6550_; lean_object* v___x_6552_; uint8_t v_isShared_6553_; uint8_t v_isSharedCheck_6559_; 
v_val_6550_ = lean_ctor_get(v___x_6549_, 0);
v_isSharedCheck_6559_ = !lean_is_exclusive(v___x_6549_);
if (v_isSharedCheck_6559_ == 0)
{
v___x_6552_ = v___x_6549_;
v_isShared_6553_ = v_isSharedCheck_6559_;
goto v_resetjp_6551_;
}
else
{
lean_inc(v_val_6550_);
lean_dec(v___x_6549_);
v___x_6552_ = lean_box(0);
v_isShared_6553_ = v_isSharedCheck_6559_;
goto v_resetjp_6551_;
}
v_resetjp_6551_:
{
uint8_t v___x_6554_; 
v___x_6554_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6550_);
if (v___x_6554_ == 0)
{
lean_del_object(v___x_6552_);
lean_dec(v_val_6550_);
goto v___jp_6537_;
}
else
{
lean_object* v_directImports_6555_; lean_object* v___x_6557_; 
v_directImports_6555_ = lean_ctor_get(v_val_6550_, 2);
lean_inc_ref(v_directImports_6555_);
lean_dec(v_val_6550_);
if (v_isShared_6553_ == 0)
{
lean_ctor_set(v___x_6552_, 0, v_directImports_6555_);
v___x_6557_ = v___x_6552_;
goto v_reusejp_6556_;
}
else
{
lean_object* v_reuseFailAlloc_6558_; 
v_reuseFailAlloc_6558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6558_, 0, v_directImports_6555_);
v___x_6557_ = v_reuseFailAlloc_6558_;
goto v_reusejp_6556_;
}
v_reusejp_6556_:
{
return v___x_6557_;
}
}
}
}
v___jp_6537_:
{
lean_object* v___x_6538_; 
v___x_6538_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6535_, v_mod_6534_);
if (lean_obj_tag(v___x_6538_) == 0)
{
lean_object* v___x_6539_; 
v___x_6539_ = lean_box(0);
return v___x_6539_;
}
else
{
lean_object* v_val_6540_; lean_object* v___x_6542_; uint8_t v_isShared_6543_; uint8_t v_isSharedCheck_6548_; 
v_val_6540_ = lean_ctor_get(v___x_6538_, 0);
v_isSharedCheck_6548_ = !lean_is_exclusive(v___x_6538_);
if (v_isSharedCheck_6548_ == 0)
{
v___x_6542_ = v___x_6538_;
v_isShared_6543_ = v_isSharedCheck_6548_;
goto v_resetjp_6541_;
}
else
{
lean_inc(v_val_6540_);
lean_dec(v___x_6538_);
v___x_6542_ = lean_box(0);
v_isShared_6543_ = v_isSharedCheck_6548_;
goto v_resetjp_6541_;
}
v_resetjp_6541_:
{
lean_object* v_directImports_6544_; lean_object* v___x_6546_; 
v_directImports_6544_ = lean_ctor_get(v_val_6540_, 2);
lean_inc_ref(v_directImports_6544_);
lean_dec(v_val_6540_);
if (v_isShared_6543_ == 0)
{
lean_ctor_set(v___x_6542_, 0, v_directImports_6544_);
v___x_6546_ = v___x_6542_;
goto v_reusejp_6545_;
}
else
{
lean_object* v_reuseFailAlloc_6547_; 
v_reuseFailAlloc_6547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6547_, 0, v_directImports_6544_);
v___x_6546_ = v_reuseFailAlloc_6547_;
goto v_reusejp_6545_;
}
v_reusejp_6545_:
{
return v___x_6546_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_6560_, lean_object* v_mod_6561_){
_start:
{
lean_object* v_res_6562_; 
v_res_6562_ = l_Lean_Server_References_getDirectImports_x3f(v_self_6560_, v_mod_6561_);
lean_dec(v_mod_6561_);
lean_dec_ref(v_self_6560_);
return v_res_6562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_6563_, lean_object* v_mod_6564_){
_start:
{
lean_object* v_ileans_6565_; lean_object* v_workers_6566_; lean_object* v___x_6579_; 
v_ileans_6565_ = lean_ctor_get(v_self_6563_, 0);
v_workers_6566_ = lean_ctor_get(v_self_6563_, 1);
v___x_6579_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_6566_, v_mod_6564_);
if (lean_obj_tag(v___x_6579_) == 0)
{
goto v___jp_6567_;
}
else
{
lean_object* v_val_6580_; lean_object* v___x_6582_; uint8_t v_isShared_6583_; uint8_t v_isSharedCheck_6589_; 
v_val_6580_ = lean_ctor_get(v___x_6579_, 0);
v_isSharedCheck_6589_ = !lean_is_exclusive(v___x_6579_);
if (v_isSharedCheck_6589_ == 0)
{
v___x_6582_ = v___x_6579_;
v_isShared_6583_ = v_isSharedCheck_6589_;
goto v_resetjp_6581_;
}
else
{
lean_inc(v_val_6580_);
lean_dec(v___x_6579_);
v___x_6582_ = lean_box(0);
v_isShared_6583_ = v_isSharedCheck_6589_;
goto v_resetjp_6581_;
}
v_resetjp_6581_:
{
uint8_t v___x_6584_; 
v___x_6584_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_6580_);
if (v___x_6584_ == 0)
{
lean_del_object(v___x_6582_);
lean_dec(v_val_6580_);
goto v___jp_6567_;
}
else
{
lean_object* v_decls_6585_; lean_object* v___x_6587_; 
v_decls_6585_ = lean_ctor_get(v_val_6580_, 5);
lean_inc(v_decls_6585_);
lean_dec(v_val_6580_);
if (v_isShared_6583_ == 0)
{
lean_ctor_set(v___x_6582_, 0, v_decls_6585_);
v___x_6587_ = v___x_6582_;
goto v_reusejp_6586_;
}
else
{
lean_object* v_reuseFailAlloc_6588_; 
v_reuseFailAlloc_6588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6588_, 0, v_decls_6585_);
v___x_6587_ = v_reuseFailAlloc_6588_;
goto v_reusejp_6586_;
}
v_reusejp_6586_:
{
return v___x_6587_;
}
}
}
}
v___jp_6567_:
{
lean_object* v___x_6568_; 
v___x_6568_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_6565_, v_mod_6564_);
if (lean_obj_tag(v___x_6568_) == 0)
{
lean_object* v___x_6569_; 
v___x_6569_ = lean_box(0);
return v___x_6569_;
}
else
{
lean_object* v_val_6570_; lean_object* v___x_6572_; uint8_t v_isShared_6573_; uint8_t v_isSharedCheck_6578_; 
v_val_6570_ = lean_ctor_get(v___x_6568_, 0);
v_isSharedCheck_6578_ = !lean_is_exclusive(v___x_6568_);
if (v_isSharedCheck_6578_ == 0)
{
v___x_6572_ = v___x_6568_;
v_isShared_6573_ = v_isSharedCheck_6578_;
goto v_resetjp_6571_;
}
else
{
lean_inc(v_val_6570_);
lean_dec(v___x_6568_);
v___x_6572_ = lean_box(0);
v_isShared_6573_ = v_isSharedCheck_6578_;
goto v_resetjp_6571_;
}
v_resetjp_6571_:
{
lean_object* v_decls_6574_; lean_object* v___x_6576_; 
v_decls_6574_ = lean_ctor_get(v_val_6570_, 4);
lean_inc(v_decls_6574_);
lean_dec(v_val_6570_);
if (v_isShared_6573_ == 0)
{
lean_ctor_set(v___x_6572_, 0, v_decls_6574_);
v___x_6576_ = v___x_6572_;
goto v_reusejp_6575_;
}
else
{
lean_object* v_reuseFailAlloc_6577_; 
v_reuseFailAlloc_6577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6577_, 0, v_decls_6574_);
v___x_6576_ = v_reuseFailAlloc_6577_;
goto v_reusejp_6575_;
}
v_reusejp_6575_:
{
return v___x_6576_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_6590_, lean_object* v_mod_6591_){
_start:
{
lean_object* v_res_6592_; 
v_res_6592_ = l_Lean_Server_References_getDecls_x3f(v_self_6590_, v_mod_6591_);
lean_dec(v_mod_6591_);
lean_dec_ref(v_self_6590_);
return v_res_6592_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_6593_, lean_object* v_x_6594_){
_start:
{
if (lean_obj_tag(v_x_6594_) == 0)
{
lean_object* v_k_6595_; lean_object* v_v_6596_; lean_object* v_l_6597_; lean_object* v_r_6598_; lean_object* v___x_6599_; lean_object* v___x_6600_; lean_object* v___x_6601_; 
v_k_6595_ = lean_ctor_get(v_x_6594_, 1);
v_v_6596_ = lean_ctor_get(v_x_6594_, 2);
v_l_6597_ = lean_ctor_get(v_x_6594_, 3);
v_r_6598_ = lean_ctor_get(v_x_6594_, 4);
v___x_6599_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6593_, v_l_6597_);
lean_inc(v_v_6596_);
lean_inc(v_k_6595_);
v___x_6600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6600_, 0, v_k_6595_);
lean_ctor_set(v___x_6600_, 1, v_v_6596_);
v___x_6601_ = lean_array_push(v___x_6599_, v___x_6600_);
v_init_6593_ = v___x_6601_;
v_x_6594_ = v_r_6598_;
goto _start;
}
else
{
return v_init_6593_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_6603_, lean_object* v_x_6604_){
_start:
{
lean_object* v_res_6605_; 
v_res_6605_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6603_, v_x_6604_);
lean_dec(v_x_6604_);
return v_res_6605_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_6606_, lean_object* v_k_6607_){
_start:
{
if (lean_obj_tag(v_t_6606_) == 0)
{
lean_object* v_k_6608_; lean_object* v_v_6609_; lean_object* v_l_6610_; lean_object* v_r_6611_; uint8_t v___x_6612_; 
v_k_6608_ = lean_ctor_get(v_t_6606_, 1);
v_v_6609_ = lean_ctor_get(v_t_6606_, 2);
v_l_6610_ = lean_ctor_get(v_t_6606_, 3);
v_r_6611_ = lean_ctor_get(v_t_6606_, 4);
v___x_6612_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_6607_, v_k_6608_);
switch(v___x_6612_)
{
case 0:
{
v_t_6606_ = v_l_6610_;
goto _start;
}
case 1:
{
lean_object* v___x_6614_; 
lean_inc(v_v_6609_);
v___x_6614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6614_, 0, v_v_6609_);
return v___x_6614_;
}
default: 
{
v_t_6606_ = v_r_6611_;
goto _start;
}
}
}
else
{
lean_object* v___x_6616_; 
v___x_6616_ = lean_box(0);
return v___x_6616_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_6617_, lean_object* v_k_6618_){
_start:
{
lean_object* v_res_6619_; 
v_res_6619_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6617_, v_k_6618_);
lean_dec_ref(v_k_6618_);
lean_dec(v_t_6617_);
return v_res_6619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_6620_, lean_object* v_as_6621_, size_t v_sz_6622_, size_t v_i_6623_, lean_object* v_b_6624_){
_start:
{
lean_object* v_a_6626_; uint8_t v___x_6630_; 
v___x_6630_ = lean_usize_dec_lt(v_i_6623_, v_sz_6622_);
if (v___x_6630_ == 0)
{
return v_b_6624_;
}
else
{
lean_object* v_a_6631_; lean_object* v_snd_6632_; lean_object* v_snd_6633_; lean_object* v_fst_6634_; lean_object* v___x_6636_; uint8_t v_isShared_6637_; uint8_t v_isSharedCheck_6662_; 
v_a_6631_ = lean_array_uget(v_as_6621_, v_i_6623_);
v_snd_6632_ = lean_ctor_get(v_a_6631_, 1);
lean_inc(v_snd_6632_);
v_snd_6633_ = lean_ctor_get(v_snd_6632_, 1);
lean_inc(v_snd_6633_);
v_fst_6634_ = lean_ctor_get(v_a_6631_, 0);
v_isSharedCheck_6662_ = !lean_is_exclusive(v_a_6631_);
if (v_isSharedCheck_6662_ == 0)
{
lean_object* v_unused_6663_; 
v_unused_6663_ = lean_ctor_get(v_a_6631_, 1);
lean_dec(v_unused_6663_);
v___x_6636_ = v_a_6631_;
v_isShared_6637_ = v_isSharedCheck_6662_;
goto v_resetjp_6635_;
}
else
{
lean_inc(v_fst_6634_);
lean_dec(v_a_6631_);
v___x_6636_ = lean_box(0);
v_isShared_6637_ = v_isSharedCheck_6662_;
goto v_resetjp_6635_;
}
v_resetjp_6635_:
{
lean_object* v_fst_6638_; lean_object* v___x_6640_; uint8_t v_isShared_6641_; uint8_t v_isSharedCheck_6660_; 
v_fst_6638_ = lean_ctor_get(v_snd_6632_, 0);
v_isSharedCheck_6660_ = !lean_is_exclusive(v_snd_6632_);
if (v_isSharedCheck_6660_ == 0)
{
lean_object* v_unused_6661_; 
v_unused_6661_ = lean_ctor_get(v_snd_6632_, 1);
lean_dec(v_unused_6661_);
v___x_6640_ = v_snd_6632_;
v_isShared_6641_ = v_isSharedCheck_6660_;
goto v_resetjp_6639_;
}
else
{
lean_inc(v_fst_6638_);
lean_dec(v_snd_6632_);
v___x_6640_ = lean_box(0);
v_isShared_6641_ = v_isSharedCheck_6660_;
goto v_resetjp_6639_;
}
v_resetjp_6639_:
{
lean_object* v_fst_6642_; lean_object* v_snd_6643_; lean_object* v___x_6645_; uint8_t v_isShared_6646_; uint8_t v_isSharedCheck_6659_; 
v_fst_6642_ = lean_ctor_get(v_snd_6633_, 0);
v_snd_6643_ = lean_ctor_get(v_snd_6633_, 1);
v_isSharedCheck_6659_ = !lean_is_exclusive(v_snd_6633_);
if (v_isSharedCheck_6659_ == 0)
{
v___x_6645_ = v_snd_6633_;
v_isShared_6646_ = v_isSharedCheck_6659_;
goto v_resetjp_6644_;
}
else
{
lean_inc(v_snd_6643_);
lean_inc(v_fst_6642_);
lean_dec(v_snd_6633_);
v___x_6645_ = lean_box(0);
v_isShared_6646_ = v_isSharedCheck_6659_;
goto v_resetjp_6644_;
}
v_resetjp_6644_:
{
lean_object* v___x_6647_; 
v___x_6647_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_6642_, v_ident_6620_);
lean_dec(v_fst_6642_);
if (lean_obj_tag(v___x_6647_) == 0)
{
lean_del_object(v___x_6645_);
lean_dec(v_snd_6643_);
lean_del_object(v___x_6640_);
lean_dec(v_fst_6638_);
lean_del_object(v___x_6636_);
lean_dec(v_fst_6634_);
v_a_6626_ = v_b_6624_;
goto v___jp_6625_;
}
else
{
lean_object* v_val_6648_; lean_object* v___x_6650_; 
v_val_6648_ = lean_ctor_get(v___x_6647_, 0);
lean_inc(v_val_6648_);
lean_dec_ref_known(v___x_6647_, 1);
if (v_isShared_6646_ == 0)
{
lean_ctor_set(v___x_6645_, 0, v_val_6648_);
v___x_6650_ = v___x_6645_;
goto v_reusejp_6649_;
}
else
{
lean_object* v_reuseFailAlloc_6658_; 
v_reuseFailAlloc_6658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6658_, 0, v_val_6648_);
lean_ctor_set(v_reuseFailAlloc_6658_, 1, v_snd_6643_);
v___x_6650_ = v_reuseFailAlloc_6658_;
goto v_reusejp_6649_;
}
v_reusejp_6649_:
{
lean_object* v___x_6652_; 
if (v_isShared_6641_ == 0)
{
lean_ctor_set(v___x_6640_, 1, v___x_6650_);
lean_ctor_set(v___x_6640_, 0, v_fst_6634_);
v___x_6652_ = v___x_6640_;
goto v_reusejp_6651_;
}
else
{
lean_object* v_reuseFailAlloc_6657_; 
v_reuseFailAlloc_6657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6657_, 0, v_fst_6634_);
lean_ctor_set(v_reuseFailAlloc_6657_, 1, v___x_6650_);
v___x_6652_ = v_reuseFailAlloc_6657_;
goto v_reusejp_6651_;
}
v_reusejp_6651_:
{
lean_object* v___x_6654_; 
if (v_isShared_6637_ == 0)
{
lean_ctor_set(v___x_6636_, 1, v___x_6652_);
lean_ctor_set(v___x_6636_, 0, v_fst_6638_);
v___x_6654_ = v___x_6636_;
goto v_reusejp_6653_;
}
else
{
lean_object* v_reuseFailAlloc_6656_; 
v_reuseFailAlloc_6656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6656_, 0, v_fst_6638_);
lean_ctor_set(v_reuseFailAlloc_6656_, 1, v___x_6652_);
v___x_6654_ = v_reuseFailAlloc_6656_;
goto v_reusejp_6653_;
}
v_reusejp_6653_:
{
lean_object* v___x_6655_; 
v___x_6655_ = lean_array_push(v_b_6624_, v___x_6654_);
v_a_6626_ = v___x_6655_;
goto v___jp_6625_;
}
}
}
}
}
}
}
}
v___jp_6625_:
{
size_t v___x_6627_; size_t v___x_6628_; 
v___x_6627_ = ((size_t)1ULL);
v___x_6628_ = lean_usize_add(v_i_6623_, v___x_6627_);
v_i_6623_ = v___x_6628_;
v_b_6624_ = v_a_6626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_6664_, lean_object* v_as_6665_, lean_object* v_sz_6666_, lean_object* v_i_6667_, lean_object* v_b_6668_){
_start:
{
size_t v_sz_boxed_6669_; size_t v_i_boxed_6670_; lean_object* v_res_6671_; 
v_sz_boxed_6669_ = lean_unbox_usize(v_sz_6666_);
lean_dec(v_sz_6666_);
v_i_boxed_6670_ = lean_unbox_usize(v_i_6667_);
lean_dec(v_i_6667_);
v_res_6671_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6664_, v_as_6665_, v_sz_boxed_6669_, v_i_boxed_6670_, v_b_6668_);
lean_dec_ref(v_as_6665_);
lean_dec_ref(v_ident_6664_);
return v_res_6671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_6678_, lean_object* v_ident_6679_){
_start:
{
lean_object* v___y_6681_; 
if (lean_obj_tag(v_ident_6679_) == 0)
{
lean_object* v___x_6686_; lean_object* v___x_6687_; lean_object* v___x_6688_; 
v___x_6686_ = l_Lean_Server_References_allRefs(v_self_6678_);
v___x_6687_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_6688_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_6687_, v___x_6686_);
lean_dec(v___x_6686_);
v___y_6681_ = v___x_6688_;
goto v___jp_6680_;
}
else
{
lean_object* v_moduleName_6689_; lean_object* v_identModuleName_6690_; lean_object* v___x_6691_; 
v_moduleName_6689_ = lean_ctor_get(v_ident_6679_, 0);
lean_inc_ref(v_moduleName_6689_);
v_identModuleName_6690_ = l_String_toName(v_moduleName_6689_);
v___x_6691_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6678_, v_identModuleName_6690_);
if (lean_obj_tag(v___x_6691_) == 0)
{
lean_object* v___x_6692_; 
lean_dec(v_identModuleName_6690_);
v___x_6692_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_6681_ = v___x_6692_;
goto v___jp_6680_;
}
else
{
lean_object* v_val_6693_; lean_object* v___x_6694_; lean_object* v___x_6695_; lean_object* v___x_6696_; lean_object* v___x_6697_; 
v_val_6693_ = lean_ctor_get(v___x_6691_, 0);
lean_inc(v_val_6693_);
lean_dec_ref_known(v___x_6691_, 1);
v___x_6694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6694_, 0, v_identModuleName_6690_);
lean_ctor_set(v___x_6694_, 1, v_val_6693_);
v___x_6695_ = lean_unsigned_to_nat(1u);
v___x_6696_ = lean_mk_empty_array_with_capacity(v___x_6695_);
v___x_6697_ = lean_array_push(v___x_6696_, v___x_6694_);
v___y_6681_ = v___x_6697_;
goto v___jp_6680_;
}
}
v___jp_6680_:
{
lean_object* v_result_6682_; size_t v_sz_6683_; size_t v___x_6684_; lean_object* v___x_6685_; 
v_result_6682_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_6683_ = lean_array_size(v___y_6681_);
v___x_6684_ = ((size_t)0ULL);
v___x_6685_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_6679_, v___y_6681_, v_sz_6683_, v___x_6684_, v_result_6682_);
lean_dec_ref(v___y_6681_);
lean_dec_ref(v_ident_6679_);
return v___x_6685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_6698_, lean_object* v_t_6699_, lean_object* v_k_6700_){
_start:
{
lean_object* v___x_6701_; 
v___x_6701_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_6699_, v_k_6700_);
return v___x_6701_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_6702_, lean_object* v_t_6703_, lean_object* v_k_6704_){
_start:
{
lean_object* v_res_6705_; 
v_res_6705_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_6702_, v_t_6703_, v_k_6704_);
lean_dec_ref(v_k_6704_);
lean_dec(v_t_6703_);
return v_res_6705_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_6706_, lean_object* v_t_6707_){
_start:
{
lean_object* v___x_6708_; 
v___x_6708_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_6706_, v_t_6707_);
return v___x_6708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_6709_, lean_object* v_t_6710_){
_start:
{
lean_object* v_res_6711_; 
v_res_6711_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_6709_, v_t_6710_);
lean_dec(v_t_6710_);
return v_res_6711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_6712_, lean_object* v_module_6713_, lean_object* v_pos_6714_, uint8_t v_includeStop_6715_){
_start:
{
lean_object* v___x_6716_; 
v___x_6716_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6712_, v_module_6713_);
if (lean_obj_tag(v___x_6716_) == 0)
{
lean_object* v___x_6717_; 
v___x_6717_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_6717_;
}
else
{
lean_object* v_val_6718_; lean_object* v_snd_6719_; lean_object* v_fst_6720_; lean_object* v___x_6721_; 
v_val_6718_ = lean_ctor_get(v___x_6716_, 0);
lean_inc(v_val_6718_);
lean_dec_ref_known(v___x_6716_, 1);
v_snd_6719_ = lean_ctor_get(v_val_6718_, 1);
lean_inc(v_snd_6719_);
lean_dec(v_val_6718_);
v_fst_6720_ = lean_ctor_get(v_snd_6719_, 0);
lean_inc(v_fst_6720_);
lean_dec(v_snd_6719_);
v___x_6721_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_6720_, v_pos_6714_, v_includeStop_6715_);
return v___x_6721_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_6722_, lean_object* v_module_6723_, lean_object* v_pos_6724_, lean_object* v_includeStop_6725_){
_start:
{
uint8_t v_includeStop_boxed_6726_; lean_object* v_res_6727_; 
v_includeStop_boxed_6726_ = lean_unbox(v_includeStop_6725_);
v_res_6727_ = l_Lean_Server_References_findAt(v_self_6722_, v_module_6723_, v_pos_6724_, v_includeStop_boxed_6726_);
lean_dec_ref(v_pos_6724_);
lean_dec(v_module_6723_);
return v_res_6727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_6728_, lean_object* v_module_6729_, lean_object* v_pos_6730_, uint8_t v_includeStop_6731_){
_start:
{
lean_object* v___x_6732_; 
v___x_6732_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_6728_, v_module_6729_);
if (lean_obj_tag(v___x_6732_) == 0)
{
lean_object* v___x_6733_; 
v___x_6733_ = lean_box(0);
return v___x_6733_;
}
else
{
lean_object* v_val_6734_; lean_object* v_snd_6735_; lean_object* v_fst_6736_; lean_object* v___x_6737_; 
v_val_6734_ = lean_ctor_get(v___x_6732_, 0);
lean_inc(v_val_6734_);
lean_dec_ref_known(v___x_6732_, 1);
v_snd_6735_ = lean_ctor_get(v_val_6734_, 1);
lean_inc(v_snd_6735_);
lean_dec(v_val_6734_);
v_fst_6736_ = lean_ctor_get(v_snd_6735_, 0);
lean_inc(v_fst_6736_);
lean_dec(v_snd_6735_);
v___x_6737_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_6736_, v_pos_6730_, v_includeStop_6731_);
lean_dec(v_fst_6736_);
return v___x_6737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_6738_, lean_object* v_module_6739_, lean_object* v_pos_6740_, lean_object* v_includeStop_6741_){
_start:
{
uint8_t v_includeStop_boxed_6742_; lean_object* v_res_6743_; 
v_includeStop_boxed_6742_ = lean_unbox(v_includeStop_6741_);
v_res_6743_ = l_Lean_Server_References_findRange_x3f(v_self_6738_, v_module_6739_, v_pos_6740_, v_includeStop_boxed_6742_);
lean_dec_ref(v_pos_6740_);
lean_dec(v_module_6739_);
return v_res_6743_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_6744_, lean_object* v_k_6745_){
_start:
{
if (lean_obj_tag(v_t_6744_) == 0)
{
lean_object* v_k_6746_; lean_object* v_v_6747_; lean_object* v_l_6748_; lean_object* v_r_6749_; uint8_t v___x_6750_; 
v_k_6746_ = lean_ctor_get(v_t_6744_, 1);
v_v_6747_ = lean_ctor_get(v_t_6744_, 2);
v_l_6748_ = lean_ctor_get(v_t_6744_, 3);
v_r_6749_ = lean_ctor_get(v_t_6744_, 4);
v___x_6750_ = lean_string_compare(v_k_6745_, v_k_6746_);
switch(v___x_6750_)
{
case 0:
{
v_t_6744_ = v_l_6748_;
goto _start;
}
case 1:
{
lean_object* v___x_6752_; 
lean_inc(v_v_6747_);
v___x_6752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6752_, 0, v_v_6747_);
return v___x_6752_;
}
default: 
{
v_t_6744_ = v_r_6749_;
goto _start;
}
}
}
else
{
lean_object* v___x_6754_; 
v___x_6754_ = lean_box(0);
return v___x_6754_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_6755_, lean_object* v_k_6756_){
_start:
{
lean_object* v_res_6757_; 
v_res_6757_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6755_, v_k_6756_);
lean_dec_ref(v_k_6756_);
lean_dec(v_t_6755_);
return v_res_6757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_6758_, lean_object* v_name_6759_){
_start:
{
lean_object* v___x_6760_; 
v___x_6760_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_6758_, v_name_6759_);
if (lean_obj_tag(v___x_6760_) == 0)
{
lean_object* v___x_6761_; 
lean_dec_ref(v_name_6759_);
v___x_6761_ = lean_box(0);
return v___x_6761_;
}
else
{
lean_object* v_val_6762_; lean_object* v___x_6764_; uint8_t v_isShared_6765_; uint8_t v_isSharedCheck_6772_; 
v_val_6762_ = lean_ctor_get(v___x_6760_, 0);
v_isSharedCheck_6772_ = !lean_is_exclusive(v___x_6760_);
if (v_isSharedCheck_6772_ == 0)
{
v___x_6764_ = v___x_6760_;
v_isShared_6765_ = v_isSharedCheck_6772_;
goto v_resetjp_6763_;
}
else
{
lean_inc(v_val_6762_);
lean_dec(v___x_6760_);
v___x_6764_ = lean_box(0);
v_isShared_6765_ = v_isSharedCheck_6772_;
goto v_resetjp_6763_;
}
v_resetjp_6763_:
{
lean_object* v___x_6766_; lean_object* v___x_6767_; lean_object* v___x_6768_; lean_object* v___x_6770_; 
v___x_6766_ = l_Lean_Lsp_DeclInfo_range(v_val_6762_);
v___x_6767_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_6762_);
lean_dec(v_val_6762_);
v___x_6768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6768_, 0, v_name_6759_);
lean_ctor_set(v___x_6768_, 1, v___x_6766_);
lean_ctor_set(v___x_6768_, 2, v___x_6767_);
if (v_isShared_6765_ == 0)
{
lean_ctor_set(v___x_6764_, 0, v___x_6768_);
v___x_6770_ = v___x_6764_;
goto v_reusejp_6769_;
}
else
{
lean_object* v_reuseFailAlloc_6771_; 
v_reuseFailAlloc_6771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6771_, 0, v___x_6768_);
v___x_6770_ = v_reuseFailAlloc_6771_;
goto v_reusejp_6769_;
}
v_reusejp_6769_:
{
return v___x_6770_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_6773_, lean_object* v_name_6774_){
_start:
{
lean_object* v_res_6775_; 
v_res_6775_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_6773_, v_name_6774_);
lean_dec(v_ds_6773_);
return v_res_6775_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_6776_, lean_object* v_t_6777_, lean_object* v_k_6778_){
_start:
{
lean_object* v___x_6779_; 
v___x_6779_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_6777_, v_k_6778_);
return v___x_6779_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_6780_, lean_object* v_t_6781_, lean_object* v_k_6782_){
_start:
{
lean_object* v_res_6783_; 
v_res_6783_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_6780_, v_t_6781_, v_k_6782_);
lean_dec_ref(v_k_6782_);
lean_dec(v_t_6781_);
return v_res_6783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_6784_, lean_object* v_fst_6785_, lean_object* v_snd_6786_, lean_object* v_as_6787_, size_t v_sz_6788_, size_t v_i_6789_, lean_object* v_b_6790_){
_start:
{
uint8_t v___x_6791_; 
v___x_6791_ = lean_usize_dec_lt(v_i_6789_, v_sz_6788_);
if (v___x_6791_ == 0)
{
lean_dec(v_fst_6785_);
lean_dec_ref(v_fst_6784_);
return v_b_6790_;
}
else
{
lean_object* v_a_6792_; lean_object* v___y_6794_; lean_object* v___x_6802_; 
v_a_6792_ = lean_array_uget_borrowed(v_as_6787_, v_i_6789_);
v___x_6802_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_6792_);
if (lean_obj_tag(v___x_6802_) == 0)
{
lean_object* v___x_6803_; 
v___x_6803_ = lean_box(0);
v___y_6794_ = v___x_6803_;
goto v___jp_6793_;
}
else
{
lean_object* v_val_6804_; lean_object* v___x_6805_; 
v_val_6804_ = lean_ctor_get(v___x_6802_, 0);
lean_inc(v_val_6804_);
lean_dec_ref_known(v___x_6802_, 1);
v___x_6805_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6786_, v_val_6804_);
v___y_6794_ = v___x_6805_;
goto v___jp_6793_;
}
v___jp_6793_:
{
lean_object* v___x_6795_; lean_object* v___x_6796_; lean_object* v___x_6797_; lean_object* v___x_6798_; size_t v___x_6799_; size_t v___x_6800_; 
v___x_6795_ = l_Lean_Lsp_RefInfo_Location_range(v_a_6792_);
lean_inc_ref(v_fst_6784_);
v___x_6796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6796_, 0, v_fst_6784_);
lean_ctor_set(v___x_6796_, 1, v___x_6795_);
lean_inc(v_fst_6785_);
v___x_6797_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6797_, 0, v___x_6796_);
lean_ctor_set(v___x_6797_, 1, v_fst_6785_);
lean_ctor_set(v___x_6797_, 2, v___y_6794_);
v___x_6798_ = lean_array_push(v_b_6790_, v___x_6797_);
v___x_6799_ = ((size_t)1ULL);
v___x_6800_ = lean_usize_add(v_i_6789_, v___x_6799_);
v_i_6789_ = v___x_6800_;
v_b_6790_ = v___x_6798_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_6806_, lean_object* v_fst_6807_, lean_object* v_snd_6808_, lean_object* v_as_6809_, lean_object* v_sz_6810_, lean_object* v_i_6811_, lean_object* v_b_6812_){
_start:
{
size_t v_sz_boxed_6813_; size_t v_i_boxed_6814_; lean_object* v_res_6815_; 
v_sz_boxed_6813_ = lean_unbox_usize(v_sz_6810_);
lean_dec(v_sz_6810_);
v_i_boxed_6814_ = lean_unbox_usize(v_i_6811_);
lean_dec(v_i_6811_);
v_res_6815_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6806_, v_fst_6807_, v_snd_6808_, v_as_6809_, v_sz_boxed_6813_, v_i_boxed_6814_, v_b_6812_);
lean_dec_ref(v_as_6809_);
lean_dec(v_snd_6808_);
return v_res_6815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_6816_, lean_object* v_as_6817_, size_t v_sz_6818_, size_t v_i_6819_, lean_object* v_b_6820_){
_start:
{
uint8_t v___x_6821_; 
v___x_6821_ = lean_usize_dec_lt(v_i_6819_, v_sz_6818_);
if (v___x_6821_ == 0)
{
return v_b_6820_;
}
else
{
lean_object* v_a_6822_; lean_object* v_snd_6823_; lean_object* v_snd_6824_; lean_object* v_fst_6825_; lean_object* v_fst_6826_; lean_object* v_fst_6827_; lean_object* v_snd_6828_; lean_object* v___x_6830_; uint8_t v_isShared_6831_; uint8_t v_isSharedCheck_6855_; 
v_a_6822_ = lean_array_uget_borrowed(v_as_6817_, v_i_6819_);
v_snd_6823_ = lean_ctor_get(v_a_6822_, 1);
v_snd_6824_ = lean_ctor_get(v_snd_6823_, 1);
lean_inc(v_snd_6824_);
v_fst_6825_ = lean_ctor_get(v_a_6822_, 0);
v_fst_6826_ = lean_ctor_get(v_snd_6823_, 0);
v_fst_6827_ = lean_ctor_get(v_snd_6824_, 0);
v_snd_6828_ = lean_ctor_get(v_snd_6824_, 1);
v_isSharedCheck_6855_ = !lean_is_exclusive(v_snd_6824_);
if (v_isSharedCheck_6855_ == 0)
{
v___x_6830_ = v_snd_6824_;
v_isShared_6831_ = v_isSharedCheck_6855_;
goto v_resetjp_6829_;
}
else
{
lean_inc(v_snd_6828_);
lean_inc(v_fst_6827_);
lean_dec(v_snd_6824_);
v___x_6830_ = lean_box(0);
v_isShared_6831_ = v_isSharedCheck_6855_;
goto v_resetjp_6829_;
}
v_resetjp_6829_:
{
lean_object* v_result_6833_; 
if (v_includeDefinition_6816_ == 0)
{
lean_del_object(v___x_6830_);
v_result_6833_ = v_b_6820_;
goto v___jp_6832_;
}
else
{
lean_object* v_definition_x3f_6841_; 
v_definition_x3f_6841_ = lean_ctor_get(v_fst_6827_, 0);
if (lean_obj_tag(v_definition_x3f_6841_) == 0)
{
lean_del_object(v___x_6830_);
v_result_6833_ = v_b_6820_;
goto v___jp_6832_;
}
else
{
lean_object* v_val_6842_; lean_object* v___y_6844_; lean_object* v___x_6851_; 
v_val_6842_ = lean_ctor_get(v_definition_x3f_6841_, 0);
v___x_6851_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6842_);
if (lean_obj_tag(v___x_6851_) == 0)
{
lean_object* v___x_6852_; 
v___x_6852_ = lean_box(0);
v___y_6844_ = v___x_6852_;
goto v___jp_6843_;
}
else
{
lean_object* v_val_6853_; lean_object* v___x_6854_; 
v_val_6853_ = lean_ctor_get(v___x_6851_, 0);
lean_inc(v_val_6853_);
lean_dec_ref_known(v___x_6851_, 1);
v___x_6854_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6828_, v_val_6853_);
v___y_6844_ = v___x_6854_;
goto v___jp_6843_;
}
v___jp_6843_:
{
lean_object* v___x_6845_; lean_object* v___x_6847_; 
v___x_6845_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6842_);
lean_inc(v_fst_6825_);
if (v_isShared_6831_ == 0)
{
lean_ctor_set(v___x_6830_, 1, v___x_6845_);
lean_ctor_set(v___x_6830_, 0, v_fst_6825_);
v___x_6847_ = v___x_6830_;
goto v_reusejp_6846_;
}
else
{
lean_object* v_reuseFailAlloc_6850_; 
v_reuseFailAlloc_6850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6850_, 0, v_fst_6825_);
lean_ctor_set(v_reuseFailAlloc_6850_, 1, v___x_6845_);
v___x_6847_ = v_reuseFailAlloc_6850_;
goto v_reusejp_6846_;
}
v_reusejp_6846_:
{
lean_object* v___x_6848_; lean_object* v___x_6849_; 
lean_inc(v_fst_6826_);
v___x_6848_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6848_, 0, v___x_6847_);
lean_ctor_set(v___x_6848_, 1, v_fst_6826_);
lean_ctor_set(v___x_6848_, 2, v___y_6844_);
v___x_6849_ = lean_array_push(v_b_6820_, v___x_6848_);
v_result_6833_ = v___x_6849_;
goto v___jp_6832_;
}
}
}
}
v___jp_6832_:
{
lean_object* v_usages_6834_; size_t v_sz_6835_; size_t v___x_6836_; lean_object* v___x_6837_; size_t v___x_6838_; size_t v___x_6839_; 
v_usages_6834_ = lean_ctor_get(v_fst_6827_, 1);
lean_inc_ref(v_usages_6834_);
lean_dec(v_fst_6827_);
v_sz_6835_ = lean_array_size(v_usages_6834_);
v___x_6836_ = ((size_t)0ULL);
lean_inc(v_fst_6826_);
lean_inc(v_fst_6825_);
v___x_6837_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_6825_, v_fst_6826_, v_snd_6828_, v_usages_6834_, v_sz_6835_, v___x_6836_, v_result_6833_);
lean_dec_ref(v_usages_6834_);
lean_dec(v_snd_6828_);
v___x_6838_ = ((size_t)1ULL);
v___x_6839_ = lean_usize_add(v_i_6819_, v___x_6838_);
v_i_6819_ = v___x_6839_;
v_b_6820_ = v___x_6837_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_6856_, lean_object* v_as_6857_, lean_object* v_sz_6858_, lean_object* v_i_6859_, lean_object* v_b_6860_){
_start:
{
uint8_t v_includeDefinition_boxed_6861_; size_t v_sz_boxed_6862_; size_t v_i_boxed_6863_; lean_object* v_res_6864_; 
v_includeDefinition_boxed_6861_ = lean_unbox(v_includeDefinition_6856_);
v_sz_boxed_6862_ = lean_unbox_usize(v_sz_6858_);
lean_dec(v_sz_6858_);
v_i_boxed_6863_ = lean_unbox_usize(v_i_6859_);
lean_dec(v_i_6859_);
v_res_6864_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_6861_, v_as_6857_, v_sz_boxed_6862_, v_i_boxed_6863_, v_b_6860_);
lean_dec_ref(v_as_6857_);
return v_res_6864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_6867_, lean_object* v_ident_6868_, uint8_t v_includeDefinition_6869_){
_start:
{
lean_object* v_result_6870_; lean_object* v___x_6871_; size_t v_sz_6872_; size_t v___x_6873_; lean_object* v___x_6874_; 
v_result_6870_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_6871_ = l_Lean_Server_References_allRefsFor(v_self_6867_, v_ident_6868_);
v_sz_6872_ = lean_array_size(v___x_6871_);
v___x_6873_ = ((size_t)0ULL);
v___x_6874_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_6869_, v___x_6871_, v_sz_6872_, v___x_6873_, v_result_6870_);
lean_dec_ref(v___x_6871_);
return v___x_6874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_6875_, lean_object* v_ident_6876_, lean_object* v_includeDefinition_6877_){
_start:
{
uint8_t v_includeDefinition_boxed_6878_; lean_object* v_res_6879_; 
v_includeDefinition_boxed_6878_ = lean_unbox(v_includeDefinition_6877_);
v_res_6879_ = l_Lean_Server_References_referringTo(v_self_6875_, v_ident_6876_, v_includeDefinition_boxed_6878_);
return v_res_6879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_6883_, size_t v_sz_6884_, size_t v_i_6885_, lean_object* v_b_6886_){
_start:
{
uint8_t v___x_6887_; 
v___x_6887_ = lean_usize_dec_lt(v_i_6885_, v_sz_6884_);
if (v___x_6887_ == 0)
{
lean_inc_ref(v_b_6886_);
return v_b_6886_;
}
else
{
lean_object* v_a_6888_; lean_object* v_snd_6889_; lean_object* v_snd_6890_; lean_object* v_fst_6891_; lean_object* v_fst_6892_; lean_object* v_fst_6893_; lean_object* v_snd_6894_; lean_object* v___x_6896_; uint8_t v_isShared_6897_; uint8_t v_isSharedCheck_6932_; 
v_a_6888_ = lean_array_uget_borrowed(v_as_6883_, v_i_6885_);
v_snd_6889_ = lean_ctor_get(v_a_6888_, 1);
v_snd_6890_ = lean_ctor_get(v_snd_6889_, 1);
lean_inc(v_snd_6890_);
v_fst_6891_ = lean_ctor_get(v_snd_6890_, 0);
lean_inc(v_fst_6891_);
v_fst_6892_ = lean_ctor_get(v_a_6888_, 0);
v_fst_6893_ = lean_ctor_get(v_snd_6889_, 0);
v_snd_6894_ = lean_ctor_get(v_snd_6890_, 1);
v_isSharedCheck_6932_ = !lean_is_exclusive(v_snd_6890_);
if (v_isSharedCheck_6932_ == 0)
{
lean_object* v_unused_6933_; 
v_unused_6933_ = lean_ctor_get(v_snd_6890_, 0);
lean_dec(v_unused_6933_);
v___x_6896_ = v_snd_6890_;
v_isShared_6897_ = v_isSharedCheck_6932_;
goto v_resetjp_6895_;
}
else
{
lean_inc(v_snd_6894_);
lean_dec(v_snd_6890_);
v___x_6896_ = lean_box(0);
v_isShared_6897_ = v_isSharedCheck_6932_;
goto v_resetjp_6895_;
}
v_resetjp_6895_:
{
lean_object* v_definition_x3f_6898_; lean_object* v___x_6900_; uint8_t v_isShared_6901_; uint8_t v_isSharedCheck_6930_; 
v_definition_x3f_6898_ = lean_ctor_get(v_fst_6891_, 0);
v_isSharedCheck_6930_ = !lean_is_exclusive(v_fst_6891_);
if (v_isSharedCheck_6930_ == 0)
{
lean_object* v_unused_6931_; 
v_unused_6931_ = lean_ctor_get(v_fst_6891_, 1);
lean_dec(v_unused_6931_);
v___x_6900_ = v_fst_6891_;
v_isShared_6901_ = v_isSharedCheck_6930_;
goto v_resetjp_6899_;
}
else
{
lean_inc(v_definition_x3f_6898_);
lean_dec(v_fst_6891_);
v___x_6900_ = lean_box(0);
v_isShared_6901_ = v_isSharedCheck_6930_;
goto v_resetjp_6899_;
}
v_resetjp_6899_:
{
lean_object* v___x_6902_; 
v___x_6902_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_6898_) == 0)
{
lean_object* v___x_6903_; size_t v___x_6904_; size_t v___x_6905_; 
lean_del_object(v___x_6900_);
lean_del_object(v___x_6896_);
lean_dec(v_snd_6894_);
v___x_6903_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_6904_ = ((size_t)1ULL);
v___x_6905_ = lean_usize_add(v_i_6885_, v___x_6904_);
v_i_6885_ = v___x_6905_;
v_b_6886_ = v___x_6903_;
goto _start;
}
else
{
lean_object* v_val_6907_; lean_object* v___x_6909_; uint8_t v_isShared_6910_; uint8_t v_isSharedCheck_6929_; 
v_val_6907_ = lean_ctor_get(v_definition_x3f_6898_, 0);
v_isSharedCheck_6929_ = !lean_is_exclusive(v_definition_x3f_6898_);
if (v_isSharedCheck_6929_ == 0)
{
v___x_6909_ = v_definition_x3f_6898_;
v_isShared_6910_ = v_isSharedCheck_6929_;
goto v_resetjp_6908_;
}
else
{
lean_inc(v_val_6907_);
lean_dec(v_definition_x3f_6898_);
v___x_6909_ = lean_box(0);
v_isShared_6910_ = v_isSharedCheck_6929_;
goto v_resetjp_6908_;
}
v_resetjp_6908_:
{
lean_object* v___y_6912_; lean_object* v___x_6925_; 
v___x_6925_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_6907_);
if (lean_obj_tag(v___x_6925_) == 0)
{
lean_object* v___x_6926_; 
lean_dec(v_snd_6894_);
v___x_6926_ = lean_box(0);
v___y_6912_ = v___x_6926_;
goto v___jp_6911_;
}
else
{
lean_object* v_val_6927_; lean_object* v___x_6928_; 
v_val_6927_ = lean_ctor_get(v___x_6925_, 0);
lean_inc(v_val_6927_);
lean_dec_ref_known(v___x_6925_, 1);
v___x_6928_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_6894_, v_val_6927_);
lean_dec(v_snd_6894_);
v___y_6912_ = v___x_6928_;
goto v___jp_6911_;
}
v___jp_6911_:
{
lean_object* v___x_6913_; lean_object* v___x_6915_; 
v___x_6913_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6907_);
lean_dec(v_val_6907_);
lean_inc(v_fst_6892_);
if (v_isShared_6901_ == 0)
{
lean_ctor_set(v___x_6900_, 1, v___x_6913_);
lean_ctor_set(v___x_6900_, 0, v_fst_6892_);
v___x_6915_ = v___x_6900_;
goto v_reusejp_6914_;
}
else
{
lean_object* v_reuseFailAlloc_6924_; 
v_reuseFailAlloc_6924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6924_, 0, v_fst_6892_);
lean_ctor_set(v_reuseFailAlloc_6924_, 1, v___x_6913_);
v___x_6915_ = v_reuseFailAlloc_6924_;
goto v_reusejp_6914_;
}
v_reusejp_6914_:
{
lean_object* v___x_6916_; lean_object* v___x_6918_; 
lean_inc(v_fst_6893_);
v___x_6916_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6916_, 0, v___x_6915_);
lean_ctor_set(v___x_6916_, 1, v_fst_6893_);
lean_ctor_set(v___x_6916_, 2, v___y_6912_);
if (v_isShared_6910_ == 0)
{
lean_ctor_set(v___x_6909_, 0, v___x_6916_);
v___x_6918_ = v___x_6909_;
goto v_reusejp_6917_;
}
else
{
lean_object* v_reuseFailAlloc_6923_; 
v_reuseFailAlloc_6923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6923_, 0, v___x_6916_);
v___x_6918_ = v_reuseFailAlloc_6923_;
goto v_reusejp_6917_;
}
v_reusejp_6917_:
{
lean_object* v___x_6919_; lean_object* v___x_6921_; 
v___x_6919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6919_, 0, v___x_6918_);
if (v_isShared_6897_ == 0)
{
lean_ctor_set(v___x_6896_, 1, v___x_6902_);
lean_ctor_set(v___x_6896_, 0, v___x_6919_);
v___x_6921_ = v___x_6896_;
goto v_reusejp_6920_;
}
else
{
lean_object* v_reuseFailAlloc_6922_; 
v_reuseFailAlloc_6922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6922_, 0, v___x_6919_);
lean_ctor_set(v_reuseFailAlloc_6922_, 1, v___x_6902_);
v___x_6921_ = v_reuseFailAlloc_6922_;
goto v_reusejp_6920_;
}
v_reusejp_6920_:
{
return v___x_6921_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_6934_, lean_object* v_sz_6935_, lean_object* v_i_6936_, lean_object* v_b_6937_){
_start:
{
size_t v_sz_boxed_6938_; size_t v_i_boxed_6939_; lean_object* v_res_6940_; 
v_sz_boxed_6938_ = lean_unbox_usize(v_sz_6935_);
lean_dec(v_sz_6935_);
v_i_boxed_6939_ = lean_unbox_usize(v_i_6936_);
lean_dec(v_i_6936_);
v_res_6940_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_6934_, v_sz_boxed_6938_, v_i_boxed_6939_, v_b_6937_);
lean_dec_ref(v_b_6937_);
lean_dec_ref(v_as_6934_);
return v_res_6940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_6941_, lean_object* v_ident_6942_){
_start:
{
lean_object* v___x_6943_; lean_object* v___x_6944_; lean_object* v___x_6945_; size_t v_sz_6946_; size_t v___x_6947_; lean_object* v___x_6948_; lean_object* v_fst_6949_; 
v___x_6943_ = l_Lean_Server_References_allRefsFor(v_self_6941_, v_ident_6942_);
v___x_6944_ = lean_box(0);
v___x_6945_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_6946_ = lean_array_size(v___x_6943_);
v___x_6947_ = ((size_t)0ULL);
v___x_6948_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_6943_, v_sz_6946_, v___x_6947_, v___x_6945_);
lean_dec_ref(v___x_6943_);
v_fst_6949_ = lean_ctor_get(v___x_6948_, 0);
lean_inc(v_fst_6949_);
lean_dec_ref(v___x_6948_);
if (lean_obj_tag(v_fst_6949_) == 0)
{
return v___x_6944_;
}
else
{
lean_object* v_val_6950_; 
v_val_6950_ = lean_ctor_get(v_fst_6949_, 0);
lean_inc(v_val_6950_);
lean_dec_ref_known(v_fst_6949_, 1);
return v_val_6950_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_6951_, lean_object* v_a_6952_, lean_object* v_fst_6953_, lean_object* v_init_6954_, lean_object* v_x_6955_){
_start:
{
if (lean_obj_tag(v_x_6955_) == 0)
{
lean_object* v_k_6957_; lean_object* v_v_6958_; lean_object* v_l_6959_; lean_object* v_r_6960_; lean_object* v___x_6961_; 
v_k_6957_ = lean_ctor_get(v_x_6955_, 1);
lean_inc(v_k_6957_);
v_v_6958_ = lean_ctor_get(v_x_6955_, 2);
lean_inc(v_v_6958_);
v_l_6959_ = lean_ctor_get(v_x_6955_, 3);
lean_inc(v_l_6959_);
v_r_6960_ = lean_ctor_get(v_x_6955_, 4);
lean_inc(v_r_6960_);
lean_dec_ref_known(v_x_6955_, 5);
lean_inc_ref(v_fst_6953_);
lean_inc(v_a_6952_);
lean_inc_ref(v_filterMapIdent_6951_);
v___x_6961_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6951_, v_a_6952_, v_fst_6953_, v_init_6954_, v_l_6959_);
if (lean_obj_tag(v_k_6957_) == 0)
{
lean_object* v_definition_x3f_6962_; 
v_definition_x3f_6962_ = lean_ctor_get(v_v_6958_, 0);
lean_inc(v_definition_x3f_6962_);
lean_dec(v_v_6958_);
if (lean_obj_tag(v_definition_x3f_6962_) == 0)
{
lean_object* v_a_6963_; 
lean_dec_ref_known(v_k_6957_, 2);
v_a_6963_ = lean_ctor_get(v___x_6961_, 0);
lean_inc(v_a_6963_);
lean_dec_ref(v___x_6961_);
v_init_6954_ = v_a_6963_;
v_x_6955_ = v_r_6960_;
goto _start;
}
else
{
lean_object* v_a_6965_; lean_object* v_identName_6966_; lean_object* v_val_6967_; lean_object* v___x_6968_; lean_object* v___x_6969_; 
v_a_6965_ = lean_ctor_get(v___x_6961_, 0);
lean_inc(v_a_6965_);
lean_dec_ref(v___x_6961_);
v_identName_6966_ = lean_ctor_get(v_k_6957_, 1);
lean_inc_ref(v_identName_6966_);
lean_dec_ref_known(v_k_6957_, 2);
v_val_6967_ = lean_ctor_get(v_definition_x3f_6962_, 0);
lean_inc(v_val_6967_);
lean_dec_ref_known(v_definition_x3f_6962_, 1);
v___x_6968_ = l_String_toName(v_identName_6966_);
lean_inc_ref(v_filterMapIdent_6951_);
v___x_6969_ = lean_apply_1(v_filterMapIdent_6951_, v___x_6968_);
if (lean_obj_tag(v___x_6969_) == 0)
{
lean_dec(v_val_6967_);
v_init_6954_ = v_a_6965_;
v_x_6955_ = v_r_6960_;
goto _start;
}
else
{
lean_object* v_val_6971_; lean_object* v___x_6972_; lean_object* v___x_6973_; lean_object* v___x_6974_; 
v_val_6971_ = lean_ctor_get(v___x_6969_, 0);
lean_inc(v_val_6971_);
lean_dec_ref_known(v___x_6969_, 1);
v___x_6972_ = l_Lean_Lsp_RefInfo_Location_range(v_val_6967_);
lean_dec(v_val_6967_);
lean_inc_ref(v_fst_6953_);
lean_inc(v_a_6952_);
v___x_6973_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6973_, 0, v_a_6952_);
lean_ctor_set(v___x_6973_, 1, v_fst_6953_);
lean_ctor_set(v___x_6973_, 2, v_val_6971_);
lean_ctor_set(v___x_6973_, 3, v___x_6972_);
v___x_6974_ = lean_array_push(v_a_6965_, v___x_6973_);
v_init_6954_ = v___x_6974_;
v_x_6955_ = v_r_6960_;
goto _start;
}
}
}
else
{
lean_object* v_a_6976_; 
lean_dec_ref_known(v_k_6957_, 2);
lean_dec(v_v_6958_);
v_a_6976_ = lean_ctor_get(v___x_6961_, 0);
lean_inc(v_a_6976_);
lean_dec_ref(v___x_6961_);
v_init_6954_ = v_a_6976_;
v_x_6955_ = v_r_6960_;
goto _start;
}
}
else
{
lean_object* v___x_6978_; 
lean_dec_ref(v_fst_6953_);
lean_dec(v_a_6952_);
lean_dec_ref(v_filterMapIdent_6951_);
v___x_6978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6978_, 0, v_init_6954_);
return v___x_6978_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_6979_, lean_object* v_a_6980_, lean_object* v_fst_6981_, lean_object* v_init_6982_, lean_object* v_x_6983_, lean_object* v___y_6984_){
_start:
{
lean_object* v_res_6985_; 
v_res_6985_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6979_, v_a_6980_, v_fst_6981_, v_init_6982_, v_x_6983_);
return v_res_6985_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_6986_, lean_object* v_cancelTk_x3f_6987_, lean_object* v_init_6988_, lean_object* v_x_6989_){
_start:
{
lean_object* v_d_6992_; 
if (lean_obj_tag(v_x_6989_) == 0)
{
lean_object* v_k_6994_; lean_object* v_v_6995_; lean_object* v_l_6996_; lean_object* v_r_6997_; lean_object* v___x_6998_; lean_object* v_val_7000_; lean_object* v___x_7003_; 
v_k_6994_ = lean_ctor_get(v_x_6989_, 1);
lean_inc(v_k_6994_);
v_v_6995_ = lean_ctor_get(v_x_6989_, 2);
lean_inc(v_v_6995_);
v_l_6996_ = lean_ctor_get(v_x_6989_, 3);
lean_inc(v_l_6996_);
v_r_6997_ = lean_ctor_get(v_x_6989_, 4);
lean_inc(v_r_6997_);
lean_dec_ref_known(v_x_6989_, 5);
v___x_6998_ = lean_box(0);
lean_inc(v_cancelTk_x3f_6987_);
lean_inc_ref(v_filterMapIdent_6986_);
v___x_7003_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_6986_, v_cancelTk_x3f_6987_, v_init_6988_, v_l_6996_);
if (lean_obj_tag(v___x_7003_) == 0)
{
lean_object* v_a_7004_; 
lean_dec(v_r_6997_);
lean_dec(v_v_6995_);
lean_dec(v_k_6994_);
lean_dec(v_cancelTk_x3f_6987_);
lean_dec_ref(v_filterMapIdent_6986_);
v_a_7004_ = lean_ctor_get(v___x_7003_, 0);
lean_inc(v_a_7004_);
lean_dec_ref_known(v___x_7003_, 1);
v_d_6992_ = v_a_7004_;
goto v___jp_6991_;
}
else
{
lean_object* v_snd_7005_; lean_object* v_a_7006_; lean_object* v_fst_7007_; lean_object* v_fst_7008_; lean_object* v_snd_7009_; lean_object* v___x_7011_; uint8_t v_isShared_7012_; uint8_t v_isSharedCheck_7029_; 
v_snd_7005_ = lean_ctor_get(v_v_6995_, 1);
lean_inc(v_snd_7005_);
v_a_7006_ = lean_ctor_get(v___x_7003_, 0);
lean_inc(v_a_7006_);
lean_dec_ref_known(v___x_7003_, 1);
v_fst_7007_ = lean_ctor_get(v_v_6995_, 0);
lean_inc(v_fst_7007_);
lean_dec(v_v_6995_);
v_fst_7008_ = lean_ctor_get(v_snd_7005_, 0);
lean_inc(v_fst_7008_);
lean_dec(v_snd_7005_);
v_snd_7009_ = lean_ctor_get(v_a_7006_, 1);
v_isSharedCheck_7029_ = !lean_is_exclusive(v_a_7006_);
if (v_isSharedCheck_7029_ == 0)
{
lean_object* v_unused_7030_; 
v_unused_7030_ = lean_ctor_get(v_a_7006_, 0);
lean_dec(v_unused_7030_);
v___x_7011_ = v_a_7006_;
v_isShared_7012_ = v_isSharedCheck_7029_;
goto v_resetjp_7010_;
}
else
{
lean_inc(v_snd_7009_);
lean_dec(v_a_7006_);
v___x_7011_ = lean_box(0);
v_isShared_7012_ = v_isSharedCheck_7029_;
goto v_resetjp_7010_;
}
v_resetjp_7010_:
{
if (lean_obj_tag(v_cancelTk_x3f_6987_) == 0)
{
lean_del_object(v___x_7011_);
goto v___jp_7013_;
}
else
{
lean_object* v_val_7016_; uint8_t v___x_7017_; 
v_val_7016_ = lean_ctor_get(v_cancelTk_x3f_6987_, 0);
v___x_7017_ = l_IO_CancelToken_isSet(v_val_7016_);
if (v___x_7017_ == 0)
{
lean_del_object(v___x_7011_);
goto v___jp_7013_;
}
else
{
lean_object* v___x_7019_; uint8_t v_isShared_7020_; uint8_t v_isSharedCheck_7027_; 
lean_dec(v_fst_7008_);
lean_dec(v_fst_7007_);
lean_dec(v_r_6997_);
lean_dec(v_k_6994_);
lean_dec_ref(v_filterMapIdent_6986_);
v_isSharedCheck_7027_ = !lean_is_exclusive(v_cancelTk_x3f_6987_);
if (v_isSharedCheck_7027_ == 0)
{
lean_object* v_unused_7028_; 
v_unused_7028_ = lean_ctor_get(v_cancelTk_x3f_6987_, 0);
lean_dec(v_unused_7028_);
v___x_7019_ = v_cancelTk_x3f_6987_;
v_isShared_7020_ = v_isSharedCheck_7027_;
goto v_resetjp_7018_;
}
else
{
lean_dec(v_cancelTk_x3f_6987_);
v___x_7019_ = lean_box(0);
v_isShared_7020_ = v_isSharedCheck_7027_;
goto v_resetjp_7018_;
}
v_resetjp_7018_:
{
lean_object* v___x_7022_; 
lean_inc(v_snd_7009_);
if (v_isShared_7020_ == 0)
{
lean_ctor_set(v___x_7019_, 0, v_snd_7009_);
v___x_7022_ = v___x_7019_;
goto v_reusejp_7021_;
}
else
{
lean_object* v_reuseFailAlloc_7026_; 
v_reuseFailAlloc_7026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7026_, 0, v_snd_7009_);
v___x_7022_ = v_reuseFailAlloc_7026_;
goto v_reusejp_7021_;
}
v_reusejp_7021_:
{
lean_object* v___x_7024_; 
if (v_isShared_7012_ == 0)
{
lean_ctor_set(v___x_7011_, 0, v___x_7022_);
v___x_7024_ = v___x_7011_;
goto v_reusejp_7023_;
}
else
{
lean_object* v_reuseFailAlloc_7025_; 
v_reuseFailAlloc_7025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7025_, 0, v___x_7022_);
lean_ctor_set(v_reuseFailAlloc_7025_, 1, v_snd_7009_);
v___x_7024_ = v_reuseFailAlloc_7025_;
goto v_reusejp_7023_;
}
v_reusejp_7023_:
{
v_d_6992_ = v___x_7024_;
goto v___jp_6991_;
}
}
}
}
}
v___jp_7013_:
{
lean_object* v___x_7014_; lean_object* v_a_7015_; 
lean_inc_ref(v_filterMapIdent_6986_);
v___x_7014_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_6986_, v_k_6994_, v_fst_7007_, v_snd_7009_, v_fst_7008_);
v_a_7015_ = lean_ctor_get(v___x_7014_, 0);
lean_inc(v_a_7015_);
lean_dec_ref(v___x_7014_);
v_val_7000_ = v_a_7015_;
goto v___jp_6999_;
}
}
}
v___jp_6999_:
{
lean_object* v___x_7001_; 
v___x_7001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7001_, 0, v___x_6998_);
lean_ctor_set(v___x_7001_, 1, v_val_7000_);
v_init_6988_ = v___x_7001_;
v_x_6989_ = v_r_6997_;
goto _start;
}
}
else
{
lean_object* v___x_7031_; 
lean_dec(v_cancelTk_x3f_6987_);
lean_dec_ref(v_filterMapIdent_6986_);
v___x_7031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7031_, 0, v_init_6988_);
return v___x_7031_;
}
v___jp_6991_:
{
lean_object* v___x_6993_; 
v___x_6993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6993_, 0, v_d_6992_);
return v___x_6993_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_7032_, lean_object* v_cancelTk_x3f_7033_, lean_object* v_init_7034_, lean_object* v_x_7035_, lean_object* v___y_7036_){
_start:
{
lean_object* v_res_7037_; 
v_res_7037_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7032_, v_cancelTk_x3f_7033_, v_init_7034_, v_x_7035_);
return v_res_7037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_7043_, lean_object* v_filterMapIdent_7044_, lean_object* v_cancelTk_x3f_7045_){
_start:
{
lean_object* v_val_7048_; lean_object* v___x_7052_; lean_object* v___x_7053_; lean_object* v___x_7054_; lean_object* v_a_7055_; 
v___x_7052_ = l_Lean_Server_References_allRefs(v_self_7043_);
v___x_7053_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_7054_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7044_, v_cancelTk_x3f_7045_, v___x_7053_, v___x_7052_);
v_a_7055_ = lean_ctor_get(v___x_7054_, 0);
lean_inc(v_a_7055_);
lean_dec_ref(v___x_7054_);
v_val_7048_ = v_a_7055_;
goto v___jp_7047_;
v___jp_7047_:
{
lean_object* v_fst_7049_; 
v_fst_7049_ = lean_ctor_get(v_val_7048_, 0);
if (lean_obj_tag(v_fst_7049_) == 0)
{
lean_object* v_snd_7050_; 
v_snd_7050_ = lean_ctor_get(v_val_7048_, 1);
lean_inc(v_snd_7050_);
lean_dec_ref(v_val_7048_);
return v_snd_7050_;
}
else
{
lean_object* v_val_7051_; 
lean_inc_ref(v_fst_7049_);
lean_dec_ref(v_val_7048_);
v_val_7051_ = lean_ctor_get(v_fst_7049_, 0);
lean_inc(v_val_7051_);
lean_dec_ref_known(v_fst_7049_, 1);
return v_val_7051_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_7056_, lean_object* v_filterMapIdent_7057_, lean_object* v_cancelTk_x3f_7058_, lean_object* v_a_7059_){
_start:
{
lean_object* v_res_7060_; 
v_res_7060_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7056_, v_filterMapIdent_7057_, v_cancelTk_x3f_7058_);
return v_res_7060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_7061_, lean_object* v_self_7062_, lean_object* v_filterMapIdent_7063_, lean_object* v_cancelTk_x3f_7064_){
_start:
{
lean_object* v___x_7066_; 
v___x_7066_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_7062_, v_filterMapIdent_7063_, v_cancelTk_x3f_7064_);
return v___x_7066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_7067_, lean_object* v_self_7068_, lean_object* v_filterMapIdent_7069_, lean_object* v_cancelTk_x3f_7070_, lean_object* v_a_7071_){
_start:
{
lean_object* v_res_7072_; 
v_res_7072_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_7067_, v_self_7068_, v_filterMapIdent_7069_, v_cancelTk_x3f_7070_);
return v_res_7072_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_7073_, lean_object* v_filterMapIdent_7074_, lean_object* v_a_7075_, lean_object* v_fst_7076_, lean_object* v_init_7077_, lean_object* v_x_7078_){
_start:
{
lean_object* v___x_7080_; 
v___x_7080_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_7074_, v_a_7075_, v_fst_7076_, v_init_7077_, v_x_7078_);
return v___x_7080_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_7081_, lean_object* v_filterMapIdent_7082_, lean_object* v_a_7083_, lean_object* v_fst_7084_, lean_object* v_init_7085_, lean_object* v_x_7086_, lean_object* v___y_7087_){
_start:
{
lean_object* v_res_7088_; 
v_res_7088_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_7081_, v_filterMapIdent_7082_, v_a_7083_, v_fst_7084_, v_init_7085_, v_x_7086_);
return v_res_7088_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_7089_, lean_object* v_filterMapIdent_7090_, lean_object* v_cancelTk_x3f_7091_, lean_object* v_init_7092_, lean_object* v_x_7093_){
_start:
{
lean_object* v___x_7095_; 
v___x_7095_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_7090_, v_cancelTk_x3f_7091_, v_init_7092_, v_x_7093_);
return v___x_7095_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_7096_, lean_object* v_filterMapIdent_7097_, lean_object* v_cancelTk_x3f_7098_, lean_object* v_init_7099_, lean_object* v_x_7100_, lean_object* v___y_7101_){
_start:
{
lean_object* v_res_7102_; 
v_res_7102_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_7096_, v_filterMapIdent_7097_, v_cancelTk_x3f_7098_, v_init_7099_, v_x_7100_);
return v_res_7102_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_7103_){
_start:
{
lean_object* v___x_7104_; lean_object* v___x_7105_; 
v___x_7104_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_7105_ = lean_panic_fn_borrowed(v___x_7104_, v_msg_7103_);
return v___x_7105_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_7109_; lean_object* v___x_7110_; lean_object* v___x_7111_; lean_object* v___x_7112_; lean_object* v___x_7113_; lean_object* v___x_7114_; 
v___x_7109_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_7110_ = lean_unsigned_to_nat(14u);
v___x_7111_ = lean_unsigned_to_nat(22u);
v___x_7112_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_7113_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_7114_ = l_mkPanicMessageWithDecl(v___x_7113_, v___x_7112_, v___x_7111_, v___x_7110_, v___x_7109_);
return v___x_7114_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_7115_, lean_object* v_init_7116_, lean_object* v_x_7117_){
_start:
{
if (lean_obj_tag(v_x_7117_) == 0)
{
lean_object* v_k_7118_; lean_object* v_v_7119_; lean_object* v_l_7120_; lean_object* v_r_7121_; lean_object* v___x_7122_; lean_object* v_a_7123_; lean_object* v_fst_7124_; lean_object* v_snd_7125_; lean_object* v___y_7127_; lean_object* v_index_7142_; lean_object* v___x_7143_; 
v_k_7118_ = lean_ctor_get(v_x_7117_, 1);
v_v_7119_ = lean_ctor_get(v_x_7117_, 2);
v_l_7120_ = lean_ctor_get(v_x_7117_, 3);
v_r_7121_ = lean_ctor_get(v_x_7117_, 4);
v___x_7122_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7115_, v_init_7116_, v_l_7120_);
v_a_7123_ = lean_ctor_get(v___x_7122_, 0);
lean_inc(v_a_7123_);
lean_dec_ref(v___x_7122_);
v_fst_7124_ = lean_ctor_get(v_v_7119_, 0);
v_snd_7125_ = lean_ctor_get(v_v_7119_, 1);
v_index_7142_ = lean_ctor_get(v_snd_7125_, 1);
v___x_7143_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_7142_, v_requestedMod_7115_);
if (lean_obj_tag(v___x_7143_) == 0)
{
v_init_7116_ = v_a_7123_;
v_x_7117_ = v_r_7121_;
goto _start;
}
else
{
lean_object* v_val_7145_; lean_object* v___x_7146_; 
v_val_7145_ = lean_ctor_get(v___x_7143_, 0);
lean_inc(v_val_7145_);
lean_dec_ref_known(v___x_7143_, 1);
v___x_7146_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_7145_);
lean_dec(v_val_7145_);
if (lean_obj_tag(v___x_7146_) == 0)
{
lean_object* v___x_7147_; lean_object* v___x_7148_; 
v___x_7147_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_7148_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_7147_);
v___y_7127_ = v___x_7148_;
goto v___jp_7126_;
}
else
{
lean_object* v_val_7149_; 
v_val_7149_ = lean_ctor_get(v___x_7146_, 0);
lean_inc(v_val_7149_);
lean_dec_ref_known(v___x_7146_, 1);
v___y_7127_ = v_val_7149_;
goto v___jp_7126_;
}
}
v___jp_7126_:
{
uint8_t v_isAll_7128_; uint8_t v_isPrivate_7129_; uint8_t v_metaKind_7130_; lean_object* v___x_7132_; uint8_t v_isShared_7133_; uint8_t v_isSharedCheck_7139_; 
v_isAll_7128_ = lean_ctor_get_uint8(v___y_7127_, sizeof(void*)*2);
v_isPrivate_7129_ = lean_ctor_get_uint8(v___y_7127_, sizeof(void*)*2 + 1);
v_metaKind_7130_ = lean_ctor_get_uint8(v___y_7127_, sizeof(void*)*2 + 2);
v_isSharedCheck_7139_ = !lean_is_exclusive(v___y_7127_);
if (v_isSharedCheck_7139_ == 0)
{
lean_object* v_unused_7140_; lean_object* v_unused_7141_; 
v_unused_7140_ = lean_ctor_get(v___y_7127_, 1);
lean_dec(v_unused_7140_);
v_unused_7141_ = lean_ctor_get(v___y_7127_, 0);
lean_dec(v_unused_7141_);
v___x_7132_ = v___y_7127_;
v_isShared_7133_ = v_isSharedCheck_7139_;
goto v_resetjp_7131_;
}
else
{
lean_dec(v___y_7127_);
v___x_7132_ = lean_box(0);
v_isShared_7133_ = v_isSharedCheck_7139_;
goto v_resetjp_7131_;
}
v_resetjp_7131_:
{
lean_object* v___x_7135_; 
lean_inc(v_fst_7124_);
lean_inc(v_k_7118_);
if (v_isShared_7133_ == 0)
{
lean_ctor_set(v___x_7132_, 1, v_fst_7124_);
lean_ctor_set(v___x_7132_, 0, v_k_7118_);
v___x_7135_ = v___x_7132_;
goto v_reusejp_7134_;
}
else
{
lean_object* v_reuseFailAlloc_7138_; 
v_reuseFailAlloc_7138_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_7138_, 0, v_k_7118_);
lean_ctor_set(v_reuseFailAlloc_7138_, 1, v_fst_7124_);
lean_ctor_set_uint8(v_reuseFailAlloc_7138_, sizeof(void*)*2, v_isAll_7128_);
lean_ctor_set_uint8(v_reuseFailAlloc_7138_, sizeof(void*)*2 + 1, v_isPrivate_7129_);
lean_ctor_set_uint8(v_reuseFailAlloc_7138_, sizeof(void*)*2 + 2, v_metaKind_7130_);
v___x_7135_ = v_reuseFailAlloc_7138_;
goto v_reusejp_7134_;
}
v_reusejp_7134_:
{
lean_object* v___x_7136_; 
v___x_7136_ = lean_array_push(v_a_7123_, v___x_7135_);
v_init_7116_ = v___x_7136_;
v_x_7117_ = v_r_7121_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_7150_; 
v___x_7150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7150_, 0, v_init_7116_);
return v___x_7150_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_7151_, lean_object* v_init_7152_, lean_object* v_x_7153_){
_start:
{
lean_object* v_res_7154_; 
v_res_7154_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7151_, v_init_7152_, v_x_7153_);
lean_dec(v_x_7153_);
lean_dec(v_requestedMod_7151_);
return v_res_7154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_7155_, lean_object* v_requestedMod_7156_){
_start:
{
lean_object* v_result_7157_; lean_object* v___x_7158_; lean_object* v___x_7159_; lean_object* v_a_7160_; 
v_result_7157_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_7158_ = l_Lean_Server_References_allDirectImports(v_self_7155_);
v___x_7159_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_7156_, v_result_7157_, v___x_7158_);
lean_dec(v___x_7158_);
v_a_7160_ = lean_ctor_get(v___x_7159_, 0);
lean_inc(v_a_7160_);
lean_dec_ref(v___x_7159_);
return v_a_7160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_7161_, lean_object* v_requestedMod_7162_){
_start:
{
lean_object* v_res_7163_; 
v_res_7163_ = l_Lean_Server_References_importedBy(v_self_7161_, v_requestedMod_7162_);
lean_dec(v_requestedMod_7162_);
return v_res_7163_;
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
