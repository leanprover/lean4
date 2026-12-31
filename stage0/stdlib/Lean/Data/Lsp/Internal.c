// Lean compiler output
// Module: Lean.Data.Lsp.Internal
// Imports: public import Lean.Data.Lsp.Basic public import Lean.Data.JsonRpc public import Lean.Data.DeclarationRange public import Init.Data.Array.GetLit public import Init.Data.Range.Polymorphic import Init.Omega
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
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Except_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_pure___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
lean_object* l_Lean_Array_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_String_compare___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonRange_fromJson(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_List_toJson(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_toJson___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Lsp_instToJsonRange_toJson(lean_object*);
static const lean_string_object l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Lsp_instInhabitedImportInfo_default___closed__0 = (const lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instInhabitedImportInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Lsp_instInhabitedImportInfo_default___closed__1 = (const lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedImportInfo_default = (const lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedImportInfo = (const lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonImportInfo___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonImportInfo___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonImportInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonImportInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonImportInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonImportInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonImportInfo = (const lean_object*)&l_Lean_Lsp_instToJsonImportInfo___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected array, got other JSON type"};
static const lean_object* l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonImportInfo___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonImportInfo___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonImportInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonImportInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonImportInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonImportInfo = (const lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_instBEqRefIdent_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instBEqRefIdent_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instBEqRefIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instBEqRefIdent_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instBEqRefIdent___closed__0 = (const lean_object*)&l_Lean_Lsp_instBEqRefIdent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instBEqRefIdent = (const lean_object*)&l_Lean_Lsp_instBEqRefIdent___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Lsp_instHashableRefIdent_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instHashableRefIdent_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instHashableRefIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instHashableRefIdent_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instHashableRefIdent___closed__0 = (const lean_object*)&l_Lean_Lsp_instHashableRefIdent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instHashableRefIdent = (const lean_object*)&l_Lean_Lsp_instHashableRefIdent___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instInhabitedRefIdent_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value),((lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instInhabitedRefIdent_default___closed__0 = (const lean_object*)&l_Lean_Lsp_instInhabitedRefIdent_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedRefIdent_default = (const lean_object*)&l_Lean_Lsp_instInhabitedRefIdent_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedRefIdent = (const lean_object*)&l_Lean_Lsp_instInhabitedRefIdent_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instOrdRefIdent_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instOrdRefIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instOrdRefIdent_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instOrdRefIdent___closed__0 = (const lean_object*)&l_Lean_Lsp_instOrdRefIdent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instOrdRefIdent = (const lean_object*)&l_Lean_Lsp_instOrdRefIdent___closed__0_value;
static const lean_string_object l_Lean_Lsp_RefIdent_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "expected a 3-element array, got '"};
static const lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f___closed__0 = (const lean_object*)&l_Lean_Lsp_RefIdent_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lean_Lsp_RefIdent_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected 0 or 1, got '"};
static const lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f___closed__2 = (const lean_object*)&l_Lean_Lsp_RefIdent_fromJson_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f___boxed(lean_object*);
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__0;
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__1;
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__2;
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__4;
static lean_once_cell_t l_Lean_Lsp_RefIdent_toJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_RefIdent_toJson___closed__5;
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_RefIdent_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_RefIdent_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_RefIdent_instFromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_RefIdent_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefIdent_instFromJson = (const lean_object*)&l_Lean_Lsp_RefIdent_instFromJson___closed__0_value;
static const lean_closure_object l_Lean_Lsp_RefIdent_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_RefIdent_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_RefIdent_instToJson___closed__0 = (const lean_object*)&l_Lean_Lsp_RefIdent_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefIdent_instToJson = (const lean_object*)&l_Lean_Lsp_RefIdent_instToJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_range___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_selectionRange___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDeclInfo___lam__0(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonDeclInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonDeclInfo___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonDeclInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonDeclInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonDeclInfo = (const lean_object*)&l_Lean_Lsp_instToJsonDeclInfo___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected list of length 8, not length "};
static const lean_object* l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected list"};
static const lean_object* l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDeclInfo___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDeclInfo___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonDeclInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonDeclInfo___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_instFromJsonDeclInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonDeclInfo = (const lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instEmptyCollectionDecls___aux__1;
LEAN_EXPORT lean_object* l_Lean_Lsp_instEmptyCollectionDecls;
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__0 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__1 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__2 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__2_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__3 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__3_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__4 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__4_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__5 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__5_value;
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__6 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__0_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__7 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__7_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__2_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__3_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__4_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__5_value)}};
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__8 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__8_value),((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__6_value)}};
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo = (const lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonDecls___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonDecls___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instToJsonDecls___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonDecls___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonDecls___closed__1 = (const lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instToJsonDecls___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonDecls___lam__2, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__1_value),((lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instToJsonDecls___closed__2 = (const lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonDecls = (const lean_object*)&l_Lean_Lsp_instToJsonDecls___closed__2_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonDecls___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonDecls___lam__0___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDecls___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDecls___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_compare___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___lam__1___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonDecls___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDecls___lam__1___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___lam__1___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDecls___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDecls___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__2_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__3 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__3_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__4 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__4_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonDecls___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__4_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__5_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonDecls___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__5_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__6_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__1_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__2_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__3_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__7 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__7_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_bind___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__8 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__8_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonDecls___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__7_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__8_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__9 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__9_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonDecls___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonDecls___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__9_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonDecls___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__10_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonDecls = (const lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__10_value;
static const lean_ctor_object l_Lean_Lsp_RefInfo_instInhabitedLocation_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instInhabitedImportInfo_default___closed__0_value)}};
static const lean_object* l_Lean_Lsp_RefInfo_instInhabitedLocation_default___closed__0 = (const lean_object*)&l_Lean_Lsp_RefInfo_instInhabitedLocation_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefInfo_instInhabitedLocation_default = (const lean_object*)&l_Lean_Lsp_RefInfo_instInhabitedLocation_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefInfo_instInhabitedLocation = (const lean_object*)&l_Lean_Lsp_RefInfo_instInhabitedLocation_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_mk___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_range___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0_value;
static const lean_string_object l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usages"};
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonRefInfo___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonRefInfo___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__1 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonRefInfo___lam__2, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__1_value)} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__2 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__2_value;
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__3 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__3_value;
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_List_toJson, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__3_value)} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__4 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__4_value;
static const lean_closure_object l_Lean_Lsp_instToJsonRefInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonRefInfo___lam__3, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__4_value),((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__2_value),((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__1_value)} };
static const lean_object* l_Lean_Lsp_instToJsonRefInfo___closed__5 = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonRefInfo = (const lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__5_value;
static const lean_string_object l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Expected list of length 4 or 5, not "};
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRefInfo___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRefInfo___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRefInfo___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRefInfo___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonRefInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Array_fromJson_x3f___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__1_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__2_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Option_fromJson_x3f___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__2_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__3 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__3_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Array_fromJson_x3f___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__2_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__4 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__4_value;
static const lean_closure_object l_Lean_Lsp_instFromJsonRefInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonRefInfo___lam__1___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__3_value),((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__4_value),((lean_object*)&l_Lean_Lsp_instFromJsonDecls___closed__9_value),((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonRefInfo___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonRefInfo = (const lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instEmptyCollectionModuleRefs___aux__1;
LEAN_EXPORT lean_object* l_Lean_Lsp_instEmptyCollectionModuleRefs;
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_instToJsonModuleRefs___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__2___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonModuleRefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonModuleRefs___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instToJsonModuleRefs___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__0_value;
static const lean_closure_object l_Lean_Lsp_instToJsonModuleRefs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonModuleRefs___lam__0___boxed, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__0_value),((lean_object*)&l_Lean_Lsp_instToJsonRefInfo___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instToJsonModuleRefs___closed__1 = (const lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__1_value;
static const lean_closure_object l_Lean_Lsp_instToJsonModuleRefs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonModuleRefs___lam__2, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9_value),((lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__1_value)} };
static const lean_object* l_Lean_Lsp_instToJsonModuleRefs___closed__2 = (const lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonModuleRefs = (const lean_object*)&l_Lean_Lsp_instToJsonModuleRefs___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonModuleRefs___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected even-length array"};
static const lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonModuleRefs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonModuleRefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonModuleRefs___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRefInfo___closed__0_value)} };
static const lean_object* l_Lean_Lsp_instFromJsonModuleRefs___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonModuleRefs___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonModuleRefs = (const lean_object*)&l_Lean_Lsp_instFromJsonModuleRefs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Lsp"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "LeanILeanHeaderSetupInfoParams"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__3 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 71, 232, 96, 38, 120, 115, 9)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 68, 50, 73, 160, 48, 142, 108)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__8 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "isSetupFailure"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(120, 71, 255, 216, 122, 125, 37, 209)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__14 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "directImports"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(113, 107, 65, 139, 239, 150, 173, 242)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__19 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams = (const lean_object*)&l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LeanIleanInfoParams"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 203, 234, 116, 96, 81, 39, 191)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "references"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 234, 189, 66, 81, 216, 208, 197)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__7 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__7_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decls"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11_value),LEAN_SCALAR_PTR_LITERAL(44, 160, 58, 0, 137, 124, 237, 95)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__12 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__12_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanIleanInfoParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIleanInfoParams___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanIleanInfoParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanIleanInfoParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanIleanInfoParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanIleanInfoParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanIleanInfoParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanIleanInfoParams = (const lean_object*)&l_Lean_Lsp_instToJsonLeanIleanInfoParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "importClosure"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "LeanImportClosureParams"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(168, 46, 39, 145, 64, 232, 10, 239)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 59, 80, 112, 20, 250, 24, 1)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanImportClosureParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanImportClosureParams___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanImportClosureParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanImportClosureParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanImportClosureParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanImportClosureParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanImportClosureParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanImportClosureParams = (const lean_object*)&l_Lean_Lsp_instToJsonLeanImportClosureParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "staleDependency"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "LeanStaleDependencyParams"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 219, 232, 96, 172, 178, 164, 179)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 114, 98, 202, 15, 244, 42, 22)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanStaleDependencyParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanStaleDependencyParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanStaleDependencyParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanStaleDependencyParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanStaleDependencyParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanStaleDependencyParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanStaleDependencyParams = (const lean_object*)&l_Lean_Lsp_instToJsonLeanStaleDependencyParams___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_allExcept_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_allExcept_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_renamed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_renamed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__1_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "renamed"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__2_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "allExcept"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__3 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__3_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__4 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__4_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__5_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namespace"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__6_value),LEAN_SCALAR_PTR_LITERAL(29, 171, 189, 33, 127, 223, 44, 88)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__7 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__7_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "exceptions"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__8 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__8_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__8_value),LEAN_SCALAR_PTR_LITERAL(192, 220, 58, 79, 173, 93, 125, 104)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__9 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__9_value;
static const lean_array_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__7_value),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__9_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__10_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__10_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__11 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__11_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "from"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__12 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__12_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__12_value),LEAN_SCALAR_PTR_LITERAL(51, 132, 19, 107, 10, 182, 190, 14)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__13 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__13_value;
static const lean_string_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "to"};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__14 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(203, 162, 13, 215, 195, 228, 231, 139)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__15 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__15_value;
static const lean_array_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__13_value),((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__15_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__16 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__16_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__16_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__17 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__17_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonOpenNamespace_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonOpenNamespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonOpenNamespace = (const lean_object*)&l_Lean_Lsp_instFromJsonOpenNamespace___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonOpenNamespace_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonOpenNamespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonOpenNamespace_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonOpenNamespace___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonOpenNamespace___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonOpenNamespace = (const lean_object*)&l_Lean_Lsp_instToJsonOpenNamespace___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "identifier"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "LeanModuleQuery"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(173, 124, 7, 179, 233, 81, 44, 231)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 30, 163, 185, 99, 139, 146, 235)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "openNamespaces"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(84, 10, 255, 246, 172, 0, 163, 196)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanModuleQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanModuleQuery___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanModuleQuery_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanModuleQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanModuleQuery_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanModuleQuery___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanModuleQuery___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanModuleQuery = (const lean_object*)&l_Lean_Lsp_instToJsonLeanModuleQuery___closed__0_value;
static const lean_string_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "a request id needs to be a number or a string"};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__0 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__1 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "sourceRequestID"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "LeanQueryModuleParams"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(169, 1, 217, 58, 51, 228, 82, 97)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 152, 164, 59, 36, 1, 26, 169)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "queries"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(67, 69, 35, 158, 6, 191, 84, 222)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanQueryModuleParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleParams___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanQueryModuleParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanQueryModuleParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleParams___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanQueryModuleParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleParams = (const lean_object*)&l_Lean_Lsp_instToJsonLeanQueryModuleParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LeanIdentifier"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(186, 34, 237, 78, 120, 102, 249, 11)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 181, 135, 119, 7, 66, 71)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "decl"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(122, 197, 108, 116, 168, 105, 88, 191)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "isExactMatch"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(184, 254, 2, 171, 133, 246, 126, 123)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__15 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanIdentifier___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanIdentifier___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanIdentifier_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanIdentifier___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanIdentifier_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanIdentifier___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanIdentifier___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanIdentifier = (const lean_object*)&l_Lean_Lsp_instToJsonLeanIdentifier___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "queryResults"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "LeanQueryModuleResponse"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(43, 4, 13, 130, 17, 133, 248, 128)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 102, 170, 178, 152, 193, 48, 141)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanQueryModuleResponse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanQueryModuleResponse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleResponse___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanQueryModuleResponse___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleResponse = (const lean_object*)&l_Lean_Lsp_instToJsonLeanQueryModuleResponse___closed__0_value;
static const lean_array_object l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default___closed__0 = (const lean_object*)&l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default = (const lean_object*)&l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instInhabitedLeanQueryModuleResponse = (const lean_object*)&l_Lean_Lsp_instInhabitedLeanQueryModuleResponse_default___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LeanDeclIdent"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 27, 219, 221, 117, 72, 148, 223)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanDeclIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanDeclIdent___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanDeclIdent_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanDeclIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanDeclIdent_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanDeclIdent___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanDeclIdent___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanDeclIdent = (const lean_object*)&l_Lean_Lsp_instToJsonLeanDeclIdent___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "originSelectionRange"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LeanLocationLink"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 146, 238, 203, 212, 254, 171, 194)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "originSelectionRange\?"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__5_value),LEAN_SCALAR_PTR_LITERAL(113, 74, 194, 55, 146, 231, 63, 35)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "targetUri"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10_value),LEAN_SCALAR_PTR_LITERAL(175, 177, 170, 233, 220, 50, 208, 212)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__11 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "targetRange"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15_value),LEAN_SCALAR_PTR_LITERAL(45, 64, 248, 134, 128, 146, 245, 203)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__16 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__16_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "targetSelectionRange"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20_value),LEAN_SCALAR_PTR_LITERAL(152, 179, 191, 7, 212, 29, 154, 211)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__21 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__21_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__25 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__25_value;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ident\?"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__26 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__26_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__26_value),LEAN_SCALAR_PTR_LITERAL(48, 54, 166, 138, 27, 67, 37, 23)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__27 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__27_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30;
static const lean_string_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "isDefault"};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31_value),LEAN_SCALAR_PTR_LITERAL(109, 30, 229, 216, 225, 52, 237, 248)}};
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__32 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__32_value;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34;
static lean_once_cell_t l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonLeanLocationLink___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink = (const lean_object*)&l_Lean_Lsp_instFromJsonLeanLocationLink___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanLocationLink_toJson(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonLeanLocationLink___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonLeanLocationLink_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonLeanLocationLink___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonLeanLocationLink___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonLeanLocationLink = (const lean_object*)&l_Lean_Lsp_instToJsonLeanLocationLink___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonImportInfo___lam__0(lean_object* v_info_7_){
_start:
{
lean_object* v_module_8_; uint8_t v_isPrivate_9_; uint8_t v_isAll_10_; uint8_t v_isMeta_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v_module_8_ = lean_ctor_get(v_info_7_, 0);
v_isPrivate_9_ = lean_ctor_get_uint8(v_info_7_, sizeof(void*)*1);
v_isAll_10_ = lean_ctor_get_uint8(v_info_7_, sizeof(void*)*1 + 1);
v_isMeta_11_ = lean_ctor_get_uint8(v_info_7_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_8_);
v___x_12_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_12_, 0, v_module_8_);
v___x_13_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_13_, 0, v_isPrivate_9_);
v___x_14_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_14_, 0, v_isAll_10_);
v___x_15_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_15_, 0, v_isMeta_11_);
v___x_16_ = lean_unsigned_to_nat(4u);
v___x_17_ = lean_mk_empty_array_with_capacity(v___x_16_);
v___x_18_ = lean_array_push(v___x_17_, v___x_12_);
v___x_19_ = lean_array_push(v___x_18_, v___x_13_);
v___x_20_ = lean_array_push(v___x_19_, v___x_14_);
v___x_21_ = lean_array_push(v___x_20_, v___x_15_);
v___x_22_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_22_, 0, v___x_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonImportInfo___lam__0___boxed(lean_object* v_info_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Lsp_instToJsonImportInfo___lam__0(v_info_23_);
lean_dec_ref(v_info_23_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonImportInfo___lam__0(lean_object* v_x_30_){
_start:
{
if (lean_obj_tag(v_x_30_) == 4)
{
lean_object* v_elems_33_; lean_object* v___x_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v_elems_33_ = lean_ctor_get(v_x_30_, 0);
v___x_34_ = lean_array_get_size(v_elems_33_);
v___x_35_ = lean_unsigned_to_nat(4u);
v___x_36_ = lean_nat_dec_eq(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
goto v___jp_31_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___y_39_; uint8_t v___y_40_; 
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_array_fget_borrowed(v_elems_33_, v___x_37_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_38_);
v___y_39_ = _res.v0;
v___y_40_ = _res.v1;
}
if (v___y_40_ == 0)
{
uint8_t v_tag_41_; 
v_tag_41_ = 0;
struct lean_results_1 _res = {v___y_39_, v_tag_41_};
return _res;
}
else
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___y_44_; uint8_t v___y_45_; 
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_array_fget_borrowed(v_elems_33_, v___x_42_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_43_);
v___y_44_ = _res.v0;
v___y_45_ = _res.v1;
}
if (v___y_45_ == 0)
{
uint8_t v_tag_46_; 
lean_dec(v___y_39_);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___y_44_, v_tag_46_};
return _res;
}
else
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___y_49_; uint8_t v___y_50_; 
v___x_47_ = lean_unsigned_to_nat(2u);
v___x_48_ = lean_array_fget_borrowed(v_elems_33_, v___x_47_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_48_);
v___y_49_ = _res.v0;
v___y_50_ = _res.v1;
}
if (v___y_50_ == 0)
{
uint8_t v_tag_51_; 
lean_dec(v___y_44_);
lean_dec(v___y_39_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___y_49_, v_tag_51_};
return _res;
}
else
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___y_54_; uint8_t v___y_55_; 
v___x_52_ = lean_unsigned_to_nat(3u);
v___x_53_ = lean_array_fget_borrowed(v_elems_33_, v___x_52_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_53_);
v___y_54_ = _res.v0;
v___y_55_ = _res.v1;
}
if (v___y_55_ == 0)
{
uint8_t v_tag_56_; 
lean_dec(v___y_49_);
lean_dec(v___y_44_);
lean_dec(v___y_39_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___y_54_, v_tag_56_};
return _res;
}
else
{
lean_object* v___x_57_; uint8_t v___x_58_; uint8_t v___x_59_; uint8_t v___x_60_; uint8_t v_tag_61_; 
v___x_57_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_57_, 0, v___y_39_);
v___x_58_ = lean_unbox(v___y_44_);
lean_dec(v___y_44_);
lean_ctor_set_uint8(v___x_57_, sizeof(void*)*1, v___x_58_);
v___x_59_ = lean_unbox(v___y_49_);
lean_dec(v___y_49_);
lean_ctor_set_uint8(v___x_57_, sizeof(void*)*1 + 1, v___x_59_);
v___x_60_ = lean_unbox(v___y_54_);
lean_dec(v___y_54_);
lean_ctor_set_uint8(v___x_57_, sizeof(void*)*1 + 2, v___x_60_);
v_tag_61_ = 1;
struct lean_results_1 _res = {v___x_57_, v_tag_61_};
return _res;
}
}
}
}
}
}
else
{
goto v___jp_31_;
}
v___jp_31_:
{
lean_object* v___x_32_; 
v___x_32_ = ((lean_object*)(l_Lean_Lsp_instFromJsonImportInfo___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_32_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_32_);
lean_dec_ref(v___x_32_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonImportInfo___lam__0___boxed(lean_object* v_x_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonImportInfo___lam__0(v_x_62_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v_x_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorIdx___impl(lean_object* v_x_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_obj_tag_nat(v_x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorIdx___impl___boxed(lean_object* v_x_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_Lean_Lsp_RefIdent_ctorIdx___impl(v_x_68_);
lean_dec_ref(v_x_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim___redArg(lean_object* v_t_70_, lean_object* v_k_71_){
_start:
{
lean_object* v_moduleName_72_; lean_object* v_identName_73_; lean_object* v___x_74_; 
v_moduleName_72_ = lean_ctor_get(v_t_70_, 0);
lean_inc_ref(v_moduleName_72_);
v_identName_73_ = lean_ctor_get(v_t_70_, 1);
lean_inc_ref(v_identName_73_);
lean_dec_ref(v_t_70_);
v___x_74_ = lean_apply_2(v_k_71_, v_moduleName_72_, v_identName_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim(lean_object* v_motive_75_, lean_object* v_ctorIdx_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_k_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_Lsp_RefIdent_ctorElim___redArg(v_t_77_, v_k_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_ctorElim___boxed(lean_object* v_motive_81_, lean_object* v_ctorIdx_82_, lean_object* v_t_83_, lean_object* v_h_84_, lean_object* v_k_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Lean_Lsp_RefIdent_ctorElim(v_motive_81_, v_ctorIdx_82_, v_t_83_, v_h_84_, v_k_85_);
lean_dec(v_ctorIdx_82_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_const_elim___redArg(lean_object* v_t_87_, lean_object* v_const_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_Lean_Lsp_RefIdent_ctorElim___redArg(v_t_87_, v_const_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_const_elim(lean_object* v_motive_90_, lean_object* v_t_91_, lean_object* v_h_92_, lean_object* v_const_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Lean_Lsp_RefIdent_ctorElim___redArg(v_t_91_, v_const_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fvar_elim___redArg(lean_object* v_t_95_, lean_object* v_fvar_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_Lsp_RefIdent_ctorElim___redArg(v_t_95_, v_fvar_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fvar_elim(lean_object* v_motive_98_, lean_object* v_t_99_, lean_object* v_h_100_, lean_object* v_fvar_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l_Lean_Lsp_RefIdent_ctorElim___redArg(v_t_99_, v_fvar_101_);
return v___x_102_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_instBEqRefIdent_beq(lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
lean_object* v_a_106_; lean_object* v_a_107_; lean_object* v_b_108_; lean_object* v_b_109_; 
if (lean_ptr_tag(v_x_103_) == 0)
{
if (lean_ptr_tag(v_x_104_) == 0)
{
lean_object* v_moduleName_112_; lean_object* v_identName_113_; lean_object* v_moduleName_114_; lean_object* v_identName_115_; 
v_moduleName_112_ = lean_ctor_get(v_x_103_, 0);
v_identName_113_ = lean_ctor_get(v_x_103_, 1);
v_moduleName_114_ = lean_ctor_get(v_x_104_, 0);
v_identName_115_ = lean_ctor_get(v_x_104_, 1);
v_a_106_ = v_moduleName_112_;
v_a_107_ = v_identName_113_;
v_b_108_ = v_moduleName_114_;
v_b_109_ = v_identName_115_;
goto v___jp_105_;
}
else
{
uint8_t v___x_116_; 
v___x_116_ = 0;
return v___x_116_;
}
}
else
{
if (lean_ptr_tag(v_x_104_) == 1)
{
lean_object* v_moduleName_117_; lean_object* v_id_118_; lean_object* v_moduleName_119_; lean_object* v_id_120_; 
v_moduleName_117_ = lean_ctor_get(v_x_103_, 0);
v_id_118_ = lean_ctor_get(v_x_103_, 1);
v_moduleName_119_ = lean_ctor_get(v_x_104_, 0);
v_id_120_ = lean_ctor_get(v_x_104_, 1);
v_a_106_ = v_moduleName_117_;
v_a_107_ = v_id_118_;
v_b_108_ = v_moduleName_119_;
v_b_109_ = v_id_120_;
goto v___jp_105_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 0;
return v___x_121_;
}
}
v___jp_105_:
{
uint8_t v___x_110_; 
v___x_110_ = lean_string_dec_eq(v_a_106_, v_b_108_);
if (v___x_110_ == 0)
{
return v___x_110_;
}
else
{
uint8_t v___x_111_; 
v___x_111_ = lean_string_dec_eq(v_a_107_, v_b_109_);
return v___x_111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instBEqRefIdent_beq___boxed(lean_object* v_x_122_, lean_object* v_x_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l_Lean_Lsp_instBEqRefIdent_beq(v_x_122_, v_x_123_);
lean_dec_ref(v_x_123_);
lean_dec_ref(v_x_122_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT uint64_t l_Lean_Lsp_instHashableRefIdent_hash(lean_object* v_t_128_){
_start:
{
if (lean_ptr_tag(v_t_128_) == 0)
{
lean_object* v_moduleName_129_; lean_object* v_identName_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v___x_133_; uint64_t v___x_134_; uint64_t v___x_135_; 
v_moduleName_129_ = lean_ctor_get(v_t_128_, 0);
v_identName_130_ = lean_ctor_get(v_t_128_, 1);
v___x_131_ = 0ULL;
v___x_132_ = lean_string_hash(v_moduleName_129_);
v___x_133_ = lean_uint64_mix_hash(v___x_131_, v___x_132_);
v___x_134_ = lean_string_hash(v_identName_130_);
v___x_135_ = lean_uint64_mix_hash(v___x_133_, v___x_134_);
return v___x_135_;
}
else
{
lean_object* v_moduleName_136_; lean_object* v_id_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; 
v_moduleName_136_ = lean_ctor_get(v_t_128_, 0);
v_id_137_ = lean_ctor_get(v_t_128_, 1);
v___x_138_ = 1ULL;
v___x_139_ = lean_string_hash(v_moduleName_136_);
v___x_140_ = lean_uint64_mix_hash(v___x_138_, v___x_139_);
v___x_141_ = lean_string_hash(v_id_137_);
v___x_142_ = lean_uint64_mix_hash(v___x_140_, v___x_141_);
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instHashableRefIdent_hash___boxed(lean_object* v_t_143_){
_start:
{
uint64_t v_res_144_; lean_object* v_r_145_; 
v_res_144_ = l_Lean_Lsp_instHashableRefIdent_hash(v_t_143_);
lean_dec_ref(v_t_143_);
v_r_145_ = lean_box_uint64(v_res_144_);
return v_r_145_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object* v_x_152_, lean_object* v_x_153_){
_start:
{
lean_object* v_a_155_; lean_object* v_a_156_; lean_object* v_b_157_; lean_object* v_b_158_; 
if (lean_ptr_tag(v_x_152_) == 0)
{
if (lean_ptr_tag(v_x_153_) == 0)
{
lean_object* v_moduleName_161_; lean_object* v_identName_162_; lean_object* v_moduleName_163_; lean_object* v_identName_164_; 
v_moduleName_161_ = lean_ctor_get(v_x_152_, 0);
v_identName_162_ = lean_ctor_get(v_x_152_, 1);
v_moduleName_163_ = lean_ctor_get(v_x_153_, 0);
v_identName_164_ = lean_ctor_get(v_x_153_, 1);
v_a_155_ = v_moduleName_161_;
v_a_156_ = v_identName_162_;
v_b_157_ = v_moduleName_163_;
v_b_158_ = v_identName_164_;
goto v___jp_154_;
}
else
{
uint8_t v___x_165_; 
v___x_165_ = 0;
return v___x_165_;
}
}
else
{
if (lean_ptr_tag(v_x_153_) == 0)
{
uint8_t v___x_166_; 
v___x_166_ = 2;
return v___x_166_;
}
else
{
lean_object* v_moduleName_167_; lean_object* v_id_168_; lean_object* v_moduleName_169_; lean_object* v_id_170_; 
v_moduleName_167_ = lean_ctor_get(v_x_152_, 0);
v_id_168_ = lean_ctor_get(v_x_152_, 1);
v_moduleName_169_ = lean_ctor_get(v_x_153_, 0);
v_id_170_ = lean_ctor_get(v_x_153_, 1);
v_a_155_ = v_moduleName_167_;
v_a_156_ = v_id_168_;
v_b_157_ = v_moduleName_169_;
v_b_158_ = v_id_170_;
goto v___jp_154_;
}
}
v___jp_154_:
{
uint8_t v___x_159_; 
v___x_159_ = lean_string_compare(v_a_155_, v_b_157_);
if (v___x_159_ == 1)
{
uint8_t v___x_160_; 
v___x_160_ = lean_string_compare(v_a_156_, v_b_158_);
return v___x_160_;
}
else
{
return v___x_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instOrdRefIdent_ord___boxed(lean_object* v_x_171_, lean_object* v_x_172_){
_start:
{
uint8_t v_res_173_; lean_object* v_r_174_; 
v_res_173_ = l_Lean_Lsp_instOrdRefIdent_ord(v_x_171_, v_x_172_);
lean_dec_ref(v_x_172_);
lean_dec_ref(v_x_171_);
v_r_174_ = lean_box(v_res_173_);
return v_r_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object* v_x_180_){
_start:
{
lean_object* v_j_182_; 
if (lean_obj_tag(v_x_180_) == 4)
{
lean_object* v_elems_190_; lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_elems_190_ = lean_ctor_get(v_x_180_, 0);
v___x_191_ = lean_array_get_size(v_elems_190_);
v___x_192_ = lean_unsigned_to_nat(3u);
v___x_193_ = lean_nat_dec_eq(v___x_191_, v___x_192_);
if (v___x_193_ == 0)
{
v_j_182_ = v_x_180_;
goto v___jp_181_;
}
else
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
lean_inc_ref(v_elems_190_);
lean_dec_ref_known(v_x_180_, 1);
v___x_194_ = lean_unsigned_to_nat(1u);
v___x_195_ = lean_array_fget_borrowed(v_elems_190_, v___x_194_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_195_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
uint8_t v_tag_198_; 
lean_dec_ref(v_elems_190_);
v_tag_198_ = 0;
struct lean_results_1 _res = {v___y_196_, v_tag_198_};
return _res;
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___y_201_; uint8_t v___y_202_; 
v___x_199_ = lean_unsigned_to_nat(2u);
v___x_200_ = lean_array_fget_borrowed(v_elems_190_, v___x_199_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_200_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
uint8_t v_tag_203_; 
lean_dec(v___y_196_);
lean_dec_ref(v_elems_190_);
v_tag_203_ = 0;
struct lean_results_1 _res = {v___y_201_, v_tag_203_};
return _res;
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___y_206_; uint8_t v___y_207_; 
v___x_204_ = lean_unsigned_to_nat(0u);
v___x_205_ = lean_array_fget(v_elems_190_, v___x_204_);
lean_dec_ref(v_elems_190_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_205_);
v___y_206_ = _res.v0;
v___y_207_ = _res.v1;
}
if (v___y_207_ == 0)
{
uint8_t v_tag_208_; 
lean_dec(v___x_205_);
lean_dec(v___y_201_);
lean_dec(v___y_196_);
v_tag_208_ = 0;
struct lean_results_1 _res = {v___y_206_, v_tag_208_};
return _res;
}
else
{
uint8_t v___x_209_; 
v___x_209_ = lean_nat_dec_eq(v___y_206_, v___x_204_);
if (v___x_209_ == 0)
{
uint8_t v___x_210_; 
v___x_210_ = lean_nat_dec_eq(v___y_206_, v___x_194_);
lean_dec(v___y_206_);
if (v___x_210_ == 0)
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v_tag_217_; 
lean_dec(v___y_201_);
lean_dec(v___y_196_);
v___x_211_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__2));
v___x_212_ = lean_unsigned_to_nat(80u);
v___x_213_ = l_Lean_Json_pretty(v___x_205_, v___x_212_);
v___x_214_ = lean_string_append(v___x_211_, v___x_213_);
lean_dec_ref(v___x_213_);
v___x_215_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_216_ = lean_string_append(v___x_214_, v___x_215_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
else
{
lean_object* v___x_218_; uint8_t v_tag_219_; 
lean_dec(v___x_205_);
v___x_218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_218_, 0, v___y_196_);
lean_ctor_set(v___x_218_, 1, v___y_201_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
return _res;
}
}
else
{
lean_object* v___x_220_; uint8_t v_tag_221_; 
lean_dec(v___y_206_);
lean_dec(v___x_205_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v___y_196_);
lean_ctor_set(v___x_220_, 1, v___y_201_);
v_tag_221_ = 1;
struct lean_results_1 _res = {v___x_220_, v_tag_221_};
return _res;
}
}
}
}
}
}
else
{
v_j_182_ = v_x_180_;
goto v___jp_181_;
}
v___jp_181_:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v_tag_189_; 
v___x_183_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__0));
v___x_184_ = lean_unsigned_to_nat(80u);
v___x_185_ = l_Lean_Json_pretty(v_j_182_, v___x_184_);
v___x_186_ = lean_string_append(v___x_183_, v___x_185_);
lean_dec_ref(v___x_185_);
v___x_187_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_188_ = lean_string_append(v___x_186_, v___x_187_);
v_tag_189_ = 0;
struct lean_results_1 _res = {v___x_188_, v_tag_189_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f___boxed(lean_object* v_x_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l_Lean_Lsp_RefIdent_fromJson_x3f(v_x_222_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
return v_res_223_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__0(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_unsigned_to_nat(0u);
v___x_225_ = l_Lean_JsonNumber_fromNat(v___x_224_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__1(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__0, &l_Lean_Lsp_RefIdent_toJson___closed__0_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__0);
v___x_227_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
return v___x_227_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__2(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_228_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__1, &l_Lean_Lsp_RefIdent_toJson___closed__1_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__1);
v___x_229_ = lean_unsigned_to_nat(3u);
v___x_230_ = lean_mk_empty_array_with_capacity(v___x_229_);
v___x_231_ = lean_array_push(v___x_230_, v___x_228_);
return v___x_231_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__3(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_unsigned_to_nat(1u);
v___x_233_ = l_Lean_JsonNumber_fromNat(v___x_232_);
return v___x_233_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__4(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__3, &l_Lean_Lsp_RefIdent_toJson___closed__3_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__3);
v___x_235_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
return v___x_235_;
}
}
static lean_object* _init_l_Lean_Lsp_RefIdent_toJson___closed__5(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__4, &l_Lean_Lsp_RefIdent_toJson___closed__4_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__4);
v___x_237_ = lean_unsigned_to_nat(3u);
v___x_238_ = lean_mk_empty_array_with_capacity(v___x_237_);
v___x_239_ = lean_array_push(v___x_238_, v___x_236_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_toJson(lean_object* v_x_240_){
_start:
{
if (lean_ptr_tag(v_x_240_) == 0)
{
lean_object* v_moduleName_241_; lean_object* v_identName_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v_moduleName_241_ = lean_ctor_get(v_x_240_, 0);
v_identName_242_ = lean_ctor_get(v_x_240_, 1);
lean_inc_ref(v_moduleName_241_);
v___x_243_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_243_, 0, v_moduleName_241_);
lean_inc_ref(v_identName_242_);
v___x_244_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_244_, 0, v_identName_242_);
v___x_245_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__2, &l_Lean_Lsp_RefIdent_toJson___closed__2_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__2);
v___x_246_ = lean_array_push(v___x_245_, v___x_243_);
v___x_247_ = lean_array_push(v___x_246_, v___x_244_);
v___x_248_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return v___x_248_;
}
else
{
lean_object* v_moduleName_249_; lean_object* v_id_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v_moduleName_249_ = lean_ctor_get(v_x_240_, 0);
v_id_250_ = lean_ctor_get(v_x_240_, 1);
lean_inc_ref(v_moduleName_249_);
v___x_251_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_251_, 0, v_moduleName_249_);
lean_inc_ref(v_id_250_);
v___x_252_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_252_, 0, v_id_250_);
v___x_253_ = lean_obj_once(&l_Lean_Lsp_RefIdent_toJson___closed__5, &l_Lean_Lsp_RefIdent_toJson___closed__5_once, _init_l_Lean_Lsp_RefIdent_toJson___closed__5);
v___x_254_ = lean_array_push(v___x_253_, v___x_251_);
v___x_255_ = lean_array_push(v___x_254_, v___x_252_);
v___x_256_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_256_, 0, v___x_255_);
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefIdent_toJson___boxed(lean_object* v_x_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_Lean_Lsp_RefIdent_toJson(v_x_257_);
lean_dec_ref(v_x_257_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges(lean_object* v_r_263_){
_start:
{
lean_object* v_range_264_; lean_object* v_pos_265_; lean_object* v_endPos_266_; lean_object* v_selectionRange_267_; lean_object* v_pos_268_; lean_object* v_endPos_269_; lean_object* v_charUtf16_270_; lean_object* v_endCharUtf16_271_; lean_object* v_line_272_; lean_object* v_line_273_; lean_object* v_charUtf16_274_; lean_object* v_endCharUtf16_275_; lean_object* v_line_276_; lean_object* v_line_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v_range_264_ = lean_ctor_get(v_r_263_, 0);
v_pos_265_ = lean_ctor_get(v_range_264_, 0);
v_endPos_266_ = lean_ctor_get(v_range_264_, 2);
v_selectionRange_267_ = lean_ctor_get(v_r_263_, 1);
v_pos_268_ = lean_ctor_get(v_selectionRange_267_, 0);
v_endPos_269_ = lean_ctor_get(v_selectionRange_267_, 2);
v_charUtf16_270_ = lean_ctor_get(v_range_264_, 1);
v_endCharUtf16_271_ = lean_ctor_get(v_range_264_, 3);
v_line_272_ = lean_ctor_get(v_pos_265_, 0);
v_line_273_ = lean_ctor_get(v_endPos_266_, 0);
v_charUtf16_274_ = lean_ctor_get(v_selectionRange_267_, 1);
v_endCharUtf16_275_ = lean_ctor_get(v_selectionRange_267_, 3);
v_line_276_ = lean_ctor_get(v_pos_268_, 0);
v_line_277_ = lean_ctor_get(v_endPos_269_, 0);
v___x_278_ = lean_unsigned_to_nat(1u);
v___x_279_ = lean_nat_sub(v_line_272_, v___x_278_);
v___x_280_ = lean_nat_sub(v_line_273_, v___x_278_);
v___x_281_ = lean_nat_sub(v_line_276_, v___x_278_);
v___x_282_ = lean_nat_sub(v_line_277_, v___x_278_);
lean_inc(v_endCharUtf16_275_);
lean_inc(v_charUtf16_274_);
lean_inc(v_endCharUtf16_271_);
lean_inc(v_charUtf16_270_);
v___x_283_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_283_, 0, v___x_279_);
lean_ctor_set(v___x_283_, 1, v_charUtf16_270_);
lean_ctor_set(v___x_283_, 2, v___x_280_);
lean_ctor_set(v___x_283_, 3, v_endCharUtf16_271_);
lean_ctor_set(v___x_283_, 4, v___x_281_);
lean_ctor_set(v___x_283_, 5, v_charUtf16_274_);
lean_ctor_set(v___x_283_, 6, v___x_282_);
lean_ctor_set(v___x_283_, 7, v_endCharUtf16_275_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges___boxed(lean_object* v_r_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_r_284_);
lean_dec_ref(v_r_284_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_range(lean_object* v_i_286_){
_start:
{
lean_object* v_rangeStartPosLine_287_; lean_object* v_rangeStartPosCharacter_288_; lean_object* v_rangeEndPosLine_289_; lean_object* v_rangeEndPosCharacter_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_rangeStartPosLine_287_ = lean_ctor_get(v_i_286_, 0);
v_rangeStartPosCharacter_288_ = lean_ctor_get(v_i_286_, 1);
v_rangeEndPosLine_289_ = lean_ctor_get(v_i_286_, 2);
v_rangeEndPosCharacter_290_ = lean_ctor_get(v_i_286_, 3);
lean_inc(v_rangeStartPosCharacter_288_);
lean_inc(v_rangeStartPosLine_287_);
v___x_291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_291_, 0, v_rangeStartPosLine_287_);
lean_ctor_set(v___x_291_, 1, v_rangeStartPosCharacter_288_);
lean_inc(v_rangeEndPosCharacter_290_);
lean_inc(v_rangeEndPosLine_289_);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v_rangeEndPosLine_289_);
lean_ctor_set(v___x_292_, 1, v_rangeEndPosCharacter_290_);
v___x_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_291_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_range___boxed(lean_object* v_i_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Lean_Lsp_DeclInfo_range(v_i_294_);
lean_dec_ref(v_i_294_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object* v_i_296_){
_start:
{
lean_object* v_selectionRangeStartPosLine_297_; lean_object* v_selectionRangeStartPosCharacter_298_; lean_object* v_selectionRangeEndPosLine_299_; lean_object* v_selectionRangeEndPosCharacter_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v_selectionRangeStartPosLine_297_ = lean_ctor_get(v_i_296_, 4);
v_selectionRangeStartPosCharacter_298_ = lean_ctor_get(v_i_296_, 5);
v_selectionRangeEndPosLine_299_ = lean_ctor_get(v_i_296_, 6);
v_selectionRangeEndPosCharacter_300_ = lean_ctor_get(v_i_296_, 7);
lean_inc(v_selectionRangeStartPosCharacter_298_);
lean_inc(v_selectionRangeStartPosLine_297_);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v_selectionRangeStartPosLine_297_);
lean_ctor_set(v___x_301_, 1, v_selectionRangeStartPosCharacter_298_);
lean_inc(v_selectionRangeEndPosCharacter_300_);
lean_inc(v_selectionRangeEndPosLine_299_);
v___x_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_302_, 0, v_selectionRangeEndPosLine_299_);
lean_ctor_set(v___x_302_, 1, v_selectionRangeEndPosCharacter_300_);
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_301_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_DeclInfo_selectionRange___boxed(lean_object* v_i_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_Lsp_DeclInfo_selectionRange(v_i_304_);
lean_dec_ref(v_i_304_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDeclInfo___lam__0(lean_object* v_i_306_){
_start:
{
lean_object* v_rangeStartPosLine_307_; lean_object* v_rangeStartPosCharacter_308_; lean_object* v_rangeEndPosLine_309_; lean_object* v_rangeEndPosCharacter_310_; lean_object* v_selectionRangeStartPosLine_311_; lean_object* v_selectionRangeStartPosCharacter_312_; lean_object* v_selectionRangeEndPosLine_313_; lean_object* v_selectionRangeEndPosCharacter_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_rangeStartPosLine_307_ = lean_ctor_get(v_i_306_, 0);
lean_inc(v_rangeStartPosLine_307_);
v_rangeStartPosCharacter_308_ = lean_ctor_get(v_i_306_, 1);
lean_inc(v_rangeStartPosCharacter_308_);
v_rangeEndPosLine_309_ = lean_ctor_get(v_i_306_, 2);
lean_inc(v_rangeEndPosLine_309_);
v_rangeEndPosCharacter_310_ = lean_ctor_get(v_i_306_, 3);
lean_inc(v_rangeEndPosCharacter_310_);
v_selectionRangeStartPosLine_311_ = lean_ctor_get(v_i_306_, 4);
lean_inc(v_selectionRangeStartPosLine_311_);
v_selectionRangeStartPosCharacter_312_ = lean_ctor_get(v_i_306_, 5);
lean_inc(v_selectionRangeStartPosCharacter_312_);
v_selectionRangeEndPosLine_313_ = lean_ctor_get(v_i_306_, 6);
lean_inc(v_selectionRangeEndPosLine_313_);
v_selectionRangeEndPosCharacter_314_ = lean_ctor_get(v_i_306_, 7);
lean_inc(v_selectionRangeEndPosCharacter_314_);
lean_dec_ref(v_i_306_);
v___x_315_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_307_);
v___x_316_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
v___x_317_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_308_);
v___x_318_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
v___x_319_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_309_);
v___x_320_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
v___x_321_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_310_);
v___x_322_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
v___x_323_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_311_);
v___x_324_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
v___x_325_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_312_);
v___x_326_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
v___x_327_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_313_);
v___x_328_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_328_, 0, v___x_327_);
v___x_329_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_314_);
v___x_330_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
v___x_331_ = lean_unsigned_to_nat(8u);
v___x_332_ = lean_mk_empty_array_with_capacity(v___x_331_);
v___x_333_ = lean_array_push(v___x_332_, v___x_316_);
v___x_334_ = lean_array_push(v___x_333_, v___x_318_);
v___x_335_ = lean_array_push(v___x_334_, v___x_320_);
v___x_336_ = lean_array_push(v___x_335_, v___x_322_);
v___x_337_ = lean_array_push(v___x_336_, v___x_324_);
v___x_338_ = lean_array_push(v___x_337_, v___x_326_);
v___x_339_ = lean_array_push(v___x_338_, v___x_328_);
v___x_340_ = lean_array_push(v___x_339_, v___x_330_);
v___x_341_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
return v___x_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDeclInfo___lam__0(lean_object* v___x_348_, lean_object* v_x_349_){
_start:
{
if (lean_obj_tag(v_x_349_) == 4)
{
lean_object* v_elems_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v_elems_350_ = lean_ctor_get(v_x_349_, 0);
v___x_351_ = lean_array_get_size(v_elems_350_);
v___x_352_ = lean_unsigned_to_nat(8u);
v___x_353_ = lean_nat_dec_eq(v___x_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v_tag_357_; 
v___x_354_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0));
v___x_355_ = l_Nat_reprFast(v___x_351_);
v___x_356_ = lean_string_append(v___x_354_, v___x_355_);
lean_dec_ref(v___x_355_);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
else
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_358_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_359_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
uint8_t v_tag_362_; 
v_tag_362_ = 0;
struct lean_results_1 _res = {v___y_360_, v_tag_362_};
return _res;
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___y_365_; uint8_t v___y_366_; 
v___x_363_ = lean_unsigned_to_nat(1u);
v___x_364_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_363_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_364_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
uint8_t v_tag_367_; 
lean_dec(v___y_360_);
v_tag_367_ = 0;
struct lean_results_1 _res = {v___y_365_, v_tag_367_};
return _res;
}
else
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___y_370_; uint8_t v___y_371_; 
v___x_368_ = lean_unsigned_to_nat(2u);
v___x_369_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_368_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_369_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
uint8_t v_tag_372_; 
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v___y_370_, v_tag_372_};
return _res;
}
else
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v___x_373_ = lean_unsigned_to_nat(3u);
v___x_374_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_373_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_374_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
uint8_t v_tag_377_; 
lean_dec(v___y_370_);
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_377_ = 0;
struct lean_results_1 _res = {v___y_375_, v_tag_377_};
return _res;
}
else
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___y_380_; uint8_t v___y_381_; 
v___x_378_ = lean_unsigned_to_nat(4u);
v___x_379_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_378_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_379_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
if (v___y_381_ == 0)
{
uint8_t v_tag_382_; 
lean_dec(v___y_375_);
lean_dec(v___y_370_);
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___y_380_, v_tag_382_};
return _res;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___y_385_; uint8_t v___y_386_; 
v___x_383_ = lean_unsigned_to_nat(5u);
v___x_384_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_383_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_384_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
uint8_t v_tag_387_; 
lean_dec(v___y_380_);
lean_dec(v___y_375_);
lean_dec(v___y_370_);
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_387_ = 0;
struct lean_results_1 _res = {v___y_385_, v_tag_387_};
return _res;
}
else
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___y_390_; uint8_t v___y_391_; 
v___x_388_ = lean_unsigned_to_nat(6u);
v___x_389_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_388_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_389_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
uint8_t v_tag_392_; 
lean_dec(v___y_385_);
lean_dec(v___y_380_);
lean_dec(v___y_375_);
lean_dec(v___y_370_);
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_392_ = 0;
struct lean_results_1 _res = {v___y_390_, v_tag_392_};
return _res;
}
else
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
v___x_393_ = lean_unsigned_to_nat(7u);
v___x_394_ = lean_array_get_borrowed(v___x_348_, v_elems_350_, v___x_393_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_394_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
if (v___y_396_ == 0)
{
uint8_t v_tag_397_; 
lean_dec(v___y_390_);
lean_dec(v___y_385_);
lean_dec(v___y_380_);
lean_dec(v___y_375_);
lean_dec(v___y_370_);
lean_dec(v___y_365_);
lean_dec(v___y_360_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___y_395_, v_tag_397_};
return _res;
}
else
{
lean_object* v___x_398_; uint8_t v_tag_399_; 
v___x_398_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_398_, 0, v___y_360_);
lean_ctor_set(v___x_398_, 1, v___y_365_);
lean_ctor_set(v___x_398_, 2, v___y_370_);
lean_ctor_set(v___x_398_, 3, v___y_375_);
lean_ctor_set(v___x_398_, 4, v___y_380_);
lean_ctor_set(v___x_398_, 5, v___y_385_);
lean_ctor_set(v___x_398_, 6, v___y_390_);
lean_ctor_set(v___x_398_, 7, v___y_395_);
v_tag_399_ = 1;
struct lean_results_1 _res = {v___x_398_, v_tag_399_};
return _res;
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
lean_object* v___x_400_; 
v___x_400_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_400_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_400_);
lean_dec_ref(v___x_400_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDeclInfo___lam__0___boxed(lean_object* v___x_401_, lean_object* v_x_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonDeclInfo___lam__0(v___x_401_, v_x_402_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v_x_402_);
lean_dec(v___x_401_);
return v_res_403_;
}
}
static lean_object* _init_l_Lean_Lsp_instEmptyCollectionDecls___aux__1(void){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = lean_box(1);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_Lsp_instEmptyCollectionDecls(void){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = lean_box(1);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___lam__0(lean_object* v_f_409_, lean_object* v_a_410_, lean_object* v_b_411_, lean_object* v_c_412_){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v_a_410_);
lean_ctor_set(v___x_413_, 1, v_b_411_);
v___x_414_ = lean_apply_2(v_f_409_, v___x_413_, v_c_412_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg(lean_object* v_m_434_, lean_object* v_init_435_, lean_object* v_f_436_){
_start:
{
lean_object* v___f_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_a_440_; 
v___f_437_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_437_, 0, v_f_436_);
v___x_438_ = ((lean_object*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9));
v___x_439_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_438_, v___f_437_, v_init_435_, v_m_434_);
v_a_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_440_);
lean_dec(v___x_439_);
return v_a_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1(lean_object* v_00_u03b2_441_, lean_object* v_m_442_, lean_object* v_init_443_, lean_object* v_f_444_){
_start:
{
lean_object* v___f_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v_a_448_; 
v___f_445_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_445_, 0, v_f_444_);
v___x_446_ = ((lean_object*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9));
v___x_447_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_446_, v___f_445_, v_init_443_, v_m_442_);
v_a_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc(v_a_448_);
lean_dec(v___x_447_);
return v_a_448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(lean_object* v___y_449_, lean_object* v_init_450_, lean_object* v_x_451_){
_start:
{
if (!lean_is_scalar(v_x_451_))
{
lean_object* v_k_452_; lean_object* v_v_453_; lean_object* v_l_454_; lean_object* v_r_455_; lean_object* v___x_456_; 
v_k_452_ = lean_ctor_get(v_x_451_, 1);
v_v_453_ = lean_ctor_get(v_x_451_, 2);
v_l_454_ = lean_ctor_get(v_x_451_, 3);
v_r_455_ = lean_ctor_get(v_x_451_, 4);
lean_inc_ref(v___y_449_);
v___x_456_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(v___y_449_, v_init_450_, v_l_454_);
if (lean_ptr_tag(v___x_456_) == 0)
{
lean_dec_ref(v___y_449_);
return v___x_456_;
}
else
{
lean_object* v_a_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v_a_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_456_, 1);
lean_inc(v_v_453_);
lean_inc(v_k_452_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v_k_452_);
lean_ctor_set(v___x_458_, 1, v_v_453_);
lean_inc_ref(v___y_449_);
v___x_459_ = lean_apply_2(v___y_449_, v___x_458_, v_a_457_);
if (lean_ptr_tag(v___x_459_) == 0)
{
lean_dec_ref(v___y_449_);
return v___x_459_;
}
else
{
lean_object* v_a_460_; 
v_a_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc(v_a_460_);
lean_dec_ref_known(v___x_459_, 1);
v_init_450_ = v_a_460_;
v_x_451_ = v_r_455_;
goto _start;
}
}
}
else
{
lean_object* v___x_462_; 
lean_dec_ref(v___y_449_);
v___x_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_462_, 0, v_init_450_);
return v___x_462_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg___boxed(lean_object* v___y_463_, lean_object* v_init_464_, lean_object* v_x_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(v___y_463_, v_init_464_, v_x_465_);
lean_dec(v_x_465_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___x_471_; lean_object* v_a_472_; 
v___x_471_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(v___y_470_, v___y_469_, v___y_468_);
v_a_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_a_472_);
lean_dec_ref(v___x_471_);
return v_a_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0___boxed(lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(v___y_473_, v___y_474_, v___y_475_, v___y_476_);
lean_dec(v___y_474_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0(lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v_init_482_, lean_object* v_x_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___redArg(v___y_481_, v_init_482_, v_x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0___boxed(lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v_init_487_, lean_object* v_x_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instForInIdDeclsProdStringDeclInfo_spec__0(v___y_485_, v___y_486_, v_init_487_, v_x_488_);
lean_dec(v_x_488_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__0(lean_object* v_x_490_){
_start:
{
lean_object* v_snd_491_; lean_object* v_fst_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_534_; 
v_snd_491_ = lean_ctor_get(v_x_490_, 1);
v_fst_492_ = lean_ctor_get(v_x_490_, 0);
v_isSharedCheck_534_ = !lean_is_exclusive(v_x_490_);
if (v_isSharedCheck_534_ == 0)
{
v___x_494_ = v_x_490_;
v_isShared_495_ = v_isSharedCheck_534_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_snd_491_);
lean_inc(v_fst_492_);
lean_dec(v_x_490_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_534_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v_rangeStartPosLine_496_; lean_object* v_rangeStartPosCharacter_497_; lean_object* v_rangeEndPosLine_498_; lean_object* v_rangeEndPosCharacter_499_; lean_object* v_selectionRangeStartPosLine_500_; lean_object* v_selectionRangeStartPosCharacter_501_; lean_object* v_selectionRangeEndPosLine_502_; lean_object* v_selectionRangeEndPosCharacter_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_532_; 
v_rangeStartPosLine_496_ = lean_ctor_get(v_snd_491_, 0);
lean_inc(v_rangeStartPosLine_496_);
v_rangeStartPosCharacter_497_ = lean_ctor_get(v_snd_491_, 1);
lean_inc(v_rangeStartPosCharacter_497_);
v_rangeEndPosLine_498_ = lean_ctor_get(v_snd_491_, 2);
lean_inc(v_rangeEndPosLine_498_);
v_rangeEndPosCharacter_499_ = lean_ctor_get(v_snd_491_, 3);
lean_inc(v_rangeEndPosCharacter_499_);
v_selectionRangeStartPosLine_500_ = lean_ctor_get(v_snd_491_, 4);
lean_inc(v_selectionRangeStartPosLine_500_);
v_selectionRangeStartPosCharacter_501_ = lean_ctor_get(v_snd_491_, 5);
lean_inc(v_selectionRangeStartPosCharacter_501_);
v_selectionRangeEndPosLine_502_ = lean_ctor_get(v_snd_491_, 6);
lean_inc(v_selectionRangeEndPosLine_502_);
v_selectionRangeEndPosCharacter_503_ = lean_ctor_get(v_snd_491_, 7);
lean_inc(v_selectionRangeEndPosCharacter_503_);
lean_dec(v_snd_491_);
v___x_504_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_496_);
v___x_505_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
v___x_506_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_497_);
v___x_507_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
v___x_508_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_498_);
v___x_509_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
v___x_510_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_499_);
v___x_511_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
v___x_512_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_500_);
v___x_513_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
v___x_514_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_501_);
v___x_515_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
v___x_516_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_502_);
v___x_517_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
v___x_518_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_503_);
v___x_519_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
v___x_520_ = lean_unsigned_to_nat(8u);
v___x_521_ = lean_mk_empty_array_with_capacity(v___x_520_);
v___x_522_ = lean_array_push(v___x_521_, v___x_505_);
v___x_523_ = lean_array_push(v___x_522_, v___x_507_);
v___x_524_ = lean_array_push(v___x_523_, v___x_509_);
v___x_525_ = lean_array_push(v___x_524_, v___x_511_);
v___x_526_ = lean_array_push(v___x_525_, v___x_513_);
v___x_527_ = lean_array_push(v___x_526_, v___x_515_);
v___x_528_ = lean_array_push(v___x_527_, v___x_517_);
v___x_529_ = lean_array_push(v___x_528_, v___x_519_);
v___x_530_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 1, v___x_530_);
v___x_532_ = v___x_494_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_fst_492_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v___x_530_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__1(lean_object* v_x1_535_, lean_object* v_x2_536_, lean_object* v_x3_537_){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_538_, 0, v_x1_535_);
lean_ctor_set(v___x_538_, 1, v_x2_536_);
v___x_539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_539_, 0, v___x_538_);
lean_ctor_set(v___x_539_, 1, v_x3_537_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonDecls___lam__2(lean_object* v___f_540_, lean_object* v___f_541_, lean_object* v_m_542_){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_543_ = lean_box(0);
v___x_544_ = ((lean_object*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9));
v___x_545_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_544_, v___f_540_, v___x_543_, v_m_542_);
v___x_546_ = l_List_mapTR_loop___redArg(v___f_541_, v___x_545_, v___x_543_);
v___x_547_ = l_Lean_Json_mkObj(v___x_546_);
lean_dec(v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDecls___lam__0(lean_object* v___x_556_, lean_object* v_m_557_, lean_object* v_k_558_, lean_object* v_v_559_){
_start:
{
if (lean_obj_tag(v_v_559_) == 4)
{
lean_object* v_elems_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v___x_563_; 
v_elems_560_ = lean_ctor_get(v_v_559_, 0);
v___x_561_ = lean_array_get_size(v_elems_560_);
v___x_562_ = lean_unsigned_to_nat(8u);
v___x_563_ = lean_nat_dec_eq(v___x_561_, v___x_562_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; uint8_t v_tag_567_; 
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v___x_564_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0));
v___x_565_ = l_Nat_reprFast(v___x_561_);
v___x_566_ = lean_string_append(v___x_564_, v___x_565_);
lean_dec_ref(v___x_565_);
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
else
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___y_571_; uint8_t v___y_572_; 
v___x_568_ = lean_box(0);
v___x_569_ = lean_unsigned_to_nat(0u);
v___x_570_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_569_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_570_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
uint8_t v_tag_573_; 
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___y_571_, v_tag_573_};
return _res;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___y_576_; uint8_t v___y_577_; 
v___x_574_ = lean_unsigned_to_nat(1u);
v___x_575_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_574_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_575_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
uint8_t v_tag_578_; 
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_578_ = 0;
struct lean_results_1 _res = {v___y_576_, v_tag_578_};
return _res;
}
else
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v___x_579_ = lean_unsigned_to_nat(2u);
v___x_580_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_579_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_580_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
uint8_t v_tag_583_; 
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___y_581_, v_tag_583_};
return _res;
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v___x_584_ = lean_unsigned_to_nat(3u);
v___x_585_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_584_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_585_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
uint8_t v_tag_588_; 
lean_dec(v___y_581_);
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___y_586_, v_tag_588_};
return _res;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___y_591_; uint8_t v___y_592_; 
v___x_589_ = lean_unsigned_to_nat(4u);
v___x_590_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_589_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_590_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
uint8_t v_tag_593_; 
lean_dec(v___y_586_);
lean_dec(v___y_581_);
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_593_ = 0;
struct lean_results_1 _res = {v___y_591_, v_tag_593_};
return _res;
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___y_596_; uint8_t v___y_597_; 
v___x_594_ = lean_unsigned_to_nat(5u);
v___x_595_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_594_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_595_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
uint8_t v_tag_598_; 
lean_dec(v___y_591_);
lean_dec(v___y_586_);
lean_dec(v___y_581_);
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_598_ = 0;
struct lean_results_1 _res = {v___y_596_, v_tag_598_};
return _res;
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_601_; uint8_t v___y_602_; 
v___x_599_ = lean_unsigned_to_nat(6u);
v___x_600_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_599_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_600_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
uint8_t v_tag_603_; 
lean_dec(v___y_596_);
lean_dec(v___y_591_);
lean_dec(v___y_586_);
lean_dec(v___y_581_);
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_603_ = 0;
struct lean_results_1 _res = {v___y_601_, v_tag_603_};
return _res;
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v___x_604_ = lean_unsigned_to_nat(7u);
v___x_605_ = lean_array_get_borrowed(v___x_568_, v_elems_560_, v___x_604_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_605_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
uint8_t v_tag_608_; 
lean_dec(v___y_601_);
lean_dec(v___y_596_);
lean_dec(v___y_591_);
lean_dec(v___y_586_);
lean_dec(v___y_581_);
lean_dec(v___y_576_);
lean_dec(v___y_571_);
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v_tag_608_ = 0;
struct lean_results_1 _res = {v___y_606_, v_tag_608_};
return _res;
}
else
{
lean_object* v___x_609_; lean_object* v___x_610_; uint8_t v_tag_611_; 
v___x_609_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_609_, 0, v___y_571_);
lean_ctor_set(v___x_609_, 1, v___y_576_);
lean_ctor_set(v___x_609_, 2, v___y_581_);
lean_ctor_set(v___x_609_, 3, v___y_586_);
lean_ctor_set(v___x_609_, 4, v___y_591_);
lean_ctor_set(v___x_609_, 5, v___y_596_);
lean_ctor_set(v___x_609_, 6, v___y_601_);
lean_ctor_set(v___x_609_, 7, v___y_606_);
v___x_610_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_556_, v_k_558_, v___x_609_, v_m_557_);
v_tag_611_ = 1;
struct lean_results_1 _res = {v___x_610_, v_tag_611_};
return _res;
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
lean_object* v___x_612_; 
lean_dec_ref(v_k_558_);
lean_dec(v_m_557_);
lean_dec_ref(v___x_556_);
v___x_612_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDecls___lam__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_612_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_612_);
lean_dec_ref(v___x_612_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDecls___lam__0___boxed(lean_object* v___x_613_, lean_object* v_m_614_, lean_object* v_k_615_, lean_object* v_v_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonDecls___lam__0(v___x_613_, v_m_614_, v_k_615_, v_v_616_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v_v_616_);
return v_res_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonDecls___lam__1(lean_object* v___x_621_, lean_object* v_j_622_){
_start:
{
lean_object* v___y_623_; uint8_t v___y_624_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_j_622_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
uint8_t v_tag_625_; 
lean_dec_ref(v___x_621_);
v_tag_625_ = 0;
struct lean_results_1 _res = {v___y_623_, v_tag_625_};
return _res;
}
else
{
lean_object* v___f_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___f_626_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDecls___lam__1___closed__1));
v___x_627_ = lean_box(1);
v___x_628_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v___x_621_, v___f_626_, v___x_627_, v___y_623_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_628_);
lean_dec_ref(v___x_628_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonDecls___lam__1___boxed(lean_object* v___x_629_, lean_object* v_j_630_){
_start:
{
lean_object* v_res_631_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonDecls___lam__1(v___x_629_, v_j_630_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec(v_j_630_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object* v_range_659_, lean_object* v_parentDecl_x3f_660_){
_start:
{
if (!lean_is_scalar(v_parentDecl_x3f_660_))
{
lean_object* v_start_669_; lean_object* v_end_670_; lean_object* v_line_671_; lean_object* v_character_672_; lean_object* v_line_673_; lean_object* v_character_674_; lean_object* v_val_675_; lean_object* v___x_676_; 
v_start_669_ = lean_ctor_get(v_range_659_, 0);
v_end_670_ = lean_ctor_get(v_range_659_, 1);
v_line_671_ = lean_ctor_get(v_start_669_, 0);
v_character_672_ = lean_ctor_get(v_start_669_, 1);
v_line_673_ = lean_ctor_get(v_end_670_, 0);
v_character_674_ = lean_ctor_get(v_end_670_, 1);
v_val_675_ = lean_ctor_get(v_parentDecl_x3f_660_, 0);
lean_inc(v_val_675_);
lean_inc(v_character_674_);
lean_inc(v_line_673_);
lean_inc(v_character_672_);
lean_inc(v_line_671_);
v___x_676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_676_, 0, v_line_671_);
lean_ctor_set(v___x_676_, 1, v_character_672_);
lean_ctor_set(v___x_676_, 2, v_line_673_);
lean_ctor_set(v___x_676_, 3, v_character_674_);
lean_ctor_set(v___x_676_, 4, v_val_675_);
return v___x_676_;
}
else
{
lean_object* v_start_661_; lean_object* v_end_662_; lean_object* v_line_663_; lean_object* v_character_664_; lean_object* v_line_665_; lean_object* v_character_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v_start_661_ = lean_ctor_get(v_range_659_, 0);
v_end_662_ = lean_ctor_get(v_range_659_, 1);
v_line_663_ = lean_ctor_get(v_start_661_, 0);
v_character_664_ = lean_ctor_get(v_start_661_, 1);
v_line_665_ = lean_ctor_get(v_end_662_, 0);
v_character_666_ = lean_ctor_get(v_end_662_, 1);
v___x_667_ = ((lean_object*)(l_Lean_Lsp_instInhabitedImportInfo_default___closed__0));
lean_inc(v_character_666_);
lean_inc(v_line_665_);
lean_inc(v_character_664_);
lean_inc(v_line_663_);
v___x_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_668_, 0, v_line_663_);
lean_ctor_set(v___x_668_, 1, v_character_664_);
lean_ctor_set(v___x_668_, 2, v_line_665_);
lean_ctor_set(v___x_668_, 3, v_character_666_);
lean_ctor_set(v___x_668_, 4, v___x_667_);
return v___x_668_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_mk___boxed(lean_object* v_range_677_, lean_object* v_parentDecl_x3f_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_677_, v_parentDecl_x3f_678_);
lean_dec(v_parentDecl_x3f_678_);
lean_dec_ref(v_range_677_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object* v_l_680_){
_start:
{
lean_object* v_startPosLine_681_; lean_object* v_startPosCharacter_682_; lean_object* v_endPosLine_683_; lean_object* v_endPosCharacter_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v_startPosLine_681_ = lean_ctor_get(v_l_680_, 0);
v_startPosCharacter_682_ = lean_ctor_get(v_l_680_, 1);
v_endPosLine_683_ = lean_ctor_get(v_l_680_, 2);
v_endPosCharacter_684_ = lean_ctor_get(v_l_680_, 3);
lean_inc(v_startPosCharacter_682_);
lean_inc(v_startPosLine_681_);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v_startPosLine_681_);
lean_ctor_set(v___x_685_, 1, v_startPosCharacter_682_);
lean_inc(v_endPosCharacter_684_);
lean_inc(v_endPosLine_683_);
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v_endPosLine_683_);
lean_ctor_set(v___x_686_, 1, v_endPosCharacter_684_);
v___x_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_685_);
lean_ctor_set(v___x_687_, 1, v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_range___boxed(lean_object* v_l_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Lean_Lsp_RefInfo_Location_range(v_l_688_);
lean_dec_ref(v_l_688_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object* v_l_690_){
_start:
{
lean_object* v_parentDecl_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_parentDecl_691_ = lean_ctor_get(v_l_690_, 4);
v___x_692_ = lean_string_utf8_byte_size(v_parentDecl_691_);
v___x_693_ = lean_unsigned_to_nat(0u);
v___x_694_ = lean_nat_dec_eq(v___x_692_, v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; 
lean_inc_ref(v_parentDecl_691_);
v___x_695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_695_, 0, v_parentDecl_691_);
return v___x_695_;
}
else
{
lean_object* v___x_696_; 
v___x_696_ = lean_box(0);
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f___boxed(lean_object* v_l_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_l_697_);
lean_dec_ref(v_l_697_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__0(lean_object* v_n_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = l_Lean_JsonNumber_fromNat(v_n_699_);
v___x_701_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__1(lean_object* v___f_702_, lean_object* v_l_703_){
_start:
{
lean_object* v_startPosLine_704_; lean_object* v_startPosCharacter_705_; lean_object* v_endPosLine_706_; lean_object* v_endPosCharacter_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v_range_713_; lean_object* v___x_714_; 
v_startPosLine_704_ = lean_ctor_get(v_l_703_, 0);
v_startPosCharacter_705_ = lean_ctor_get(v_l_703_, 1);
v_endPosLine_706_ = lean_ctor_get(v_l_703_, 2);
v_endPosCharacter_707_ = lean_ctor_get(v_l_703_, 3);
v___x_708_ = lean_box(0);
lean_inc(v_endPosCharacter_707_);
v___x_709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_709_, 0, v_endPosCharacter_707_);
lean_ctor_set(v___x_709_, 1, v___x_708_);
lean_inc(v_endPosLine_706_);
v___x_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_710_, 0, v_endPosLine_706_);
lean_ctor_set(v___x_710_, 1, v___x_709_);
lean_inc(v_startPosCharacter_705_);
v___x_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_711_, 0, v_startPosCharacter_705_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
lean_inc(v_startPosLine_704_);
v___x_712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_712_, 0, v_startPosLine_704_);
lean_ctor_set(v___x_712_, 1, v___x_711_);
v_range_713_ = l_List_mapTR_loop___redArg(v___f_702_, v___x_712_, v___x_708_);
v___x_714_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_l_703_);
if (!lean_is_scalar(v___x_714_))
{
lean_object* v_val_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_725_; 
v_val_716_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_725_ == 0)
{
v___x_718_ = v___x_714_;
v_isShared_719_ = v_isSharedCheck_725_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_val_716_);
lean_dec(v___x_714_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_725_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_721_; 
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 3);
v___x_721_ = v___x_718_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_val_716_);
v___x_721_ = v_reuseFailAlloc_724_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v___x_708_);
v___x_723_ = l_List_appendTR___redArg(v_range_713_, v___x_722_);
return v___x_723_;
}
}
}
else
{
lean_object* v___x_715_; 
v___x_715_ = l_List_appendTR___redArg(v_range_713_, v___x_708_);
return v___x_715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__1___boxed(lean_object* v___f_726_, lean_object* v_l_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Lean_Lsp_instToJsonRefInfo___lam__1(v___f_726_, v_l_727_);
lean_dec_ref(v_l_727_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__2(lean_object* v_locationToList_729_, lean_object* v_x_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = lean_apply_1(v_locationToList_729_, v_x_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRefInfo___lam__3(lean_object* v___x_734_, lean_object* v___f_735_, lean_object* v_locationToList_736_, lean_object* v_i_737_){
_start:
{
lean_object* v_definition_x3f_738_; lean_object* v_usages_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_771_; 
v_definition_x3f_738_ = lean_ctor_get(v_i_737_, 0);
v_usages_739_ = lean_ctor_get(v_i_737_, 1);
v_isSharedCheck_771_ = !lean_is_exclusive(v_i_737_);
if (v_isSharedCheck_771_ == 0)
{
v___x_741_ = v_i_737_;
v_isShared_742_ = v_isSharedCheck_771_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_usages_739_);
lean_inc(v_definition_x3f_738_);
lean_dec(v_i_737_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_771_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_743_; lean_object* v___y_745_; 
v___x_743_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
if (!lean_is_scalar(v_definition_x3f_738_))
{
lean_object* v_val_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_770_; 
v_val_762_ = lean_ctor_get(v_definition_x3f_738_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v_definition_x3f_738_);
if (v_isSharedCheck_770_ == 0)
{
v___x_764_ = v_definition_x3f_738_;
v_isShared_765_ = v_isSharedCheck_770_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_val_762_);
lean_dec(v_definition_x3f_738_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_770_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_766_; lean_object* v___x_768_; 
v___x_766_ = lean_apply_1(v_locationToList_736_, v_val_762_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 0, v___x_766_);
v___x_768_ = v___x_764_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_766_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
v___y_745_ = v___x_768_;
goto v___jp_744_;
}
}
}
else
{
lean_object* v___x_761_; 
lean_dec_ref(v_locationToList_736_);
v___x_761_ = lean_box(0);
v___y_745_ = v___x_761_;
goto v___jp_744_;
}
v___jp_744_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
lean_inc_ref(v___x_734_);
v___x_746_ = l_Lean_Option_toJson___redArg(v___x_734_, v___y_745_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_746_);
lean_ctor_set(v___x_741_, 0, v___x_743_);
v___x_748_ = v___x_741_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v___x_746_);
v___x_748_ = v_reuseFailAlloc_760_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_749_; lean_object* v___x_750_; size_t v_sz_751_; size_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_749_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
v___x_750_ = ((lean_object*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9));
v_sz_751_ = lean_array_size(v_usages_739_);
v___x_752_ = ((size_t)0ULL);
v___x_753_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_750_, v___f_735_, v_sz_751_, v___x_752_, v_usages_739_);
v___x_754_ = l_Lean_Array_toJson___redArg(v___x_734_, v___x_753_);
v___x_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_749_);
lean_ctor_set(v___x_755_, 1, v___x_754_);
v___x_756_ = lean_box(0);
v___x_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_757_, 0, v___x_755_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_748_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v___x_759_ = l_Lean_Json_mkObj(v___x_758_);
lean_dec_ref_known(v___x_758_, 2);
return v___x_759_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRefInfo___lam__0(lean_object* v_a_786_){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_821_; 
v___x_787_ = lean_array_get_size(v_a_786_);
v___x_788_ = lean_unsigned_to_nat(4u);
v___x_821_ = lean_nat_dec_eq(v___x_787_, v___x_788_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = lean_unsigned_to_nat(5u);
v___x_823_ = lean_nat_dec_eq(v___x_787_, v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v_tag_827_; 
v___x_824_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0));
v___x_825_ = l_Nat_reprFast(v___x_787_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
v_tag_827_ = 0;
struct lean_results_1 _res = {v___x_826_, v_tag_827_};
return _res;
}
else
{
goto v___jp_789_;
}
}
else
{
goto v___jp_789_;
}
v___jp_789_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___y_792_; uint8_t v___y_793_; 
v___x_790_ = lean_unsigned_to_nat(0u);
v___x_791_ = lean_array_fget_borrowed(v_a_786_, v___x_790_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_791_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
uint8_t v_tag_794_; 
v_tag_794_ = 0;
struct lean_results_1 _res = {v___y_792_, v_tag_794_};
return _res;
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___y_797_; uint8_t v___y_798_; 
v___x_795_ = lean_unsigned_to_nat(1u);
v___x_796_ = lean_array_fget_borrowed(v_a_786_, v___x_795_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_796_);
v___y_797_ = _res.v0;
v___y_798_ = _res.v1;
}
if (v___y_798_ == 0)
{
uint8_t v_tag_799_; 
lean_dec(v___y_792_);
v_tag_799_ = 0;
struct lean_results_1 _res = {v___y_797_, v_tag_799_};
return _res;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
v___x_800_ = lean_unsigned_to_nat(2u);
v___x_801_ = lean_array_fget_borrowed(v_a_786_, v___x_800_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_801_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
if (v___y_803_ == 0)
{
uint8_t v_tag_804_; 
lean_dec(v___y_797_);
lean_dec(v___y_792_);
v_tag_804_ = 0;
struct lean_results_1 _res = {v___y_802_, v_tag_804_};
return _res;
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v___x_805_ = lean_unsigned_to_nat(3u);
v___x_806_ = lean_array_fget_borrowed(v_a_786_, v___x_805_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_806_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
uint8_t v_tag_809_; 
lean_dec(v___y_802_);
lean_dec(v___y_797_);
lean_dec(v___y_792_);
v_tag_809_ = 0;
struct lean_results_1 _res = {v___y_807_, v_tag_809_};
return _res;
}
else
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = lean_unsigned_to_nat(5u);
v___x_811_ = lean_nat_dec_eq(v___x_787_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_813_; uint8_t v_tag_814_; 
v___x_812_ = ((lean_object*)(l_Lean_Lsp_instInhabitedImportInfo_default___closed__0));
v___x_813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_813_, 0, v___y_792_);
lean_ctor_set(v___x_813_, 1, v___y_797_);
lean_ctor_set(v___x_813_, 2, v___y_802_);
lean_ctor_set(v___x_813_, 3, v___y_807_);
lean_ctor_set(v___x_813_, 4, v___x_812_);
v_tag_814_ = 1;
struct lean_results_1 _res = {v___x_813_, v_tag_814_};
return _res;
}
else
{
lean_object* v___x_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v___x_815_ = lean_array_fget_borrowed(v_a_786_, v___x_788_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_815_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
uint8_t v_tag_818_; 
lean_dec(v___y_807_);
lean_dec(v___y_802_);
lean_dec(v___y_797_);
lean_dec(v___y_792_);
v_tag_818_ = 0;
struct lean_results_1 _res = {v___y_816_, v_tag_818_};
return _res;
}
else
{
lean_object* v___x_819_; uint8_t v_tag_820_; 
v___x_819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_819_, 0, v___y_792_);
lean_ctor_set(v___x_819_, 1, v___y_797_);
lean_ctor_set(v___x_819_, 2, v___y_802_);
lean_ctor_set(v___x_819_, 3, v___y_807_);
lean_ctor_set(v___x_819_, 4, v___y_816_);
v_tag_820_ = 1;
struct lean_results_1 _res = {v___x_819_, v_tag_820_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRefInfo___lam__0___boxed(lean_object* v_a_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRefInfo___lam__0(v_a_828_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec_ref(v_a_828_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRefInfo___lam__1(lean_object* v___x_830_, lean_object* v___x_831_, lean_object* v___x_832_, lean_object* v_toLocation_833_, lean_object* v_j_834_){
_start:
{
lean_object* v_definition_x3f_836_; lean_object* v___x_849_; lean_object* v___y_850_; uint8_t v___y_851_; 
v___x_849_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_834_, v___x_830_, v___x_849_);
v___y_850_ = _res.v0;
v___y_851_ = _res.v1;
}
if (v___y_851_ == 0)
{
uint8_t v_tag_852_; 
lean_dec_ref(v_toLocation_833_);
lean_dec_ref(v___x_832_);
lean_dec_ref(v___x_831_);
v_tag_852_ = 0;
struct lean_results_1 _res = {v___y_850_, v_tag_852_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_850_))
{
lean_object* v_val_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_865_; 
v_val_854_ = lean_ctor_get(v___y_850_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___y_850_);
if (v_isSharedCheck_865_ == 0)
{
v___x_856_ = v___y_850_;
v_isShared_857_ = v_isSharedCheck_865_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_val_854_);
lean_dec(v___y_850_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_865_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_858_; 
lean_inc_ref(v_toLocation_833_);
v___x_858_ = lean_apply_1(v_toLocation_833_, v_val_854_);
if (lean_ptr_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; uint8_t v_tag_860_; 
lean_del_object(v___x_856_);
lean_dec_ref(v_toLocation_833_);
lean_dec_ref(v___x_832_);
lean_dec_ref(v___x_831_);
v_a_859_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_a_859_);
lean_dec_ref_known(v___x_858_, 1);
v_tag_860_ = 0;
struct lean_results_1 _res = {v_a_859_, v_tag_860_};
return _res;
}
else
{
lean_object* v_a_861_; lean_object* v___x_863_; 
v_a_861_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_a_861_);
lean_dec_ref_known(v___x_858_, 1);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v_a_861_);
v___x_863_ = v___x_856_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
v_definition_x3f_836_ = v___x_863_;
goto v___jp_835_;
}
}
}
}
else
{
lean_object* v___x_853_; 
v___x_853_ = lean_box(0);
v_definition_x3f_836_ = v___x_853_;
goto v___jp_835_;
}
}
v___jp_835_:
{
lean_object* v___x_837_; lean_object* v___y_838_; uint8_t v___y_839_; 
v___x_837_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_834_, v___x_831_, v___x_837_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
if (v___y_839_ == 0)
{
uint8_t v_tag_840_; 
lean_dec(v_definition_x3f_836_);
lean_dec_ref(v_toLocation_833_);
lean_dec_ref(v___x_832_);
v_tag_840_ = 0;
struct lean_results_1 _res = {v___y_838_, v_tag_840_};
return _res;
}
else
{
size_t v_sz_841_; size_t v___x_842_; lean_object* v___x_843_; 
v_sz_841_ = lean_array_size(v___y_838_);
v___x_842_ = ((size_t)0ULL);
v___x_843_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_832_, v_toLocation_833_, v_sz_841_, v___x_842_, v___y_838_);
if (lean_obj_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; uint8_t v_tag_845_; 
lean_dec(v_definition_x3f_836_);
v_a_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_844_);
lean_dec_ref_known(v___x_843_, 1);
v_tag_845_ = 0;
struct lean_results_1 _res = {v_a_844_, v_tag_845_};
return _res;
}
else
{
lean_object* v_a_846_; lean_object* v___x_847_; uint8_t v_tag_848_; 
v_a_846_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_846_);
lean_dec_ref_known(v___x_843_, 1);
v___x_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_847_, 0, v_definition_x3f_836_);
lean_ctor_set(v___x_847_, 1, v_a_846_);
v_tag_848_ = 1;
struct lean_results_1 _res = {v___x_847_, v_tag_848_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRefInfo___lam__1___boxed(lean_object* v___x_866_, lean_object* v___x_867_, lean_object* v___x_868_, lean_object* v_toLocation_869_, lean_object* v_j_870_){
_start:
{
lean_object* v_res_871_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRefInfo___lam__1(v___x_866_, v___x_867_, v___x_868_, v_toLocation_869_, v_j_870_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v_j_870_);
return v_res_871_;
}
}
static lean_object* _init_l_Lean_Lsp_instEmptyCollectionModuleRefs___aux__1(void){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = lean_box(1);
return v___x_886_;
}
}
static lean_object* _init_l_Lean_Lsp_instEmptyCollectionModuleRefs(void){
_start:
{
lean_object* v___x_887_; 
v___x_887_ = lean_box(1);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__0(lean_object* v_f_888_, lean_object* v_a_889_, lean_object* v_b_890_, lean_object* v_c_891_){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v_a_889_);
lean_ctor_set(v___x_892_, 1, v_b_890_);
v___x_893_ = lean_apply_2(v_f_888_, v___x_892_, v_c_891_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_894_, lean_object* v_____do__lift_895_){
_start:
{
lean_object* v_a_896_; lean_object* v___x_897_; 
v_a_896_ = lean_ctor_get(v_____do__lift_895_, 0);
lean_inc(v_a_896_);
lean_dec_ref(v_____do__lift_895_);
v___x_897_ = lean_apply_2(v_toPure_894_, lean_box(0), v_a_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg(lean_object* v_inst_898_, lean_object* v_m_899_, lean_object* v_init_900_, lean_object* v_f_901_){
_start:
{
lean_object* v_toApplicative_902_; lean_object* v_toBind_903_; lean_object* v_toPure_904_; lean_object* v___f_905_; lean_object* v___x_906_; lean_object* v___f_907_; lean_object* v___x_908_; 
v_toApplicative_902_ = lean_ctor_get(v_inst_898_, 0);
v_toBind_903_ = lean_ctor_get(v_inst_898_, 1);
lean_inc(v_toBind_903_);
v_toPure_904_ = lean_ctor_get(v_toApplicative_902_, 1);
lean_inc(v_toPure_904_);
v___f_905_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_905_, 0, v_f_901_);
v___x_906_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_898_, v___f_905_, v_init_900_, v_m_899_);
v___f_907_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_907_, 0, v_toPure_904_);
v___x_908_ = lean_apply_4(v_toBind_903_, lean_box(0), lean_box(0), v___x_906_, v___f_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1(lean_object* v_m_909_, lean_object* v_inst_910_, lean_object* v_00_u03b2_911_, lean_object* v_m_912_, lean_object* v_init_913_, lean_object* v_f_914_){
_start:
{
lean_object* v_toApplicative_915_; lean_object* v_toBind_916_; lean_object* v_toPure_917_; lean_object* v___f_918_; lean_object* v___x_919_; lean_object* v___f_920_; lean_object* v___x_921_; 
v_toApplicative_915_ = lean_ctor_get(v_inst_910_, 0);
v_toBind_916_ = lean_ctor_get(v_inst_910_, 1);
lean_inc(v_toBind_916_);
v_toPure_917_ = lean_ctor_get(v_toApplicative_915_, 1);
lean_inc(v_toPure_917_);
v___f_918_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_918_, 0, v_f_914_);
v___x_919_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_910_, v___f_918_, v_init_913_, v_m_912_);
v___f_920_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_920_, 0, v_toPure_917_);
v___x_921_ = lean_apply_4(v_toBind_916_, lean_box(0), lean_box(0), v___x_919_, v___f_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___redArg(lean_object* v_inst_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_923_, 0, lean_box(0));
lean_closure_set(v___x_923_, 1, v_inst_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad(lean_object* v_m_924_, lean_object* v_inst_925_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = lean_alloc_closure((void*)(l_Lean_Lsp_instForInModuleRefsProdRefIdentRefInfoOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_926_, 0, lean_box(0));
lean_closure_set(v___x_926_, 1, v_inst_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__1(lean_object* v___f_927_, lean_object* v_x_928_){
_start:
{
lean_object* v_startPosLine_929_; lean_object* v_startPosCharacter_930_; lean_object* v_endPosLine_931_; lean_object* v_endPosCharacter_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v_range_938_; lean_object* v___x_939_; 
v_startPosLine_929_ = lean_ctor_get(v_x_928_, 0);
v_startPosCharacter_930_ = lean_ctor_get(v_x_928_, 1);
v_endPosLine_931_ = lean_ctor_get(v_x_928_, 2);
v_endPosCharacter_932_ = lean_ctor_get(v_x_928_, 3);
v___x_933_ = lean_box(0);
lean_inc(v_endPosCharacter_932_);
v___x_934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_934_, 0, v_endPosCharacter_932_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
lean_inc(v_endPosLine_931_);
v___x_935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_935_, 0, v_endPosLine_931_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
lean_inc(v_startPosCharacter_930_);
v___x_936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_936_, 0, v_startPosCharacter_930_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
lean_inc(v_startPosLine_929_);
v___x_937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_937_, 0, v_startPosLine_929_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v_range_938_ = l_List_mapTR_loop___redArg(v___f_927_, v___x_937_, v___x_933_);
v___x_939_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_x_928_);
if (!lean_is_scalar(v___x_939_))
{
lean_object* v_val_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_950_; 
v_val_941_ = lean_ctor_get(v___x_939_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_950_ == 0)
{
v___x_943_ = v___x_939_;
v_isShared_944_ = v_isSharedCheck_950_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_val_941_);
lean_dec(v___x_939_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_950_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_946_; 
if (v_isShared_944_ == 0)
{
lean_ctor_set_tag(v___x_943_, 3);
v___x_946_ = v___x_943_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_val_941_);
v___x_946_ = v_reuseFailAlloc_949_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
lean_ctor_set(v___x_947_, 1, v___x_933_);
v___x_948_ = l_List_appendTR___redArg(v_range_938_, v___x_947_);
return v___x_948_;
}
}
}
else
{
lean_object* v___x_940_; 
v___x_940_ = l_List_appendTR___redArg(v_range_938_, v___x_933_);
return v___x_940_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__1___boxed(lean_object* v___f_951_, lean_object* v_x_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_Lean_Lsp_instToJsonModuleRefs___lam__1(v___f_951_, v_x_952_);
lean_dec_ref(v_x_952_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__0(lean_object* v___f_954_, lean_object* v___f_955_, lean_object* v_a_956_, lean_object* v_b_957_, lean_object* v_c_958_){
_start:
{
lean_object* v_definition_x3f_959_; lean_object* v_usages_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_1014_; 
v_definition_x3f_959_ = lean_ctor_get(v_b_957_, 0);
v_usages_960_ = lean_ctor_get(v_b_957_, 1);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_b_957_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_962_ = v_b_957_;
v_isShared_963_ = v_isSharedCheck_1014_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_usages_960_);
lean_inc(v_definition_x3f_959_);
lean_dec(v_b_957_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_1014_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___y_969_; lean_object* v___y_988_; 
v___x_964_ = l_Lean_Lsp_RefIdent_toJson(v_a_956_);
v___x_965_ = lean_array_push(v_c_958_, v___x_964_);
v___x_966_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___closed__4));
v___x_967_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
if (!lean_is_scalar(v_definition_x3f_959_))
{
lean_object* v_val_991_; lean_object* v_startPosLine_992_; lean_object* v_startPosCharacter_993_; lean_object* v_endPosLine_994_; lean_object* v_endPosCharacter_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_range_1001_; lean_object* v___x_1002_; 
v_val_991_ = lean_ctor_get(v_definition_x3f_959_, 0);
lean_inc(v_val_991_);
lean_dec_ref_known(v_definition_x3f_959_, 1);
v_startPosLine_992_ = lean_ctor_get(v_val_991_, 0);
v_startPosCharacter_993_ = lean_ctor_get(v_val_991_, 1);
v_endPosLine_994_ = lean_ctor_get(v_val_991_, 2);
v_endPosCharacter_995_ = lean_ctor_get(v_val_991_, 3);
v___x_996_ = lean_box(0);
lean_inc(v_endPosCharacter_995_);
v___x_997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_997_, 0, v_endPosCharacter_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
lean_inc(v_endPosLine_994_);
v___x_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_998_, 0, v_endPosLine_994_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
lean_inc(v_startPosCharacter_993_);
v___x_999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_999_, 0, v_startPosCharacter_993_);
lean_ctor_set(v___x_999_, 1, v___x_998_);
lean_inc(v_startPosLine_992_);
v___x_1000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1000_, 0, v_startPosLine_992_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v_range_1001_ = l_List_mapTR_loop___redArg(v___f_955_, v___x_1000_, v___x_996_);
v___x_1002_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_991_);
lean_dec(v_val_991_);
if (!lean_is_scalar(v___x_1002_))
{
lean_object* v_val_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1013_; 
v_val_1004_ = lean_ctor_get(v___x_1002_, 0);
v_isSharedCheck_1013_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_1006_ = v___x_1002_;
v_isShared_1007_ = v_isSharedCheck_1013_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_val_1004_);
lean_dec(v___x_1002_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1013_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
lean_ctor_set_tag(v___x_1006_, 3);
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_val_1004_);
v___x_1009_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___x_996_);
v___x_1011_ = l_List_appendTR___redArg(v_range_1001_, v___x_1010_);
v___y_988_ = v___x_1011_;
goto v___jp_987_;
}
}
}
else
{
lean_object* v___x_1003_; 
v___x_1003_ = l_List_appendTR___redArg(v_range_1001_, v___x_996_);
v___y_988_ = v___x_1003_;
goto v___jp_987_;
}
}
else
{
lean_object* v___x_990_; 
lean_dec_ref(v___f_955_);
v___x_990_ = lean_box(0);
v___y_969_ = v___x_990_;
goto v___jp_968_;
}
v___jp_968_:
{
lean_object* v___x_970_; lean_object* v___x_972_; 
v___x_970_ = l_Lean_Option_toJson___redArg(v___x_966_, v___y_969_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 1, v___x_970_);
lean_ctor_set(v___x_962_, 0, v___x_967_);
v___x_972_ = v___x_962_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_967_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_986_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; size_t v_sz_975_; size_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_973_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
v___x_974_ = ((lean_object*)(l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___aux__1___redArg___closed__9));
v_sz_975_ = lean_array_size(v_usages_960_);
v___x_976_ = ((size_t)0ULL);
v___x_977_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_974_, v___f_954_, v_sz_975_, v___x_976_, v_usages_960_);
v___x_978_ = l_Lean_Array_toJson___redArg(v___x_966_, v___x_977_);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_973_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
v___x_980_ = lean_box(0);
v___x_981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_979_);
lean_ctor_set(v___x_981_, 1, v___x_980_);
v___x_982_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_972_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = l_Lean_Json_mkObj(v___x_982_);
lean_dec_ref_known(v___x_982_, 2);
v___x_984_ = lean_array_push(v___x_965_, v___x_983_);
v___x_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_985_, 0, v___x_984_);
return v___x_985_;
}
}
v___jp_987_:
{
lean_object* v___x_989_; 
v___x_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_989_, 0, v___y_988_);
v___y_969_ = v___x_989_;
goto v___jp_968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__0___boxed(lean_object* v___f_1015_, lean_object* v___f_1016_, lean_object* v_a_1017_, lean_object* v_b_1018_, lean_object* v_c_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_Lean_Lsp_instToJsonModuleRefs___lam__0(v___f_1015_, v___f_1016_, v_a_1017_, v_b_1018_, v_c_1019_);
lean_dec_ref(v_a_1017_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonModuleRefs___lam__2(lean_object* v___x_1023_, lean_object* v___f_1024_, lean_object* v_m_1025_){
_start:
{
lean_object* v_a_1026_; lean_object* v___x_1027_; lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1035_; 
v_a_1026_ = ((lean_object*)(l_Lean_Lsp_instToJsonModuleRefs___lam__2___closed__0));
v___x_1027_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1023_, v___f_1024_, v_a_1026_, v_m_1025_);
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1030_ = v___x_1027_;
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v___x_1027_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
lean_ctor_set_tag(v___x_1030_, 4);
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_a_1028_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonModuleRefs___lam__1(lean_object* v___x_1045_, lean_object* v___x_1046_, lean_object* v_a_1047_, lean_object* v___x_1048_, lean_object* v_toLocation_1049_, lean_object* v___x_1050_, lean_object* v___x_1051_, lean_object* v_next_1052_, lean_object* v_acc_1053_, lean_object* v_h_1054_, lean_object* v_G_1055_){
_start:
{
uint8_t v___x_1056_; 
v___x_1056_ = lean_nat_dec_lt(v_next_1052_, v___x_1045_);
if (v___x_1056_ == 0)
{
uint8_t v_tag_1057_; 
lean_dec_ref(v_G_1055_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1057_ = 1;
struct lean_results_1 _res = {v_acc_1053_, v_tag_1057_};
return _res;
}
else
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___y_1060_; uint8_t v___y_1061_; 
v___x_1058_ = lean_nat_mul(v___x_1046_, v_next_1052_);
v___x_1059_ = lean_array_fget_borrowed(v_a_1047_, v___x_1058_);
lean_inc(v___x_1059_);
{
struct lean_results_1 _res = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1059_);
v___y_1060_ = _res.v0;
v___y_1061_ = _res.v1;
}
if (v___y_1061_ == 0)
{
uint8_t v_tag_1062_; 
lean_dec(v___x_1058_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1062_ = 0;
struct lean_results_1 _res = {v___y_1060_, v_tag_1062_};
return _res;
}
else
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
v___x_1063_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDecls___closed__9));
v___x_1064_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___closed__3));
v___x_1065_ = lean_nat_add(v___x_1058_, v___x_1048_);
lean_dec(v___x_1058_);
v___x_1066_ = lean_array_fget_borrowed(v_a_1047_, v___x_1065_);
lean_dec(v___x_1065_);
v___x_1067_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___x_1066_, v___x_1064_, v___x_1067_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
uint8_t v_tag_1070_; 
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1070_ = 0;
struct lean_results_1 _res = {v___y_1068_, v_tag_1070_};
return _res;
}
else
{
lean_object* v___x_1071_; lean_object* v_definition_x3f_1073_; lean_object* v_a_1089_; 
v___x_1071_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___closed__4));
if (!lean_is_scalar(v___y_1068_))
{
lean_object* v_val_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; uint8_t v___x_1122_; 
v_val_1092_ = lean_ctor_get(v___y_1068_, 0);
lean_inc(v_val_1092_);
lean_dec_ref_known(v___y_1068_, 1);
v___x_1093_ = lean_array_get_size(v_val_1092_);
v___x_1094_ = lean_unsigned_to_nat(4u);
v___x_1122_ = lean_nat_dec_eq(v___x_1093_, v___x_1094_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = lean_unsigned_to_nat(5u);
v___x_1124_ = lean_nat_dec_eq(v___x_1093_, v___x_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v_tag_1128_; 
lean_dec(v_val_1092_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v___x_1125_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0));
v___x_1126_ = l_Nat_reprFast(v___x_1093_);
v___x_1127_ = lean_string_append(v___x_1125_, v___x_1126_);
lean_dec_ref(v___x_1126_);
v_tag_1128_ = 0;
struct lean_results_1 _res = {v___x_1127_, v_tag_1128_};
return _res;
}
else
{
goto v___jp_1095_;
}
}
else
{
goto v___jp_1095_;
}
v___jp_1095_:
{
lean_object* v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
v___x_1096_ = lean_array_fget_borrowed(v_val_1092_, v___x_1051_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1096_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
uint8_t v_tag_1099_; 
lean_dec(v_val_1092_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___y_1097_, v_tag_1099_};
return _res;
}
else
{
lean_object* v___x_1100_; lean_object* v___y_1101_; uint8_t v___y_1102_; 
v___x_1100_ = lean_array_fget_borrowed(v_val_1092_, v___x_1048_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1100_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
if (v___y_1102_ == 0)
{
uint8_t v_tag_1103_; 
lean_dec(v___y_1097_);
lean_dec(v_val_1092_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1103_ = 0;
struct lean_results_1 _res = {v___y_1101_, v_tag_1103_};
return _res;
}
else
{
lean_object* v___x_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
v___x_1104_ = lean_array_fget_borrowed(v_val_1092_, v___x_1046_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1104_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
uint8_t v_tag_1107_; 
lean_dec(v___y_1101_);
lean_dec(v___y_1097_);
lean_dec(v_val_1092_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___y_1105_, v_tag_1107_};
return _res;
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___y_1110_; uint8_t v___y_1111_; 
v___x_1108_ = lean_unsigned_to_nat(3u);
v___x_1109_ = lean_array_fget_borrowed(v_val_1092_, v___x_1108_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1109_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
uint8_t v_tag_1112_; 
lean_dec(v___y_1105_);
lean_dec(v___y_1101_);
lean_dec(v___y_1097_);
lean_dec(v_val_1092_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1112_ = 0;
struct lean_results_1 _res = {v___y_1110_, v_tag_1112_};
return _res;
}
else
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = lean_unsigned_to_nat(5u);
v___x_1114_ = lean_nat_dec_eq(v___x_1093_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
lean_dec(v_val_1092_);
v___x_1115_ = ((lean_object*)(l_Lean_Lsp_instInhabitedImportInfo_default___closed__0));
v___x_1116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1116_, 0, v___y_1097_);
lean_ctor_set(v___x_1116_, 1, v___y_1101_);
lean_ctor_set(v___x_1116_, 2, v___y_1105_);
lean_ctor_set(v___x_1116_, 3, v___y_1110_);
lean_ctor_set(v___x_1116_, 4, v___x_1115_);
v_a_1089_ = v___x_1116_;
goto v___jp_1088_;
}
else
{
lean_object* v___x_1117_; lean_object* v___y_1118_; uint8_t v___y_1119_; 
v___x_1117_ = lean_array_fget(v_val_1092_, v___x_1094_);
lean_dec(v_val_1092_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1117_);
v___y_1118_ = _res.v0;
v___y_1119_ = _res.v1;
}
lean_dec(v___x_1117_);
if (v___y_1119_ == 0)
{
uint8_t v_tag_1120_; 
lean_dec(v___y_1110_);
lean_dec(v___y_1105_);
lean_dec(v___y_1101_);
lean_dec(v___y_1097_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1120_ = 0;
struct lean_results_1 _res = {v___y_1118_, v_tag_1120_};
return _res;
}
else
{
lean_object* v___x_1121_; 
v___x_1121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1121_, 0, v___y_1097_);
lean_ctor_set(v___x_1121_, 1, v___y_1101_);
lean_ctor_set(v___x_1121_, 2, v___y_1105_);
lean_ctor_set(v___x_1121_, 3, v___y_1110_);
lean_ctor_set(v___x_1121_, 4, v___y_1118_);
v_a_1089_ = v___x_1121_;
goto v___jp_1088_;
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
lean_object* v___x_1091_; 
v___x_1091_ = lean_box(0);
v_definition_x3f_1073_ = v___x_1091_;
goto v___jp_1072_;
}
v___jp_1072_:
{
lean_object* v___x_1074_; lean_object* v___y_1075_; uint8_t v___y_1076_; 
v___x_1074_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___x_1066_, v___x_1071_, v___x_1074_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
if (v___y_1076_ == 0)
{
uint8_t v_tag_1077_; 
lean_dec(v_definition_x3f_1073_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_toLocation_1049_);
v_tag_1077_ = 0;
struct lean_results_1 _res = {v___y_1075_, v_tag_1077_};
return _res;
}
else
{
size_t v_sz_1078_; size_t v___x_1079_; lean_object* v___x_1080_; 
v_sz_1078_ = lean_array_size(v___y_1075_);
v___x_1079_ = ((size_t)0ULL);
v___x_1080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1063_, v_toLocation_1049_, v_sz_1078_, v___x_1079_, v___y_1075_);
if (lean_obj_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; uint8_t v_tag_1082_; 
lean_dec(v_definition_x3f_1073_);
lean_dec(v___y_1060_);
lean_dec_ref(v_G_1055_);
lean_dec(v_acc_1053_);
lean_dec_ref(v___x_1050_);
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1081_);
lean_dec_ref_known(v___x_1080_, 1);
v_tag_1082_ = 0;
struct lean_results_1 _res = {v_a_1081_, v_tag_1082_};
return _res;
}
else
{
lean_object* v_a_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1083_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1083_);
lean_dec_ref_known(v___x_1080_, 1);
v___x_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1084_, 0, v_definition_x3f_1073_);
lean_ctor_set(v___x_1084_, 1, v_a_1083_);
v___x_1085_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_1050_, v___y_1060_, v___x_1084_, v_acc_1053_);
v___x_1086_ = lean_nat_add(v_next_1052_, v___x_1048_);
v___x_1087_ = lean_apply_4(v_G_1055_, v___x_1086_, v___x_1085_, lean_box(0), lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1087_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1087_);
lean_dec_ref(v___x_1087_);
return _res;
}
}
}
v___jp_1088_:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1090_, 0, v_a_1089_);
v_definition_x3f_1073_ = v___x_1090_;
goto v___jp_1072_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__1___boxed(lean_object* v___x_1129_, lean_object* v___x_1130_, lean_object* v_a_1131_, lean_object* v___x_1132_, lean_object* v_toLocation_1133_, lean_object* v___x_1134_, lean_object* v___x_1135_, lean_object* v_next_1136_, lean_object* v_acc_1137_, lean_object* v_h_1138_, lean_object* v_G_1139_){
_start:
{
lean_object* v_res_1140_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonModuleRefs___lam__1(v___x_1129_, v___x_1130_, v_a_1131_, v___x_1132_, v_toLocation_1133_, v___x_1134_, v___x_1135_, v_next_1136_, v_acc_1137_, v_h_1138_, v_G_1139_);
v_res_1140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1140_, 0, _res.v0);
}
lean_dec(v_next_1136_);
lean_dec(v___x_1135_);
lean_dec(v___x_1132_);
lean_dec_ref(v_a_1131_);
lean_dec(v___x_1130_);
lean_dec(v___x_1129_);
return v_res_1140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonModuleRefs___lam__0(lean_object* v_toLocation_1144_, lean_object* v_j_1145_){
_start:
{
lean_object* v___y_1146_; uint8_t v___y_1147_; 
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v_j_1145_);
v___y_1146_ = _res.v0;
v___y_1147_ = _res.v1;
}
if (v___y_1147_ == 0)
{
uint8_t v_tag_1148_; 
lean_dec_ref(v_toLocation_1144_);
v_tag_1148_ = 0;
struct lean_results_1 _res = {v___y_1146_, v_tag_1148_};
return _res;
}
else
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1149_ = lean_array_get_size(v___y_1146_);
v___x_1150_ = lean_unsigned_to_nat(2u);
v___x_1151_ = lean_nat_mod(v___x_1149_, v___x_1150_);
v___x_1152_ = lean_unsigned_to_nat(0u);
v___x_1153_ = lean_nat_dec_eq(v___x_1151_, v___x_1152_);
lean_dec(v___x_1151_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; 
lean_dec(v___y_1146_);
lean_dec_ref(v_toLocation_1144_);
v___x_1154_ = ((lean_object*)(l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1154_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1154_);
lean_dec_ref(v___x_1154_);
return _res;
}
else
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; 
v___x_1155_ = ((lean_object*)(l_Lean_Lsp_instOrdRefIdent___closed__0));
v___x_1156_ = lean_box(1);
v___x_1157_ = lean_unsigned_to_nat(1u);
v___x_1158_ = lean_nat_shiftr(v___x_1149_, v___x_1157_);
v___f_1159_ = lean_alloc_closure((void*)(l_Lean_Lsp_instFromJsonModuleRefs___lam__1___boxed), 11, 7);
lean_closure_set(v___f_1159_, 0, v___x_1158_);
lean_closure_set(v___f_1159_, 1, v___x_1150_);
lean_closure_set(v___f_1159_, 2, v___y_1146_);
lean_closure_set(v___f_1159_, 3, v___x_1157_);
lean_closure_set(v___f_1159_, 4, v_toLocation_1144_);
lean_closure_set(v___f_1159_, 5, v___x_1155_);
lean_closure_set(v___f_1159_, 6, v___x_1152_);
v___x_1160_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1159_, v___x_1152_, v___x_1156_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1160_);
lean_dec_ref(v___x_1160_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonModuleRefs___lam__0___boxed(lean_object* v_toLocation_1161_, lean_object* v_j_1162_){
_start:
{
lean_object* v_res_1163_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonModuleRefs___lam__0(v_toLocation_1161_, v_j_1162_);
v_res_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1163_, 0, _res.v0);
}
lean_dec(v_j_1162_);
return v_res_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0(lean_object* v_j_1167_, lean_object* v_k_1168_){
_start:
{
lean_object* v___x_1169_; lean_object* v___y_1170_; uint8_t v___y_1171_; 
v___x_1169_ = l_Lean_Json_getObjValD(v_j_1167_, v_k_1168_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1169_);
v___y_1170_ = _res.v0;
v___y_1171_ = _res.v1;
}
lean_dec(v___x_1169_);
struct lean_results_1 _res = {v___y_1170_, v___y_1171_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0___boxed(lean_object* v_j_1172_, lean_object* v_k_1173_){
_start:
{
lean_object* v_res_1174_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0(v_j_1172_, v_k_1173_);
v_res_1174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1174_, 0, _res.v0);
}
lean_dec_ref(v_k_1173_);
lean_dec(v_j_1172_);
return v_res_1174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(lean_object* v_j_1175_, lean_object* v_k_1176_){
_start:
{
lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v___x_1177_ = l_Lean_Json_getObjValD(v_j_1175_, v_k_1176_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1177_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
lean_dec(v___x_1177_);
struct lean_results_1 _res = {v___y_1178_, v___y_1179_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1___boxed(lean_object* v_j_1180_, lean_object* v_k_1181_){
_start:
{
lean_object* v_res_1182_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(v_j_1180_, v_k_1181_);
v_res_1182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1182_, 0, _res.v0);
}
lean_dec_ref(v_k_1181_);
lean_dec(v_j_1180_);
return v_res_1182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3(size_t v_sz_1185_, size_t v_i_1186_, lean_object* v_bs_1187_){
_start:
{
uint8_t v___x_1190_; 
v___x_1190_ = lean_usize_dec_lt(v_i_1186_, v_sz_1185_);
if (v___x_1190_ == 0)
{
uint8_t v_tag_1191_; 
v_tag_1191_ = 1;
struct lean_results_1 _res = {v_bs_1187_, v_tag_1191_};
return _res;
}
else
{
lean_object* v_v_1192_; 
v_v_1192_ = lean_array_uget_borrowed(v_bs_1187_, v_i_1186_);
if (lean_obj_tag(v_v_1192_) == 4)
{
lean_object* v_elems_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v_elems_1193_ = lean_ctor_get(v_v_1192_, 0);
v___x_1194_ = lean_array_get_size(v_elems_1193_);
v___x_1195_ = lean_unsigned_to_nat(4u);
v___x_1196_ = lean_nat_dec_eq(v___x_1194_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_dec_ref(v_bs_1187_);
goto v___jp_1188_;
}
else
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___y_1199_; uint8_t v___y_1200_; 
v___x_1197_ = lean_unsigned_to_nat(0u);
v___x_1198_ = lean_array_fget_borrowed(v_elems_1193_, v___x_1197_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1198_);
v___y_1199_ = _res.v0;
v___y_1200_ = _res.v1;
}
if (v___y_1200_ == 0)
{
uint8_t v_tag_1201_; 
lean_dec_ref(v_bs_1187_);
v_tag_1201_ = 0;
struct lean_results_1 _res = {v___y_1199_, v_tag_1201_};
return _res;
}
else
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___y_1204_; uint8_t v___y_1205_; 
v___x_1202_ = lean_unsigned_to_nat(1u);
v___x_1203_ = lean_array_fget_borrowed(v_elems_1193_, v___x_1202_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1203_);
v___y_1204_ = _res.v0;
v___y_1205_ = _res.v1;
}
if (v___y_1205_ == 0)
{
uint8_t v_tag_1206_; 
lean_dec(v___y_1199_);
lean_dec_ref(v_bs_1187_);
v_tag_1206_ = 0;
struct lean_results_1 _res = {v___y_1204_, v_tag_1206_};
return _res;
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v___x_1207_ = lean_unsigned_to_nat(2u);
v___x_1208_ = lean_array_fget_borrowed(v_elems_1193_, v___x_1207_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1208_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
uint8_t v_tag_1211_; 
lean_dec(v___y_1204_);
lean_dec(v___y_1199_);
lean_dec_ref(v_bs_1187_);
v_tag_1211_ = 0;
struct lean_results_1 _res = {v___y_1209_, v_tag_1211_};
return _res;
}
else
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; 
v___x_1212_ = lean_unsigned_to_nat(3u);
v___x_1213_ = lean_array_fget_borrowed(v_elems_1193_, v___x_1212_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_1213_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
if (v___y_1215_ == 0)
{
uint8_t v_tag_1216_; 
lean_dec(v___y_1209_);
lean_dec(v___y_1204_);
lean_dec(v___y_1199_);
lean_dec_ref(v_bs_1187_);
v_tag_1216_ = 0;
struct lean_results_1 _res = {v___y_1214_, v_tag_1216_};
return _res;
}
else
{
lean_object* v_bs_x27_1217_; lean_object* v___x_1218_; uint8_t v___x_1219_; uint8_t v___x_1220_; uint8_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; lean_object* v___x_1224_; 
v_bs_x27_1217_ = lean_array_uset(v_bs_1187_, v_i_1186_, v___x_1197_);
v___x_1218_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1218_, 0, v___y_1199_);
v___x_1219_ = lean_unbox(v___y_1204_);
lean_dec(v___y_1204_);
lean_ctor_set_uint8(v___x_1218_, sizeof(void*)*1, v___x_1219_);
v___x_1220_ = lean_unbox(v___y_1209_);
lean_dec(v___y_1209_);
lean_ctor_set_uint8(v___x_1218_, sizeof(void*)*1 + 1, v___x_1220_);
v___x_1221_ = lean_unbox(v___y_1214_);
lean_dec(v___y_1214_);
lean_ctor_set_uint8(v___x_1218_, sizeof(void*)*1 + 2, v___x_1221_);
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_add(v_i_1186_, v___x_1222_);
v___x_1224_ = lean_array_uset(v_bs_x27_1217_, v_i_1186_, v___x_1218_);
v_i_1186_ = v___x_1223_;
v_bs_1187_ = v___x_1224_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_1187_);
goto v___jp_1188_;
}
}
v___jp_1188_:
{
lean_object* v___x_1189_; 
v___x_1189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1189_);
lean_dec_ref(v___x_1189_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1227_, lean_object* v_i_1228_, lean_object* v_bs_1229_){
_start:
{
size_t v_sz_boxed_1230_; size_t v_i_boxed_1231_; lean_object* v_res_1232_; 
v_sz_boxed_1230_ = lean_unbox_usize(v_sz_1227_);
lean_dec(v_sz_1227_);
v_i_boxed_1231_ = lean_unbox_usize(v_i_1228_);
lean_dec(v_i_1228_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_1230_, v_i_boxed_1231_, v_bs_1229_);
v_res_1232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1232_, 0, _res.v0);
}
return v_res_1232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2(lean_object* v_x_1234_){
_start:
{
if (lean_obj_tag(v_x_1234_) == 4)
{
lean_object* v_elems_1235_; size_t v_sz_1236_; size_t v___x_1237_; 
v_elems_1235_ = lean_ctor_get(v_x_1234_, 0);
lean_inc_ref(v_elems_1235_);
lean_dec_ref_known(v_x_1234_, 1);
v_sz_1236_ = lean_array_size(v_elems_1235_);
v___x_1237_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2_spec__3(v_sz_1236_, v___x_1237_, v_elems_1235_);
}
else
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v_tag_1246_; 
v___x_1240_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_1241_ = lean_unsigned_to_nat(80u);
v___x_1242_ = l_Lean_Json_pretty(v_x_1234_, v___x_1241_);
v___x_1243_ = lean_string_append(v___x_1240_, v___x_1242_);
lean_dec_ref(v___x_1242_);
v___x_1244_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_1245_ = lean_string_append(v___x_1243_, v___x_1244_);
v_tag_1246_ = 0;
struct lean_results_1 _res = {v___x_1245_, v_tag_1246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___boxed(lean_object* v_x_1247_){
_start:
{
lean_object* v_res_1248_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2(v_x_1247_);
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
return v_res_1248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2(lean_object* v_j_1249_, lean_object* v_k_1250_){
_start:
{
lean_object* v___x_1251_; 
v___x_1251_ = l_Lean_Json_getObjValD(v_j_1249_, v_k_1250_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2(v___x_1251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2___boxed(lean_object* v_j_1254_, lean_object* v_k_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2(v_j_1254_, v_k_1255_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec_ref(v_k_1255_);
lean_dec(v_j_1254_);
return v_res_1256_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1265_ = 1;
v___x_1266_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__4));
v___x_1267_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1266_, v___x_1265_);
return v___x_1267_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1269_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_1270_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__5);
v___x_1271_ = lean_string_append(v___x_1270_, v___x_1269_);
return v___x_1271_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1274_ = 1;
v___x_1275_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__8));
v___x_1276_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1275_, v___x_1274_);
return v___x_1276_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1277_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9);
v___x_1278_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7);
v___x_1279_ = lean_string_append(v___x_1278_, v___x_1277_);
return v___x_1279_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1281_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_1282_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__10);
v___x_1283_ = lean_string_append(v___x_1282_, v___x_1281_);
return v___x_1283_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1287_ = 1;
v___x_1288_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__14));
v___x_1289_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1288_, v___x_1287_);
return v___x_1289_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1290_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__15);
v___x_1291_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7);
v___x_1292_ = lean_string_append(v___x_1291_, v___x_1290_);
return v___x_1292_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1293_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_1294_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__16);
v___x_1295_ = lean_string_append(v___x_1294_, v___x_1293_);
return v___x_1295_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1299_ = 1;
v___x_1300_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__19));
v___x_1301_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1300_, v___x_1299_);
return v___x_1301_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1302_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__20);
v___x_1303_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__7);
v___x_1304_ = lean_string_append(v___x_1303_, v___x_1302_);
return v___x_1304_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1305_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_1306_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__21);
v___x_1307_ = lean_string_append(v___x_1306_, v___x_1305_);
return v___x_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson(lean_object* v_json_1308_){
_start:
{
lean_object* v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v___x_1309_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0(v_json_1308_, v___x_1309_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___x_1312_; lean_object* v___x_1313_; uint8_t v_tag_1314_; 
v___x_1312_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__12);
v___x_1313_ = lean_string_append(v___x_1312_, v___y_1310_);
lean_dec(v___y_1310_);
v_tag_1314_ = 0;
struct lean_results_1 _res = {v___x_1313_, v_tag_1314_};
return _res;
}
else
{
lean_object* v___x_1315_; lean_object* v___y_1316_; uint8_t v___y_1317_; 
v___x_1315_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(v_json_1308_, v___x_1315_);
v___y_1316_ = _res.v0;
v___y_1317_ = _res.v1;
}
if (v___y_1317_ == 0)
{
lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v_tag_1320_; 
lean_dec(v___y_1310_);
v___x_1318_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__17);
v___x_1319_ = lean_string_append(v___x_1318_, v___y_1316_);
lean_dec(v___y_1316_);
v_tag_1320_ = 0;
struct lean_results_1 _res = {v___x_1319_, v_tag_1320_};
return _res;
}
else
{
lean_object* v___x_1321_; lean_object* v___y_1322_; uint8_t v___y_1323_; 
v___x_1321_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2(v_json_1308_, v___x_1321_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; uint8_t v_tag_1326_; 
lean_dec(v___y_1316_);
lean_dec(v___y_1310_);
v___x_1324_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__22);
v___x_1325_ = lean_string_append(v___x_1324_, v___y_1322_);
lean_dec(v___y_1322_);
v_tag_1326_ = 0;
struct lean_results_1 _res = {v___x_1325_, v_tag_1326_};
return _res;
}
else
{
lean_object* v___x_1327_; uint8_t v___x_1328_; uint8_t v_tag_1329_; 
v___x_1327_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1327_, 0, v___y_1310_);
lean_ctor_set(v___x_1327_, 1, v___y_1322_);
v___x_1328_ = lean_unbox(v___y_1316_);
lean_dec(v___y_1316_);
lean_ctor_set_uint8(v___x_1327_, sizeof(void*)*2, v___x_1328_);
v_tag_1329_ = 1;
struct lean_results_1 _res = {v___x_1327_, v_tag_1329_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___boxed(lean_object* v_json_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson(v_json_1330_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v_json_1330_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0(size_t v_sz_1334_, size_t v_i_1335_, lean_object* v_bs_1336_){
_start:
{
uint8_t v___x_1337_; 
v___x_1337_ = lean_usize_dec_lt(v_i_1335_, v_sz_1334_);
if (v___x_1337_ == 0)
{
return v_bs_1336_;
}
else
{
lean_object* v_v_1338_; lean_object* v_module_1339_; uint8_t v_isPrivate_1340_; uint8_t v_isAll_1341_; uint8_t v_isMeta_1342_; lean_object* v___x_1343_; lean_object* v_bs_x27_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; size_t v___x_1356_; size_t v___x_1357_; lean_object* v___x_1358_; 
v_v_1338_ = lean_array_uget_borrowed(v_bs_1336_, v_i_1335_);
v_module_1339_ = lean_ctor_get(v_v_1338_, 0);
lean_inc_ref(v_module_1339_);
v_isPrivate_1340_ = lean_ctor_get_uint8(v_v_1338_, sizeof(void*)*1);
v_isAll_1341_ = lean_ctor_get_uint8(v_v_1338_, sizeof(void*)*1 + 1);
v_isMeta_1342_ = lean_ctor_get_uint8(v_v_1338_, sizeof(void*)*1 + 2);
v___x_1343_ = lean_unsigned_to_nat(0u);
v_bs_x27_1344_ = lean_array_uset(v_bs_1336_, v_i_1335_, v___x_1343_);
v___x_1345_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1345_, 0, v_module_1339_);
v___x_1346_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1346_, 0, v_isPrivate_1340_);
v___x_1347_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1347_, 0, v_isAll_1341_);
v___x_1348_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1348_, 0, v_isMeta_1342_);
v___x_1349_ = lean_unsigned_to_nat(4u);
v___x_1350_ = lean_mk_empty_array_with_capacity(v___x_1349_);
v___x_1351_ = lean_array_push(v___x_1350_, v___x_1345_);
v___x_1352_ = lean_array_push(v___x_1351_, v___x_1346_);
v___x_1353_ = lean_array_push(v___x_1352_, v___x_1347_);
v___x_1354_ = lean_array_push(v___x_1353_, v___x_1348_);
v___x_1355_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
v___x_1356_ = ((size_t)1ULL);
v___x_1357_ = lean_usize_add(v_i_1335_, v___x_1356_);
v___x_1358_ = lean_array_uset(v_bs_x27_1344_, v_i_1335_, v___x_1355_);
v_i_1335_ = v___x_1357_;
v_bs_1336_ = v___x_1358_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1360_, lean_object* v_i_1361_, lean_object* v_bs_1362_){
_start:
{
size_t v_sz_boxed_1363_; size_t v_i_boxed_1364_; lean_object* v_res_1365_; 
v_sz_boxed_1363_ = lean_unbox_usize(v_sz_1360_);
lean_dec(v_sz_1360_);
v_i_boxed_1364_ = lean_unbox_usize(v_i_1361_);
lean_dec(v_i_1361_);
v_res_1365_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0(v_sz_boxed_1363_, v_i_boxed_1364_, v_bs_1362_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0(lean_object* v_a_1366_){
_start:
{
size_t v_sz_1367_; size_t v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v_sz_1367_ = lean_array_size(v_a_1366_);
v___x_1368_ = ((size_t)0ULL);
v___x_1369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0_spec__0(v_sz_1367_, v___x_1368_, v_a_1366_);
v___x_1370_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(lean_object* v_a_1371_, lean_object* v_a_1372_){
_start:
{
if (!lean_is_scalar(v_a_1371_))
{
lean_object* v_head_1374_; lean_object* v_tail_1375_; lean_object* v___x_1376_; 
v_head_1374_ = lean_ctor_get(v_a_1371_, 0);
lean_inc(v_head_1374_);
v_tail_1375_ = lean_ctor_get(v_a_1371_, 1);
lean_inc(v_tail_1375_);
lean_dec_ref_known(v_a_1371_, 2);
v___x_1376_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1372_, v_head_1374_);
v_a_1371_ = v_tail_1375_;
v_a_1372_ = v___x_1376_;
goto _start;
}
else
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_array_to_list(v_a_1372_);
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson(lean_object* v_x_1380_){
_start:
{
lean_object* v_version_1381_; uint8_t v_isSetupFailure_1382_; lean_object* v_directImports_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v_version_1381_ = lean_ctor_get(v_x_1380_, 0);
lean_inc(v_version_1381_);
v_isSetupFailure_1382_ = lean_ctor_get_uint8(v_x_1380_, sizeof(void*)*2);
v_directImports_1383_ = lean_ctor_get(v_x_1380_, 1);
lean_inc_ref(v_directImports_1383_);
lean_dec_ref(v_x_1380_);
v___x_1384_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0));
v___x_1385_ = l_Lean_JsonNumber_fromNat(v_version_1381_);
v___x_1386_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
v___x_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1384_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
v___x_1388_ = lean_box(0);
v___x_1389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1387_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__13));
v___x_1391_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1391_, 0, v_isSetupFailure_1382_);
v___x_1392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1390_);
lean_ctor_set(v___x_1392_, 1, v___x_1391_);
v___x_1393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___x_1388_);
v___x_1394_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__18));
v___x_1395_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__0(v_directImports_1383_);
v___x_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1394_);
lean_ctor_set(v___x_1396_, 1, v___x_1395_);
v___x_1397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1396_);
lean_ctor_set(v___x_1397_, 1, v___x_1388_);
v___x_1398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1397_);
lean_ctor_set(v___x_1398_, 1, v___x_1388_);
v___x_1399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1393_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v___x_1400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1389_);
lean_ctor_set(v___x_1400_, 1, v___x_1399_);
v___x_1401_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_1402_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_1400_, v___x_1401_);
v___x_1403_ = l_Lean_Json_mkObj(v___x_1402_);
lean_dec(v___x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(lean_object* v_k_1406_, lean_object* v_v_1407_, lean_object* v_t_1408_){
_start:
{
if (!lean_is_scalar(v_t_1408_))
{
lean_object* v_size_1409_; lean_object* v_k_1410_; lean_object* v_v_1411_; lean_object* v_l_1412_; lean_object* v_r_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1675_; 
v_size_1409_ = lean_ctor_get(v_t_1408_, 0);
v_k_1410_ = lean_ctor_get(v_t_1408_, 1);
v_v_1411_ = lean_ctor_get(v_t_1408_, 2);
v_l_1412_ = lean_ctor_get(v_t_1408_, 3);
v_r_1413_ = lean_ctor_get(v_t_1408_, 4);
v_isSharedCheck_1675_ = !lean_is_exclusive(v_t_1408_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1415_ = v_t_1408_;
v_isShared_1416_ = v_isSharedCheck_1675_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_r_1413_);
lean_inc(v_l_1412_);
lean_inc(v_v_1411_);
lean_inc(v_k_1410_);
lean_inc(v_size_1409_);
lean_dec(v_t_1408_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1675_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
uint8_t v___x_1417_; 
v___x_1417_ = lean_string_compare(v_k_1406_, v_k_1410_);
switch(v___x_1417_)
{
case 0:
{
lean_object* v_impl_1418_; lean_object* v___x_1419_; 
lean_dec(v_size_1409_);
v_impl_1418_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(v_k_1406_, v_v_1407_, v_l_1412_);
v___x_1419_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1413_))
{
lean_object* v_size_1420_; lean_object* v_size_1421_; lean_object* v_k_1422_; lean_object* v_v_1423_; lean_object* v_l_1424_; lean_object* v_r_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v_size_1420_ = lean_ctor_get(v_r_1413_, 0);
v_size_1421_ = lean_ctor_get(v_impl_1418_, 0);
v_k_1422_ = lean_ctor_get(v_impl_1418_, 1);
v_v_1423_ = lean_ctor_get(v_impl_1418_, 2);
v_l_1424_ = lean_ctor_get(v_impl_1418_, 3);
v_r_1425_ = lean_ctor_get(v_impl_1418_, 4);
lean_inc(v_r_1425_);
v___x_1426_ = lean_unsigned_to_nat(3u);
v___x_1427_ = lean_nat_mul(v___x_1426_, v_size_1420_);
v___x_1428_ = lean_nat_dec_lt(v___x_1427_, v_size_1421_);
lean_dec(v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
lean_dec(v_r_1425_);
v___x_1429_ = lean_nat_add(v___x_1419_, v_size_1421_);
v___x_1430_ = lean_nat_add(v___x_1429_, v_size_1420_);
lean_dec(v___x_1429_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 3, v_impl_1418_);
lean_ctor_set(v___x_1415_, 0, v___x_1430_);
v___x_1432_ = v___x_1415_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1433_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1433_, 3, v_impl_1418_);
lean_ctor_set(v_reuseFailAlloc_1433_, 4, v_r_1413_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
else
{
lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1490_; 
lean_inc(v_l_1424_);
lean_inc(v_v_1423_);
lean_inc(v_k_1422_);
lean_inc(v_size_1421_);
v_isSharedCheck_1490_ = !lean_is_exclusive(v_impl_1418_);
if (v_isSharedCheck_1490_ == 0)
{
lean_object* v_unused_1491_; lean_object* v_unused_1492_; lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1491_ = lean_ctor_get(v_impl_1418_, 4);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v_impl_1418_, 3);
lean_dec(v_unused_1492_);
v_unused_1493_ = lean_ctor_get(v_impl_1418_, 2);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_impl_1418_, 1);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_impl_1418_, 0);
lean_dec(v_unused_1495_);
v___x_1435_ = v_impl_1418_;
v_isShared_1436_ = v_isSharedCheck_1490_;
goto v_resetjp_1434_;
}
else
{
lean_dec(v_impl_1418_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1490_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v_size_1437_; lean_object* v_size_1438_; lean_object* v_k_1439_; lean_object* v_v_1440_; lean_object* v_l_1441_; lean_object* v_r_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; 
v_size_1437_ = lean_ctor_get(v_l_1424_, 0);
v_size_1438_ = lean_ctor_get(v_r_1425_, 0);
v_k_1439_ = lean_ctor_get(v_r_1425_, 1);
v_v_1440_ = lean_ctor_get(v_r_1425_, 2);
v_l_1441_ = lean_ctor_get(v_r_1425_, 3);
v_r_1442_ = lean_ctor_get(v_r_1425_, 4);
v___x_1443_ = lean_unsigned_to_nat(2u);
v___x_1444_ = lean_nat_mul(v___x_1443_, v_size_1437_);
v___x_1445_ = lean_nat_dec_lt(v_size_1438_, v___x_1444_);
lean_dec(v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1474_; 
lean_inc(v_r_1442_);
lean_inc(v_l_1441_);
lean_inc(v_v_1440_);
lean_inc(v_k_1439_);
v_isSharedCheck_1474_ = !lean_is_exclusive(v_r_1425_);
if (v_isSharedCheck_1474_ == 0)
{
lean_object* v_unused_1475_; lean_object* v_unused_1476_; lean_object* v_unused_1477_; lean_object* v_unused_1478_; lean_object* v_unused_1479_; 
v_unused_1475_ = lean_ctor_get(v_r_1425_, 4);
lean_dec(v_unused_1475_);
v_unused_1476_ = lean_ctor_get(v_r_1425_, 3);
lean_dec(v_unused_1476_);
v_unused_1477_ = lean_ctor_get(v_r_1425_, 2);
lean_dec(v_unused_1477_);
v_unused_1478_ = lean_ctor_get(v_r_1425_, 1);
lean_dec(v_unused_1478_);
v_unused_1479_ = lean_ctor_get(v_r_1425_, 0);
lean_dec(v_unused_1479_);
v___x_1447_ = v_r_1425_;
v_isShared_1448_ = v_isSharedCheck_1474_;
goto v_resetjp_1446_;
}
else
{
lean_dec(v_r_1425_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1474_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___x_1462_; lean_object* v___y_1464_; 
v___x_1449_ = lean_nat_add(v___x_1419_, v_size_1421_);
lean_dec(v_size_1421_);
v___x_1450_ = lean_nat_add(v___x_1449_, v_size_1420_);
lean_dec(v___x_1449_);
v___x_1462_ = lean_nat_add(v___x_1419_, v_size_1437_);
if (!lean_is_scalar(v_l_1441_))
{
lean_object* v_size_1472_; 
v_size_1472_ = lean_ctor_get(v_l_1441_, 0);
lean_inc(v_size_1472_);
v___y_1464_ = v_size_1472_;
goto v___jp_1463_;
}
else
{
lean_object* v___x_1473_; 
v___x_1473_ = lean_unsigned_to_nat(0u);
v___y_1464_ = v___x_1473_;
goto v___jp_1463_;
}
v___jp_1451_:
{
lean_object* v___x_1455_; lean_object* v___x_1457_; 
v___x_1455_ = lean_nat_add(v___y_1453_, v___y_1454_);
lean_dec(v___y_1454_);
lean_dec(v___y_1453_);
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 4, v_r_1413_);
lean_ctor_set(v___x_1447_, 3, v_r_1442_);
lean_ctor_set(v___x_1447_, 2, v_v_1411_);
lean_ctor_set(v___x_1447_, 1, v_k_1410_);
lean_ctor_set(v___x_1447_, 0, v___x_1455_);
v___x_1457_ = v___x_1447_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1455_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v_r_1442_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v_r_1413_);
v___x_1457_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1459_; 
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 4, v___x_1457_);
lean_ctor_set(v___x_1435_, 3, v___y_1452_);
lean_ctor_set(v___x_1435_, 2, v_v_1440_);
lean_ctor_set(v___x_1435_, 1, v_k_1439_);
lean_ctor_set(v___x_1435_, 0, v___x_1450_);
v___x_1459_ = v___x_1435_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_k_1439_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v_v_1440_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v___y_1452_);
lean_ctor_set(v_reuseFailAlloc_1460_, 4, v___x_1457_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
v___jp_1463_:
{
lean_object* v___x_1465_; lean_object* v___x_1467_; 
v___x_1465_ = lean_nat_add(v___x_1462_, v___y_1464_);
lean_dec(v___y_1464_);
lean_dec(v___x_1462_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_l_1441_);
lean_ctor_set(v___x_1415_, 3, v_l_1424_);
lean_ctor_set(v___x_1415_, 2, v_v_1423_);
lean_ctor_set(v___x_1415_, 1, v_k_1422_);
lean_ctor_set(v___x_1415_, 0, v___x_1465_);
v___x_1467_ = v___x_1415_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1465_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_k_1422_);
lean_ctor_set(v_reuseFailAlloc_1471_, 2, v_v_1423_);
lean_ctor_set(v_reuseFailAlloc_1471_, 3, v_l_1424_);
lean_ctor_set(v_reuseFailAlloc_1471_, 4, v_l_1441_);
v___x_1467_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_nat_add(v___x_1419_, v_size_1420_);
if (!lean_is_scalar(v_r_1442_))
{
lean_object* v_size_1469_; 
v_size_1469_ = lean_ctor_get(v_r_1442_, 0);
lean_inc(v_size_1469_);
v___y_1452_ = v___x_1467_;
v___y_1453_ = v___x_1468_;
v___y_1454_ = v_size_1469_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_unsigned_to_nat(0u);
v___y_1452_ = v___x_1467_;
v___y_1453_ = v___x_1468_;
v___y_1454_ = v___x_1470_;
goto v___jp_1451_;
}
}
}
}
}
else
{
lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; 
v___x_1480_ = lean_nat_add(v___x_1419_, v_size_1421_);
lean_dec(v_size_1421_);
v___x_1481_ = lean_nat_add(v___x_1480_, v_size_1420_);
lean_dec(v___x_1480_);
v___x_1482_ = lean_nat_add(v___x_1419_, v_size_1420_);
v___x_1483_ = lean_nat_add(v___x_1482_, v_size_1438_);
lean_dec(v___x_1482_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 4, v_r_1413_);
lean_ctor_set(v___x_1435_, 3, v_r_1425_);
lean_ctor_set(v___x_1435_, 2, v_v_1411_);
lean_ctor_set(v___x_1435_, 1, v_k_1410_);
lean_ctor_set(v___x_1435_, 0, v___x_1483_);
v___x_1485_ = v___x_1435_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1489_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1489_, 3, v_r_1425_);
lean_ctor_set(v_reuseFailAlloc_1489_, 4, v_r_1413_);
v___x_1485_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1487_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v___x_1485_);
lean_ctor_set(v___x_1415_, 3, v_l_1424_);
lean_ctor_set(v___x_1415_, 2, v_v_1423_);
lean_ctor_set(v___x_1415_, 1, v_k_1422_);
lean_ctor_set(v___x_1415_, 0, v___x_1481_);
v___x_1487_ = v___x_1415_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_k_1422_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_v_1423_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_l_1424_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
}
else
{
lean_object* v_l_1496_; 
v_l_1496_ = lean_ctor_get(v_impl_1418_, 3);
if (!lean_is_scalar(v_l_1496_))
{
lean_object* v_r_1497_; lean_object* v_k_1498_; lean_object* v_v_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1510_; 
lean_inc_ref(v_l_1496_);
v_r_1497_ = lean_ctor_get(v_impl_1418_, 4);
v_k_1498_ = lean_ctor_get(v_impl_1418_, 1);
v_v_1499_ = lean_ctor_get(v_impl_1418_, 2);
v_isSharedCheck_1510_ = !lean_is_exclusive(v_impl_1418_);
if (v_isSharedCheck_1510_ == 0)
{
lean_object* v_unused_1511_; lean_object* v_unused_1512_; 
v_unused_1511_ = lean_ctor_get(v_impl_1418_, 3);
lean_dec(v_unused_1511_);
v_unused_1512_ = lean_ctor_get(v_impl_1418_, 0);
lean_dec(v_unused_1512_);
v___x_1501_ = v_impl_1418_;
v_isShared_1502_ = v_isSharedCheck_1510_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_r_1497_);
lean_inc(v_v_1499_);
lean_inc(v_k_1498_);
lean_dec(v_impl_1418_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1510_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1503_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1497_);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 3, v_r_1497_);
lean_ctor_set(v___x_1501_, 2, v_v_1411_);
lean_ctor_set(v___x_1501_, 1, v_k_1410_);
lean_ctor_set(v___x_1501_, 0, v___x_1419_);
v___x_1505_ = v___x_1501_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_r_1497_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v_r_1497_);
v___x_1505_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1507_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v___x_1505_);
lean_ctor_set(v___x_1415_, 3, v_l_1496_);
lean_ctor_set(v___x_1415_, 2, v_v_1499_);
lean_ctor_set(v___x_1415_, 1, v_k_1498_);
lean_ctor_set(v___x_1415_, 0, v___x_1503_);
v___x_1507_ = v___x_1415_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_k_1498_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_v_1499_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v_l_1496_);
lean_ctor_set(v_reuseFailAlloc_1508_, 4, v___x_1505_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
return v___x_1507_;
}
}
}
}
else
{
lean_object* v_r_1513_; 
v_r_1513_ = lean_ctor_get(v_impl_1418_, 4);
lean_inc(v_r_1513_);
if (!lean_is_scalar(v_r_1513_))
{
lean_object* v_k_1514_; lean_object* v_v_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1538_; 
lean_inc(v_l_1496_);
v_k_1514_ = lean_ctor_get(v_impl_1418_, 1);
v_v_1515_ = lean_ctor_get(v_impl_1418_, 2);
v_isSharedCheck_1538_ = !lean_is_exclusive(v_impl_1418_);
if (v_isSharedCheck_1538_ == 0)
{
lean_object* v_unused_1539_; lean_object* v_unused_1540_; lean_object* v_unused_1541_; 
v_unused_1539_ = lean_ctor_get(v_impl_1418_, 4);
lean_dec(v_unused_1539_);
v_unused_1540_ = lean_ctor_get(v_impl_1418_, 3);
lean_dec(v_unused_1540_);
v_unused_1541_ = lean_ctor_get(v_impl_1418_, 0);
lean_dec(v_unused_1541_);
v___x_1517_ = v_impl_1418_;
v_isShared_1518_ = v_isSharedCheck_1538_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_v_1515_);
lean_inc(v_k_1514_);
lean_dec(v_impl_1418_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1538_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v_k_1519_; lean_object* v_v_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1534_; 
v_k_1519_ = lean_ctor_get(v_r_1513_, 1);
v_v_1520_ = lean_ctor_get(v_r_1513_, 2);
v_isSharedCheck_1534_ = !lean_is_exclusive(v_r_1513_);
if (v_isSharedCheck_1534_ == 0)
{
lean_object* v_unused_1535_; lean_object* v_unused_1536_; lean_object* v_unused_1537_; 
v_unused_1535_ = lean_ctor_get(v_r_1513_, 4);
lean_dec(v_unused_1535_);
v_unused_1536_ = lean_ctor_get(v_r_1513_, 3);
lean_dec(v_unused_1536_);
v_unused_1537_ = lean_ctor_get(v_r_1513_, 0);
lean_dec(v_unused_1537_);
v___x_1522_ = v_r_1513_;
v_isShared_1523_ = v_isSharedCheck_1534_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_v_1520_);
lean_inc(v_k_1519_);
lean_dec(v_r_1513_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1534_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; lean_object* v___x_1526_; 
v___x_1524_ = lean_unsigned_to_nat(3u);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 4, v_l_1496_);
lean_ctor_set(v___x_1522_, 3, v_l_1496_);
lean_ctor_set(v___x_1522_, 2, v_v_1515_);
lean_ctor_set(v___x_1522_, 1, v_k_1514_);
lean_ctor_set(v___x_1522_, 0, v___x_1419_);
v___x_1526_ = v___x_1522_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1533_, 3, v_l_1496_);
lean_ctor_set(v_reuseFailAlloc_1533_, 4, v_l_1496_);
v___x_1526_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_l_1496_);
lean_ctor_set(v___x_1517_, 2, v_v_1411_);
lean_ctor_set(v___x_1517_, 1, v_k_1410_);
lean_ctor_set(v___x_1517_, 0, v___x_1419_);
v___x_1528_ = v___x_1517_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1532_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1532_, 3, v_l_1496_);
lean_ctor_set(v_reuseFailAlloc_1532_, 4, v_l_1496_);
v___x_1528_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1530_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v___x_1528_);
lean_ctor_set(v___x_1415_, 3, v___x_1526_);
lean_ctor_set(v___x_1415_, 2, v_v_1520_);
lean_ctor_set(v___x_1415_, 1, v_k_1519_);
lean_ctor_set(v___x_1415_, 0, v___x_1524_);
v___x_1530_ = v___x_1415_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_k_1519_);
lean_ctor_set(v_reuseFailAlloc_1531_, 2, v_v_1520_);
lean_ctor_set(v_reuseFailAlloc_1531_, 3, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1531_, 4, v___x_1528_);
v___x_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
return v___x_1530_;
}
}
}
}
}
}
else
{
lean_object* v___x_1542_; lean_object* v___x_1544_; 
v___x_1542_ = lean_unsigned_to_nat(2u);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_r_1513_);
lean_ctor_set(v___x_1415_, 3, v_impl_1418_);
lean_ctor_set(v___x_1415_, 0, v___x_1542_);
v___x_1544_ = v___x_1415_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1545_, 3, v_impl_1418_);
lean_ctor_set(v_reuseFailAlloc_1545_, 4, v_r_1513_);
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
case 1:
{
lean_object* v___x_1547_; 
lean_dec(v_v_1411_);
lean_dec(v_k_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 2, v_v_1407_);
lean_ctor_set(v___x_1415_, 1, v_k_1406_);
v___x_1547_ = v___x_1415_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v_size_1409_);
lean_ctor_set(v_reuseFailAlloc_1548_, 1, v_k_1406_);
lean_ctor_set(v_reuseFailAlloc_1548_, 2, v_v_1407_);
lean_ctor_set(v_reuseFailAlloc_1548_, 3, v_l_1412_);
lean_ctor_set(v_reuseFailAlloc_1548_, 4, v_r_1413_);
v___x_1547_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
return v___x_1547_;
}
}
case 2:
{
lean_object* v_impl_1549_; lean_object* v___x_1550_; 
lean_dec(v_size_1409_);
v_impl_1549_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(v_k_1406_, v_v_1407_, v_r_1413_);
v___x_1550_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1412_))
{
lean_object* v_size_1551_; lean_object* v_size_1552_; lean_object* v_k_1553_; lean_object* v_v_1554_; lean_object* v_l_1555_; lean_object* v_r_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v_size_1551_ = lean_ctor_get(v_l_1412_, 0);
v_size_1552_ = lean_ctor_get(v_impl_1549_, 0);
v_k_1553_ = lean_ctor_get(v_impl_1549_, 1);
v_v_1554_ = lean_ctor_get(v_impl_1549_, 2);
v_l_1555_ = lean_ctor_get(v_impl_1549_, 3);
lean_inc(v_l_1555_);
v_r_1556_ = lean_ctor_get(v_impl_1549_, 4);
v___x_1557_ = lean_unsigned_to_nat(3u);
v___x_1558_ = lean_nat_mul(v___x_1557_, v_size_1551_);
v___x_1559_ = lean_nat_dec_lt(v___x_1558_, v_size_1552_);
lean_dec(v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1563_; 
lean_dec(v_l_1555_);
v___x_1560_ = lean_nat_add(v___x_1550_, v_size_1551_);
v___x_1561_ = lean_nat_add(v___x_1560_, v_size_1552_);
lean_dec(v___x_1560_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_impl_1549_);
lean_ctor_set(v___x_1415_, 0, v___x_1561_);
v___x_1563_ = v___x_1415_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v___x_1561_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1564_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1564_, 3, v_l_1412_);
lean_ctor_set(v_reuseFailAlloc_1564_, 4, v_impl_1549_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
else
{
lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1619_; 
lean_inc(v_r_1556_);
lean_inc(v_v_1554_);
lean_inc(v_k_1553_);
lean_inc(v_size_1552_);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_impl_1549_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; lean_object* v_unused_1621_; lean_object* v_unused_1622_; lean_object* v_unused_1623_; lean_object* v_unused_1624_; 
v_unused_1620_ = lean_ctor_get(v_impl_1549_, 4);
lean_dec(v_unused_1620_);
v_unused_1621_ = lean_ctor_get(v_impl_1549_, 3);
lean_dec(v_unused_1621_);
v_unused_1622_ = lean_ctor_get(v_impl_1549_, 2);
lean_dec(v_unused_1622_);
v_unused_1623_ = lean_ctor_get(v_impl_1549_, 1);
lean_dec(v_unused_1623_);
v_unused_1624_ = lean_ctor_get(v_impl_1549_, 0);
lean_dec(v_unused_1624_);
v___x_1566_ = v_impl_1549_;
v_isShared_1567_ = v_isSharedCheck_1619_;
goto v_resetjp_1565_;
}
else
{
lean_dec(v_impl_1549_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1619_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v_size_1568_; lean_object* v_k_1569_; lean_object* v_v_1570_; lean_object* v_l_1571_; lean_object* v_r_1572_; lean_object* v_size_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v_size_1568_ = lean_ctor_get(v_l_1555_, 0);
v_k_1569_ = lean_ctor_get(v_l_1555_, 1);
v_v_1570_ = lean_ctor_get(v_l_1555_, 2);
v_l_1571_ = lean_ctor_get(v_l_1555_, 3);
v_r_1572_ = lean_ctor_get(v_l_1555_, 4);
v_size_1573_ = lean_ctor_get(v_r_1556_, 0);
v___x_1574_ = lean_unsigned_to_nat(2u);
v___x_1575_ = lean_nat_mul(v___x_1574_, v_size_1573_);
v___x_1576_ = lean_nat_dec_lt(v_size_1568_, v___x_1575_);
lean_dec(v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1604_; 
lean_inc(v_r_1572_);
lean_inc(v_l_1571_);
lean_inc(v_v_1570_);
lean_inc(v_k_1569_);
v_isSharedCheck_1604_ = !lean_is_exclusive(v_l_1555_);
if (v_isSharedCheck_1604_ == 0)
{
lean_object* v_unused_1605_; lean_object* v_unused_1606_; lean_object* v_unused_1607_; lean_object* v_unused_1608_; lean_object* v_unused_1609_; 
v_unused_1605_ = lean_ctor_get(v_l_1555_, 4);
lean_dec(v_unused_1605_);
v_unused_1606_ = lean_ctor_get(v_l_1555_, 3);
lean_dec(v_unused_1606_);
v_unused_1607_ = lean_ctor_get(v_l_1555_, 2);
lean_dec(v_unused_1607_);
v_unused_1608_ = lean_ctor_get(v_l_1555_, 1);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_l_1555_, 0);
lean_dec(v_unused_1609_);
v___x_1578_ = v_l_1555_;
v_isShared_1579_ = v_isSharedCheck_1604_;
goto v_resetjp_1577_;
}
else
{
lean_dec(v_l_1555_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1604_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1594_; 
v___x_1580_ = lean_nat_add(v___x_1550_, v_size_1551_);
v___x_1581_ = lean_nat_add(v___x_1580_, v_size_1552_);
lean_dec(v_size_1552_);
if (!lean_is_scalar(v_l_1571_))
{
lean_object* v_size_1602_; 
v_size_1602_ = lean_ctor_get(v_l_1571_, 0);
lean_inc(v_size_1602_);
v___y_1594_ = v_size_1602_;
goto v___jp_1593_;
}
else
{
lean_object* v___x_1603_; 
v___x_1603_ = lean_unsigned_to_nat(0u);
v___y_1594_ = v___x_1603_;
goto v___jp_1593_;
}
v___jp_1582_:
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1586_ = lean_nat_add(v___y_1583_, v___y_1585_);
lean_dec(v___y_1585_);
lean_dec(v___y_1583_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 4, v_r_1556_);
lean_ctor_set(v___x_1578_, 3, v_r_1572_);
lean_ctor_set(v___x_1578_, 2, v_v_1554_);
lean_ctor_set(v___x_1578_, 1, v_k_1553_);
lean_ctor_set(v___x_1578_, 0, v___x_1586_);
v___x_1588_ = v___x_1578_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_k_1553_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_v_1554_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v_r_1572_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v_r_1556_);
v___x_1588_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
lean_object* v___x_1590_; 
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 4, v___x_1588_);
lean_ctor_set(v___x_1566_, 3, v___y_1584_);
lean_ctor_set(v___x_1566_, 2, v_v_1570_);
lean_ctor_set(v___x_1566_, 1, v_k_1569_);
lean_ctor_set(v___x_1566_, 0, v___x_1581_);
v___x_1590_ = v___x_1566_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_k_1569_);
lean_ctor_set(v_reuseFailAlloc_1591_, 2, v_v_1570_);
lean_ctor_set(v_reuseFailAlloc_1591_, 3, v___y_1584_);
lean_ctor_set(v_reuseFailAlloc_1591_, 4, v___x_1588_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
}
v___jp_1593_:
{
lean_object* v___x_1595_; lean_object* v___x_1597_; 
v___x_1595_ = lean_nat_add(v___x_1580_, v___y_1594_);
lean_dec(v___y_1594_);
lean_dec(v___x_1580_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_l_1571_);
lean_ctor_set(v___x_1415_, 0, v___x_1595_);
v___x_1597_ = v___x_1415_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v___x_1595_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1601_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1601_, 3, v_l_1412_);
lean_ctor_set(v_reuseFailAlloc_1601_, 4, v_l_1571_);
v___x_1597_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_nat_add(v___x_1550_, v_size_1573_);
if (!lean_is_scalar(v_r_1572_))
{
lean_object* v_size_1599_; 
v_size_1599_ = lean_ctor_get(v_r_1572_, 0);
lean_inc(v_size_1599_);
v___y_1583_ = v___x_1598_;
v___y_1584_ = v___x_1597_;
v___y_1585_ = v_size_1599_;
goto v___jp_1582_;
}
else
{
lean_object* v___x_1600_; 
v___x_1600_ = lean_unsigned_to_nat(0u);
v___y_1583_ = v___x_1598_;
v___y_1584_ = v___x_1597_;
v___y_1585_ = v___x_1600_;
goto v___jp_1582_;
}
}
}
}
}
else
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1614_; 
v___x_1610_ = lean_nat_add(v___x_1550_, v_size_1551_);
v___x_1611_ = lean_nat_add(v___x_1610_, v_size_1552_);
lean_dec(v_size_1552_);
v___x_1612_ = lean_nat_add(v___x_1610_, v_size_1568_);
lean_dec(v___x_1610_);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 4, v_l_1555_);
lean_ctor_set(v___x_1566_, 3, v_l_1412_);
lean_ctor_set(v___x_1566_, 2, v_v_1411_);
lean_ctor_set(v___x_1566_, 1, v_k_1410_);
lean_ctor_set(v___x_1566_, 0, v___x_1612_);
v___x_1614_ = v___x_1566_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1612_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1618_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1618_, 3, v_l_1412_);
lean_ctor_set(v_reuseFailAlloc_1618_, 4, v_l_1555_);
v___x_1614_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
lean_object* v___x_1616_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_r_1556_);
lean_ctor_set(v___x_1415_, 3, v___x_1614_);
lean_ctor_set(v___x_1415_, 2, v_v_1554_);
lean_ctor_set(v___x_1415_, 1, v_k_1553_);
lean_ctor_set(v___x_1415_, 0, v___x_1611_);
v___x_1616_ = v___x_1415_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_k_1553_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_v_1554_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_r_1556_);
v___x_1616_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
return v___x_1616_;
}
}
}
}
}
}
else
{
lean_object* v_l_1625_; 
v_l_1625_ = lean_ctor_get(v_impl_1549_, 3);
lean_inc(v_l_1625_);
if (!lean_is_scalar(v_l_1625_))
{
lean_object* v_r_1626_; lean_object* v_k_1627_; lean_object* v_v_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1651_; 
v_r_1626_ = lean_ctor_get(v_impl_1549_, 4);
v_k_1627_ = lean_ctor_get(v_impl_1549_, 1);
v_v_1628_ = lean_ctor_get(v_impl_1549_, 2);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_impl_1549_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; lean_object* v_unused_1653_; 
v_unused_1652_ = lean_ctor_get(v_impl_1549_, 3);
lean_dec(v_unused_1652_);
v_unused_1653_ = lean_ctor_get(v_impl_1549_, 0);
lean_dec(v_unused_1653_);
v___x_1630_ = v_impl_1549_;
v_isShared_1631_ = v_isSharedCheck_1651_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_r_1626_);
lean_inc(v_v_1628_);
lean_inc(v_k_1627_);
lean_dec(v_impl_1549_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1651_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v_k_1632_; lean_object* v_v_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1647_; 
v_k_1632_ = lean_ctor_get(v_l_1625_, 1);
v_v_1633_ = lean_ctor_get(v_l_1625_, 2);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_l_1625_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; lean_object* v_unused_1649_; lean_object* v_unused_1650_; 
v_unused_1648_ = lean_ctor_get(v_l_1625_, 4);
lean_dec(v_unused_1648_);
v_unused_1649_ = lean_ctor_get(v_l_1625_, 3);
lean_dec(v_unused_1649_);
v_unused_1650_ = lean_ctor_get(v_l_1625_, 0);
lean_dec(v_unused_1650_);
v___x_1635_ = v_l_1625_;
v_isShared_1636_ = v_isSharedCheck_1647_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_v_1633_);
lean_inc(v_k_1632_);
lean_dec(v_l_1625_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1647_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1637_; lean_object* v___x_1639_; 
v___x_1637_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1626_, 2);
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 4, v_r_1626_);
lean_ctor_set(v___x_1635_, 3, v_r_1626_);
lean_ctor_set(v___x_1635_, 2, v_v_1411_);
lean_ctor_set(v___x_1635_, 1, v_k_1410_);
lean_ctor_set(v___x_1635_, 0, v___x_1550_);
v___x_1639_ = v___x_1635_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v_r_1626_);
lean_ctor_set(v_reuseFailAlloc_1646_, 4, v_r_1626_);
v___x_1639_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
lean_object* v___x_1641_; 
lean_inc(v_r_1626_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 3, v_r_1626_);
lean_ctor_set(v___x_1630_, 0, v___x_1550_);
v___x_1641_ = v___x_1630_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1645_, 1, v_k_1627_);
lean_ctor_set(v_reuseFailAlloc_1645_, 2, v_v_1628_);
lean_ctor_set(v_reuseFailAlloc_1645_, 3, v_r_1626_);
lean_ctor_set(v_reuseFailAlloc_1645_, 4, v_r_1626_);
v___x_1641_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
lean_object* v___x_1643_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v___x_1641_);
lean_ctor_set(v___x_1415_, 3, v___x_1639_);
lean_ctor_set(v___x_1415_, 2, v_v_1633_);
lean_ctor_set(v___x_1415_, 1, v_k_1632_);
lean_ctor_set(v___x_1415_, 0, v___x_1637_);
v___x_1643_ = v___x_1415_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1637_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_k_1632_);
lean_ctor_set(v_reuseFailAlloc_1644_, 2, v_v_1633_);
lean_ctor_set(v_reuseFailAlloc_1644_, 3, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1644_, 4, v___x_1641_);
v___x_1643_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
return v___x_1643_;
}
}
}
}
}
}
else
{
lean_object* v_r_1654_; 
v_r_1654_ = lean_ctor_get(v_impl_1549_, 4);
lean_inc(v_r_1654_);
if (!lean_is_scalar(v_r_1654_))
{
lean_object* v_k_1655_; lean_object* v_v_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1667_; 
v_k_1655_ = lean_ctor_get(v_impl_1549_, 1);
v_v_1656_ = lean_ctor_get(v_impl_1549_, 2);
v_isSharedCheck_1667_ = !lean_is_exclusive(v_impl_1549_);
if (v_isSharedCheck_1667_ == 0)
{
lean_object* v_unused_1668_; lean_object* v_unused_1669_; lean_object* v_unused_1670_; 
v_unused_1668_ = lean_ctor_get(v_impl_1549_, 4);
lean_dec(v_unused_1668_);
v_unused_1669_ = lean_ctor_get(v_impl_1549_, 3);
lean_dec(v_unused_1669_);
v_unused_1670_ = lean_ctor_get(v_impl_1549_, 0);
lean_dec(v_unused_1670_);
v___x_1658_ = v_impl_1549_;
v_isShared_1659_ = v_isSharedCheck_1667_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_v_1656_);
lean_inc(v_k_1655_);
lean_dec(v_impl_1549_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1667_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = lean_unsigned_to_nat(3u);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 4, v_l_1625_);
lean_ctor_set(v___x_1658_, 2, v_v_1411_);
lean_ctor_set(v___x_1658_, 1, v_k_1410_);
lean_ctor_set(v___x_1658_, 0, v___x_1550_);
v___x_1662_ = v___x_1658_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1666_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1666_, 3, v_l_1625_);
lean_ctor_set(v_reuseFailAlloc_1666_, 4, v_l_1625_);
v___x_1662_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
lean_object* v___x_1664_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_r_1654_);
lean_ctor_set(v___x_1415_, 3, v___x_1662_);
lean_ctor_set(v___x_1415_, 2, v_v_1656_);
lean_ctor_set(v___x_1415_, 1, v_k_1655_);
lean_ctor_set(v___x_1415_, 0, v___x_1660_);
v___x_1664_ = v___x_1415_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1660_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v_k_1655_);
lean_ctor_set(v_reuseFailAlloc_1665_, 2, v_v_1656_);
lean_ctor_set(v_reuseFailAlloc_1665_, 3, v___x_1662_);
lean_ctor_set(v_reuseFailAlloc_1665_, 4, v_r_1654_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
}
}
else
{
lean_object* v___x_1671_; lean_object* v___x_1673_; 
v___x_1671_ = lean_unsigned_to_nat(2u);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 4, v_impl_1549_);
lean_ctor_set(v___x_1415_, 3, v_r_1654_);
lean_ctor_set(v___x_1415_, 0, v___x_1671_);
v___x_1673_ = v___x_1415_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v_k_1410_);
lean_ctor_set(v_reuseFailAlloc_1674_, 2, v_v_1411_);
lean_ctor_set(v_reuseFailAlloc_1674_, 3, v_r_1654_);
lean_ctor_set(v_reuseFailAlloc_1674_, 4, v_impl_1549_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
return v___x_1673_;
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
lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1676_ = lean_unsigned_to_nat(1u);
v___x_1677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
lean_ctor_set(v___x_1677_, 1, v_k_1406_);
lean_ctor_set(v___x_1677_, 2, v_v_1407_);
lean_ctor_set(v___x_1677_, 3, v_t_1408_);
lean_ctor_set(v___x_1677_, 4, v_t_1408_);
return v___x_1677_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7(lean_object* v_init_1678_, lean_object* v_x_1679_){
_start:
{
if (!lean_is_scalar(v_x_1679_))
{
lean_object* v_k_1680_; lean_object* v_v_1681_; lean_object* v_l_1682_; lean_object* v_r_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; 
v_k_1680_ = lean_ctor_get(v_x_1679_, 1);
lean_inc(v_k_1680_);
v_v_1681_ = lean_ctor_get(v_x_1679_, 2);
lean_inc(v_v_1681_);
v_l_1682_ = lean_ctor_get(v_x_1679_, 3);
lean_inc(v_l_1682_);
v_r_1683_ = lean_ctor_get(v_x_1679_, 4);
lean_inc(v_r_1683_);
lean_dec_ref_known(v_x_1679_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7(v_init_1678_, v_l_1682_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_dec(v_r_1683_);
lean_dec(v_v_1681_);
lean_dec(v_k_1680_);
struct lean_results_1 _res = {v___y_1684_, v___y_1685_};
return _res;
}
else
{
if (lean_obj_tag(v_v_1681_) == 4)
{
lean_object* v_elems_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v___x_1689_; 
v_elems_1686_ = lean_ctor_get(v_v_1681_, 0);
lean_inc_ref(v_elems_1686_);
lean_dec_ref_known(v_v_1681_, 1);
v___x_1687_ = lean_array_get_size(v_elems_1686_);
v___x_1688_ = lean_unsigned_to_nat(8u);
v___x_1689_ = lean_nat_dec_eq(v___x_1687_, v___x_1688_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v_tag_1693_; 
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v___x_1690_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDeclInfo___lam__0___closed__0));
v___x_1691_ = l_Nat_reprFast(v___x_1687_);
v___x_1692_ = lean_string_append(v___x_1690_, v___x_1691_);
lean_dec_ref(v___x_1691_);
v_tag_1693_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1693_};
return _res;
}
else
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___y_1697_; uint8_t v___y_1698_; 
v___x_1694_ = lean_box(0);
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1695_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1696_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
uint8_t v_tag_1699_; 
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1699_ = 0;
struct lean_results_1 _res = {v___y_1697_, v_tag_1699_};
return _res;
}
else
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___y_1702_; uint8_t v___y_1703_; 
v___x_1700_ = lean_unsigned_to_nat(1u);
v___x_1701_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1700_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1701_);
v___y_1702_ = _res.v0;
v___y_1703_ = _res.v1;
}
if (v___y_1703_ == 0)
{
uint8_t v_tag_1704_; 
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1704_ = 0;
struct lean_results_1 _res = {v___y_1702_, v_tag_1704_};
return _res;
}
else
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___y_1707_; uint8_t v___y_1708_; 
v___x_1705_ = lean_unsigned_to_nat(2u);
v___x_1706_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1705_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1706_);
v___y_1707_ = _res.v0;
v___y_1708_ = _res.v1;
}
if (v___y_1708_ == 0)
{
uint8_t v_tag_1709_; 
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1709_ = 0;
struct lean_results_1 _res = {v___y_1707_, v_tag_1709_};
return _res;
}
else
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___y_1712_; uint8_t v___y_1713_; 
v___x_1710_ = lean_unsigned_to_nat(3u);
v___x_1711_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1710_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1711_);
v___y_1712_ = _res.v0;
v___y_1713_ = _res.v1;
}
if (v___y_1713_ == 0)
{
uint8_t v_tag_1714_; 
lean_dec(v___y_1707_);
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1714_ = 0;
struct lean_results_1 _res = {v___y_1712_, v_tag_1714_};
return _res;
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___y_1717_; uint8_t v___y_1718_; 
v___x_1715_ = lean_unsigned_to_nat(4u);
v___x_1716_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1715_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1716_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
if (v___y_1718_ == 0)
{
uint8_t v_tag_1719_; 
lean_dec(v___y_1712_);
lean_dec(v___y_1707_);
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1719_ = 0;
struct lean_results_1 _res = {v___y_1717_, v_tag_1719_};
return _res;
}
else
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; 
v___x_1720_ = lean_unsigned_to_nat(5u);
v___x_1721_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1720_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1721_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
if (v___y_1723_ == 0)
{
uint8_t v_tag_1724_; 
lean_dec(v___y_1717_);
lean_dec(v___y_1712_);
lean_dec(v___y_1707_);
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1724_ = 0;
struct lean_results_1 _res = {v___y_1722_, v_tag_1724_};
return _res;
}
else
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___y_1727_; uint8_t v___y_1728_; 
v___x_1725_ = lean_unsigned_to_nat(6u);
v___x_1726_ = lean_array_get_borrowed(v___x_1694_, v_elems_1686_, v___x_1725_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1726_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
uint8_t v_tag_1729_; 
lean_dec(v___y_1722_);
lean_dec(v___y_1717_);
lean_dec(v___y_1712_);
lean_dec(v___y_1707_);
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec_ref(v_elems_1686_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1729_ = 0;
struct lean_results_1 _res = {v___y_1727_, v_tag_1729_};
return _res;
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___y_1732_; uint8_t v___y_1733_; 
v___x_1730_ = lean_unsigned_to_nat(7u);
v___x_1731_ = lean_array_get(v___x_1694_, v_elems_1686_, v___x_1730_);
lean_dec_ref(v_elems_1686_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1731_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
lean_dec(v___x_1731_);
if (v___y_1733_ == 0)
{
uint8_t v_tag_1734_; 
lean_dec(v___y_1727_);
lean_dec(v___y_1722_);
lean_dec(v___y_1717_);
lean_dec(v___y_1712_);
lean_dec(v___y_1707_);
lean_dec(v___y_1702_);
lean_dec(v___y_1697_);
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_k_1680_);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___y_1732_, v_tag_1734_};
return _res;
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1735_, 0, v___y_1697_);
lean_ctor_set(v___x_1735_, 1, v___y_1702_);
lean_ctor_set(v___x_1735_, 2, v___y_1707_);
lean_ctor_set(v___x_1735_, 3, v___y_1712_);
lean_ctor_set(v___x_1735_, 4, v___y_1717_);
lean_ctor_set(v___x_1735_, 5, v___y_1722_);
lean_ctor_set(v___x_1735_, 6, v___y_1727_);
lean_ctor_set(v___x_1735_, 7, v___y_1732_);
v___x_1736_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(v_k_1680_, v___x_1735_, v___y_1684_);
v_init_1678_ = v___x_1736_;
v_x_1679_ = v_r_1683_;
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
lean_object* v___x_1739_; 
lean_dec(v___y_1684_);
lean_dec(v_r_1683_);
lean_dec(v_v_1681_);
lean_dec(v_k_1680_);
v___x_1739_ = ((lean_object*)(l_Lean_Lsp_instFromJsonDecls___lam__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1739_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1739_);
lean_dec_ref(v___x_1739_);
return _res;
}
}
}
else
{
uint8_t v_tag_1740_; 
v_tag_1740_ = 1;
struct lean_results_1 _res = {v_init_1678_, v_tag_1740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7___boxed(lean_object* v_init_1741_, lean_object* v_x_1742_){
_start:
{
lean_object* v_res_1743_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7(v_init_1741_, v_x_1742_);
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
return v_res_1743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1(lean_object* v_j_1744_, lean_object* v_k_1745_){
_start:
{
lean_object* v___x_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v___x_1746_ = l_Lean_Json_getObjValD(v_j_1744_, v_k_1745_);
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v___x_1746_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
lean_dec(v___x_1746_);
if (v___y_1748_ == 0)
{
uint8_t v_tag_1749_; 
v_tag_1749_ = 0;
struct lean_results_1 _res = {v___y_1747_, v_tag_1749_};
return _res;
}
else
{
lean_object* v___x_1750_; 
v___x_1750_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__7(v___x_1750_, v___y_1747_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1___boxed(lean_object* v_j_1753_, lean_object* v_k_1754_){
_start:
{
lean_object* v_res_1755_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1(v_j_1753_, v_k_1754_);
v_res_1755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1755_, 0, _res.v0);
}
lean_dec_ref(v_k_1754_);
lean_dec(v_j_1753_);
return v_res_1755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10(size_t v_sz_1756_, size_t v_i_1757_, lean_object* v_bs_1758_){
_start:
{
uint8_t v___x_1759_; 
v___x_1759_ = lean_usize_dec_lt(v_i_1757_, v_sz_1756_);
if (v___x_1759_ == 0)
{
uint8_t v_tag_1760_; 
v_tag_1760_ = 1;
struct lean_results_1 _res = {v_bs_1758_, v_tag_1760_};
return _res;
}
else
{
lean_object* v_v_1761_; lean_object* v___x_1762_; lean_object* v_bs_x27_1763_; size_t v___x_1764_; size_t v___x_1765_; lean_object* v___x_1766_; 
v_v_1761_ = lean_array_uget(v_bs_1758_, v_i_1757_);
v___x_1762_ = lean_unsigned_to_nat(0u);
v_bs_x27_1763_ = lean_array_uset(v_bs_1758_, v_i_1757_, v___x_1762_);
v___x_1764_ = ((size_t)1ULL);
v___x_1765_ = lean_usize_add(v_i_1757_, v___x_1764_);
v___x_1766_ = lean_array_uset(v_bs_x27_1763_, v_i_1757_, v_v_1761_);
v_i_1757_ = v___x_1765_;
v_bs_1758_ = v___x_1766_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10___boxed(lean_object* v_sz_1769_, lean_object* v_i_1770_, lean_object* v_bs_1771_){
_start:
{
size_t v_sz_boxed_1772_; size_t v_i_boxed_1773_; lean_object* v_res_1774_; 
v_sz_boxed_1772_ = lean_unbox_usize(v_sz_1769_);
lean_dec(v_sz_1769_);
v_i_boxed_1773_ = lean_unbox_usize(v_i_1770_);
lean_dec(v_i_1770_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10(v_sz_boxed_1772_, v_i_boxed_1773_, v_bs_1771_);
v_res_1774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1774_, 0, _res.v0);
}
return v_res_1774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1775_){
_start:
{
if (lean_obj_tag(v_x_1775_) == 4)
{
lean_object* v_elems_1776_; size_t v_sz_1777_; size_t v___x_1778_; 
v_elems_1776_ = lean_ctor_get(v_x_1775_, 0);
lean_inc_ref(v_elems_1776_);
lean_dec_ref_known(v_x_1775_, 1);
v_sz_1777_ = lean_array_size(v_elems_1776_);
v___x_1778_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3_spec__10(v_sz_1777_, v___x_1778_, v_elems_1776_);
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v_tag_1787_; 
v___x_1781_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_1782_ = lean_unsigned_to_nat(80u);
v___x_1783_ = l_Lean_Json_pretty(v_x_1775_, v___x_1782_);
v___x_1784_ = lean_string_append(v___x_1781_, v___x_1783_);
lean_dec_ref(v___x_1783_);
v___x_1785_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_1786_ = lean_string_append(v___x_1784_, v___x_1785_);
v_tag_1787_ = 0;
struct lean_results_1 _res = {v___x_1786_, v_tag_1787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_1788_){
_start:
{
lean_object* v_res_1789_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3(v_x_1788_);
v_res_1789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1789_, 0, _res.v0);
}
return v_res_1789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5(lean_object* v_x_1792_){
_start:
{
if (lean_obj_tag(v_x_1792_) == 0)
{
lean_object* v___x_1793_; 
v___x_1793_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1793_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1793_);
lean_dec_ref(v___x_1793_);
return _res;
}
else
{
lean_object* v___y_1794_; uint8_t v___y_1795_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3(v_x_1792_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
uint8_t v_tag_1796_; 
v_tag_1796_ = 0;
struct lean_results_1 _res = {v___y_1794_, v_tag_1796_};
return _res;
}
else
{
lean_object* v___x_1797_; uint8_t v_tag_1798_; 
v___x_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1797_, 0, v___y_1794_);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v___x_1797_, v_tag_1798_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5___boxed(lean_object* v_x_1799_){
_start:
{
lean_object* v_res_1800_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5(v_x_1799_);
v_res_1800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1800_, 0, _res.v0);
}
return v_res_1800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3(lean_object* v_j_1801_, lean_object* v_k_1802_){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = l_Lean_Json_getObjValD(v_j_1801_, v_k_1802_);
return l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3_spec__5(v___x_1803_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3___boxed(lean_object* v_j_1806_, lean_object* v_k_1807_){
_start:
{
lean_object* v_res_1808_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3(v_j_1806_, v_k_1807_);
v_res_1808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1808_, 0, _res.v0);
}
lean_dec_ref(v_k_1807_);
lean_dec(v_j_1806_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(lean_object* v_k_1809_, lean_object* v_v_1810_, lean_object* v_t_1811_){
_start:
{
if (!lean_is_scalar(v_t_1811_))
{
lean_object* v_size_1812_; lean_object* v_k_1813_; lean_object* v_v_1814_; lean_object* v_l_1815_; lean_object* v_r_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_2078_; 
v_size_1812_ = lean_ctor_get(v_t_1811_, 0);
v_k_1813_ = lean_ctor_get(v_t_1811_, 1);
v_v_1814_ = lean_ctor_get(v_t_1811_, 2);
v_l_1815_ = lean_ctor_get(v_t_1811_, 3);
v_r_1816_ = lean_ctor_get(v_t_1811_, 4);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_t_1811_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_1818_ = v_t_1811_;
v_isShared_1819_ = v_isSharedCheck_2078_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_r_1816_);
lean_inc(v_l_1815_);
lean_inc(v_v_1814_);
lean_inc(v_k_1813_);
lean_inc(v_size_1812_);
lean_dec(v_t_1811_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_2078_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
uint8_t v___x_1820_; 
v___x_1820_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_1809_, v_k_1813_);
switch(v___x_1820_)
{
case 0:
{
lean_object* v_impl_1821_; lean_object* v___x_1822_; 
lean_dec(v_size_1812_);
v_impl_1821_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(v_k_1809_, v_v_1810_, v_l_1815_);
v___x_1822_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1816_))
{
lean_object* v_size_1823_; lean_object* v_size_1824_; lean_object* v_k_1825_; lean_object* v_v_1826_; lean_object* v_l_1827_; lean_object* v_r_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; 
v_size_1823_ = lean_ctor_get(v_r_1816_, 0);
v_size_1824_ = lean_ctor_get(v_impl_1821_, 0);
v_k_1825_ = lean_ctor_get(v_impl_1821_, 1);
v_v_1826_ = lean_ctor_get(v_impl_1821_, 2);
v_l_1827_ = lean_ctor_get(v_impl_1821_, 3);
v_r_1828_ = lean_ctor_get(v_impl_1821_, 4);
lean_inc(v_r_1828_);
v___x_1829_ = lean_unsigned_to_nat(3u);
v___x_1830_ = lean_nat_mul(v___x_1829_, v_size_1823_);
v___x_1831_ = lean_nat_dec_lt(v___x_1830_, v_size_1824_);
lean_dec(v___x_1830_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1835_; 
lean_dec(v_r_1828_);
v___x_1832_ = lean_nat_add(v___x_1822_, v_size_1824_);
v___x_1833_ = lean_nat_add(v___x_1832_, v_size_1823_);
lean_dec(v___x_1832_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 3, v_impl_1821_);
lean_ctor_set(v___x_1818_, 0, v___x_1833_);
v___x_1835_ = v___x_1818_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v___x_1833_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1836_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1836_, 3, v_impl_1821_);
lean_ctor_set(v_reuseFailAlloc_1836_, 4, v_r_1816_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
return v___x_1835_;
}
}
else
{
lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1893_; 
lean_inc(v_l_1827_);
lean_inc(v_v_1826_);
lean_inc(v_k_1825_);
lean_inc(v_size_1824_);
v_isSharedCheck_1893_ = !lean_is_exclusive(v_impl_1821_);
if (v_isSharedCheck_1893_ == 0)
{
lean_object* v_unused_1894_; lean_object* v_unused_1895_; lean_object* v_unused_1896_; lean_object* v_unused_1897_; lean_object* v_unused_1898_; 
v_unused_1894_ = lean_ctor_get(v_impl_1821_, 4);
lean_dec(v_unused_1894_);
v_unused_1895_ = lean_ctor_get(v_impl_1821_, 3);
lean_dec(v_unused_1895_);
v_unused_1896_ = lean_ctor_get(v_impl_1821_, 2);
lean_dec(v_unused_1896_);
v_unused_1897_ = lean_ctor_get(v_impl_1821_, 1);
lean_dec(v_unused_1897_);
v_unused_1898_ = lean_ctor_get(v_impl_1821_, 0);
lean_dec(v_unused_1898_);
v___x_1838_ = v_impl_1821_;
v_isShared_1839_ = v_isSharedCheck_1893_;
goto v_resetjp_1837_;
}
else
{
lean_dec(v_impl_1821_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1893_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v_size_1840_; lean_object* v_size_1841_; lean_object* v_k_1842_; lean_object* v_v_1843_; lean_object* v_l_1844_; lean_object* v_r_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; uint8_t v___x_1848_; 
v_size_1840_ = lean_ctor_get(v_l_1827_, 0);
v_size_1841_ = lean_ctor_get(v_r_1828_, 0);
v_k_1842_ = lean_ctor_get(v_r_1828_, 1);
v_v_1843_ = lean_ctor_get(v_r_1828_, 2);
v_l_1844_ = lean_ctor_get(v_r_1828_, 3);
v_r_1845_ = lean_ctor_get(v_r_1828_, 4);
v___x_1846_ = lean_unsigned_to_nat(2u);
v___x_1847_ = lean_nat_mul(v___x_1846_, v_size_1840_);
v___x_1848_ = lean_nat_dec_lt(v_size_1841_, v___x_1847_);
lean_dec(v___x_1847_);
if (v___x_1848_ == 0)
{
lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1877_; 
lean_inc(v_r_1845_);
lean_inc(v_l_1844_);
lean_inc(v_v_1843_);
lean_inc(v_k_1842_);
v_isSharedCheck_1877_ = !lean_is_exclusive(v_r_1828_);
if (v_isSharedCheck_1877_ == 0)
{
lean_object* v_unused_1878_; lean_object* v_unused_1879_; lean_object* v_unused_1880_; lean_object* v_unused_1881_; lean_object* v_unused_1882_; 
v_unused_1878_ = lean_ctor_get(v_r_1828_, 4);
lean_dec(v_unused_1878_);
v_unused_1879_ = lean_ctor_get(v_r_1828_, 3);
lean_dec(v_unused_1879_);
v_unused_1880_ = lean_ctor_get(v_r_1828_, 2);
lean_dec(v_unused_1880_);
v_unused_1881_ = lean_ctor_get(v_r_1828_, 1);
lean_dec(v_unused_1881_);
v_unused_1882_ = lean_ctor_get(v_r_1828_, 0);
lean_dec(v_unused_1882_);
v___x_1850_ = v_r_1828_;
v_isShared_1851_ = v_isSharedCheck_1877_;
goto v_resetjp_1849_;
}
else
{
lean_dec(v_r_1828_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1877_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___x_1865_; lean_object* v___y_1867_; 
v___x_1852_ = lean_nat_add(v___x_1822_, v_size_1824_);
lean_dec(v_size_1824_);
v___x_1853_ = lean_nat_add(v___x_1852_, v_size_1823_);
lean_dec(v___x_1852_);
v___x_1865_ = lean_nat_add(v___x_1822_, v_size_1840_);
if (!lean_is_scalar(v_l_1844_))
{
lean_object* v_size_1875_; 
v_size_1875_ = lean_ctor_get(v_l_1844_, 0);
lean_inc(v_size_1875_);
v___y_1867_ = v_size_1875_;
goto v___jp_1866_;
}
else
{
lean_object* v___x_1876_; 
v___x_1876_ = lean_unsigned_to_nat(0u);
v___y_1867_ = v___x_1876_;
goto v___jp_1866_;
}
v___jp_1854_:
{
lean_object* v___x_1858_; lean_object* v___x_1860_; 
v___x_1858_ = lean_nat_add(v___y_1856_, v___y_1857_);
lean_dec(v___y_1857_);
lean_dec(v___y_1856_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_r_1816_);
lean_ctor_set(v___x_1850_, 3, v_r_1845_);
lean_ctor_set(v___x_1850_, 2, v_v_1814_);
lean_ctor_set(v___x_1850_, 1, v_k_1813_);
lean_ctor_set(v___x_1850_, 0, v___x_1858_);
v___x_1860_ = v___x_1850_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1864_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1864_, 3, v_r_1845_);
lean_ctor_set(v_reuseFailAlloc_1864_, 4, v_r_1816_);
v___x_1860_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v___x_1862_; 
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 4, v___x_1860_);
lean_ctor_set(v___x_1838_, 3, v___y_1855_);
lean_ctor_set(v___x_1838_, 2, v_v_1843_);
lean_ctor_set(v___x_1838_, 1, v_k_1842_);
lean_ctor_set(v___x_1838_, 0, v___x_1853_);
v___x_1862_ = v___x_1838_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_k_1842_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v_v_1843_);
lean_ctor_set(v_reuseFailAlloc_1863_, 3, v___y_1855_);
lean_ctor_set(v_reuseFailAlloc_1863_, 4, v___x_1860_);
v___x_1862_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
return v___x_1862_;
}
}
}
v___jp_1866_:
{
lean_object* v___x_1868_; lean_object* v___x_1870_; 
v___x_1868_ = lean_nat_add(v___x_1865_, v___y_1867_);
lean_dec(v___y_1867_);
lean_dec(v___x_1865_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_l_1844_);
lean_ctor_set(v___x_1818_, 3, v_l_1827_);
lean_ctor_set(v___x_1818_, 2, v_v_1826_);
lean_ctor_set(v___x_1818_, 1, v_k_1825_);
lean_ctor_set(v___x_1818_, 0, v___x_1868_);
v___x_1870_ = v___x_1818_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1874_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1874_, 3, v_l_1827_);
lean_ctor_set(v_reuseFailAlloc_1874_, 4, v_l_1844_);
v___x_1870_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1871_; 
v___x_1871_ = lean_nat_add(v___x_1822_, v_size_1823_);
if (!lean_is_scalar(v_r_1845_))
{
lean_object* v_size_1872_; 
v_size_1872_ = lean_ctor_get(v_r_1845_, 0);
lean_inc(v_size_1872_);
v___y_1855_ = v___x_1870_;
v___y_1856_ = v___x_1871_;
v___y_1857_ = v_size_1872_;
goto v___jp_1854_;
}
else
{
lean_object* v___x_1873_; 
v___x_1873_ = lean_unsigned_to_nat(0u);
v___y_1855_ = v___x_1870_;
v___y_1856_ = v___x_1871_;
v___y_1857_ = v___x_1873_;
goto v___jp_1854_;
}
}
}
}
}
else
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1888_; 
v___x_1883_ = lean_nat_add(v___x_1822_, v_size_1824_);
lean_dec(v_size_1824_);
v___x_1884_ = lean_nat_add(v___x_1883_, v_size_1823_);
lean_dec(v___x_1883_);
v___x_1885_ = lean_nat_add(v___x_1822_, v_size_1823_);
v___x_1886_ = lean_nat_add(v___x_1885_, v_size_1841_);
lean_dec(v___x_1885_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 4, v_r_1816_);
lean_ctor_set(v___x_1838_, 3, v_r_1828_);
lean_ctor_set(v___x_1838_, 2, v_v_1814_);
lean_ctor_set(v___x_1838_, 1, v_k_1813_);
lean_ctor_set(v___x_1838_, 0, v___x_1886_);
v___x_1888_ = v___x_1838_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1886_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1892_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1892_, 3, v_r_1828_);
lean_ctor_set(v_reuseFailAlloc_1892_, 4, v_r_1816_);
v___x_1888_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___x_1890_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v___x_1888_);
lean_ctor_set(v___x_1818_, 3, v_l_1827_);
lean_ctor_set(v___x_1818_, 2, v_v_1826_);
lean_ctor_set(v___x_1818_, 1, v_k_1825_);
lean_ctor_set(v___x_1818_, 0, v___x_1884_);
v___x_1890_ = v___x_1818_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1884_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1891_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1891_, 3, v_l_1827_);
lean_ctor_set(v_reuseFailAlloc_1891_, 4, v___x_1888_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
}
}
}
else
{
lean_object* v_l_1899_; 
v_l_1899_ = lean_ctor_get(v_impl_1821_, 3);
if (!lean_is_scalar(v_l_1899_))
{
lean_object* v_r_1900_; lean_object* v_k_1901_; lean_object* v_v_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1913_; 
lean_inc_ref(v_l_1899_);
v_r_1900_ = lean_ctor_get(v_impl_1821_, 4);
v_k_1901_ = lean_ctor_get(v_impl_1821_, 1);
v_v_1902_ = lean_ctor_get(v_impl_1821_, 2);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_impl_1821_);
if (v_isSharedCheck_1913_ == 0)
{
lean_object* v_unused_1914_; lean_object* v_unused_1915_; 
v_unused_1914_ = lean_ctor_get(v_impl_1821_, 3);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v_impl_1821_, 0);
lean_dec(v_unused_1915_);
v___x_1904_ = v_impl_1821_;
v_isShared_1905_ = v_isSharedCheck_1913_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_r_1900_);
lean_inc(v_v_1902_);
lean_inc(v_k_1901_);
lean_dec(v_impl_1821_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1913_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1906_; lean_object* v___x_1908_; 
v___x_1906_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1900_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 3, v_r_1900_);
lean_ctor_set(v___x_1904_, 2, v_v_1814_);
lean_ctor_set(v___x_1904_, 1, v_k_1813_);
lean_ctor_set(v___x_1904_, 0, v___x_1822_);
v___x_1908_ = v___x_1904_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1912_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1912_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1912_, 3, v_r_1900_);
lean_ctor_set(v_reuseFailAlloc_1912_, 4, v_r_1900_);
v___x_1908_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1910_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v___x_1908_);
lean_ctor_set(v___x_1818_, 3, v_l_1899_);
lean_ctor_set(v___x_1818_, 2, v_v_1902_);
lean_ctor_set(v___x_1818_, 1, v_k_1901_);
lean_ctor_set(v___x_1818_, 0, v___x_1906_);
v___x_1910_ = v___x_1818_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1906_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_k_1901_);
lean_ctor_set(v_reuseFailAlloc_1911_, 2, v_v_1902_);
lean_ctor_set(v_reuseFailAlloc_1911_, 3, v_l_1899_);
lean_ctor_set(v_reuseFailAlloc_1911_, 4, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
}
else
{
lean_object* v_r_1916_; 
v_r_1916_ = lean_ctor_get(v_impl_1821_, 4);
lean_inc(v_r_1916_);
if (!lean_is_scalar(v_r_1916_))
{
lean_object* v_k_1917_; lean_object* v_v_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1941_; 
lean_inc(v_l_1899_);
v_k_1917_ = lean_ctor_get(v_impl_1821_, 1);
v_v_1918_ = lean_ctor_get(v_impl_1821_, 2);
v_isSharedCheck_1941_ = !lean_is_exclusive(v_impl_1821_);
if (v_isSharedCheck_1941_ == 0)
{
lean_object* v_unused_1942_; lean_object* v_unused_1943_; lean_object* v_unused_1944_; 
v_unused_1942_ = lean_ctor_get(v_impl_1821_, 4);
lean_dec(v_unused_1942_);
v_unused_1943_ = lean_ctor_get(v_impl_1821_, 3);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v_impl_1821_, 0);
lean_dec(v_unused_1944_);
v___x_1920_ = v_impl_1821_;
v_isShared_1921_ = v_isSharedCheck_1941_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_v_1918_);
lean_inc(v_k_1917_);
lean_dec(v_impl_1821_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1941_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v_k_1922_; lean_object* v_v_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1937_; 
v_k_1922_ = lean_ctor_get(v_r_1916_, 1);
v_v_1923_ = lean_ctor_get(v_r_1916_, 2);
v_isSharedCheck_1937_ = !lean_is_exclusive(v_r_1916_);
if (v_isSharedCheck_1937_ == 0)
{
lean_object* v_unused_1938_; lean_object* v_unused_1939_; lean_object* v_unused_1940_; 
v_unused_1938_ = lean_ctor_get(v_r_1916_, 4);
lean_dec(v_unused_1938_);
v_unused_1939_ = lean_ctor_get(v_r_1916_, 3);
lean_dec(v_unused_1939_);
v_unused_1940_ = lean_ctor_get(v_r_1916_, 0);
lean_dec(v_unused_1940_);
v___x_1925_ = v_r_1916_;
v_isShared_1926_ = v_isSharedCheck_1937_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_v_1923_);
lean_inc(v_k_1922_);
lean_dec(v_r_1916_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1937_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1927_ = lean_unsigned_to_nat(3u);
if (v_isShared_1926_ == 0)
{
lean_ctor_set(v___x_1925_, 4, v_l_1899_);
lean_ctor_set(v___x_1925_, 3, v_l_1899_);
lean_ctor_set(v___x_1925_, 2, v_v_1918_);
lean_ctor_set(v___x_1925_, 1, v_k_1917_);
lean_ctor_set(v___x_1925_, 0, v___x_1822_);
v___x_1929_ = v___x_1925_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v_k_1917_);
lean_ctor_set(v_reuseFailAlloc_1936_, 2, v_v_1918_);
lean_ctor_set(v_reuseFailAlloc_1936_, 3, v_l_1899_);
lean_ctor_set(v_reuseFailAlloc_1936_, 4, v_l_1899_);
v___x_1929_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v___x_1931_; 
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 4, v_l_1899_);
lean_ctor_set(v___x_1920_, 2, v_v_1814_);
lean_ctor_set(v___x_1920_, 1, v_k_1813_);
lean_ctor_set(v___x_1920_, 0, v___x_1822_);
v___x_1931_ = v___x_1920_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1935_, 3, v_l_1899_);
lean_ctor_set(v_reuseFailAlloc_1935_, 4, v_l_1899_);
v___x_1931_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1933_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v___x_1931_);
lean_ctor_set(v___x_1818_, 3, v___x_1929_);
lean_ctor_set(v___x_1818_, 2, v_v_1923_);
lean_ctor_set(v___x_1818_, 1, v_k_1922_);
lean_ctor_set(v___x_1818_, 0, v___x_1927_);
v___x_1933_ = v___x_1818_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_k_1922_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v_v_1923_);
lean_ctor_set(v_reuseFailAlloc_1934_, 3, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1934_, 4, v___x_1931_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
}
else
{
lean_object* v___x_1945_; lean_object* v___x_1947_; 
v___x_1945_ = lean_unsigned_to_nat(2u);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_r_1916_);
lean_ctor_set(v___x_1818_, 3, v_impl_1821_);
lean_ctor_set(v___x_1818_, 0, v___x_1945_);
v___x_1947_ = v___x_1818_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v___x_1945_);
lean_ctor_set(v_reuseFailAlloc_1948_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1948_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1948_, 3, v_impl_1821_);
lean_ctor_set(v_reuseFailAlloc_1948_, 4, v_r_1916_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1950_; 
lean_dec(v_v_1814_);
lean_dec(v_k_1813_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 2, v_v_1810_);
lean_ctor_set(v___x_1818_, 1, v_k_1809_);
v___x_1950_ = v___x_1818_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v_size_1812_);
lean_ctor_set(v_reuseFailAlloc_1951_, 1, v_k_1809_);
lean_ctor_set(v_reuseFailAlloc_1951_, 2, v_v_1810_);
lean_ctor_set(v_reuseFailAlloc_1951_, 3, v_l_1815_);
lean_ctor_set(v_reuseFailAlloc_1951_, 4, v_r_1816_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
case 2:
{
lean_object* v_impl_1952_; lean_object* v___x_1953_; 
lean_dec(v_size_1812_);
v_impl_1952_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(v_k_1809_, v_v_1810_, v_r_1816_);
v___x_1953_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1815_))
{
lean_object* v_size_1954_; lean_object* v_size_1955_; lean_object* v_k_1956_; lean_object* v_v_1957_; lean_object* v_l_1958_; lean_object* v_r_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v___x_1962_; 
v_size_1954_ = lean_ctor_get(v_l_1815_, 0);
v_size_1955_ = lean_ctor_get(v_impl_1952_, 0);
v_k_1956_ = lean_ctor_get(v_impl_1952_, 1);
v_v_1957_ = lean_ctor_get(v_impl_1952_, 2);
v_l_1958_ = lean_ctor_get(v_impl_1952_, 3);
lean_inc(v_l_1958_);
v_r_1959_ = lean_ctor_get(v_impl_1952_, 4);
v___x_1960_ = lean_unsigned_to_nat(3u);
v___x_1961_ = lean_nat_mul(v___x_1960_, v_size_1954_);
v___x_1962_ = lean_nat_dec_lt(v___x_1961_, v_size_1955_);
lean_dec(v___x_1961_);
if (v___x_1962_ == 0)
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
lean_dec(v_l_1958_);
v___x_1963_ = lean_nat_add(v___x_1953_, v_size_1954_);
v___x_1964_ = lean_nat_add(v___x_1963_, v_size_1955_);
lean_dec(v___x_1963_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_impl_1952_);
lean_ctor_set(v___x_1818_, 0, v___x_1964_);
v___x_1966_ = v___x_1818_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1967_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1967_, 3, v_l_1815_);
lean_ctor_set(v_reuseFailAlloc_1967_, 4, v_impl_1952_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
else
{
lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_2022_; 
lean_inc(v_r_1959_);
lean_inc(v_v_1957_);
lean_inc(v_k_1956_);
lean_inc(v_size_1955_);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_impl_1952_);
if (v_isSharedCheck_2022_ == 0)
{
lean_object* v_unused_2023_; lean_object* v_unused_2024_; lean_object* v_unused_2025_; lean_object* v_unused_2026_; lean_object* v_unused_2027_; 
v_unused_2023_ = lean_ctor_get(v_impl_1952_, 4);
lean_dec(v_unused_2023_);
v_unused_2024_ = lean_ctor_get(v_impl_1952_, 3);
lean_dec(v_unused_2024_);
v_unused_2025_ = lean_ctor_get(v_impl_1952_, 2);
lean_dec(v_unused_2025_);
v_unused_2026_ = lean_ctor_get(v_impl_1952_, 1);
lean_dec(v_unused_2026_);
v_unused_2027_ = lean_ctor_get(v_impl_1952_, 0);
lean_dec(v_unused_2027_);
v___x_1969_ = v_impl_1952_;
v_isShared_1970_ = v_isSharedCheck_2022_;
goto v_resetjp_1968_;
}
else
{
lean_dec(v_impl_1952_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_2022_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v_size_1971_; lean_object* v_k_1972_; lean_object* v_v_1973_; lean_object* v_l_1974_; lean_object* v_r_1975_; lean_object* v_size_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v_size_1971_ = lean_ctor_get(v_l_1958_, 0);
v_k_1972_ = lean_ctor_get(v_l_1958_, 1);
v_v_1973_ = lean_ctor_get(v_l_1958_, 2);
v_l_1974_ = lean_ctor_get(v_l_1958_, 3);
v_r_1975_ = lean_ctor_get(v_l_1958_, 4);
v_size_1976_ = lean_ctor_get(v_r_1959_, 0);
v___x_1977_ = lean_unsigned_to_nat(2u);
v___x_1978_ = lean_nat_mul(v___x_1977_, v_size_1976_);
v___x_1979_ = lean_nat_dec_lt(v_size_1971_, v___x_1978_);
lean_dec(v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2007_; 
lean_inc(v_r_1975_);
lean_inc(v_l_1974_);
lean_inc(v_v_1973_);
lean_inc(v_k_1972_);
v_isSharedCheck_2007_ = !lean_is_exclusive(v_l_1958_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; lean_object* v_unused_2009_; lean_object* v_unused_2010_; lean_object* v_unused_2011_; lean_object* v_unused_2012_; 
v_unused_2008_ = lean_ctor_get(v_l_1958_, 4);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v_l_1958_, 3);
lean_dec(v_unused_2009_);
v_unused_2010_ = lean_ctor_get(v_l_1958_, 2);
lean_dec(v_unused_2010_);
v_unused_2011_ = lean_ctor_get(v_l_1958_, 1);
lean_dec(v_unused_2011_);
v_unused_2012_ = lean_ctor_get(v_l_1958_, 0);
lean_dec(v_unused_2012_);
v___x_1981_ = v_l_1958_;
v_isShared_1982_ = v_isSharedCheck_2007_;
goto v_resetjp_1980_;
}
else
{
lean_dec(v_l_1958_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2007_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___y_1986_; lean_object* v___y_1987_; lean_object* v___y_1988_; lean_object* v___y_1997_; 
v___x_1983_ = lean_nat_add(v___x_1953_, v_size_1954_);
v___x_1984_ = lean_nat_add(v___x_1983_, v_size_1955_);
lean_dec(v_size_1955_);
if (!lean_is_scalar(v_l_1974_))
{
lean_object* v_size_2005_; 
v_size_2005_ = lean_ctor_get(v_l_1974_, 0);
lean_inc(v_size_2005_);
v___y_1997_ = v_size_2005_;
goto v___jp_1996_;
}
else
{
lean_object* v___x_2006_; 
v___x_2006_ = lean_unsigned_to_nat(0u);
v___y_1997_ = v___x_2006_;
goto v___jp_1996_;
}
v___jp_1985_:
{
lean_object* v___x_1989_; lean_object* v___x_1991_; 
v___x_1989_ = lean_nat_add(v___y_1987_, v___y_1988_);
lean_dec(v___y_1988_);
lean_dec(v___y_1987_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 4, v_r_1959_);
lean_ctor_set(v___x_1981_, 3, v_r_1975_);
lean_ctor_set(v___x_1981_, 2, v_v_1957_);
lean_ctor_set(v___x_1981_, 1, v_k_1956_);
lean_ctor_set(v___x_1981_, 0, v___x_1989_);
v___x_1991_ = v___x_1981_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v___x_1989_);
lean_ctor_set(v_reuseFailAlloc_1995_, 1, v_k_1956_);
lean_ctor_set(v_reuseFailAlloc_1995_, 2, v_v_1957_);
lean_ctor_set(v_reuseFailAlloc_1995_, 3, v_r_1975_);
lean_ctor_set(v_reuseFailAlloc_1995_, 4, v_r_1959_);
v___x_1991_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
lean_object* v___x_1993_; 
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 4, v___x_1991_);
lean_ctor_set(v___x_1969_, 3, v___y_1986_);
lean_ctor_set(v___x_1969_, 2, v_v_1973_);
lean_ctor_set(v___x_1969_, 1, v_k_1972_);
lean_ctor_set(v___x_1969_, 0, v___x_1984_);
v___x_1993_ = v___x_1969_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1984_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_k_1972_);
lean_ctor_set(v_reuseFailAlloc_1994_, 2, v_v_1973_);
lean_ctor_set(v_reuseFailAlloc_1994_, 3, v___y_1986_);
lean_ctor_set(v_reuseFailAlloc_1994_, 4, v___x_1991_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
}
v___jp_1996_:
{
lean_object* v___x_1998_; lean_object* v___x_2000_; 
v___x_1998_ = lean_nat_add(v___x_1983_, v___y_1997_);
lean_dec(v___y_1997_);
lean_dec(v___x_1983_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_l_1974_);
lean_ctor_set(v___x_1818_, 0, v___x_1998_);
v___x_2000_ = v___x_1818_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_1998_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_2004_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_2004_, 3, v_l_1815_);
lean_ctor_set(v_reuseFailAlloc_2004_, 4, v_l_1974_);
v___x_2000_ = v_reuseFailAlloc_2004_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
lean_object* v___x_2001_; 
v___x_2001_ = lean_nat_add(v___x_1953_, v_size_1976_);
if (!lean_is_scalar(v_r_1975_))
{
lean_object* v_size_2002_; 
v_size_2002_ = lean_ctor_get(v_r_1975_, 0);
lean_inc(v_size_2002_);
v___y_1986_ = v___x_2000_;
v___y_1987_ = v___x_2001_;
v___y_1988_ = v_size_2002_;
goto v___jp_1985_;
}
else
{
lean_object* v___x_2003_; 
v___x_2003_ = lean_unsigned_to_nat(0u);
v___y_1986_ = v___x_2000_;
v___y_1987_ = v___x_2001_;
v___y_1988_ = v___x_2003_;
goto v___jp_1985_;
}
}
}
}
}
else
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2017_; 
v___x_2013_ = lean_nat_add(v___x_1953_, v_size_1954_);
v___x_2014_ = lean_nat_add(v___x_2013_, v_size_1955_);
lean_dec(v_size_1955_);
v___x_2015_ = lean_nat_add(v___x_2013_, v_size_1971_);
lean_dec(v___x_2013_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 4, v_l_1958_);
lean_ctor_set(v___x_1969_, 3, v_l_1815_);
lean_ctor_set(v___x_1969_, 2, v_v_1814_);
lean_ctor_set(v___x_1969_, 1, v_k_1813_);
lean_ctor_set(v___x_1969_, 0, v___x_2015_);
v___x_2017_ = v___x_1969_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2021_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_2021_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_2021_, 3, v_l_1815_);
lean_ctor_set(v_reuseFailAlloc_2021_, 4, v_l_1958_);
v___x_2017_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
lean_object* v___x_2019_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_r_1959_);
lean_ctor_set(v___x_1818_, 3, v___x_2017_);
lean_ctor_set(v___x_1818_, 2, v_v_1957_);
lean_ctor_set(v___x_1818_, 1, v_k_1956_);
lean_ctor_set(v___x_1818_, 0, v___x_2014_);
v___x_2019_ = v___x_1818_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_k_1956_);
lean_ctor_set(v_reuseFailAlloc_2020_, 2, v_v_1957_);
lean_ctor_set(v_reuseFailAlloc_2020_, 3, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2020_, 4, v_r_1959_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
}
}
}
}
else
{
lean_object* v_l_2028_; 
v_l_2028_ = lean_ctor_get(v_impl_1952_, 3);
lean_inc(v_l_2028_);
if (!lean_is_scalar(v_l_2028_))
{
lean_object* v_r_2029_; lean_object* v_k_2030_; lean_object* v_v_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2054_; 
v_r_2029_ = lean_ctor_get(v_impl_1952_, 4);
v_k_2030_ = lean_ctor_get(v_impl_1952_, 1);
v_v_2031_ = lean_ctor_get(v_impl_1952_, 2);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_impl_1952_);
if (v_isSharedCheck_2054_ == 0)
{
lean_object* v_unused_2055_; lean_object* v_unused_2056_; 
v_unused_2055_ = lean_ctor_get(v_impl_1952_, 3);
lean_dec(v_unused_2055_);
v_unused_2056_ = lean_ctor_get(v_impl_1952_, 0);
lean_dec(v_unused_2056_);
v___x_2033_ = v_impl_1952_;
v_isShared_2034_ = v_isSharedCheck_2054_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_r_2029_);
lean_inc(v_v_2031_);
lean_inc(v_k_2030_);
lean_dec(v_impl_1952_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2054_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v_k_2035_; lean_object* v_v_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2050_; 
v_k_2035_ = lean_ctor_get(v_l_2028_, 1);
v_v_2036_ = lean_ctor_get(v_l_2028_, 2);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_l_2028_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; lean_object* v_unused_2052_; lean_object* v_unused_2053_; 
v_unused_2051_ = lean_ctor_get(v_l_2028_, 4);
lean_dec(v_unused_2051_);
v_unused_2052_ = lean_ctor_get(v_l_2028_, 3);
lean_dec(v_unused_2052_);
v_unused_2053_ = lean_ctor_get(v_l_2028_, 0);
lean_dec(v_unused_2053_);
v___x_2038_ = v_l_2028_;
v_isShared_2039_ = v_isSharedCheck_2050_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_v_2036_);
lean_inc(v_k_2035_);
lean_dec(v_l_2028_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2050_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2040_; lean_object* v___x_2042_; 
v___x_2040_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2029_, 2);
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 4, v_r_2029_);
lean_ctor_set(v___x_2038_, 3, v_r_2029_);
lean_ctor_set(v___x_2038_, 2, v_v_1814_);
lean_ctor_set(v___x_2038_, 1, v_k_1813_);
lean_ctor_set(v___x_2038_, 0, v___x_1953_);
v___x_2042_ = v___x_2038_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_2049_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_2049_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_2049_, 3, v_r_2029_);
lean_ctor_set(v_reuseFailAlloc_2049_, 4, v_r_2029_);
v___x_2042_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
lean_object* v___x_2044_; 
lean_inc(v_r_2029_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 3, v_r_2029_);
lean_ctor_set(v___x_2033_, 0, v___x_1953_);
v___x_2044_ = v___x_2033_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_2048_, 1, v_k_2030_);
lean_ctor_set(v_reuseFailAlloc_2048_, 2, v_v_2031_);
lean_ctor_set(v_reuseFailAlloc_2048_, 3, v_r_2029_);
lean_ctor_set(v_reuseFailAlloc_2048_, 4, v_r_2029_);
v___x_2044_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
lean_object* v___x_2046_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v___x_2044_);
lean_ctor_set(v___x_1818_, 3, v___x_2042_);
lean_ctor_set(v___x_1818_, 2, v_v_2036_);
lean_ctor_set(v___x_1818_, 1, v_k_2035_);
lean_ctor_set(v___x_1818_, 0, v___x_2040_);
v___x_2046_ = v___x_1818_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2040_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v_k_2035_);
lean_ctor_set(v_reuseFailAlloc_2047_, 2, v_v_2036_);
lean_ctor_set(v_reuseFailAlloc_2047_, 3, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2047_, 4, v___x_2044_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
}
}
}
else
{
lean_object* v_r_2057_; 
v_r_2057_ = lean_ctor_get(v_impl_1952_, 4);
lean_inc(v_r_2057_);
if (!lean_is_scalar(v_r_2057_))
{
lean_object* v_k_2058_; lean_object* v_v_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2070_; 
v_k_2058_ = lean_ctor_get(v_impl_1952_, 1);
v_v_2059_ = lean_ctor_get(v_impl_1952_, 2);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_impl_1952_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; lean_object* v_unused_2072_; lean_object* v_unused_2073_; 
v_unused_2071_ = lean_ctor_get(v_impl_1952_, 4);
lean_dec(v_unused_2071_);
v_unused_2072_ = lean_ctor_get(v_impl_1952_, 3);
lean_dec(v_unused_2072_);
v_unused_2073_ = lean_ctor_get(v_impl_1952_, 0);
lean_dec(v_unused_2073_);
v___x_2061_ = v_impl_1952_;
v_isShared_2062_ = v_isSharedCheck_2070_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_v_2059_);
lean_inc(v_k_2058_);
lean_dec(v_impl_1952_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2070_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2063_; lean_object* v___x_2065_; 
v___x_2063_ = lean_unsigned_to_nat(3u);
if (v_isShared_2062_ == 0)
{
lean_ctor_set(v___x_2061_, 4, v_l_2028_);
lean_ctor_set(v___x_2061_, 2, v_v_1814_);
lean_ctor_set(v___x_2061_, 1, v_k_1813_);
lean_ctor_set(v___x_2061_, 0, v___x_1953_);
v___x_2065_ = v___x_2061_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v_l_2028_);
lean_ctor_set(v_reuseFailAlloc_2069_, 4, v_l_2028_);
v___x_2065_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
lean_object* v___x_2067_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_r_2057_);
lean_ctor_set(v___x_1818_, 3, v___x_2065_);
lean_ctor_set(v___x_1818_, 2, v_v_2059_);
lean_ctor_set(v___x_1818_, 1, v_k_2058_);
lean_ctor_set(v___x_1818_, 0, v___x_2063_);
v___x_2067_ = v___x_1818_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2063_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v_k_2058_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v_v_2059_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v___x_2065_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v_r_2057_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
return v___x_2067_;
}
}
}
}
else
{
lean_object* v___x_2074_; lean_object* v___x_2076_; 
v___x_2074_ = lean_unsigned_to_nat(2u);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_impl_1952_);
lean_ctor_set(v___x_1818_, 3, v_r_2057_);
lean_ctor_set(v___x_1818_, 0, v___x_2074_);
v___x_2076_ = v___x_1818_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_2077_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_2077_, 3, v_r_2057_);
lean_ctor_set(v_reuseFailAlloc_2077_, 4, v_impl_1952_);
v___x_2076_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
return v___x_2076_;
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
lean_object* v___x_2079_; lean_object* v___x_2080_; 
v___x_2079_ = lean_unsigned_to_nat(1u);
v___x_2080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2079_);
lean_ctor_set(v___x_2080_, 1, v_k_1809_);
lean_ctor_set(v___x_2080_, 2, v_v_1810_);
lean_ctor_set(v___x_2080_, 3, v_t_1811_);
lean_ctor_set(v___x_2080_, 4, v_t_1811_);
return v___x_2080_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1(size_t v_sz_2081_, size_t v_i_2082_, lean_object* v_bs_2083_){
_start:
{
uint8_t v___x_2084_; 
v___x_2084_ = lean_usize_dec_lt(v_i_2082_, v_sz_2081_);
if (v___x_2084_ == 0)
{
uint8_t v_tag_2085_; 
v_tag_2085_ = 1;
struct lean_results_1 _res = {v_bs_2083_, v_tag_2085_};
return _res;
}
else
{
lean_object* v_v_2086_; lean_object* v___x_2087_; lean_object* v_bs_x27_2088_; lean_object* v_a_2090_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2127_; 
v_v_2086_ = lean_array_uget(v_bs_2083_, v_i_2082_);
v___x_2087_ = lean_unsigned_to_nat(0u);
v_bs_x27_2088_ = lean_array_uset(v_bs_2083_, v_i_2082_, v___x_2087_);
v___x_2096_ = lean_array_get_size(v_v_2086_);
v___x_2097_ = lean_unsigned_to_nat(4u);
v___x_2127_ = lean_nat_dec_eq(v___x_2096_, v___x_2097_);
if (v___x_2127_ == 0)
{
lean_object* v___x_2128_; uint8_t v___x_2129_; 
v___x_2128_ = lean_unsigned_to_nat(5u);
v___x_2129_ = lean_nat_dec_eq(v___x_2096_, v___x_2128_);
if (v___x_2129_ == 0)
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v_tag_2133_; 
lean_dec_ref(v_bs_x27_2088_);
lean_dec(v_v_2086_);
v___x_2130_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0));
v___x_2131_ = l_Nat_reprFast(v___x_2096_);
v___x_2132_ = lean_string_append(v___x_2130_, v___x_2131_);
lean_dec_ref(v___x_2131_);
v_tag_2133_ = 0;
struct lean_results_1 _res = {v___x_2132_, v_tag_2133_};
return _res;
}
else
{
goto v___jp_2098_;
}
}
else
{
goto v___jp_2098_;
}
v___jp_2089_:
{
size_t v___x_2091_; size_t v___x_2092_; lean_object* v___x_2093_; 
v___x_2091_ = ((size_t)1ULL);
v___x_2092_ = lean_usize_add(v_i_2082_, v___x_2091_);
v___x_2093_ = lean_array_uset(v_bs_x27_2088_, v_i_2082_, v_a_2090_);
v_i_2082_ = v___x_2092_;
v_bs_2083_ = v___x_2093_;
goto _start;
}
v___jp_2098_:
{
lean_object* v___x_2099_; lean_object* v___y_2100_; uint8_t v___y_2101_; 
v___x_2099_ = lean_array_fget_borrowed(v_v_2086_, v___x_2087_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2099_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
uint8_t v_tag_2102_; 
lean_dec_ref(v_bs_x27_2088_);
lean_dec(v_v_2086_);
v_tag_2102_ = 0;
struct lean_results_1 _res = {v___y_2100_, v_tag_2102_};
return _res;
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; 
v___x_2103_ = lean_unsigned_to_nat(1u);
v___x_2104_ = lean_array_fget_borrowed(v_v_2086_, v___x_2103_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2104_);
v___y_2105_ = _res.v0;
v___y_2106_ = _res.v1;
}
if (v___y_2106_ == 0)
{
uint8_t v_tag_2107_; 
lean_dec(v___y_2100_);
lean_dec_ref(v_bs_x27_2088_);
lean_dec(v_v_2086_);
v_tag_2107_ = 0;
struct lean_results_1 _res = {v___y_2105_, v_tag_2107_};
return _res;
}
else
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___y_2110_; uint8_t v___y_2111_; 
v___x_2108_ = lean_unsigned_to_nat(2u);
v___x_2109_ = lean_array_fget_borrowed(v_v_2086_, v___x_2108_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2109_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
if (v___y_2111_ == 0)
{
uint8_t v_tag_2112_; 
lean_dec(v___y_2105_);
lean_dec(v___y_2100_);
lean_dec_ref(v_bs_x27_2088_);
lean_dec(v_v_2086_);
v_tag_2112_ = 0;
struct lean_results_1 _res = {v___y_2110_, v_tag_2112_};
return _res;
}
else
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___y_2115_; uint8_t v___y_2116_; 
v___x_2113_ = lean_unsigned_to_nat(3u);
v___x_2114_ = lean_array_fget_borrowed(v_v_2086_, v___x_2113_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2114_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
uint8_t v_tag_2117_; 
lean_dec(v___y_2110_);
lean_dec(v___y_2105_);
lean_dec(v___y_2100_);
lean_dec_ref(v_bs_x27_2088_);
lean_dec(v_v_2086_);
v_tag_2117_ = 0;
struct lean_results_1 _res = {v___y_2115_, v_tag_2117_};
return _res;
}
else
{
lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = lean_unsigned_to_nat(5u);
v___x_2119_ = lean_nat_dec_eq(v___x_2096_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; lean_object* v___x_2121_; 
lean_dec(v_v_2086_);
v___x_2120_ = ((lean_object*)(l_Lean_Lsp_instInhabitedImportInfo_default___closed__0));
v___x_2121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2121_, 0, v___y_2100_);
lean_ctor_set(v___x_2121_, 1, v___y_2105_);
lean_ctor_set(v___x_2121_, 2, v___y_2110_);
lean_ctor_set(v___x_2121_, 3, v___y_2115_);
lean_ctor_set(v___x_2121_, 4, v___x_2120_);
v_a_2090_ = v___x_2121_;
goto v___jp_2089_;
}
else
{
lean_object* v___x_2122_; lean_object* v___y_2123_; uint8_t v___y_2124_; 
v___x_2122_ = lean_array_fget(v_v_2086_, v___x_2097_);
lean_dec(v_v_2086_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_2122_);
v___y_2123_ = _res.v0;
v___y_2124_ = _res.v1;
}
lean_dec(v___x_2122_);
if (v___y_2124_ == 0)
{
uint8_t v_tag_2125_; 
lean_dec(v___y_2115_);
lean_dec(v___y_2110_);
lean_dec(v___y_2105_);
lean_dec(v___y_2100_);
lean_dec_ref(v_bs_x27_2088_);
v_tag_2125_ = 0;
struct lean_results_1 _res = {v___y_2123_, v_tag_2125_};
return _res;
}
else
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2126_, 0, v___y_2100_);
lean_ctor_set(v___x_2126_, 1, v___y_2105_);
lean_ctor_set(v___x_2126_, 2, v___y_2110_);
lean_ctor_set(v___x_2126_, 3, v___y_2115_);
lean_ctor_set(v___x_2126_, 4, v___y_2123_);
v_a_2090_ = v___x_2126_;
goto v___jp_2089_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1___boxed(lean_object* v_sz_2134_, lean_object* v_i_2135_, lean_object* v_bs_2136_){
_start:
{
size_t v_sz_boxed_2137_; size_t v_i_boxed_2138_; lean_object* v_res_2139_; 
v_sz_boxed_2137_ = lean_unbox_usize(v_sz_2134_);
lean_dec(v_sz_2134_);
v_i_boxed_2138_ = lean_unbox_usize(v_i_2135_);
lean_dec(v_i_2135_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1(v_sz_boxed_2137_, v_i_boxed_2138_, v_bs_2136_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
return v_res_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4(size_t v_sz_2140_, size_t v_i_2141_, lean_object* v_bs_2142_){
_start:
{
uint8_t v___x_2143_; 
v___x_2143_ = lean_usize_dec_lt(v_i_2141_, v_sz_2140_);
if (v___x_2143_ == 0)
{
uint8_t v_tag_2144_; 
v_tag_2144_ = 1;
struct lean_results_1 _res = {v_bs_2142_, v_tag_2144_};
return _res;
}
else
{
lean_object* v_v_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; 
v_v_2145_ = lean_array_uget_borrowed(v_bs_2142_, v_i_2141_);
lean_inc(v_v_2145_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__3(v_v_2145_);
v___y_2146_ = _res.v0;
v___y_2147_ = _res.v1;
}
if (v___y_2147_ == 0)
{
uint8_t v_tag_2148_; 
lean_dec_ref(v_bs_2142_);
v_tag_2148_ = 0;
struct lean_results_1 _res = {v___y_2146_, v_tag_2148_};
return _res;
}
else
{
lean_object* v___x_2149_; lean_object* v_bs_x27_2150_; size_t v___x_2151_; size_t v___x_2152_; lean_object* v___x_2153_; 
v___x_2149_ = lean_unsigned_to_nat(0u);
v_bs_x27_2150_ = lean_array_uset(v_bs_2142_, v_i_2141_, v___x_2149_);
v___x_2151_ = ((size_t)1ULL);
v___x_2152_ = lean_usize_add(v_i_2141_, v___x_2151_);
v___x_2153_ = lean_array_uset(v_bs_x27_2150_, v_i_2141_, v___y_2146_);
v_i_2141_ = v___x_2152_;
v_bs_2142_ = v___x_2153_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_sz_2156_, lean_object* v_i_2157_, lean_object* v_bs_2158_){
_start:
{
size_t v_sz_boxed_2159_; size_t v_i_boxed_2160_; lean_object* v_res_2161_; 
v_sz_boxed_2159_ = lean_unbox_usize(v_sz_2156_);
lean_dec(v_sz_2156_);
v_i_boxed_2160_ = lean_unbox_usize(v_i_2157_);
lean_dec(v_i_2157_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4(v_sz_boxed_2159_, v_i_boxed_2160_, v_bs_2158_);
v_res_2161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2161_, 0, _res.v0);
}
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1(lean_object* v_x_2162_){
_start:
{
if (lean_obj_tag(v_x_2162_) == 4)
{
lean_object* v_elems_2163_; size_t v_sz_2164_; size_t v___x_2165_; 
v_elems_2163_ = lean_ctor_get(v_x_2162_, 0);
lean_inc_ref(v_elems_2163_);
lean_dec_ref_known(v_x_2162_, 1);
v_sz_2164_ = lean_array_size(v_elems_2163_);
v___x_2165_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1_spec__4(v_sz_2164_, v___x_2165_, v_elems_2163_);
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v_tag_2174_; 
v___x_2168_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_2169_ = lean_unsigned_to_nat(80u);
v___x_2170_ = l_Lean_Json_pretty(v_x_2162_, v___x_2169_);
v___x_2171_ = lean_string_append(v___x_2168_, v___x_2170_);
lean_dec_ref(v___x_2170_);
v___x_2172_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_2173_ = lean_string_append(v___x_2171_, v___x_2172_);
v_tag_2174_ = 0;
struct lean_results_1 _res = {v___x_2173_, v_tag_2174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_x_2175_){
_start:
{
lean_object* v_res_2176_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1(v_x_2175_);
v_res_2176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2176_, 0, _res.v0);
}
return v_res_2176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0(lean_object* v_j_2177_, lean_object* v_k_2178_){
_start:
{
lean_object* v___x_2179_; 
v___x_2179_ = l_Lean_Json_getObjValD(v_j_2177_, v_k_2178_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0_spec__1(v___x_2179_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0___boxed(lean_object* v_j_2182_, lean_object* v_k_2183_){
_start:
{
lean_object* v_res_2184_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0(v_j_2182_, v_k_2183_);
v_res_2184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2184_, 0, _res.v0);
}
lean_dec_ref(v_k_2183_);
lean_dec(v_j_2182_);
return v_res_2184_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg(lean_object* v_upperBound_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_b_2188_){
_start:
{
uint8_t v___x_2189_; 
v___x_2189_ = lean_nat_dec_lt(v_a_2187_, v_upperBound_2185_);
if (v___x_2189_ == 0)
{
uint8_t v_tag_2190_; 
lean_dec(v_a_2187_);
v_tag_2190_ = 1;
struct lean_results_1 _res = {v_b_2188_, v_tag_2190_};
return _res;
}
else
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___y_2194_; uint8_t v___y_2195_; 
v___x_2191_ = lean_unsigned_to_nat(2u);
v___x_2192_ = lean_nat_mul(v___x_2191_, v_a_2187_);
v___x_2193_ = lean_array_fget_borrowed(v_a_2186_, v___x_2192_);
lean_inc(v___x_2193_);
{
struct lean_results_1 _res = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_2193_);
v___y_2194_ = _res.v0;
v___y_2195_ = _res.v1;
}
if (v___y_2195_ == 0)
{
uint8_t v_tag_2196_; 
lean_dec(v___x_2192_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2196_ = 0;
struct lean_results_1 _res = {v___y_2194_, v_tag_2196_};
return _res;
}
else
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v_definition_x3f_2201_; lean_object* v_a_2217_; lean_object* v___x_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; 
v___x_2197_ = lean_unsigned_to_nat(1u);
v___x_2198_ = lean_nat_add(v___x_2192_, v___x_2197_);
lean_dec(v___x_2192_);
v___x_2199_ = lean_array_fget_borrowed(v_a_2186_, v___x_2198_);
lean_dec(v___x_2198_);
v___x_2219_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__3(v___x_2199_, v___x_2219_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
uint8_t v_tag_2222_; 
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2222_ = 0;
struct lean_results_1 _res = {v___y_2220_, v_tag_2222_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_2220_))
{
lean_object* v_val_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2255_; 
v_val_2224_ = lean_ctor_get(v___y_2220_, 0);
lean_inc(v_val_2224_);
lean_dec_ref_known(v___y_2220_, 1);
v___x_2225_ = lean_unsigned_to_nat(0u);
v___x_2226_ = lean_array_get_size(v_val_2224_);
v___x_2227_ = lean_unsigned_to_nat(4u);
v___x_2255_ = lean_nat_dec_eq(v___x_2226_, v___x_2227_);
if (v___x_2255_ == 0)
{
lean_object* v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = lean_unsigned_to_nat(5u);
v___x_2257_ = lean_nat_dec_eq(v___x_2226_, v___x_2256_);
if (v___x_2257_ == 0)
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; uint8_t v_tag_2261_; 
lean_dec(v_val_2224_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v___x_2258_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRefInfo___lam__0___closed__0));
v___x_2259_ = l_Nat_reprFast(v___x_2226_);
v___x_2260_ = lean_string_append(v___x_2258_, v___x_2259_);
lean_dec_ref(v___x_2259_);
v_tag_2261_ = 0;
struct lean_results_1 _res = {v___x_2260_, v_tag_2261_};
return _res;
}
else
{
goto v___jp_2228_;
}
}
else
{
goto v___jp_2228_;
}
v___jp_2228_:
{
lean_object* v___x_2229_; lean_object* v___y_2230_; uint8_t v___y_2231_; 
v___x_2229_ = lean_array_fget_borrowed(v_val_2224_, v___x_2225_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2229_);
v___y_2230_ = _res.v0;
v___y_2231_ = _res.v1;
}
if (v___y_2231_ == 0)
{
uint8_t v_tag_2232_; 
lean_dec(v_val_2224_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2232_ = 0;
struct lean_results_1 _res = {v___y_2230_, v_tag_2232_};
return _res;
}
else
{
lean_object* v___x_2233_; lean_object* v___y_2234_; uint8_t v___y_2235_; 
v___x_2233_ = lean_array_fget_borrowed(v_val_2224_, v___x_2197_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2233_);
v___y_2234_ = _res.v0;
v___y_2235_ = _res.v1;
}
if (v___y_2235_ == 0)
{
uint8_t v_tag_2236_; 
lean_dec(v___y_2230_);
lean_dec(v_val_2224_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___y_2234_, v_tag_2236_};
return _res;
}
else
{
lean_object* v___x_2237_; lean_object* v___y_2238_; uint8_t v___y_2239_; 
v___x_2237_ = lean_array_fget_borrowed(v_val_2224_, v___x_2191_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2237_);
v___y_2238_ = _res.v0;
v___y_2239_ = _res.v1;
}
if (v___y_2239_ == 0)
{
uint8_t v_tag_2240_; 
lean_dec(v___y_2234_);
lean_dec(v___y_2230_);
lean_dec(v_val_2224_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2240_ = 0;
struct lean_results_1 _res = {v___y_2238_, v_tag_2240_};
return _res;
}
else
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___y_2243_; uint8_t v___y_2244_; 
v___x_2241_ = lean_unsigned_to_nat(3u);
v___x_2242_ = lean_array_fget_borrowed(v_val_2224_, v___x_2241_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_2242_);
v___y_2243_ = _res.v0;
v___y_2244_ = _res.v1;
}
if (v___y_2244_ == 0)
{
uint8_t v_tag_2245_; 
lean_dec(v___y_2238_);
lean_dec(v___y_2234_);
lean_dec(v___y_2230_);
lean_dec(v_val_2224_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___y_2243_, v_tag_2245_};
return _res;
}
else
{
lean_object* v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = lean_unsigned_to_nat(5u);
v___x_2247_ = lean_nat_dec_eq(v___x_2226_, v___x_2246_);
if (v___x_2247_ == 0)
{
lean_object* v___x_2248_; lean_object* v___x_2249_; 
lean_dec(v_val_2224_);
v___x_2248_ = ((lean_object*)(l_Lean_Lsp_instInhabitedImportInfo_default___closed__0));
v___x_2249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2249_, 0, v___y_2230_);
lean_ctor_set(v___x_2249_, 1, v___y_2234_);
lean_ctor_set(v___x_2249_, 2, v___y_2238_);
lean_ctor_set(v___x_2249_, 3, v___y_2243_);
lean_ctor_set(v___x_2249_, 4, v___x_2248_);
v_a_2217_ = v___x_2249_;
goto v___jp_2216_;
}
else
{
lean_object* v___x_2250_; lean_object* v___y_2251_; uint8_t v___y_2252_; 
v___x_2250_ = lean_array_fget(v_val_2224_, v___x_2227_);
lean_dec(v_val_2224_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_2250_);
v___y_2251_ = _res.v0;
v___y_2252_ = _res.v1;
}
lean_dec(v___x_2250_);
if (v___y_2252_ == 0)
{
uint8_t v_tag_2253_; 
lean_dec(v___y_2243_);
lean_dec(v___y_2238_);
lean_dec(v___y_2234_);
lean_dec(v___y_2230_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2253_ = 0;
struct lean_results_1 _res = {v___y_2251_, v_tag_2253_};
return _res;
}
else
{
lean_object* v___x_2254_; 
v___x_2254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2254_, 0, v___y_2230_);
lean_ctor_set(v___x_2254_, 1, v___y_2234_);
lean_ctor_set(v___x_2254_, 2, v___y_2238_);
lean_ctor_set(v___x_2254_, 3, v___y_2243_);
lean_ctor_set(v___x_2254_, 4, v___y_2251_);
v_a_2217_ = v___x_2254_;
goto v___jp_2216_;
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
lean_object* v___x_2223_; 
v___x_2223_ = lean_box(0);
v_definition_x3f_2201_ = v___x_2223_;
goto v___jp_2200_;
}
}
v___jp_2200_:
{
lean_object* v___x_2202_; lean_object* v___y_2203_; uint8_t v___y_2204_; 
v___x_2202_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__0(v___x_2199_, v___x_2202_);
v___y_2203_ = _res.v0;
v___y_2204_ = _res.v1;
}
if (v___y_2204_ == 0)
{
uint8_t v_tag_2205_; 
lean_dec(v_definition_x3f_2201_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2205_ = 0;
struct lean_results_1 _res = {v___y_2203_, v_tag_2205_};
return _res;
}
else
{
size_t v_sz_2206_; size_t v___x_2207_; lean_object* v___y_2208_; uint8_t v___y_2209_; 
v_sz_2206_ = lean_array_size(v___y_2203_);
v___x_2207_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__1(v_sz_2206_, v___x_2207_, v___y_2203_);
v___y_2208_ = _res.v0;
v___y_2209_ = _res.v1;
}
if (v___y_2209_ == 0)
{
uint8_t v_tag_2210_; 
lean_dec(v_definition_x3f_2201_);
lean_dec(v___y_2194_);
lean_dec(v_b_2188_);
lean_dec(v_a_2187_);
v_tag_2210_ = 0;
struct lean_results_1 _res = {v___y_2208_, v_tag_2210_};
return _res;
}
else
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2211_, 0, v_definition_x3f_2201_);
lean_ctor_set(v___x_2211_, 1, v___y_2208_);
v___x_2212_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(v___y_2194_, v___x_2211_, v_b_2188_);
v___x_2213_ = lean_nat_add(v_a_2187_, v___x_2197_);
lean_dec(v_a_2187_);
v_a_2187_ = v___x_2213_;
v_b_2188_ = v___x_2212_;
goto _start;
}
}
}
v___jp_2216_:
{
lean_object* v___x_2218_; 
v___x_2218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2218_, 0, v_a_2217_);
v_definition_x3f_2201_ = v___x_2218_;
goto v___jp_2200_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg___boxed(lean_object* v_upperBound_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_b_2265_){
_start:
{
lean_object* v_res_2266_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg(v_upperBound_2262_, v_a_2263_, v_a_2264_, v_b_2265_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec_ref(v_a_2263_);
lean_dec(v_upperBound_2262_);
return v_res_2266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0(lean_object* v_j_2267_, lean_object* v_k_2268_){
_start:
{
lean_object* v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v___x_2269_ = l_Lean_Json_getObjValD(v_j_2267_, v_k_2268_);
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v___x_2269_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
lean_dec(v___x_2269_);
if (v___y_2271_ == 0)
{
uint8_t v_tag_2272_; 
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___y_2270_, v_tag_2272_};
return _res;
}
else
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v___x_2273_ = lean_array_get_size(v___y_2270_);
v___x_2274_ = lean_unsigned_to_nat(2u);
v___x_2275_ = lean_nat_mod(v___x_2273_, v___x_2274_);
v___x_2276_ = lean_unsigned_to_nat(0u);
v___x_2277_ = lean_nat_dec_eq(v___x_2275_, v___x_2276_);
lean_dec(v___x_2275_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; 
lean_dec(v___y_2270_);
v___x_2278_ = ((lean_object*)(l_Lean_Lsp_instFromJsonModuleRefs___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2278_);
lean_dec_ref(v___x_2278_);
return _res;
}
else
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v___x_2279_ = lean_box(1);
v___x_2280_ = lean_unsigned_to_nat(1u);
v___x_2281_ = lean_nat_shiftr(v___x_2273_, v___x_2280_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg(v___x_2281_, v___y_2270_, v___x_2276_, v___x_2279_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
lean_dec(v___y_2270_);
lean_dec(v___x_2281_);
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0___boxed(lean_object* v_j_2284_, lean_object* v_k_2285_){
_start:
{
lean_object* v_res_2286_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0(v_j_2284_, v_k_2285_);
v_res_2286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2286_, 0, _res.v0);
}
lean_dec_ref(v_k_2285_);
lean_dec(v_j_2284_);
return v_res_2286_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v___x_2292_ = 1;
v___x_2293_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__1));
v___x_2294_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2293_, v___x_2292_);
return v___x_2294_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
v___x_2295_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_2296_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__2);
v___x_2297_ = lean_string_append(v___x_2296_, v___x_2295_);
return v___x_2297_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2298_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9, &l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9_once, _init_l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__9);
v___x_2299_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3);
v___x_2300_ = lean_string_append(v___x_2299_, v___x_2298_);
return v___x_2300_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2301_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_2302_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__4);
v___x_2303_ = lean_string_append(v___x_2302_, v___x_2301_);
return v___x_2303_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8(void){
_start:
{
uint8_t v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2307_ = 1;
v___x_2308_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__7));
v___x_2309_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2308_, v___x_2307_);
return v___x_2309_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2310_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__8);
v___x_2311_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3);
v___x_2312_ = lean_string_append(v___x_2311_, v___x_2310_);
return v___x_2312_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2313_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_2314_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__9);
v___x_2315_ = lean_string_append(v___x_2314_, v___x_2313_);
return v___x_2315_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13(void){
_start:
{
uint8_t v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2319_ = 1;
v___x_2320_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__12));
v___x_2321_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2320_, v___x_2319_);
return v___x_2321_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14(void){
_start:
{
lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2322_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__13);
v___x_2323_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__3);
v___x_2324_ = lean_string_append(v___x_2323_, v___x_2322_);
return v___x_2324_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15(void){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2325_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_2326_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__14);
v___x_2327_ = lean_string_append(v___x_2326_, v___x_2325_);
return v___x_2327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson(lean_object* v_json_2328_){
_start:
{
lean_object* v___x_2329_; lean_object* v___y_2330_; uint8_t v___y_2331_; 
v___x_2329_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__0(v_json_2328_, v___x_2329_);
v___y_2330_ = _res.v0;
v___y_2331_ = _res.v1;
}
if (v___y_2331_ == 0)
{
lean_object* v___x_2332_; lean_object* v___x_2333_; uint8_t v_tag_2334_; 
v___x_2332_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__5);
v___x_2333_ = lean_string_append(v___x_2332_, v___y_2330_);
lean_dec(v___y_2330_);
v_tag_2334_ = 0;
struct lean_results_1 _res = {v___x_2333_, v_tag_2334_};
return _res;
}
else
{
lean_object* v___x_2335_; lean_object* v___y_2336_; uint8_t v___y_2337_; 
v___x_2335_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0(v_json_2328_, v___x_2335_);
v___y_2336_ = _res.v0;
v___y_2337_ = _res.v1;
}
if (v___y_2337_ == 0)
{
lean_object* v___x_2338_; lean_object* v___x_2339_; uint8_t v_tag_2340_; 
lean_dec(v___y_2330_);
v___x_2338_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__10);
v___x_2339_ = lean_string_append(v___x_2338_, v___y_2336_);
lean_dec(v___y_2336_);
v_tag_2340_ = 0;
struct lean_results_1 _res = {v___x_2339_, v_tag_2340_};
return _res;
}
else
{
lean_object* v___x_2341_; lean_object* v___y_2342_; uint8_t v___y_2343_; 
v___x_2341_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1(v_json_2328_, v___x_2341_);
v___y_2342_ = _res.v0;
v___y_2343_ = _res.v1;
}
if (v___y_2343_ == 0)
{
lean_object* v___x_2344_; lean_object* v___x_2345_; uint8_t v_tag_2346_; 
lean_dec(v___y_2336_);
lean_dec(v___y_2330_);
v___x_2344_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15, &l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15_once, _init_l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__15);
v___x_2345_ = lean_string_append(v___x_2344_, v___y_2342_);
lean_dec(v___y_2342_);
v_tag_2346_ = 0;
struct lean_results_1 _res = {v___x_2345_, v_tag_2346_};
return _res;
}
else
{
lean_object* v___x_2347_; uint8_t v_tag_2348_; 
v___x_2347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2347_, 0, v___y_2330_);
lean_ctor_set(v___x_2347_, 1, v___y_2336_);
lean_ctor_set(v___x_2347_, 2, v___y_2342_);
v_tag_2348_ = 1;
struct lean_results_1 _res = {v___x_2347_, v_tag_2348_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___boxed(lean_object* v_json_2349_){
_start:
{
lean_object* v_res_2350_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson(v_json_2349_);
v_res_2350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2350_, 0, _res.v0);
}
lean_dec(v_json_2349_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2(lean_object* v_00_u03b2_2351_, lean_object* v_k_2352_, lean_object* v_v_2353_, lean_object* v_t_2354_, lean_object* v_hl_2355_){
_start:
{
lean_object* v___x_2356_; 
v___x_2356_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__2___redArg(v_k_2352_, v_v_2353_, v_t_2354_);
return v___x_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4(lean_object* v_upperBound_2357_, lean_object* v_a_2358_, lean_object* v_inst_2359_, lean_object* v_R_2360_, lean_object* v_a_2361_, lean_object* v_b_2362_, lean_object* v_c_2363_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___redArg(v_upperBound_2357_, v_a_2358_, v_a_2361_, v_b_2362_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4___boxed(lean_object* v_upperBound_2366_, lean_object* v_a_2367_, lean_object* v_inst_2368_, lean_object* v_R_2369_, lean_object* v_a_2370_, lean_object* v_b_2371_, lean_object* v_c_2372_){
_start:
{
lean_object* v_res_2373_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__0_spec__4(v_upperBound_2366_, v_a_2367_, v_inst_2368_, v_R_2369_, v_a_2370_, v_b_2371_, v_c_2372_);
v_res_2373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2373_, 0, _res.v0);
}
lean_dec_ref(v_a_2367_);
lean_dec(v_upperBound_2366_);
return v_res_2373_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6(lean_object* v_00_u03b2_2374_, lean_object* v_k_2375_, lean_object* v_v_2376_, lean_object* v_t_2377_, lean_object* v_hl_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson_spec__1_spec__6___redArg(v_k_2375_, v_v_2376_, v_t_2377_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8(size_t v_sz_2382_, size_t v_i_2383_, lean_object* v_bs_2384_){
_start:
{
uint8_t v___x_2385_; 
v___x_2385_ = lean_usize_dec_lt(v_i_2383_, v_sz_2382_);
if (v___x_2385_ == 0)
{
return v_bs_2384_;
}
else
{
lean_object* v_v_2386_; lean_object* v___x_2387_; lean_object* v_bs_x27_2388_; size_t v___x_2389_; size_t v___x_2390_; lean_object* v___x_2391_; 
v_v_2386_ = lean_array_uget(v_bs_2384_, v_i_2383_);
v___x_2387_ = lean_unsigned_to_nat(0u);
v_bs_x27_2388_ = lean_array_uset(v_bs_2384_, v_i_2383_, v___x_2387_);
v___x_2389_ = ((size_t)1ULL);
v___x_2390_ = lean_usize_add(v_i_2383_, v___x_2389_);
v___x_2391_ = lean_array_uset(v_bs_x27_2388_, v_i_2383_, v_v_2386_);
v_i_2383_ = v___x_2390_;
v_bs_2384_ = v___x_2391_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8___boxed(lean_object* v_sz_2393_, lean_object* v_i_2394_, lean_object* v_bs_2395_){
_start:
{
size_t v_sz_boxed_2396_; size_t v_i_boxed_2397_; lean_object* v_res_2398_; 
v_sz_boxed_2396_ = lean_unbox_usize(v_sz_2393_);
lean_dec(v_sz_2393_);
v_i_boxed_2397_ = lean_unbox_usize(v_i_2394_);
lean_dec(v_i_2394_);
v_res_2398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8(v_sz_boxed_2396_, v_i_boxed_2397_, v_bs_2395_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2(lean_object* v_a_2399_){
_start:
{
size_t v_sz_2400_; size_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v_sz_2400_ = lean_array_size(v_a_2399_);
v___x_2401_ = ((size_t)0ULL);
v___x_2402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2_spec__8(v_sz_2400_, v___x_2401_, v_a_2399_);
v___x_2403_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1(lean_object* v_a_2404_){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2405_ = lean_array_mk(v_a_2404_);
v___x_2406_ = l_Lean_Array_toJson___at___00Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1_spec__2(v___x_2405_);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1(lean_object* v_x_2407_){
_start:
{
if (!lean_is_scalar(v_x_2407_))
{
lean_object* v_val_2409_; lean_object* v___x_2410_; 
v_val_2409_ = lean_ctor_get(v_x_2407_, 0);
lean_inc(v_val_2409_);
lean_dec_ref_known(v_x_2407_, 1);
v___x_2410_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1(v_val_2409_);
return v___x_2410_;
}
else
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_box(0);
return v___x_2408_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__0(lean_object* v_a_2411_, lean_object* v_a_2412_){
_start:
{
if (!lean_is_scalar(v_a_2411_))
{
lean_object* v_head_2414_; lean_object* v_tail_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2425_; 
v_head_2414_ = lean_ctor_get(v_a_2411_, 0);
v_tail_2415_ = lean_ctor_get(v_a_2411_, 1);
v_isSharedCheck_2425_ = !lean_is_exclusive(v_a_2411_);
if (v_isSharedCheck_2425_ == 0)
{
v___x_2417_ = v_a_2411_;
v_isShared_2418_ = v_isSharedCheck_2425_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_tail_2415_);
lean_inc(v_head_2414_);
lean_dec(v_a_2411_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2425_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v___x_2419_ = l_Lean_JsonNumber_fromNat(v_head_2414_);
v___x_2420_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 1, v_a_2412_);
lean_ctor_set(v___x_2417_, 0, v___x_2420_);
v___x_2422_ = v___x_2417_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2420_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v_a_2412_);
v___x_2422_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
v_a_2411_ = v_tail_2415_;
v_a_2412_ = v___x_2422_;
goto _start;
}
}
}
else
{
lean_object* v___x_2413_; 
v___x_2413_ = l_List_reverse___redArg(v_a_2412_);
return v___x_2413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2(size_t v_sz_2426_, size_t v_i_2427_, lean_object* v_bs_2428_){
_start:
{
uint8_t v___x_2429_; 
v___x_2429_ = lean_usize_dec_lt(v_i_2427_, v_sz_2426_);
if (v___x_2429_ == 0)
{
return v_bs_2428_;
}
else
{
lean_object* v_v_2430_; lean_object* v_startPosLine_2431_; lean_object* v_startPosCharacter_2432_; lean_object* v_endPosLine_2433_; lean_object* v_endPosCharacter_2434_; lean_object* v___x_2435_; lean_object* v_bs_x27_2436_; lean_object* v___y_2438_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v_range_2448_; lean_object* v___x_2449_; 
v_v_2430_ = lean_array_uget(v_bs_2428_, v_i_2427_);
v_startPosLine_2431_ = lean_ctor_get(v_v_2430_, 0);
v_startPosCharacter_2432_ = lean_ctor_get(v_v_2430_, 1);
v_endPosLine_2433_ = lean_ctor_get(v_v_2430_, 2);
v_endPosCharacter_2434_ = lean_ctor_get(v_v_2430_, 3);
v___x_2435_ = lean_unsigned_to_nat(0u);
v_bs_x27_2436_ = lean_array_uset(v_bs_2428_, v_i_2427_, v___x_2435_);
v___x_2443_ = lean_box(0);
lean_inc(v_endPosCharacter_2434_);
v___x_2444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2444_, 0, v_endPosCharacter_2434_);
lean_ctor_set(v___x_2444_, 1, v___x_2443_);
lean_inc(v_endPosLine_2433_);
v___x_2445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2445_, 0, v_endPosLine_2433_);
lean_ctor_set(v___x_2445_, 1, v___x_2444_);
lean_inc(v_startPosCharacter_2432_);
v___x_2446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2446_, 0, v_startPosCharacter_2432_);
lean_ctor_set(v___x_2446_, 1, v___x_2445_);
lean_inc(v_startPosLine_2431_);
v___x_2447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2447_, 0, v_startPosLine_2431_);
lean_ctor_set(v___x_2447_, 1, v___x_2446_);
v_range_2448_ = l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__0(v___x_2447_, v___x_2443_);
v___x_2449_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_v_2430_);
lean_dec(v_v_2430_);
if (!lean_is_scalar(v___x_2449_))
{
lean_object* v_val_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2460_; 
v_val_2451_ = lean_ctor_get(v___x_2449_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2453_ = v___x_2449_;
v_isShared_2454_ = v_isSharedCheck_2460_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_val_2451_);
lean_dec(v___x_2449_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2460_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2456_; 
if (v_isShared_2454_ == 0)
{
lean_ctor_set_tag(v___x_2453_, 3);
v___x_2456_ = v___x_2453_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_val_2451_);
v___x_2456_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2457_, 0, v___x_2456_);
lean_ctor_set(v___x_2457_, 1, v___x_2443_);
v___x_2458_ = l_List_appendTR___redArg(v_range_2448_, v___x_2457_);
v___y_2438_ = v___x_2458_;
goto v___jp_2437_;
}
}
}
else
{
lean_object* v___x_2450_; 
v___x_2450_ = l_List_appendTR___redArg(v_range_2448_, v___x_2443_);
v___y_2438_ = v___x_2450_;
goto v___jp_2437_;
}
v___jp_2437_:
{
size_t v___x_2439_; size_t v___x_2440_; lean_object* v___x_2441_; 
v___x_2439_ = ((size_t)1ULL);
v___x_2440_ = lean_usize_add(v_i_2427_, v___x_2439_);
v___x_2441_ = lean_array_uset(v_bs_x27_2436_, v_i_2427_, v___y_2438_);
v_i_2427_ = v___x_2440_;
v_bs_2428_ = v___x_2441_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2___boxed(lean_object* v_sz_2461_, lean_object* v_i_2462_, lean_object* v_bs_2463_){
_start:
{
size_t v_sz_boxed_2464_; size_t v_i_boxed_2465_; lean_object* v_res_2466_; 
v_sz_boxed_2464_ = lean_unbox_usize(v_sz_2461_);
lean_dec(v_sz_2461_);
v_i_boxed_2465_ = lean_unbox_usize(v_i_2462_);
lean_dec(v_i_2462_);
v_res_2466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2(v_sz_boxed_2464_, v_i_boxed_2465_, v_bs_2463_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4(size_t v_sz_2467_, size_t v_i_2468_, lean_object* v_bs_2469_){
_start:
{
uint8_t v___x_2470_; 
v___x_2470_ = lean_usize_dec_lt(v_i_2468_, v_sz_2467_);
if (v___x_2470_ == 0)
{
return v_bs_2469_;
}
else
{
lean_object* v_v_2471_; lean_object* v___x_2472_; lean_object* v_bs_x27_2473_; lean_object* v___x_2474_; size_t v___x_2475_; size_t v___x_2476_; lean_object* v___x_2477_; 
v_v_2471_ = lean_array_uget(v_bs_2469_, v_i_2468_);
v___x_2472_ = lean_unsigned_to_nat(0u);
v_bs_x27_2473_ = lean_array_uset(v_bs_2469_, v_i_2468_, v___x_2472_);
v___x_2474_ = l_Lean_List_toJson___at___00Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1_spec__1(v_v_2471_);
v___x_2475_ = ((size_t)1ULL);
v___x_2476_ = lean_usize_add(v_i_2468_, v___x_2475_);
v___x_2477_ = lean_array_uset(v_bs_x27_2473_, v_i_2468_, v___x_2474_);
v_i_2468_ = v___x_2476_;
v_bs_2469_ = v___x_2477_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4___boxed(lean_object* v_sz_2479_, lean_object* v_i_2480_, lean_object* v_bs_2481_){
_start:
{
size_t v_sz_boxed_2482_; size_t v_i_boxed_2483_; lean_object* v_res_2484_; 
v_sz_boxed_2482_ = lean_unbox_usize(v_sz_2479_);
lean_dec(v_sz_2479_);
v_i_boxed_2483_ = lean_unbox_usize(v_i_2480_);
lean_dec(v_i_2480_);
v_res_2484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4(v_sz_boxed_2482_, v_i_boxed_2483_, v_bs_2481_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3(lean_object* v_a_2485_){
_start:
{
size_t v_sz_2486_; size_t v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v_sz_2486_ = lean_array_size(v_a_2485_);
v___x_2487_ = ((size_t)0ULL);
v___x_2488_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3_spec__4(v_sz_2486_, v___x_2487_, v_a_2485_);
v___x_2489_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__6(lean_object* v_init_2490_, lean_object* v_x_2491_){
_start:
{
if (!lean_is_scalar(v_x_2491_))
{
lean_object* v_k_2492_; lean_object* v_v_2493_; lean_object* v_l_2494_; lean_object* v_r_2495_; lean_object* v___x_2496_; lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2557_; 
v_k_2492_ = lean_ctor_get(v_x_2491_, 1);
lean_inc(v_k_2492_);
v_v_2493_ = lean_ctor_get(v_x_2491_, 2);
lean_inc(v_v_2493_);
v_l_2494_ = lean_ctor_get(v_x_2491_, 3);
lean_inc(v_l_2494_);
v_r_2495_ = lean_ctor_get(v_x_2491_, 4);
lean_inc(v_r_2495_);
lean_dec_ref_known(v_x_2491_, 5);
v___x_2496_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__6(v_init_2490_, v_l_2494_);
v_a_2497_ = lean_ctor_get(v___x_2496_, 0);
v_isSharedCheck_2557_ = !lean_is_exclusive(v___x_2496_);
if (v_isSharedCheck_2557_ == 0)
{
v___x_2499_ = v___x_2496_;
v_isShared_2500_ = v_isSharedCheck_2557_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v___x_2496_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2557_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v_definition_x3f_2501_; lean_object* v_usages_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2556_; 
v_definition_x3f_2501_ = lean_ctor_get(v_v_2493_, 0);
v_usages_2502_ = lean_ctor_get(v_v_2493_, 1);
v_isSharedCheck_2556_ = !lean_is_exclusive(v_v_2493_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2504_ = v_v_2493_;
v_isShared_2505_ = v_isSharedCheck_2556_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_usages_2502_);
lean_inc(v_definition_x3f_2501_);
lean_dec(v_v_2493_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2556_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___y_2510_; lean_object* v___y_2528_; 
v___x_2506_ = l_Lean_Lsp_RefIdent_toJson(v_k_2492_);
lean_dec(v_k_2492_);
v___x_2507_ = lean_array_push(v_a_2497_, v___x_2506_);
v___x_2508_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__0));
if (!lean_is_scalar(v_definition_x3f_2501_))
{
lean_object* v_val_2533_; lean_object* v_startPosLine_2534_; lean_object* v_startPosCharacter_2535_; lean_object* v_endPosLine_2536_; lean_object* v_endPosCharacter_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v_range_2543_; lean_object* v___x_2544_; 
v_val_2533_ = lean_ctor_get(v_definition_x3f_2501_, 0);
lean_inc(v_val_2533_);
lean_dec_ref_known(v_definition_x3f_2501_, 1);
v_startPosLine_2534_ = lean_ctor_get(v_val_2533_, 0);
v_startPosCharacter_2535_ = lean_ctor_get(v_val_2533_, 1);
v_endPosLine_2536_ = lean_ctor_get(v_val_2533_, 2);
v_endPosCharacter_2537_ = lean_ctor_get(v_val_2533_, 3);
v___x_2538_ = lean_box(0);
lean_inc(v_endPosCharacter_2537_);
v___x_2539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2539_, 0, v_endPosCharacter_2537_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
lean_inc(v_endPosLine_2536_);
v___x_2540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2540_, 0, v_endPosLine_2536_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
lean_inc(v_startPosCharacter_2535_);
v___x_2541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2541_, 0, v_startPosCharacter_2535_);
lean_ctor_set(v___x_2541_, 1, v___x_2540_);
lean_inc(v_startPosLine_2534_);
v___x_2542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2542_, 0, v_startPosLine_2534_);
lean_ctor_set(v___x_2542_, 1, v___x_2541_);
v_range_2543_ = l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__0(v___x_2542_, v___x_2538_);
v___x_2544_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_2533_);
lean_dec(v_val_2533_);
if (!lean_is_scalar(v___x_2544_))
{
lean_object* v_val_2546_; lean_object* v___x_2548_; uint8_t v_isShared_2549_; uint8_t v_isSharedCheck_2555_; 
v_val_2546_ = lean_ctor_get(v___x_2544_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v___x_2544_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2548_ = v___x_2544_;
v_isShared_2549_ = v_isSharedCheck_2555_;
goto v_resetjp_2547_;
}
else
{
lean_inc(v_val_2546_);
lean_dec(v___x_2544_);
v___x_2548_ = lean_box(0);
v_isShared_2549_ = v_isSharedCheck_2555_;
goto v_resetjp_2547_;
}
v_resetjp_2547_:
{
lean_object* v___x_2551_; 
if (v_isShared_2549_ == 0)
{
lean_ctor_set_tag(v___x_2548_, 3);
v___x_2551_ = v___x_2548_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v_val_2546_);
v___x_2551_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2551_);
lean_ctor_set(v___x_2552_, 1, v___x_2538_);
v___x_2553_ = l_List_appendTR___redArg(v_range_2543_, v___x_2552_);
v___y_2528_ = v___x_2553_;
goto v___jp_2527_;
}
}
}
else
{
lean_object* v___x_2545_; 
v___x_2545_ = l_List_appendTR___redArg(v_range_2543_, v___x_2538_);
v___y_2528_ = v___x_2545_;
goto v___jp_2527_;
}
}
else
{
lean_object* v___x_2532_; 
lean_del_object(v___x_2499_);
v___x_2532_ = lean_box(0);
v___y_2510_ = v___x_2532_;
goto v___jp_2509_;
}
v___jp_2509_:
{
lean_object* v___x_2511_; lean_object* v___x_2513_; 
v___x_2511_ = l_Lean_Option_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__1(v___y_2510_);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 1, v___x_2511_);
lean_ctor_set(v___x_2504_, 0, v___x_2508_);
v___x_2513_ = v___x_2504_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v___x_2511_);
v___x_2513_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2514_; size_t v_sz_2515_; size_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2514_ = ((lean_object*)(l_Lean_Lsp_instToJsonRefInfo___lam__3___closed__1));
v_sz_2515_ = lean_array_size(v_usages_2502_);
v___x_2516_ = ((size_t)0ULL);
v___x_2517_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__2(v_sz_2515_, v___x_2516_, v_usages_2502_);
v___x_2518_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__3(v___x_2517_);
v___x_2519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2514_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
v___x_2520_ = lean_box(0);
v___x_2521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2519_);
lean_ctor_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2513_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
v___x_2523_ = l_Lean_Json_mkObj(v___x_2522_);
lean_dec_ref_known(v___x_2522_, 2);
v___x_2524_ = lean_array_push(v___x_2507_, v___x_2523_);
v_init_2490_ = v___x_2524_;
v_x_2491_ = v_r_2495_;
goto _start;
}
}
v___jp_2527_:
{
lean_object* v___x_2530_; 
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v___y_2528_);
v___x_2530_ = v___x_2499_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___y_2528_);
v___x_2530_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
v___y_2510_ = v___x_2530_;
goto v___jp_2509_;
}
}
}
}
}
else
{
lean_object* v___x_2558_; 
v___x_2558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2558_, 0, v_init_2490_);
return v___x_2558_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__5(lean_object* v_a_2559_, lean_object* v_a_2560_){
_start:
{
if (!lean_is_scalar(v_a_2559_))
{
lean_object* v_head_2562_; lean_object* v_snd_2563_; lean_object* v_tail_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2616_; 
v_head_2562_ = lean_ctor_get(v_a_2559_, 0);
lean_inc(v_head_2562_);
v_snd_2563_ = lean_ctor_get(v_head_2562_, 1);
lean_inc(v_snd_2563_);
v_tail_2564_ = lean_ctor_get(v_a_2559_, 1);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_a_2559_);
if (v_isSharedCheck_2616_ == 0)
{
lean_object* v_unused_2617_; 
v_unused_2617_ = lean_ctor_get(v_a_2559_, 0);
lean_dec(v_unused_2617_);
v___x_2566_ = v_a_2559_;
v_isShared_2567_ = v_isSharedCheck_2616_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_tail_2564_);
lean_dec(v_a_2559_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2616_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v_fst_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2614_; 
v_fst_2568_ = lean_ctor_get(v_head_2562_, 0);
v_isSharedCheck_2614_ = !lean_is_exclusive(v_head_2562_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; 
v_unused_2615_ = lean_ctor_get(v_head_2562_, 1);
lean_dec(v_unused_2615_);
v___x_2570_ = v_head_2562_;
v_isShared_2571_ = v_isSharedCheck_2614_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_fst_2568_);
lean_dec(v_head_2562_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2614_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v_rangeStartPosLine_2572_; lean_object* v_rangeStartPosCharacter_2573_; lean_object* v_rangeEndPosLine_2574_; lean_object* v_rangeEndPosCharacter_2575_; lean_object* v_selectionRangeStartPosLine_2576_; lean_object* v_selectionRangeStartPosCharacter_2577_; lean_object* v_selectionRangeEndPosLine_2578_; lean_object* v_selectionRangeEndPosCharacter_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2608_; 
v_rangeStartPosLine_2572_ = lean_ctor_get(v_snd_2563_, 0);
lean_inc(v_rangeStartPosLine_2572_);
v_rangeStartPosCharacter_2573_ = lean_ctor_get(v_snd_2563_, 1);
lean_inc(v_rangeStartPosCharacter_2573_);
v_rangeEndPosLine_2574_ = lean_ctor_get(v_snd_2563_, 2);
lean_inc(v_rangeEndPosLine_2574_);
v_rangeEndPosCharacter_2575_ = lean_ctor_get(v_snd_2563_, 3);
lean_inc(v_rangeEndPosCharacter_2575_);
v_selectionRangeStartPosLine_2576_ = lean_ctor_get(v_snd_2563_, 4);
lean_inc(v_selectionRangeStartPosLine_2576_);
v_selectionRangeStartPosCharacter_2577_ = lean_ctor_get(v_snd_2563_, 5);
lean_inc(v_selectionRangeStartPosCharacter_2577_);
v_selectionRangeEndPosLine_2578_ = lean_ctor_get(v_snd_2563_, 6);
lean_inc(v_selectionRangeEndPosLine_2578_);
v_selectionRangeEndPosCharacter_2579_ = lean_ctor_get(v_snd_2563_, 7);
lean_inc(v_selectionRangeEndPosCharacter_2579_);
lean_dec(v_snd_2563_);
v___x_2580_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosLine_2572_);
v___x_2581_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2580_);
v___x_2582_ = l_Lean_JsonNumber_fromNat(v_rangeStartPosCharacter_2573_);
v___x_2583_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
v___x_2584_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosLine_2574_);
v___x_2585_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
v___x_2586_ = l_Lean_JsonNumber_fromNat(v_rangeEndPosCharacter_2575_);
v___x_2587_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
v___x_2588_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosLine_2576_);
v___x_2589_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2588_);
v___x_2590_ = l_Lean_JsonNumber_fromNat(v_selectionRangeStartPosCharacter_2577_);
v___x_2591_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2591_, 0, v___x_2590_);
v___x_2592_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosLine_2578_);
v___x_2593_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
v___x_2594_ = l_Lean_JsonNumber_fromNat(v_selectionRangeEndPosCharacter_2579_);
v___x_2595_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
v___x_2596_ = lean_unsigned_to_nat(8u);
v___x_2597_ = lean_mk_empty_array_with_capacity(v___x_2596_);
v___x_2598_ = lean_array_push(v___x_2597_, v___x_2581_);
v___x_2599_ = lean_array_push(v___x_2598_, v___x_2583_);
v___x_2600_ = lean_array_push(v___x_2599_, v___x_2585_);
v___x_2601_ = lean_array_push(v___x_2600_, v___x_2587_);
v___x_2602_ = lean_array_push(v___x_2601_, v___x_2589_);
v___x_2603_ = lean_array_push(v___x_2602_, v___x_2591_);
v___x_2604_ = lean_array_push(v___x_2603_, v___x_2593_);
v___x_2605_ = lean_array_push(v___x_2604_, v___x_2595_);
v___x_2606_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
if (v_isShared_2571_ == 0)
{
lean_ctor_set(v___x_2570_, 1, v___x_2606_);
v___x_2608_ = v___x_2570_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v_fst_2568_);
lean_ctor_set(v_reuseFailAlloc_2613_, 1, v___x_2606_);
v___x_2608_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
lean_object* v___x_2610_; 
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 1, v_a_2560_);
lean_ctor_set(v___x_2566_, 0, v___x_2608_);
v___x_2610_ = v___x_2566_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2612_; 
v_reuseFailAlloc_2612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2612_, 0, v___x_2608_);
lean_ctor_set(v_reuseFailAlloc_2612_, 1, v_a_2560_);
v___x_2610_ = v_reuseFailAlloc_2612_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
v_a_2559_ = v_tail_2564_;
v_a_2560_ = v___x_2610_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2561_; 
v___x_2561_ = l_List_reverse___redArg(v_a_2560_);
return v___x_2561_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4(lean_object* v_init_2618_, lean_object* v_x_2619_){
_start:
{
if (!lean_is_scalar(v_x_2619_))
{
lean_object* v_k_2620_; lean_object* v_v_2621_; lean_object* v_l_2622_; lean_object* v_r_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v_k_2620_ = lean_ctor_get(v_x_2619_, 1);
v_v_2621_ = lean_ctor_get(v_x_2619_, 2);
v_l_2622_ = lean_ctor_get(v_x_2619_, 3);
v_r_2623_ = lean_ctor_get(v_x_2619_, 4);
v___x_2624_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4(v_init_2618_, v_r_2623_);
lean_inc(v_v_2621_);
lean_inc(v_k_2620_);
v___x_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2625_, 0, v_k_2620_);
lean_ctor_set(v___x_2625_, 1, v_v_2621_);
v___x_2626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2626_, 0, v___x_2625_);
lean_ctor_set(v___x_2626_, 1, v___x_2624_);
v_init_2618_ = v___x_2626_;
v_x_2619_ = v_l_2622_;
goto _start;
}
else
{
return v_init_2618_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4___boxed(lean_object* v_init_2628_, lean_object* v_x_2629_){
_start:
{
lean_object* v_res_2630_; 
v_res_2630_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4(v_init_2628_, v_x_2629_);
lean_dec(v_x_2629_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanIleanInfoParams_toJson(lean_object* v_x_2631_){
_start:
{
lean_object* v_version_2632_; lean_object* v_references_2633_; lean_object* v_decls_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___y_2643_; lean_object* v_a_2658_; lean_object* v___x_2659_; lean_object* v_a_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2667_; 
v_version_2632_ = lean_ctor_get(v_x_2631_, 0);
lean_inc(v_version_2632_);
v_references_2633_ = lean_ctor_get(v_x_2631_, 1);
lean_inc(v_references_2633_);
v_decls_2634_ = lean_ctor_get(v_x_2631_, 2);
lean_inc(v_decls_2634_);
lean_dec_ref(v_x_2631_);
v___x_2635_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__0));
v___x_2636_ = l_Lean_JsonNumber_fromNat(v_version_2632_);
v___x_2637_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2636_);
v___x_2638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2635_);
lean_ctor_set(v___x_2638_, 1, v___x_2637_);
v___x_2639_ = lean_box(0);
v___x_2640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2638_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
v___x_2641_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__6));
v_a_2658_ = ((lean_object*)(l_Lean_Lsp_instToJsonModuleRefs___lam__2___closed__0));
v___x_2659_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__6(v_a_2658_, v_references_2633_);
v_a_2660_ = lean_ctor_get(v___x_2659_, 0);
v_isSharedCheck_2667_ = !lean_is_exclusive(v___x_2659_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2662_ = v___x_2659_;
v_isShared_2663_ = v_isSharedCheck_2667_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_a_2660_);
lean_dec(v___x_2659_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2667_;
goto v_resetjp_2661_;
}
v___jp_2642_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___x_2644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2641_);
lean_ctor_set(v___x_2644_, 1, v___y_2643_);
v___x_2645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2644_);
lean_ctor_set(v___x_2645_, 1, v___x_2639_);
v___x_2646_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIleanInfoParams_fromJson___closed__11));
v___x_2647_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__4(v___x_2639_, v_decls_2634_);
lean_dec(v_decls_2634_);
v___x_2648_ = l_List_mapTR_loop___at___00Lean_Lsp_instToJsonLeanIleanInfoParams_toJson_spec__5(v___x_2647_, v___x_2639_);
v___x_2649_ = l_Lean_Json_mkObj(v___x_2648_);
lean_dec(v___x_2648_);
v___x_2650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2646_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2650_);
lean_ctor_set(v___x_2651_, 1, v___x_2639_);
v___x_2652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
lean_ctor_set(v___x_2652_, 1, v___x_2639_);
v___x_2653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2653_, 0, v___x_2645_);
lean_ctor_set(v___x_2653_, 1, v___x_2652_);
v___x_2654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2654_, 0, v___x_2640_);
lean_ctor_set(v___x_2654_, 1, v___x_2653_);
v___x_2655_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_2656_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_2654_, v___x_2655_);
v___x_2657_ = l_Lean_Json_mkObj(v___x_2656_);
lean_dec(v___x_2656_);
return v___x_2657_;
}
v_resetjp_2661_:
{
lean_object* v___x_2665_; 
if (v_isShared_2663_ == 0)
{
lean_ctor_set_tag(v___x_2662_, 4);
v___x_2665_ = v___x_2662_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v_a_2660_);
v___x_2665_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
v___y_2643_ = v___x_2665_;
goto v___jp_2642_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1(size_t v_sz_2670_, size_t v_i_2671_, lean_object* v_bs_2672_){
_start:
{
uint8_t v___x_2673_; 
v___x_2673_ = lean_usize_dec_lt(v_i_2671_, v_sz_2670_);
if (v___x_2673_ == 0)
{
uint8_t v_tag_2674_; 
v_tag_2674_ = 1;
struct lean_results_1 _res = {v_bs_2672_, v_tag_2674_};
return _res;
}
else
{
lean_object* v_v_2675_; lean_object* v___y_2676_; uint8_t v___y_2677_; 
v_v_2675_ = lean_array_uget_borrowed(v_bs_2672_, v_i_2671_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_2675_);
v___y_2676_ = _res.v0;
v___y_2677_ = _res.v1;
}
if (v___y_2677_ == 0)
{
uint8_t v_tag_2678_; 
lean_dec_ref(v_bs_2672_);
v_tag_2678_ = 0;
struct lean_results_1 _res = {v___y_2676_, v_tag_2678_};
return _res;
}
else
{
lean_object* v___x_2679_; lean_object* v_bs_x27_2680_; size_t v___x_2681_; size_t v___x_2682_; lean_object* v___x_2683_; 
v___x_2679_ = lean_unsigned_to_nat(0u);
v_bs_x27_2680_ = lean_array_uset(v_bs_2672_, v_i_2671_, v___x_2679_);
v___x_2681_ = ((size_t)1ULL);
v___x_2682_ = lean_usize_add(v_i_2671_, v___x_2681_);
v___x_2683_ = lean_array_uset(v_bs_x27_2680_, v_i_2671_, v___y_2676_);
v_i_2671_ = v___x_2682_;
v_bs_2672_ = v___x_2683_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_2686_, lean_object* v_i_2687_, lean_object* v_bs_2688_){
_start:
{
size_t v_sz_boxed_2689_; size_t v_i_boxed_2690_; lean_object* v_res_2691_; 
v_sz_boxed_2689_ = lean_unbox_usize(v_sz_2686_);
lean_dec(v_sz_2686_);
v_i_boxed_2690_ = lean_unbox_usize(v_i_2687_);
lean_dec(v_i_2687_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_2689_, v_i_boxed_2690_, v_bs_2688_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
return v_res_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0(lean_object* v_x_2692_){
_start:
{
if (lean_obj_tag(v_x_2692_) == 4)
{
lean_object* v_elems_2693_; size_t v_sz_2694_; size_t v___x_2695_; 
v_elems_2693_ = lean_ctor_get(v_x_2692_, 0);
lean_inc_ref(v_elems_2693_);
lean_dec_ref_known(v_x_2692_, 1);
v_sz_2694_ = lean_array_size(v_elems_2693_);
v___x_2695_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0_spec__1(v_sz_2694_, v___x_2695_, v_elems_2693_);
}
else
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; uint8_t v_tag_2704_; 
v___x_2698_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_2699_ = lean_unsigned_to_nat(80u);
v___x_2700_ = l_Lean_Json_pretty(v_x_2692_, v___x_2699_);
v___x_2701_ = lean_string_append(v___x_2698_, v___x_2700_);
lean_dec_ref(v___x_2700_);
v___x_2702_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_2703_ = lean_string_append(v___x_2701_, v___x_2702_);
v_tag_2704_ = 0;
struct lean_results_1 _res = {v___x_2703_, v_tag_2704_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0___boxed(lean_object* v_x_2705_){
_start:
{
lean_object* v_res_2706_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0(v_x_2705_);
v_res_2706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2706_, 0, _res.v0);
}
return v_res_2706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0(lean_object* v_j_2707_, lean_object* v_k_2708_){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Lean_Json_getObjValD(v_j_2707_, v_k_2708_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0_spec__0(v___x_2709_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0___boxed(lean_object* v_j_2712_, lean_object* v_k_2713_){
_start:
{
lean_object* v_res_2714_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0(v_j_2712_, v_k_2713_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec_ref(v_k_2713_);
lean_dec(v_j_2712_);
return v_res_2714_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2721_ = 1;
v___x_2722_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__2));
v___x_2723_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2722_, v___x_2721_);
return v___x_2723_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2724_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_2725_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__3);
v___x_2726_ = lean_string_append(v___x_2725_, v___x_2724_);
return v___x_2726_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2729_ = 1;
v___x_2730_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__5));
v___x_2731_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2730_, v___x_2729_);
return v___x_2731_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2732_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__6);
v___x_2733_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__4);
v___x_2734_ = lean_string_append(v___x_2733_, v___x_2732_);
return v___x_2734_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2735_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_2736_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__7);
v___x_2737_ = lean_string_append(v___x_2736_, v___x_2735_);
return v___x_2737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson(lean_object* v_json_2738_){
_start:
{
lean_object* v___x_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v___x_2739_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson_spec__0(v_json_2738_, v___x_2739_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v_tag_2744_; 
v___x_2742_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__8);
v___x_2743_ = lean_string_append(v___x_2742_, v___y_2740_);
lean_dec(v___y_2740_);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v___x_2743_, v_tag_2744_};
return _res;
}
else
{
uint8_t v_tag_2745_; 
v_tag_2745_ = 1;
struct lean_results_1 _res = {v___y_2740_, v_tag_2745_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___boxed(lean_object* v_json_2746_){
_start:
{
lean_object* v_res_2747_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson(v_json_2746_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v_json_2746_);
return v_res_2747_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0(size_t v_sz_2750_, size_t v_i_2751_, lean_object* v_bs_2752_){
_start:
{
uint8_t v___x_2753_; 
v___x_2753_ = lean_usize_dec_lt(v_i_2751_, v_sz_2750_);
if (v___x_2753_ == 0)
{
return v_bs_2752_;
}
else
{
lean_object* v_v_2754_; lean_object* v___x_2755_; lean_object* v_bs_x27_2756_; lean_object* v___x_2757_; size_t v___x_2758_; size_t v___x_2759_; lean_object* v___x_2760_; 
v_v_2754_ = lean_array_uget(v_bs_2752_, v_i_2751_);
v___x_2755_ = lean_unsigned_to_nat(0u);
v_bs_x27_2756_ = lean_array_uset(v_bs_2752_, v_i_2751_, v___x_2755_);
v___x_2757_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2757_, 0, v_v_2754_);
v___x_2758_ = ((size_t)1ULL);
v___x_2759_ = lean_usize_add(v_i_2751_, v___x_2758_);
v___x_2760_ = lean_array_uset(v_bs_x27_2756_, v_i_2751_, v___x_2757_);
v_i_2751_ = v___x_2759_;
v_bs_2752_ = v___x_2760_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0___boxed(lean_object* v_sz_2762_, lean_object* v_i_2763_, lean_object* v_bs_2764_){
_start:
{
size_t v_sz_boxed_2765_; size_t v_i_boxed_2766_; lean_object* v_res_2767_; 
v_sz_boxed_2765_ = lean_unbox_usize(v_sz_2762_);
lean_dec(v_sz_2762_);
v_i_boxed_2766_ = lean_unbox_usize(v_i_2763_);
lean_dec(v_i_2763_);
v_res_2767_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0(v_sz_boxed_2765_, v_i_boxed_2766_, v_bs_2764_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0(lean_object* v_a_2768_){
_start:
{
size_t v_sz_2769_; size_t v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; 
v_sz_2769_ = lean_array_size(v_a_2768_);
v___x_2770_ = ((size_t)0ULL);
v___x_2771_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0_spec__0(v_sz_2769_, v___x_2770_, v_a_2768_);
v___x_2772_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanImportClosureParams_toJson(lean_object* v_x_2773_){
_start:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2774_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanImportClosureParams_fromJson___closed__0));
v___x_2775_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanImportClosureParams_toJson_spec__0(v_x_2773_);
v___x_2776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2776_, 0, v___x_2774_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
v___x_2777_ = lean_box(0);
v___x_2778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2776_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
v___x_2779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2778_);
lean_ctor_set(v___x_2779_, 1, v___x_2777_);
v___x_2780_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_2781_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_2779_, v___x_2780_);
v___x_2782_ = l_Lean_Json_mkObj(v___x_2781_);
lean_dec(v___x_2781_);
return v___x_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(lean_object* v_j_2785_, lean_object* v_k_2786_){
_start:
{
lean_object* v___x_2787_; lean_object* v___y_2788_; uint8_t v___y_2789_; 
v___x_2787_ = l_Lean_Json_getObjValD(v_j_2785_, v_k_2786_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_2787_);
v___y_2788_ = _res.v0;
v___y_2789_ = _res.v1;
}
lean_dec(v___x_2787_);
struct lean_results_1 _res = {v___y_2788_, v___y_2789_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0___boxed(lean_object* v_j_2790_, lean_object* v_k_2791_){
_start:
{
lean_object* v_res_2792_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(v_j_2790_, v_k_2791_);
v_res_2792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2792_, 0, _res.v0);
}
lean_dec_ref(v_k_2791_);
lean_dec(v_j_2790_);
return v_res_2792_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2799_ = 1;
v___x_2800_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__2));
v___x_2801_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2800_, v___x_2799_);
return v___x_2801_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; 
v___x_2802_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_2803_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__3);
v___x_2804_ = lean_string_append(v___x_2803_, v___x_2802_);
return v___x_2804_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2807_ = 1;
v___x_2808_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__5));
v___x_2809_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2808_, v___x_2807_);
return v___x_2809_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2810_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__6);
v___x_2811_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__4);
v___x_2812_ = lean_string_append(v___x_2811_, v___x_2810_);
return v___x_2812_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2813_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_2814_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__7);
v___x_2815_ = lean_string_append(v___x_2814_, v___x_2813_);
return v___x_2815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson(lean_object* v_json_2816_){
_start:
{
lean_object* v___x_2817_; lean_object* v___y_2818_; uint8_t v___y_2819_; 
v___x_2817_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(v_json_2816_, v___x_2817_);
v___y_2818_ = _res.v0;
v___y_2819_ = _res.v1;
}
if (v___y_2819_ == 0)
{
lean_object* v___x_2820_; lean_object* v___x_2821_; uint8_t v_tag_2822_; 
v___x_2820_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__8);
v___x_2821_ = lean_string_append(v___x_2820_, v___y_2818_);
lean_dec(v___y_2818_);
v_tag_2822_ = 0;
struct lean_results_1 _res = {v___x_2821_, v_tag_2822_};
return _res;
}
else
{
uint8_t v_tag_2823_; 
v_tag_2823_ = 1;
struct lean_results_1 _res = {v___y_2818_, v_tag_2823_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___boxed(lean_object* v_json_2824_){
_start:
{
lean_object* v_res_2825_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson(v_json_2824_);
v_res_2825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2825_, 0, _res.v0);
}
lean_dec(v_json_2824_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanStaleDependencyParams_toJson(lean_object* v_x_2828_){
_start:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2829_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson___closed__0));
v___x_2830_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2830_, 0, v_x_2828_);
v___x_2831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2831_, 0, v___x_2829_);
lean_ctor_set(v___x_2831_, 1, v___x_2830_);
v___x_2832_ = lean_box(0);
v___x_2833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2833_, 0, v___x_2831_);
lean_ctor_set(v___x_2833_, 1, v___x_2832_);
v___x_2834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2833_);
lean_ctor_set(v___x_2834_, 1, v___x_2832_);
v___x_2835_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_2836_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_2834_, v___x_2835_);
v___x_2837_ = l_Lean_Json_mkObj(v___x_2836_);
lean_dec(v___x_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorIdx___impl(lean_object* v_x_2840_){
_start:
{
lean_object* v___x_2841_; 
v___x_2841_ = lean_obj_tag_nat(v_x_2840_);
return v___x_2841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorIdx___impl___boxed(lean_object* v_x_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l_Lean_Lsp_OpenNamespace_ctorIdx___impl(v_x_2842_);
lean_dec_ref(v_x_2842_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim___redArg(lean_object* v_t_2844_, lean_object* v_k_2845_){
_start:
{
if (lean_ptr_tag(v_t_2844_) == 0)
{
lean_object* v_namespace_2846_; lean_object* v_exceptions_2847_; lean_object* v___x_2848_; 
v_namespace_2846_ = lean_ctor_get(v_t_2844_, 0);
lean_inc(v_namespace_2846_);
v_exceptions_2847_ = lean_ctor_get(v_t_2844_, 1);
lean_inc_ref(v_exceptions_2847_);
lean_dec_ref_known(v_t_2844_, 2);
v___x_2848_ = lean_apply_2(v_k_2845_, v_namespace_2846_, v_exceptions_2847_);
return v___x_2848_;
}
else
{
lean_object* v_from_2849_; lean_object* v_to_2850_; lean_object* v___x_2851_; 
v_from_2849_ = lean_ctor_get(v_t_2844_, 0);
lean_inc(v_from_2849_);
v_to_2850_ = lean_ctor_get(v_t_2844_, 1);
lean_inc(v_to_2850_);
lean_dec_ref_known(v_t_2844_, 2);
v___x_2851_ = lean_apply_2(v_k_2845_, v_from_2849_, v_to_2850_);
return v___x_2851_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim(lean_object* v_motive_2852_, lean_object* v_ctorIdx_2853_, lean_object* v_t_2854_, lean_object* v_h_2855_, lean_object* v_k_2856_){
_start:
{
lean_object* v___x_2857_; 
v___x_2857_ = l_Lean_Lsp_OpenNamespace_ctorElim___redArg(v_t_2854_, v_k_2856_);
return v___x_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_ctorElim___boxed(lean_object* v_motive_2858_, lean_object* v_ctorIdx_2859_, lean_object* v_t_2860_, lean_object* v_h_2861_, lean_object* v_k_2862_){
_start:
{
lean_object* v_res_2863_; 
v_res_2863_ = l_Lean_Lsp_OpenNamespace_ctorElim(v_motive_2858_, v_ctorIdx_2859_, v_t_2860_, v_h_2861_, v_k_2862_);
lean_dec(v_ctorIdx_2859_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_allExcept_elim___redArg(lean_object* v_t_2864_, lean_object* v_allExcept_2865_){
_start:
{
lean_object* v___x_2866_; 
v___x_2866_ = l_Lean_Lsp_OpenNamespace_ctorElim___redArg(v_t_2864_, v_allExcept_2865_);
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_allExcept_elim(lean_object* v_motive_2867_, lean_object* v_t_2868_, lean_object* v_h_2869_, lean_object* v_allExcept_2870_){
_start:
{
lean_object* v___x_2871_; 
v___x_2871_ = l_Lean_Lsp_OpenNamespace_ctorElim___redArg(v_t_2868_, v_allExcept_2870_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_renamed_elim___redArg(lean_object* v_t_2872_, lean_object* v_renamed_2873_){
_start:
{
lean_object* v___x_2874_; 
v___x_2874_ = l_Lean_Lsp_OpenNamespace_ctorElim___redArg(v_t_2872_, v_renamed_2873_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_OpenNamespace_renamed_elim(lean_object* v_motive_2875_, lean_object* v_t_2876_, lean_object* v_h_2877_, lean_object* v_renamed_2878_){
_start:
{
lean_object* v___x_2879_; 
v___x_2879_ = l_Lean_Lsp_OpenNamespace_ctorElim___redArg(v_t_2876_, v_renamed_2878_);
return v___x_2879_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0(size_t v_sz_2880_, size_t v_i_2881_, lean_object* v_bs_2882_){
_start:
{
uint8_t v___x_2883_; 
v___x_2883_ = lean_usize_dec_lt(v_i_2881_, v_sz_2880_);
if (v___x_2883_ == 0)
{
uint8_t v_tag_2884_; 
v_tag_2884_ = 1;
struct lean_results_1 _res = {v_bs_2882_, v_tag_2884_};
return _res;
}
else
{
lean_object* v_v_2885_; lean_object* v___y_2886_; uint8_t v___y_2887_; 
v_v_2885_ = lean_array_uget_borrowed(v_bs_2882_, v_i_2881_);
lean_inc(v_v_2885_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_v_2885_);
v___y_2886_ = _res.v0;
v___y_2887_ = _res.v1;
}
if (v___y_2887_ == 0)
{
uint8_t v_tag_2888_; 
lean_dec_ref(v_bs_2882_);
v_tag_2888_ = 0;
struct lean_results_1 _res = {v___y_2886_, v_tag_2888_};
return _res;
}
else
{
lean_object* v___x_2889_; lean_object* v_bs_x27_2890_; size_t v___x_2891_; size_t v___x_2892_; lean_object* v___x_2893_; 
v___x_2889_ = lean_unsigned_to_nat(0u);
v_bs_x27_2890_ = lean_array_uset(v_bs_2882_, v_i_2881_, v___x_2889_);
v___x_2891_ = ((size_t)1ULL);
v___x_2892_ = lean_usize_add(v_i_2881_, v___x_2891_);
v___x_2893_ = lean_array_uset(v_bs_x27_2890_, v_i_2881_, v___y_2886_);
v_i_2881_ = v___x_2892_;
v_bs_2882_ = v___x_2893_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0___boxed(lean_object* v_sz_2896_, lean_object* v_i_2897_, lean_object* v_bs_2898_){
_start:
{
size_t v_sz_boxed_2899_; size_t v_i_boxed_2900_; lean_object* v_res_2901_; 
v_sz_boxed_2899_ = lean_unbox_usize(v_sz_2896_);
lean_dec(v_sz_2896_);
v_i_boxed_2900_ = lean_unbox_usize(v_i_2897_);
lean_dec(v_i_2897_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0(v_sz_boxed_2899_, v_i_boxed_2900_, v_bs_2898_);
v_res_2901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2901_, 0, _res.v0);
}
return v_res_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0(lean_object* v_x_2902_){
_start:
{
if (lean_obj_tag(v_x_2902_) == 4)
{
lean_object* v_elems_2903_; size_t v_sz_2904_; size_t v___x_2905_; 
v_elems_2903_ = lean_ctor_get(v_x_2902_, 0);
lean_inc_ref(v_elems_2903_);
lean_dec_ref_known(v_x_2902_, 1);
v_sz_2904_ = lean_array_size(v_elems_2903_);
v___x_2905_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0_spec__0(v_sz_2904_, v___x_2905_, v_elems_2903_);
}
else
{
lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; uint8_t v_tag_2914_; 
v___x_2908_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_2909_ = lean_unsigned_to_nat(80u);
v___x_2910_ = l_Lean_Json_pretty(v_x_2902_, v___x_2909_);
v___x_2911_ = lean_string_append(v___x_2908_, v___x_2910_);
lean_dec_ref(v___x_2910_);
v___x_2912_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_2913_ = lean_string_append(v___x_2911_, v___x_2912_);
v_tag_2914_ = 0;
struct lean_results_1 _res = {v___x_2913_, v_tag_2914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0___boxed(lean_object* v_x_2915_){
_start:
{
lean_object* v_res_2916_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0(v_x_2915_);
v_res_2916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2916_, 0, _res.v0);
}
return v_res_2916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonOpenNamespace_fromJson(lean_object* v_json_2953_){
_start:
{
lean_object* v___x_2954_; 
lean_inc(v_json_2953_);
v___x_2954_ = l_Lean_Json_getTag_x3f(v_json_2953_);
if (!lean_is_scalar(v___x_2954_))
{
lean_object* v_val_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; 
v_val_2956_ = lean_ctor_get(v___x_2954_, 0);
lean_inc(v_val_2956_);
lean_dec_ref_known(v___x_2954_, 1);
v___x_2957_ = lean_box(0);
v___x_2958_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__2));
v___x_2959_ = lean_string_dec_eq(v_val_2956_, v___x_2958_);
if (v___x_2959_ == 0)
{
lean_object* v___x_2960_; uint8_t v___x_2961_; 
v___x_2960_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__3));
v___x_2961_ = lean_string_dec_eq(v_val_2956_, v___x_2960_);
lean_dec(v_val_2956_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; 
lean_dec(v_json_2953_);
v___x_2962_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2962_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2962_);
lean_dec_ref(v___x_2962_);
return _res;
}
else
{
lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2963_ = lean_unsigned_to_nat(2u);
v___x_2964_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_2953_, v___x_2960_, v___x_2963_, v___x_2964_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
lean_dec(v_json_2953_);
if (v___y_2966_ == 0)
{
uint8_t v_tag_2967_; 
v_tag_2967_ = 0;
struct lean_results_1 _res = {v___y_2965_, v_tag_2967_};
return _res;
}
else
{
lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___y_2970_; uint8_t v___y_2971_; 
v___x_2968_ = lean_unsigned_to_nat(0u);
v___x_2969_ = lean_array_get_borrowed(v___x_2957_, v___y_2965_, v___x_2968_);
lean_inc(v___x_2969_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v___x_2969_);
v___y_2970_ = _res.v0;
v___y_2971_ = _res.v1;
}
if (v___y_2971_ == 0)
{
uint8_t v_tag_2972_; 
lean_dec(v___y_2965_);
v_tag_2972_ = 0;
struct lean_results_1 _res = {v___y_2970_, v_tag_2972_};
return _res;
}
else
{
lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___y_2975_; uint8_t v___y_2976_; 
v___x_2973_ = lean_unsigned_to_nat(1u);
v___x_2974_ = lean_array_get(v___x_2957_, v___y_2965_, v___x_2973_);
lean_dec(v___y_2965_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_instFromJsonOpenNamespace_fromJson_spec__0(v___x_2974_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
if (v___y_2976_ == 0)
{
uint8_t v_tag_2977_; 
lean_dec(v___y_2970_);
v_tag_2977_ = 0;
struct lean_results_1 _res = {v___y_2975_, v_tag_2977_};
return _res;
}
else
{
lean_object* v___x_2978_; uint8_t v_tag_2979_; 
v___x_2978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2978_, 0, v___y_2970_);
lean_ctor_set(v___x_2978_, 1, v___y_2975_);
v_tag_2979_ = 1;
struct lean_results_1 _res = {v___x_2978_, v_tag_2979_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___y_2982_; uint8_t v___y_2983_; 
lean_dec(v_val_2956_);
v___x_2980_ = lean_unsigned_to_nat(2u);
v___x_2981_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__17));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_2953_, v___x_2958_, v___x_2980_, v___x_2981_);
v___y_2982_ = _res.v0;
v___y_2983_ = _res.v1;
}
lean_dec(v_json_2953_);
if (v___y_2983_ == 0)
{
uint8_t v_tag_2984_; 
v_tag_2984_ = 0;
struct lean_results_1 _res = {v___y_2982_, v_tag_2984_};
return _res;
}
else
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___y_2987_; uint8_t v___y_2988_; 
v___x_2985_ = lean_unsigned_to_nat(0u);
v___x_2986_ = lean_array_get_borrowed(v___x_2957_, v___y_2982_, v___x_2985_);
lean_inc(v___x_2986_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v___x_2986_);
v___y_2987_ = _res.v0;
v___y_2988_ = _res.v1;
}
if (v___y_2988_ == 0)
{
uint8_t v_tag_2989_; 
lean_dec(v___y_2982_);
v_tag_2989_ = 0;
struct lean_results_1 _res = {v___y_2987_, v_tag_2989_};
return _res;
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___y_2992_; uint8_t v___y_2993_; 
v___x_2990_ = lean_unsigned_to_nat(1u);
v___x_2991_ = lean_array_get(v___x_2957_, v___y_2982_, v___x_2990_);
lean_dec(v___y_2982_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v___x_2991_);
v___y_2992_ = _res.v0;
v___y_2993_ = _res.v1;
}
if (v___y_2993_ == 0)
{
uint8_t v_tag_2994_; 
lean_dec(v___y_2987_);
v_tag_2994_ = 0;
struct lean_results_1 _res = {v___y_2992_, v_tag_2994_};
return _res;
}
else
{
lean_object* v___x_2995_; uint8_t v_tag_2996_; 
v___x_2995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2995_, 0, v___y_2987_);
lean_ctor_set(v___x_2995_, 1, v___y_2992_);
v_tag_2996_ = 1;
struct lean_results_1 _res = {v___x_2995_, v_tag_2996_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2955_; 
lean_dec(v_json_2953_);
v___x_2955_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2955_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2955_);
lean_dec_ref(v___x_2955_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___boxed(lean_object* v_json_2997_){
_start:
{
lean_object* v_res_2998_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonOpenNamespace_fromJson(v_json_2997_);
v_res_2998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2998_, 0, _res.v0);
}
return v_res_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0(size_t v_sz_3001_, size_t v_i_3002_, lean_object* v_bs_3003_){
_start:
{
uint8_t v___x_3004_; 
v___x_3004_ = lean_usize_dec_lt(v_i_3002_, v_sz_3001_);
if (v___x_3004_ == 0)
{
return v_bs_3003_;
}
else
{
lean_object* v_v_3005_; lean_object* v___x_3006_; lean_object* v_bs_x27_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; size_t v___x_3010_; size_t v___x_3011_; lean_object* v___x_3012_; 
v_v_3005_ = lean_array_uget(v_bs_3003_, v_i_3002_);
v___x_3006_ = lean_unsigned_to_nat(0u);
v_bs_x27_3007_ = lean_array_uset(v_bs_3003_, v_i_3002_, v___x_3006_);
v___x_3008_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_3005_, v___x_3004_);
v___x_3009_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3009_, 0, v___x_3008_);
v___x_3010_ = ((size_t)1ULL);
v___x_3011_ = lean_usize_add(v_i_3002_, v___x_3010_);
v___x_3012_ = lean_array_uset(v_bs_x27_3007_, v_i_3002_, v___x_3009_);
v_i_3002_ = v___x_3011_;
v_bs_3003_ = v___x_3012_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0___boxed(lean_object* v_sz_3014_, lean_object* v_i_3015_, lean_object* v_bs_3016_){
_start:
{
size_t v_sz_boxed_3017_; size_t v_i_boxed_3018_; lean_object* v_res_3019_; 
v_sz_boxed_3017_ = lean_unbox_usize(v_sz_3014_);
lean_dec(v_sz_3014_);
v_i_boxed_3018_ = lean_unbox_usize(v_i_3015_);
lean_dec(v_i_3015_);
v_res_3019_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0(v_sz_boxed_3017_, v_i_boxed_3018_, v_bs_3016_);
return v_res_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0(lean_object* v_a_3020_){
_start:
{
size_t v_sz_3021_; size_t v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
v_sz_3021_ = lean_array_size(v_a_3020_);
v___x_3022_ = ((size_t)0ULL);
v___x_3023_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0_spec__0(v_sz_3021_, v___x_3022_, v_a_3020_);
v___x_3024_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3024_, 0, v___x_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonOpenNamespace_toJson(lean_object* v_x_3025_){
_start:
{
if (lean_ptr_tag(v_x_3025_) == 0)
{
lean_object* v_namespace_3026_; lean_object* v_exceptions_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3049_; 
v_namespace_3026_ = lean_ctor_get(v_x_3025_, 0);
v_exceptions_3027_ = lean_ctor_get(v_x_3025_, 1);
v_isSharedCheck_3049_ = !lean_is_exclusive(v_x_3025_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3029_ = v_x_3025_;
v_isShared_3030_ = v_isSharedCheck_3049_;
goto v_resetjp_3028_;
}
else
{
lean_inc(v_exceptions_3027_);
lean_inc(v_namespace_3026_);
lean_dec(v_x_3025_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3049_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
lean_object* v___x_3031_; lean_object* v___x_3032_; uint8_t v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3037_; 
v___x_3031_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__3));
v___x_3032_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__6));
v___x_3033_ = 1;
v___x_3034_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_namespace_3026_, v___x_3033_);
v___x_3035_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3035_, 0, v___x_3034_);
if (v_isShared_3030_ == 0)
{
lean_ctor_set(v___x_3029_, 1, v___x_3035_);
lean_ctor_set(v___x_3029_, 0, v___x_3032_);
v___x_3037_ = v___x_3029_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v___x_3032_);
lean_ctor_set(v_reuseFailAlloc_3048_, 1, v___x_3035_);
v___x_3037_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3038_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__8));
v___x_3039_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonOpenNamespace_toJson_spec__0(v_exceptions_3027_);
v___x_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3038_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
v___x_3041_ = lean_box(0);
v___x_3042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3040_);
lean_ctor_set(v___x_3042_, 1, v___x_3041_);
v___x_3043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3043_, 0, v___x_3037_);
lean_ctor_set(v___x_3043_, 1, v___x_3042_);
v___x_3044_ = l_Lean_Json_mkObj(v___x_3043_);
lean_dec_ref_known(v___x_3043_, 2);
v___x_3045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3045_, 0, v___x_3031_);
lean_ctor_set(v___x_3045_, 1, v___x_3044_);
v___x_3046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3046_, 0, v___x_3045_);
lean_ctor_set(v___x_3046_, 1, v___x_3041_);
v___x_3047_ = l_Lean_Json_mkObj(v___x_3046_);
lean_dec_ref_known(v___x_3046_, 2);
return v___x_3047_;
}
}
}
else
{
lean_object* v_from_3050_; lean_object* v_to_3051_; lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3074_; 
v_from_3050_ = lean_ctor_get(v_x_3025_, 0);
v_to_3051_ = lean_ctor_get(v_x_3025_, 1);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_x_3025_);
if (v_isSharedCheck_3074_ == 0)
{
v___x_3053_ = v_x_3025_;
v_isShared_3054_ = v_isSharedCheck_3074_;
goto v_resetjp_3052_;
}
else
{
lean_inc(v_to_3051_);
lean_inc(v_from_3050_);
lean_dec(v_x_3025_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3074_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; uint8_t v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3061_; 
v___x_3055_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__2));
v___x_3056_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__12));
v___x_3057_ = 1;
v___x_3058_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_from_3050_, v___x_3057_);
v___x_3059_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3059_, 0, v___x_3058_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set_tag(v___x_3053_, 0);
lean_ctor_set(v___x_3053_, 1, v___x_3059_);
lean_ctor_set(v___x_3053_, 0, v___x_3056_);
v___x_3061_ = v___x_3053_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v___x_3059_);
v___x_3061_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3062_ = ((lean_object*)(l_Lean_Lsp_instFromJsonOpenNamespace_fromJson___closed__14));
v___x_3063_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_to_3051_, v___x_3057_);
v___x_3064_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3064_, 0, v___x_3063_);
v___x_3065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3062_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
v___x_3066_ = lean_box(0);
v___x_3067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3065_);
lean_ctor_set(v___x_3067_, 1, v___x_3066_);
v___x_3068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3061_);
lean_ctor_set(v___x_3068_, 1, v___x_3067_);
v___x_3069_ = l_Lean_Json_mkObj(v___x_3068_);
lean_dec_ref_known(v___x_3068_, 2);
v___x_3070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3070_, 0, v___x_3055_);
lean_ctor_set(v___x_3070_, 1, v___x_3069_);
v___x_3071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3070_);
lean_ctor_set(v___x_3071_, 1, v___x_3066_);
v___x_3072_ = l_Lean_Json_mkObj(v___x_3071_);
lean_dec_ref_known(v___x_3071_, 2);
return v___x_3072_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1(size_t v_sz_3077_, size_t v_i_3078_, lean_object* v_bs_3079_){
_start:
{
uint8_t v___x_3080_; 
v___x_3080_ = lean_usize_dec_lt(v_i_3078_, v_sz_3077_);
if (v___x_3080_ == 0)
{
uint8_t v_tag_3081_; 
v_tag_3081_ = 1;
struct lean_results_1 _res = {v_bs_3079_, v_tag_3081_};
return _res;
}
else
{
lean_object* v_v_3082_; lean_object* v___y_3083_; uint8_t v___y_3084_; 
v_v_3082_ = lean_array_uget_borrowed(v_bs_3079_, v_i_3078_);
lean_inc(v_v_3082_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonOpenNamespace_fromJson(v_v_3082_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
if (v___y_3084_ == 0)
{
uint8_t v_tag_3085_; 
lean_dec_ref(v_bs_3079_);
v_tag_3085_ = 0;
struct lean_results_1 _res = {v___y_3083_, v_tag_3085_};
return _res;
}
else
{
lean_object* v___x_3086_; lean_object* v_bs_x27_3087_; size_t v___x_3088_; size_t v___x_3089_; lean_object* v___x_3090_; 
v___x_3086_ = lean_unsigned_to_nat(0u);
v_bs_x27_3087_ = lean_array_uset(v_bs_3079_, v_i_3078_, v___x_3086_);
v___x_3088_ = ((size_t)1ULL);
v___x_3089_ = lean_usize_add(v_i_3078_, v___x_3088_);
v___x_3090_ = lean_array_uset(v_bs_x27_3087_, v_i_3078_, v___y_3083_);
v_i_3078_ = v___x_3089_;
v_bs_3079_ = v___x_3090_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_3093_, lean_object* v_i_3094_, lean_object* v_bs_3095_){
_start:
{
size_t v_sz_boxed_3096_; size_t v_i_boxed_3097_; lean_object* v_res_3098_; 
v_sz_boxed_3096_ = lean_unbox_usize(v_sz_3093_);
lean_dec(v_sz_3093_);
v_i_boxed_3097_ = lean_unbox_usize(v_i_3094_);
lean_dec(v_i_3094_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_3096_, v_i_boxed_3097_, v_bs_3095_);
v_res_3098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3098_, 0, _res.v0);
}
return v_res_3098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0(lean_object* v_x_3099_){
_start:
{
if (lean_obj_tag(v_x_3099_) == 4)
{
lean_object* v_elems_3100_; size_t v_sz_3101_; size_t v___x_3102_; 
v_elems_3100_ = lean_ctor_get(v_x_3099_, 0);
lean_inc_ref(v_elems_3100_);
lean_dec_ref_known(v_x_3099_, 1);
v_sz_3101_ = lean_array_size(v_elems_3100_);
v___x_3102_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0_spec__1(v_sz_3101_, v___x_3102_, v_elems_3100_);
}
else
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; uint8_t v_tag_3111_; 
v___x_3105_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_3106_ = lean_unsigned_to_nat(80u);
v___x_3107_ = l_Lean_Json_pretty(v_x_3099_, v___x_3106_);
v___x_3108_ = lean_string_append(v___x_3105_, v___x_3107_);
lean_dec_ref(v___x_3107_);
v___x_3109_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_3110_ = lean_string_append(v___x_3108_, v___x_3109_);
v_tag_3111_ = 0;
struct lean_results_1 _res = {v___x_3110_, v_tag_3111_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0___boxed(lean_object* v_x_3112_){
_start:
{
lean_object* v_res_3113_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0(v_x_3112_);
v_res_3113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3113_, 0, _res.v0);
}
return v_res_3113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0(lean_object* v_j_3114_, lean_object* v_k_3115_){
_start:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Lean_Json_getObjValD(v_j_3114_, v_k_3115_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0_spec__0(v___x_3116_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0___boxed(lean_object* v_j_3119_, lean_object* v_k_3120_){
_start:
{
lean_object* v_res_3121_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0(v_j_3119_, v_k_3120_);
v_res_3121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3121_, 0, _res.v0);
}
lean_dec_ref(v_k_3120_);
lean_dec(v_j_3119_);
return v_res_3121_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3128_ = 1;
v___x_3129_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__2));
v___x_3130_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3129_, v___x_3128_);
return v___x_3130_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; 
v___x_3131_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3132_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__3);
v___x_3133_ = lean_string_append(v___x_3132_, v___x_3131_);
return v___x_3133_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3136_ = 1;
v___x_3137_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__5));
v___x_3138_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3137_, v___x_3136_);
return v___x_3138_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3139_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__6);
v___x_3140_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4);
v___x_3141_ = lean_string_append(v___x_3140_, v___x_3139_);
return v___x_3141_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v___x_3142_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3143_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__7);
v___x_3144_ = lean_string_append(v___x_3143_, v___x_3142_);
return v___x_3144_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11(void){
_start:
{
uint8_t v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; 
v___x_3148_ = 1;
v___x_3149_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__10));
v___x_3150_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3149_, v___x_3148_);
return v___x_3150_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12(void){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3151_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__11);
v___x_3152_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__4);
v___x_3153_ = lean_string_append(v___x_3152_, v___x_3151_);
return v___x_3153_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3154_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3155_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__12);
v___x_3156_ = lean_string_append(v___x_3155_, v___x_3154_);
return v___x_3156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson(lean_object* v_json_3157_){
_start:
{
lean_object* v___x_3158_; lean_object* v___y_3159_; uint8_t v___y_3160_; 
v___x_3158_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(v_json_3157_, v___x_3158_);
v___y_3159_ = _res.v0;
v___y_3160_ = _res.v1;
}
if (v___y_3160_ == 0)
{
lean_object* v___x_3161_; lean_object* v___x_3162_; uint8_t v_tag_3163_; 
v___x_3161_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__8);
v___x_3162_ = lean_string_append(v___x_3161_, v___y_3159_);
lean_dec(v___y_3159_);
v_tag_3163_ = 0;
struct lean_results_1 _res = {v___x_3162_, v_tag_3163_};
return _res;
}
else
{
lean_object* v___x_3164_; lean_object* v___y_3165_; uint8_t v___y_3166_; 
v___x_3164_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanModuleQuery_fromJson_spec__0(v_json_3157_, v___x_3164_);
v___y_3165_ = _res.v0;
v___y_3166_ = _res.v1;
}
if (v___y_3166_ == 0)
{
lean_object* v___x_3167_; lean_object* v___x_3168_; uint8_t v_tag_3169_; 
lean_dec(v___y_3159_);
v___x_3167_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13, &l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13_once, _init_l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__13);
v___x_3168_ = lean_string_append(v___x_3167_, v___y_3165_);
lean_dec(v___y_3165_);
v_tag_3169_ = 0;
struct lean_results_1 _res = {v___x_3168_, v_tag_3169_};
return _res;
}
else
{
lean_object* v___x_3170_; uint8_t v_tag_3171_; 
v___x_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3170_, 0, v___y_3159_);
lean_ctor_set(v___x_3170_, 1, v___y_3165_);
v_tag_3171_ = 1;
struct lean_results_1 _res = {v___x_3170_, v_tag_3171_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___boxed(lean_object* v_json_3172_){
_start:
{
lean_object* v_res_3173_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson(v_json_3172_);
v_res_3173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3173_, 0, _res.v0);
}
lean_dec(v_json_3172_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0(size_t v_sz_3176_, size_t v_i_3177_, lean_object* v_bs_3178_){
_start:
{
uint8_t v___x_3179_; 
v___x_3179_ = lean_usize_dec_lt(v_i_3177_, v_sz_3176_);
if (v___x_3179_ == 0)
{
return v_bs_3178_;
}
else
{
lean_object* v_v_3180_; lean_object* v___x_3181_; lean_object* v_bs_x27_3182_; lean_object* v___x_3183_; size_t v___x_3184_; size_t v___x_3185_; lean_object* v___x_3186_; 
v_v_3180_ = lean_array_uget(v_bs_3178_, v_i_3177_);
v___x_3181_ = lean_unsigned_to_nat(0u);
v_bs_x27_3182_ = lean_array_uset(v_bs_3178_, v_i_3177_, v___x_3181_);
v___x_3183_ = l_Lean_Lsp_instToJsonOpenNamespace_toJson(v_v_3180_);
v___x_3184_ = ((size_t)1ULL);
v___x_3185_ = lean_usize_add(v_i_3177_, v___x_3184_);
v___x_3186_ = lean_array_uset(v_bs_x27_3182_, v_i_3177_, v___x_3183_);
v_i_3177_ = v___x_3185_;
v_bs_3178_ = v___x_3186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0___boxed(lean_object* v_sz_3188_, lean_object* v_i_3189_, lean_object* v_bs_3190_){
_start:
{
size_t v_sz_boxed_3191_; size_t v_i_boxed_3192_; lean_object* v_res_3193_; 
v_sz_boxed_3191_ = lean_unbox_usize(v_sz_3188_);
lean_dec(v_sz_3188_);
v_i_boxed_3192_ = lean_unbox_usize(v_i_3189_);
lean_dec(v_i_3189_);
v_res_3193_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0(v_sz_boxed_3191_, v_i_boxed_3192_, v_bs_3190_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0(lean_object* v_a_3194_){
_start:
{
size_t v_sz_3195_; size_t v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; 
v_sz_3195_ = lean_array_size(v_a_3194_);
v___x_3196_ = ((size_t)0ULL);
v___x_3197_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0_spec__0(v_sz_3195_, v___x_3196_, v_a_3194_);
v___x_3198_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3198_, 0, v___x_3197_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanModuleQuery_toJson(lean_object* v_x_3199_){
_start:
{
lean_object* v_identifier_3200_; lean_object* v_openNamespaces_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3221_; 
v_identifier_3200_ = lean_ctor_get(v_x_3199_, 0);
v_openNamespaces_3201_ = lean_ctor_get(v_x_3199_, 1);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_x_3199_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3203_ = v_x_3199_;
v_isShared_3204_ = v_isSharedCheck_3221_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_openNamespaces_3201_);
lean_inc(v_identifier_3200_);
lean_dec(v_x_3199_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3221_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3205_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__0));
v___x_3206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3206_, 0, v_identifier_3200_);
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 1, v___x_3206_);
lean_ctor_set(v___x_3203_, 0, v___x_3205_);
v___x_3208_ = v___x_3203_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___x_3205_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v___x_3206_);
v___x_3208_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3209_ = lean_box(0);
v___x_3210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3208_);
lean_ctor_set(v___x_3210_, 1, v___x_3209_);
v___x_3211_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson___closed__9));
v___x_3212_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanModuleQuery_toJson_spec__0(v_openNamespaces_3201_);
v___x_3213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3213_, 0, v___x_3211_);
lean_ctor_set(v___x_3213_, 1, v___x_3212_);
v___x_3214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
lean_ctor_set(v___x_3214_, 1, v___x_3209_);
v___x_3215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3215_, 0, v___x_3214_);
lean_ctor_set(v___x_3215_, 1, v___x_3209_);
v___x_3216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3216_, 0, v___x_3210_);
lean_ctor_set(v___x_3216_, 1, v___x_3215_);
v___x_3217_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_3218_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_3216_, v___x_3217_);
v___x_3219_ = l_Lean_Json_mkObj(v___x_3218_);
lean_dec(v___x_3218_);
return v___x_3219_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0(lean_object* v_j_3227_, lean_object* v_k_3228_){
_start:
{
lean_object* v___x_3229_; 
v___x_3229_ = l_Lean_Json_getObjValD(v_j_3227_, v_k_3228_);
switch(lean_obj_tag(v___x_3229_))
{
case 3:
{
lean_object* v_s_3230_; lean_object* v___x_3232_; uint8_t v_isShared_3233_; uint8_t v_isSharedCheck_3238_; 
v_s_3230_ = lean_ctor_get(v___x_3229_, 0);
v_isSharedCheck_3238_ = !lean_is_exclusive(v___x_3229_);
if (v_isSharedCheck_3238_ == 0)
{
v___x_3232_ = v___x_3229_;
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
else
{
lean_inc(v_s_3230_);
lean_dec(v___x_3229_);
v___x_3232_ = lean_box(0);
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
v_resetjp_3231_:
{
lean_object* v___x_3235_; 
if (v_isShared_3233_ == 0)
{
lean_ctor_set_tag(v___x_3232_, 0);
v___x_3235_ = v___x_3232_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v_s_3230_);
v___x_3235_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
uint8_t v_tag_3236_; 
v_tag_3236_ = 1;
struct lean_results_1 _res = {v___x_3235_, v_tag_3236_};
return _res;
}
}
}
case 2:
{
lean_object* v_n_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3247_; 
v_n_3239_ = lean_ctor_get(v___x_3229_, 0);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___x_3229_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3241_ = v___x_3229_;
v_isShared_3242_ = v_isSharedCheck_3247_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_n_3239_);
lean_dec(v___x_3229_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3247_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v___x_3244_; 
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
v___x_3244_ = v___x_3241_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_n_3239_);
v___x_3244_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
uint8_t v_tag_3245_; 
v_tag_3245_ = 1;
struct lean_results_1 _res = {v___x_3244_, v_tag_3245_};
return _res;
}
}
}
default: 
{
lean_object* v___x_3248_; 
lean_dec(v___x_3229_);
v___x_3248_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3248_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3248_);
lean_dec_ref(v___x_3248_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0___boxed(lean_object* v_j_3249_, lean_object* v_k_3250_){
_start:
{
lean_object* v_res_3251_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0(v_j_3249_, v_k_3250_);
v_res_3251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3251_, 0, _res.v0);
}
lean_dec_ref(v_k_3250_);
lean_dec(v_j_3249_);
return v_res_3251_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2(size_t v_sz_3252_, size_t v_i_3253_, lean_object* v_bs_3254_){
_start:
{
uint8_t v___x_3255_; 
v___x_3255_ = lean_usize_dec_lt(v_i_3253_, v_sz_3252_);
if (v___x_3255_ == 0)
{
uint8_t v_tag_3256_; 
v_tag_3256_ = 1;
struct lean_results_1 _res = {v_bs_3254_, v_tag_3256_};
return _res;
}
else
{
lean_object* v_v_3257_; lean_object* v___y_3258_; uint8_t v___y_3259_; 
v_v_3257_ = lean_array_uget_borrowed(v_bs_3254_, v_i_3253_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanModuleQuery_fromJson(v_v_3257_);
v___y_3258_ = _res.v0;
v___y_3259_ = _res.v1;
}
if (v___y_3259_ == 0)
{
uint8_t v_tag_3260_; 
lean_dec_ref(v_bs_3254_);
v_tag_3260_ = 0;
struct lean_results_1 _res = {v___y_3258_, v_tag_3260_};
return _res;
}
else
{
lean_object* v___x_3261_; lean_object* v_bs_x27_3262_; size_t v___x_3263_; size_t v___x_3264_; lean_object* v___x_3265_; 
v___x_3261_ = lean_unsigned_to_nat(0u);
v_bs_x27_3262_ = lean_array_uset(v_bs_3254_, v_i_3253_, v___x_3261_);
v___x_3263_ = ((size_t)1ULL);
v___x_3264_ = lean_usize_add(v_i_3253_, v___x_3263_);
v___x_3265_ = lean_array_uset(v_bs_x27_3262_, v_i_3253_, v___y_3258_);
v_i_3253_ = v___x_3264_;
v_bs_3254_ = v___x_3265_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_3268_, lean_object* v_i_3269_, lean_object* v_bs_3270_){
_start:
{
size_t v_sz_boxed_3271_; size_t v_i_boxed_3272_; lean_object* v_res_3273_; 
v_sz_boxed_3271_ = lean_unbox_usize(v_sz_3268_);
lean_dec(v_sz_3268_);
v_i_boxed_3272_ = lean_unbox_usize(v_i_3269_);
lean_dec(v_i_3269_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_3271_, v_i_boxed_3272_, v_bs_3270_);
v_res_3273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3273_, 0, _res.v0);
}
return v_res_3273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1(lean_object* v_x_3274_){
_start:
{
if (lean_obj_tag(v_x_3274_) == 4)
{
lean_object* v_elems_3275_; size_t v_sz_3276_; size_t v___x_3277_; 
v_elems_3275_ = lean_ctor_get(v_x_3274_, 0);
lean_inc_ref(v_elems_3275_);
lean_dec_ref_known(v_x_3274_, 1);
v_sz_3276_ = lean_array_size(v_elems_3275_);
v___x_3277_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1_spec__2(v_sz_3276_, v___x_3277_, v_elems_3275_);
}
else
{
lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; uint8_t v_tag_3286_; 
v___x_3280_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_3281_ = lean_unsigned_to_nat(80u);
v___x_3282_ = l_Lean_Json_pretty(v_x_3274_, v___x_3281_);
v___x_3283_ = lean_string_append(v___x_3280_, v___x_3282_);
lean_dec_ref(v___x_3282_);
v___x_3284_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_3285_ = lean_string_append(v___x_3283_, v___x_3284_);
v_tag_3286_ = 0;
struct lean_results_1 _res = {v___x_3285_, v_tag_3286_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1___boxed(lean_object* v_x_3287_){
_start:
{
lean_object* v_res_3288_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1(v_x_3287_);
v_res_3288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3288_, 0, _res.v0);
}
return v_res_3288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1(lean_object* v_j_3289_, lean_object* v_k_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l_Lean_Json_getObjValD(v_j_3289_, v_k_3290_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1_spec__1(v___x_3291_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1___boxed(lean_object* v_j_3294_, lean_object* v_k_3295_){
_start:
{
lean_object* v_res_3296_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1(v_j_3294_, v_k_3295_);
v_res_3296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3296_, 0, _res.v0);
}
lean_dec_ref(v_k_3295_);
lean_dec(v_j_3294_);
return v_res_3296_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3303_ = 1;
v___x_3304_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__2));
v___x_3305_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3304_, v___x_3303_);
return v___x_3305_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; 
v___x_3306_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3307_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__3);
v___x_3308_ = lean_string_append(v___x_3307_, v___x_3306_);
return v___x_3308_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; 
v___x_3311_ = 1;
v___x_3312_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__5));
v___x_3313_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3312_, v___x_3311_);
return v___x_3313_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3314_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__6);
v___x_3315_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4);
v___x_3316_ = lean_string_append(v___x_3315_, v___x_3314_);
return v___x_3316_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3317_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3318_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__7);
v___x_3319_ = lean_string_append(v___x_3318_, v___x_3317_);
return v___x_3319_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11(void){
_start:
{
uint8_t v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3323_ = 1;
v___x_3324_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__10));
v___x_3325_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3324_, v___x_3323_);
return v___x_3325_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12(void){
_start:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3326_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__11);
v___x_3327_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__4);
v___x_3328_ = lean_string_append(v___x_3327_, v___x_3326_);
return v___x_3328_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3329_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3330_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__12);
v___x_3331_ = lean_string_append(v___x_3330_, v___x_3329_);
return v___x_3331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson(lean_object* v_json_3332_){
_start:
{
lean_object* v___x_3333_; lean_object* v___y_3334_; uint8_t v___y_3335_; 
v___x_3333_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__0(v_json_3332_, v___x_3333_);
v___y_3334_ = _res.v0;
v___y_3335_ = _res.v1;
}
if (v___y_3335_ == 0)
{
lean_object* v___x_3336_; lean_object* v___x_3337_; uint8_t v_tag_3338_; 
v___x_3336_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__8);
v___x_3337_ = lean_string_append(v___x_3336_, v___y_3334_);
lean_dec(v___y_3334_);
v_tag_3338_ = 0;
struct lean_results_1 _res = {v___x_3337_, v_tag_3338_};
return _res;
}
else
{
lean_object* v___x_3339_; lean_object* v___y_3340_; uint8_t v___y_3341_; 
v___x_3339_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson_spec__1(v_json_3332_, v___x_3339_);
v___y_3340_ = _res.v0;
v___y_3341_ = _res.v1;
}
if (v___y_3341_ == 0)
{
lean_object* v___x_3342_; lean_object* v___x_3343_; uint8_t v_tag_3344_; 
lean_dec(v___y_3334_);
v___x_3342_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13, &l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__13);
v___x_3343_ = lean_string_append(v___x_3342_, v___y_3340_);
lean_dec(v___y_3340_);
v_tag_3344_ = 0;
struct lean_results_1 _res = {v___x_3343_, v_tag_3344_};
return _res;
}
else
{
lean_object* v___x_3345_; uint8_t v_tag_3346_; 
v___x_3345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3345_, 0, v___y_3334_);
lean_ctor_set(v___x_3345_, 1, v___y_3340_);
v_tag_3346_ = 1;
struct lean_results_1 _res = {v___x_3345_, v_tag_3346_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___boxed(lean_object* v_json_3347_){
_start:
{
lean_object* v_res_3348_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson(v_json_3347_);
v_res_3348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3348_, 0, _res.v0);
}
lean_dec(v_json_3347_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0(size_t v_sz_3351_, size_t v_i_3352_, lean_object* v_bs_3353_){
_start:
{
uint8_t v___x_3354_; 
v___x_3354_ = lean_usize_dec_lt(v_i_3352_, v_sz_3351_);
if (v___x_3354_ == 0)
{
return v_bs_3353_;
}
else
{
lean_object* v_v_3355_; lean_object* v___x_3356_; lean_object* v_bs_x27_3357_; lean_object* v___x_3358_; size_t v___x_3359_; size_t v___x_3360_; lean_object* v___x_3361_; 
v_v_3355_ = lean_array_uget(v_bs_3353_, v_i_3352_);
v___x_3356_ = lean_unsigned_to_nat(0u);
v_bs_x27_3357_ = lean_array_uset(v_bs_3353_, v_i_3352_, v___x_3356_);
v___x_3358_ = l_Lean_Lsp_instToJsonLeanModuleQuery_toJson(v_v_3355_);
v___x_3359_ = ((size_t)1ULL);
v___x_3360_ = lean_usize_add(v_i_3352_, v___x_3359_);
v___x_3361_ = lean_array_uset(v_bs_x27_3357_, v_i_3352_, v___x_3358_);
v_i_3352_ = v___x_3360_;
v_bs_3353_ = v___x_3361_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0___boxed(lean_object* v_sz_3363_, lean_object* v_i_3364_, lean_object* v_bs_3365_){
_start:
{
size_t v_sz_boxed_3366_; size_t v_i_boxed_3367_; lean_object* v_res_3368_; 
v_sz_boxed_3366_ = lean_unbox_usize(v_sz_3363_);
lean_dec(v_sz_3363_);
v_i_boxed_3367_ = lean_unbox_usize(v_i_3364_);
lean_dec(v_i_3364_);
v_res_3368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0(v_sz_boxed_3366_, v_i_boxed_3367_, v_bs_3365_);
return v_res_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0(lean_object* v_a_3369_){
_start:
{
size_t v_sz_3370_; size_t v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; 
v_sz_3370_ = lean_array_size(v_a_3369_);
v___x_3371_ = ((size_t)0ULL);
v___x_3372_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0_spec__0(v_sz_3370_, v___x_3371_, v_a_3369_);
v___x_3373_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3372_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleParams_toJson(lean_object* v_x_3374_){
_start:
{
lean_object* v_sourceRequestID_3375_; lean_object* v_queries_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3414_; 
v_sourceRequestID_3375_ = lean_ctor_get(v_x_3374_, 0);
v_queries_3376_ = lean_ctor_get(v_x_3374_, 1);
v_isSharedCheck_3414_ = !lean_is_exclusive(v_x_3374_);
if (v_isSharedCheck_3414_ == 0)
{
v___x_3378_ = v_x_3374_;
v_isShared_3379_ = v_isSharedCheck_3414_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_queries_3376_);
lean_inc(v_sourceRequestID_3375_);
lean_dec(v_x_3374_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3414_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3380_; lean_object* v___y_3382_; 
v___x_3380_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__0));
switch(lean_obj_tag(v_sourceRequestID_3375_))
{
case 0:
{
lean_object* v_s_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3404_; 
v_s_3397_ = lean_ctor_get(v_sourceRequestID_3375_, 0);
v_isSharedCheck_3404_ = !lean_is_exclusive(v_sourceRequestID_3375_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3399_ = v_sourceRequestID_3375_;
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_s_3397_);
lean_dec(v_sourceRequestID_3375_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v___x_3402_; 
if (v_isShared_3400_ == 0)
{
lean_ctor_set_tag(v___x_3399_, 3);
v___x_3402_ = v___x_3399_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v_s_3397_);
v___x_3402_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
v___y_3382_ = v___x_3402_;
goto v___jp_3381_;
}
}
}
case 1:
{
lean_object* v_n_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3412_; 
v_n_3405_ = lean_ctor_get(v_sourceRequestID_3375_, 0);
v_isSharedCheck_3412_ = !lean_is_exclusive(v_sourceRequestID_3375_);
if (v_isSharedCheck_3412_ == 0)
{
v___x_3407_ = v_sourceRequestID_3375_;
v_isShared_3408_ = v_isSharedCheck_3412_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_n_3405_);
lean_dec(v_sourceRequestID_3375_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3412_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v___x_3410_; 
if (v_isShared_3408_ == 0)
{
lean_ctor_set_tag(v___x_3407_, 2);
v___x_3410_ = v___x_3407_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v_n_3405_);
v___x_3410_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
v___y_3382_ = v___x_3410_;
goto v___jp_3381_;
}
}
}
case 2:
{
lean_object* v___x_3413_; 
v___x_3413_ = lean_box(0);
v___y_3382_ = v___x_3413_;
goto v___jp_3381_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3381_:
{
lean_object* v___x_3384_; 
if (v_isShared_3379_ == 0)
{
lean_ctor_set(v___x_3378_, 1, v___y_3382_);
lean_ctor_set(v___x_3378_, 0, v___x_3380_);
v___x_3384_ = v___x_3378_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v___x_3380_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v___y_3382_);
v___x_3384_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3385_ = lean_box(0);
v___x_3386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3384_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v___x_3387_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleParams_fromJson___closed__9));
v___x_3388_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleParams_toJson_spec__0(v_queries_3376_);
v___x_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3387_);
lean_ctor_set(v___x_3389_, 1, v___x_3388_);
v___x_3390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3389_);
lean_ctor_set(v___x_3390_, 1, v___x_3385_);
v___x_3391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3391_, 0, v___x_3390_);
lean_ctor_set(v___x_3391_, 1, v___x_3385_);
v___x_3392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3392_, 0, v___x_3386_);
lean_ctor_set(v___x_3392_, 1, v___x_3391_);
v___x_3393_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_3394_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_3392_, v___x_3393_);
v___x_3395_ = l_Lean_Json_mkObj(v___x_3394_);
lean_dec(v___x_3394_);
return v___x_3395_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(lean_object* v_j_3417_, lean_object* v_k_3418_){
_start:
{
lean_object* v___x_3419_; 
v___x_3419_ = l_Lean_Json_getObjValD(v_j_3417_, v_k_3418_);
return l_Lean_Name_fromJson_x3f(v___x_3419_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0___boxed(lean_object* v_j_3422_, lean_object* v_k_3423_){
_start:
{
lean_object* v_res_3424_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(v_j_3422_, v_k_3423_);
v_res_3424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3424_, 0, _res.v0);
}
lean_dec_ref(v_k_3423_);
lean_dec(v_j_3422_);
return v_res_3424_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3431_ = 1;
v___x_3432_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__2));
v___x_3433_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3432_, v___x_3431_);
return v___x_3433_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; 
v___x_3434_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3435_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__3);
v___x_3436_ = lean_string_append(v___x_3435_, v___x_3434_);
return v___x_3436_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3439_ = 1;
v___x_3440_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__5));
v___x_3441_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3440_, v___x_3439_);
return v___x_3441_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; 
v___x_3442_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6);
v___x_3443_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4);
v___x_3444_ = lean_string_append(v___x_3443_, v___x_3442_);
return v___x_3444_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v___x_3445_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3446_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__7);
v___x_3447_ = lean_string_append(v___x_3446_, v___x_3445_);
return v___x_3447_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11(void){
_start:
{
uint8_t v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; 
v___x_3451_ = 1;
v___x_3452_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__10));
v___x_3453_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3452_, v___x_3451_);
return v___x_3453_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12(void){
_start:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v___x_3454_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11);
v___x_3455_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4);
v___x_3456_ = lean_string_append(v___x_3455_, v___x_3454_);
return v___x_3456_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3457_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3458_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__12);
v___x_3459_ = lean_string_append(v___x_3458_, v___x_3457_);
return v___x_3459_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16(void){
_start:
{
uint8_t v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; 
v___x_3463_ = 1;
v___x_3464_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__15));
v___x_3465_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3464_, v___x_3463_);
return v___x_3465_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17(void){
_start:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v___x_3466_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__16);
v___x_3467_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__4);
v___x_3468_ = lean_string_append(v___x_3467_, v___x_3466_);
return v___x_3468_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18(void){
_start:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; 
v___x_3469_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3470_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__17);
v___x_3471_ = lean_string_append(v___x_3470_, v___x_3469_);
return v___x_3471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson(lean_object* v_json_3472_){
_start:
{
lean_object* v___x_3473_; lean_object* v___y_3474_; uint8_t v___y_3475_; 
v___x_3473_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(v_json_3472_, v___x_3473_);
v___y_3474_ = _res.v0;
v___y_3475_ = _res.v1;
}
if (v___y_3475_ == 0)
{
lean_object* v___x_3476_; lean_object* v___x_3477_; uint8_t v_tag_3478_; 
v___x_3476_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__8);
v___x_3477_ = lean_string_append(v___x_3476_, v___y_3474_);
lean_dec(v___y_3474_);
v_tag_3478_ = 0;
struct lean_results_1 _res = {v___x_3477_, v_tag_3478_};
return _res;
}
else
{
lean_object* v___x_3479_; lean_object* v___y_3480_; uint8_t v___y_3481_; 
v___x_3479_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(v_json_3472_, v___x_3479_);
v___y_3480_ = _res.v0;
v___y_3481_ = _res.v1;
}
if (v___y_3481_ == 0)
{
lean_object* v___x_3482_; lean_object* v___x_3483_; uint8_t v_tag_3484_; 
lean_dec(v___y_3474_);
v___x_3482_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__13);
v___x_3483_ = lean_string_append(v___x_3482_, v___y_3480_);
lean_dec(v___y_3480_);
v_tag_3484_ = 0;
struct lean_results_1 _res = {v___x_3483_, v_tag_3484_};
return _res;
}
else
{
lean_object* v___x_3485_; lean_object* v___y_3486_; uint8_t v___y_3487_; 
v___x_3485_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(v_json_3472_, v___x_3485_);
v___y_3486_ = _res.v0;
v___y_3487_ = _res.v1;
}
if (v___y_3487_ == 0)
{
lean_object* v___x_3488_; lean_object* v___x_3489_; uint8_t v_tag_3490_; 
lean_dec(v___y_3480_);
lean_dec(v___y_3474_);
v___x_3488_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__18);
v___x_3489_ = lean_string_append(v___x_3488_, v___y_3486_);
lean_dec(v___y_3486_);
v_tag_3490_ = 0;
struct lean_results_1 _res = {v___x_3489_, v_tag_3490_};
return _res;
}
else
{
lean_object* v___x_3491_; uint8_t v___x_3492_; uint8_t v_tag_3493_; 
v___x_3491_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3491_, 0, v___y_3474_);
lean_ctor_set(v___x_3491_, 1, v___y_3480_);
v___x_3492_ = lean_unbox(v___y_3486_);
lean_dec(v___y_3486_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*2, v___x_3492_);
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___x_3491_, v_tag_3493_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___boxed(lean_object* v_json_3494_){
_start:
{
lean_object* v_res_3495_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson(v_json_3494_);
v_res_3495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3495_, 0, _res.v0);
}
lean_dec(v_json_3494_);
return v_res_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanIdentifier_toJson(lean_object* v_x_3498_){
_start:
{
lean_object* v_module_3499_; lean_object* v_decl_3500_; uint8_t v_isExactMatch_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; 
v_module_3499_ = lean_ctor_get(v_x_3498_, 0);
lean_inc(v_module_3499_);
v_decl_3500_ = lean_ctor_get(v_x_3498_, 1);
lean_inc(v_decl_3500_);
v_isExactMatch_3501_ = lean_ctor_get_uint8(v_x_3498_, sizeof(void*)*2);
lean_dec_ref(v_x_3498_);
v___x_3502_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0));
v___x_3503_ = 1;
v___x_3504_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_3499_, v___x_3503_);
v___x_3505_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3505_, 0, v___x_3504_);
v___x_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3502_);
lean_ctor_set(v___x_3506_, 1, v___x_3505_);
v___x_3507_ = lean_box(0);
v___x_3508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3508_, 0, v___x_3506_);
lean_ctor_set(v___x_3508_, 1, v___x_3507_);
v___x_3509_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9));
v___x_3510_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3500_, v___x_3503_);
v___x_3511_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
v___x_3512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3509_);
lean_ctor_set(v___x_3512_, 1, v___x_3511_);
v___x_3513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3513_, 0, v___x_3512_);
lean_ctor_set(v___x_3513_, 1, v___x_3507_);
v___x_3514_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__14));
v___x_3515_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_3515_, 0, v_isExactMatch_3501_);
v___x_3516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3516_, 0, v___x_3514_);
lean_ctor_set(v___x_3516_, 1, v___x_3515_);
v___x_3517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3516_);
lean_ctor_set(v___x_3517_, 1, v___x_3507_);
v___x_3518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
lean_ctor_set(v___x_3518_, 1, v___x_3507_);
v___x_3519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3513_);
lean_ctor_set(v___x_3519_, 1, v___x_3518_);
v___x_3520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3520_, 0, v___x_3508_);
lean_ctor_set(v___x_3520_, 1, v___x_3519_);
v___x_3521_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_3522_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_3520_, v___x_3521_);
v___x_3523_ = l_Lean_Json_mkObj(v___x_3522_);
lean_dec(v___x_3522_);
return v___x_3523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2(size_t v_sz_3526_, size_t v_i_3527_, lean_object* v_bs_3528_){
_start:
{
uint8_t v___x_3529_; 
v___x_3529_ = lean_usize_dec_lt(v_i_3527_, v_sz_3526_);
if (v___x_3529_ == 0)
{
uint8_t v_tag_3530_; 
v_tag_3530_ = 1;
struct lean_results_1 _res = {v_bs_3528_, v_tag_3530_};
return _res;
}
else
{
lean_object* v_v_3531_; lean_object* v___y_3532_; uint8_t v___y_3533_; 
v_v_3531_ = lean_array_uget_borrowed(v_bs_3528_, v_i_3527_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson(v_v_3531_);
v___y_3532_ = _res.v0;
v___y_3533_ = _res.v1;
}
if (v___y_3533_ == 0)
{
uint8_t v_tag_3534_; 
lean_dec_ref(v_bs_3528_);
v_tag_3534_ = 0;
struct lean_results_1 _res = {v___y_3532_, v_tag_3534_};
return _res;
}
else
{
lean_object* v___x_3535_; lean_object* v_bs_x27_3536_; size_t v___x_3537_; size_t v___x_3538_; lean_object* v___x_3539_; 
v___x_3535_ = lean_unsigned_to_nat(0u);
v_bs_x27_3536_ = lean_array_uset(v_bs_3528_, v_i_3527_, v___x_3535_);
v___x_3537_ = ((size_t)1ULL);
v___x_3538_ = lean_usize_add(v_i_3527_, v___x_3537_);
v___x_3539_ = lean_array_uset(v_bs_x27_3536_, v_i_3527_, v___y_3532_);
v_i_3527_ = v___x_3538_;
v_bs_3528_ = v___x_3539_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_sz_3542_, lean_object* v_i_3543_, lean_object* v_bs_3544_){
_start:
{
size_t v_sz_boxed_3545_; size_t v_i_boxed_3546_; lean_object* v_res_3547_; 
v_sz_boxed_3545_ = lean_unbox_usize(v_sz_3542_);
lean_dec(v_sz_3542_);
v_i_boxed_3546_ = lean_unbox_usize(v_i_3543_);
lean_dec(v_i_3543_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2(v_sz_boxed_3545_, v_i_boxed_3546_, v_bs_3544_);
v_res_3547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3547_, 0, _res.v0);
}
return v_res_3547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1(lean_object* v_x_3548_){
_start:
{
if (lean_obj_tag(v_x_3548_) == 4)
{
lean_object* v_elems_3549_; size_t v_sz_3550_; size_t v___x_3551_; 
v_elems_3549_ = lean_ctor_get(v_x_3548_, 0);
lean_inc_ref(v_elems_3549_);
lean_dec_ref_known(v_x_3548_, 1);
v_sz_3550_ = lean_array_size(v_elems_3549_);
v___x_3551_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1_spec__2(v_sz_3550_, v___x_3551_, v_elems_3549_);
}
else
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; uint8_t v_tag_3560_; 
v___x_3554_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_3555_ = lean_unsigned_to_nat(80u);
v___x_3556_ = l_Lean_Json_pretty(v_x_3548_, v___x_3555_);
v___x_3557_ = lean_string_append(v___x_3554_, v___x_3556_);
lean_dec_ref(v___x_3556_);
v___x_3558_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_3559_ = lean_string_append(v___x_3557_, v___x_3558_);
v_tag_3560_ = 0;
struct lean_results_1 _res = {v___x_3559_, v_tag_3560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3561_){
_start:
{
lean_object* v_res_3562_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1(v_x_3561_);
v_res_3562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3562_, 0, _res.v0);
}
return v_res_3562_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2(size_t v_sz_3563_, size_t v_i_3564_, lean_object* v_bs_3565_){
_start:
{
uint8_t v___x_3566_; 
v___x_3566_ = lean_usize_dec_lt(v_i_3564_, v_sz_3563_);
if (v___x_3566_ == 0)
{
uint8_t v_tag_3567_; 
v_tag_3567_ = 1;
struct lean_results_1 _res = {v_bs_3565_, v_tag_3567_};
return _res;
}
else
{
lean_object* v_v_3568_; lean_object* v___y_3569_; uint8_t v___y_3570_; 
v_v_3568_ = lean_array_uget_borrowed(v_bs_3565_, v_i_3564_);
lean_inc(v_v_3568_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__1(v_v_3568_);
v___y_3569_ = _res.v0;
v___y_3570_ = _res.v1;
}
if (v___y_3570_ == 0)
{
uint8_t v_tag_3571_; 
lean_dec_ref(v_bs_3565_);
v_tag_3571_ = 0;
struct lean_results_1 _res = {v___y_3569_, v_tag_3571_};
return _res;
}
else
{
lean_object* v___x_3572_; lean_object* v_bs_x27_3573_; size_t v___x_3574_; size_t v___x_3575_; lean_object* v___x_3576_; 
v___x_3572_ = lean_unsigned_to_nat(0u);
v_bs_x27_3573_ = lean_array_uset(v_bs_3565_, v_i_3564_, v___x_3572_);
v___x_3574_ = ((size_t)1ULL);
v___x_3575_ = lean_usize_add(v_i_3564_, v___x_3574_);
v___x_3576_ = lean_array_uset(v_bs_x27_3573_, v_i_3564_, v___y_3569_);
v_i_3564_ = v___x_3575_;
v_bs_3565_ = v___x_3576_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2___boxed(lean_object* v_sz_3579_, lean_object* v_i_3580_, lean_object* v_bs_3581_){
_start:
{
size_t v_sz_boxed_3582_; size_t v_i_boxed_3583_; lean_object* v_res_3584_; 
v_sz_boxed_3582_ = lean_unbox_usize(v_sz_3579_);
lean_dec(v_sz_3579_);
v_i_boxed_3583_ = lean_unbox_usize(v_i_3580_);
lean_dec(v_i_3580_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2(v_sz_boxed_3582_, v_i_boxed_3583_, v_bs_3581_);
v_res_3584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3584_, 0, _res.v0);
}
return v_res_3584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0(lean_object* v_x_3585_){
_start:
{
if (lean_obj_tag(v_x_3585_) == 4)
{
lean_object* v_elems_3586_; size_t v_sz_3587_; size_t v___x_3588_; 
v_elems_3586_ = lean_ctor_get(v_x_3585_, 0);
lean_inc_ref(v_elems_3586_);
lean_dec_ref_known(v_x_3585_, 1);
v_sz_3587_ = lean_array_size(v_elems_3586_);
v___x_3588_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0_spec__2(v_sz_3587_, v___x_3588_, v_elems_3586_);
}
else
{
lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; uint8_t v_tag_3597_; 
v___x_3591_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__2_spec__2___closed__0));
v___x_3592_ = lean_unsigned_to_nat(80u);
v___x_3593_ = l_Lean_Json_pretty(v_x_3585_, v___x_3592_);
v___x_3594_ = lean_string_append(v___x_3591_, v___x_3593_);
lean_dec_ref(v___x_3593_);
v___x_3595_ = ((lean_object*)(l_Lean_Lsp_RefIdent_fromJson_x3f___closed__1));
v___x_3596_ = lean_string_append(v___x_3594_, v___x_3595_);
v_tag_3597_ = 0;
struct lean_results_1 _res = {v___x_3596_, v_tag_3597_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0___boxed(lean_object* v_x_3598_){
_start:
{
lean_object* v_res_3599_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0(v_x_3598_);
v_res_3599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3599_, 0, _res.v0);
}
return v_res_3599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0(lean_object* v_j_3600_, lean_object* v_k_3601_){
_start:
{
lean_object* v___x_3602_; 
v___x_3602_ = l_Lean_Json_getObjValD(v_j_3600_, v_k_3601_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0_spec__0(v___x_3602_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0___boxed(lean_object* v_j_3605_, lean_object* v_k_3606_){
_start:
{
lean_object* v_res_3607_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0(v_j_3605_, v_k_3606_);
v_res_3607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3607_, 0, _res.v0);
}
lean_dec_ref(v_k_3606_);
lean_dec(v_j_3605_);
return v_res_3607_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___x_3614_ = 1;
v___x_3615_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__2));
v___x_3616_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3615_, v___x_3614_);
return v___x_3616_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3617_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3618_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__3);
v___x_3619_ = lean_string_append(v___x_3618_, v___x_3617_);
return v___x_3619_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; 
v___x_3622_ = 1;
v___x_3623_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__5));
v___x_3624_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3623_, v___x_3622_);
return v___x_3624_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3625_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__6);
v___x_3626_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__4);
v___x_3627_ = lean_string_append(v___x_3626_, v___x_3625_);
return v___x_3627_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; 
v___x_3628_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3629_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__7);
v___x_3630_ = lean_string_append(v___x_3629_, v___x_3628_);
return v___x_3630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson(lean_object* v_json_3631_){
_start:
{
lean_object* v___x_3632_; lean_object* v___y_3633_; uint8_t v___y_3634_; 
v___x_3632_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson_spec__0(v_json_3631_, v___x_3632_);
v___y_3633_ = _res.v0;
v___y_3634_ = _res.v1;
}
if (v___y_3634_ == 0)
{
lean_object* v___x_3635_; lean_object* v___x_3636_; uint8_t v_tag_3637_; 
v___x_3635_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__8);
v___x_3636_ = lean_string_append(v___x_3635_, v___y_3633_);
lean_dec(v___y_3633_);
v_tag_3637_ = 0;
struct lean_results_1 _res = {v___x_3636_, v_tag_3637_};
return _res;
}
else
{
uint8_t v_tag_3638_; 
v_tag_3638_ = 1;
struct lean_results_1 _res = {v___y_3633_, v_tag_3638_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___boxed(lean_object* v_json_3639_){
_start:
{
lean_object* v_res_3640_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson(v_json_3639_);
v_res_3640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3640_, 0, _res.v0);
}
lean_dec(v_json_3639_);
return v_res_3640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1(size_t v_sz_3643_, size_t v_i_3644_, lean_object* v_bs_3645_){
_start:
{
uint8_t v___x_3646_; 
v___x_3646_ = lean_usize_dec_lt(v_i_3644_, v_sz_3643_);
if (v___x_3646_ == 0)
{
return v_bs_3645_;
}
else
{
lean_object* v_v_3647_; lean_object* v___x_3648_; lean_object* v_bs_x27_3649_; lean_object* v___x_3650_; size_t v___x_3651_; size_t v___x_3652_; lean_object* v___x_3653_; 
v_v_3647_ = lean_array_uget(v_bs_3645_, v_i_3644_);
v___x_3648_ = lean_unsigned_to_nat(0u);
v_bs_x27_3649_ = lean_array_uset(v_bs_3645_, v_i_3644_, v___x_3648_);
v___x_3650_ = l_Lean_Lsp_instToJsonLeanIdentifier_toJson(v_v_3647_);
v___x_3651_ = ((size_t)1ULL);
v___x_3652_ = lean_usize_add(v_i_3644_, v___x_3651_);
v___x_3653_ = lean_array_uset(v_bs_x27_3649_, v_i_3644_, v___x_3650_);
v_i_3644_ = v___x_3652_;
v_bs_3645_ = v___x_3653_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_3655_, lean_object* v_i_3656_, lean_object* v_bs_3657_){
_start:
{
size_t v_sz_boxed_3658_; size_t v_i_boxed_3659_; lean_object* v_res_3660_; 
v_sz_boxed_3658_ = lean_unbox_usize(v_sz_3655_);
lean_dec(v_sz_3655_);
v_i_boxed_3659_ = lean_unbox_usize(v_i_3656_);
lean_dec(v_i_3656_);
v_res_3660_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1(v_sz_boxed_3658_, v_i_boxed_3659_, v_bs_3657_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0(lean_object* v_a_3661_){
_start:
{
size_t v_sz_3662_; size_t v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v_sz_3662_ = lean_array_size(v_a_3661_);
v___x_3663_ = ((size_t)0ULL);
v___x_3664_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0_spec__1(v_sz_3662_, v___x_3663_, v_a_3661_);
v___x_3665_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
return v___x_3665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1(size_t v_sz_3666_, size_t v_i_3667_, lean_object* v_bs_3668_){
_start:
{
uint8_t v___x_3669_; 
v___x_3669_ = lean_usize_dec_lt(v_i_3667_, v_sz_3666_);
if (v___x_3669_ == 0)
{
return v_bs_3668_;
}
else
{
lean_object* v_v_3670_; lean_object* v___x_3671_; lean_object* v_bs_x27_3672_; lean_object* v___x_3673_; size_t v___x_3674_; size_t v___x_3675_; lean_object* v___x_3676_; 
v_v_3670_ = lean_array_uget(v_bs_3668_, v_i_3667_);
v___x_3671_ = lean_unsigned_to_nat(0u);
v_bs_x27_3672_ = lean_array_uset(v_bs_3668_, v_i_3667_, v___x_3671_);
v___x_3673_ = l_Lean_Array_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__0(v_v_3670_);
v___x_3674_ = ((size_t)1ULL);
v___x_3675_ = lean_usize_add(v_i_3667_, v___x_3674_);
v___x_3676_ = lean_array_uset(v_bs_x27_3672_, v_i_3667_, v___x_3673_);
v_i_3667_ = v___x_3675_;
v_bs_3668_ = v___x_3676_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1___boxed(lean_object* v_sz_3678_, lean_object* v_i_3679_, lean_object* v_bs_3680_){
_start:
{
size_t v_sz_boxed_3681_; size_t v_i_boxed_3682_; lean_object* v_res_3683_; 
v_sz_boxed_3681_ = lean_unbox_usize(v_sz_3678_);
lean_dec(v_sz_3678_);
v_i_boxed_3682_ = lean_unbox_usize(v_i_3679_);
lean_dec(v_i_3679_);
v_res_3683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1(v_sz_boxed_3681_, v_i_boxed_3682_, v_bs_3680_);
return v_res_3683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0(lean_object* v_a_3684_){
_start:
{
size_t v_sz_3685_; size_t v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v_sz_3685_ = lean_array_size(v_a_3684_);
v___x_3686_ = ((size_t)0ULL);
v___x_3687_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0_spec__1(v_sz_3685_, v___x_3686_, v_a_3684_);
v___x_3688_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3688_, 0, v___x_3687_);
return v___x_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson(lean_object* v_x_3689_){
_start:
{
lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; 
v___x_3690_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanQueryModuleResponse_fromJson___closed__0));
v___x_3691_ = l_Lean_Array_toJson___at___00Lean_Lsp_instToJsonLeanQueryModuleResponse_toJson_spec__0(v_x_3689_);
v___x_3692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3692_, 0, v___x_3690_);
lean_ctor_set(v___x_3692_, 1, v___x_3691_);
v___x_3693_ = lean_box(0);
v___x_3694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3692_);
lean_ctor_set(v___x_3694_, 1, v___x_3693_);
v___x_3695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3695_, 0, v___x_3694_);
lean_ctor_set(v___x_3695_, 1, v___x_3693_);
v___x_3696_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_3697_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_3695_, v___x_3696_);
v___x_3698_ = l_Lean_Json_mkObj(v___x_3697_);
lean_dec(v___x_3697_);
return v___x_3698_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2(void){
_start:
{
uint8_t v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; 
v___x_3710_ = 1;
v___x_3711_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__1));
v___x_3712_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3711_, v___x_3710_);
return v___x_3712_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3(void){
_start:
{
lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
v___x_3713_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3714_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__2);
v___x_3715_ = lean_string_append(v___x_3714_, v___x_3713_);
return v___x_3715_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; 
v___x_3716_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__6);
v___x_3717_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3);
v___x_3718_ = lean_string_append(v___x_3717_, v___x_3716_);
return v___x_3718_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5(void){
_start:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v___x_3719_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3720_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__4);
v___x_3721_ = lean_string_append(v___x_3720_, v___x_3719_);
return v___x_3721_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6(void){
_start:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; 
v___x_3722_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11, &l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11_once, _init_l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__11);
v___x_3723_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__3);
v___x_3724_ = lean_string_append(v___x_3723_, v___x_3722_);
return v___x_3724_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3725_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3726_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__6);
v___x_3727_ = lean_string_append(v___x_3726_, v___x_3725_);
return v___x_3727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson(lean_object* v_json_3728_){
_start:
{
lean_object* v___x_3729_; lean_object* v___y_3730_; uint8_t v___y_3731_; 
v___x_3729_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(v_json_3728_, v___x_3729_);
v___y_3730_ = _res.v0;
v___y_3731_ = _res.v1;
}
if (v___y_3731_ == 0)
{
lean_object* v___x_3732_; lean_object* v___x_3733_; uint8_t v_tag_3734_; 
v___x_3732_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__5);
v___x_3733_ = lean_string_append(v___x_3732_, v___y_3730_);
lean_dec(v___y_3730_);
v_tag_3734_ = 0;
struct lean_results_1 _res = {v___x_3733_, v_tag_3734_};
return _res;
}
else
{
lean_object* v___x_3735_; lean_object* v___y_3736_; uint8_t v___y_3737_; 
v___x_3735_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanIdentifier_fromJson_spec__0(v_json_3728_, v___x_3735_);
v___y_3736_ = _res.v0;
v___y_3737_ = _res.v1;
}
if (v___y_3737_ == 0)
{
lean_object* v___x_3738_; lean_object* v___x_3739_; uint8_t v_tag_3740_; 
lean_dec(v___y_3730_);
v___x_3738_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___closed__7);
v___x_3739_ = lean_string_append(v___x_3738_, v___y_3736_);
lean_dec(v___y_3736_);
v_tag_3740_ = 0;
struct lean_results_1 _res = {v___x_3739_, v_tag_3740_};
return _res;
}
else
{
lean_object* v___x_3741_; uint8_t v_tag_3742_; 
v___x_3741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3741_, 0, v___y_3730_);
lean_ctor_set(v___x_3741_, 1, v___y_3736_);
v_tag_3742_ = 1;
struct lean_results_1 _res = {v___x_3741_, v_tag_3742_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson___boxed(lean_object* v_json_3743_){
_start:
{
lean_object* v_res_3744_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson(v_json_3743_);
v_res_3744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3744_, 0, _res.v0);
}
lean_dec(v_json_3743_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanDeclIdent_toJson(lean_object* v_x_3747_){
_start:
{
lean_object* v_module_3748_; lean_object* v_decl_3749_; lean_object* v___x_3751_; uint8_t v_isShared_3752_; uint8_t v_isSharedCheck_3772_; 
v_module_3748_ = lean_ctor_get(v_x_3747_, 0);
v_decl_3749_ = lean_ctor_get(v_x_3747_, 1);
v_isSharedCheck_3772_ = !lean_is_exclusive(v_x_3747_);
if (v_isSharedCheck_3772_ == 0)
{
v___x_3751_ = v_x_3747_;
v_isShared_3752_ = v_isSharedCheck_3772_;
goto v_resetjp_3750_;
}
else
{
lean_inc(v_decl_3749_);
lean_inc(v_module_3748_);
lean_dec(v_x_3747_);
v___x_3751_ = lean_box(0);
v_isShared_3752_ = v_isSharedCheck_3772_;
goto v_resetjp_3750_;
}
v_resetjp_3750_:
{
lean_object* v___x_3753_; uint8_t v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3758_; 
v___x_3753_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__0));
v___x_3754_ = 1;
v___x_3755_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_3748_, v___x_3754_);
v___x_3756_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3756_, 0, v___x_3755_);
if (v_isShared_3752_ == 0)
{
lean_ctor_set(v___x_3751_, 1, v___x_3756_);
lean_ctor_set(v___x_3751_, 0, v___x_3753_);
v___x_3758_ = v___x_3751_;
goto v_reusejp_3757_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v___x_3753_);
lean_ctor_set(v_reuseFailAlloc_3771_, 1, v___x_3756_);
v___x_3758_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3757_;
}
v_reusejp_3757_:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; 
v___x_3759_ = lean_box(0);
v___x_3760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3758_);
lean_ctor_set(v___x_3760_, 1, v___x_3759_);
v___x_3761_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanIdentifier_fromJson___closed__9));
v___x_3762_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3749_, v___x_3754_);
v___x_3763_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3762_);
v___x_3764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3761_);
lean_ctor_set(v___x_3764_, 1, v___x_3763_);
v___x_3765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3764_);
lean_ctor_set(v___x_3765_, 1, v___x_3759_);
v___x_3766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
lean_ctor_set(v___x_3766_, 1, v___x_3759_);
v___x_3767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3760_);
lean_ctor_set(v___x_3767_, 1, v___x_3766_);
v___x_3768_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_3769_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_3767_, v___x_3768_);
v___x_3770_ = l_Lean_Json_mkObj(v___x_3769_);
lean_dec(v___x_3769_);
return v___x_3770_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1(lean_object* v_j_3775_, lean_object* v_k_3776_){
_start:
{
lean_object* v___x_3777_; lean_object* v___y_3778_; uint8_t v___y_3779_; 
v___x_3777_ = l_Lean_Json_getObjValD(v_j_3775_, v_k_3776_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v___x_3777_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
lean_dec(v___x_3777_);
struct lean_results_1 _res = {v___y_3778_, v___y_3779_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1___boxed(lean_object* v_j_3780_, lean_object* v_k_3781_){
_start:
{
lean_object* v_res_3782_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1(v_j_3780_, v_k_3781_);
v_res_3782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3782_, 0, _res.v0);
}
lean_dec_ref(v_k_3781_);
lean_dec(v_j_3780_);
return v_res_3782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3(lean_object* v_x_3785_){
_start:
{
if (lean_obj_tag(v_x_3785_) == 0)
{
lean_object* v___x_3786_; 
v___x_3786_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3786_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3786_);
lean_dec_ref(v___x_3786_);
return _res;
}
else
{
lean_object* v___y_3787_; uint8_t v___y_3788_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanDeclIdent_fromJson(v_x_3785_);
v___y_3787_ = _res.v0;
v___y_3788_ = _res.v1;
}
if (v___y_3788_ == 0)
{
uint8_t v_tag_3789_; 
v_tag_3789_ = 0;
struct lean_results_1 _res = {v___y_3787_, v_tag_3789_};
return _res;
}
else
{
lean_object* v___x_3790_; uint8_t v_tag_3791_; 
v___x_3790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3790_, 0, v___y_3787_);
v_tag_3791_ = 1;
struct lean_results_1 _res = {v___x_3790_, v_tag_3791_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3___boxed(lean_object* v_x_3792_){
_start:
{
lean_object* v_res_3793_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3(v_x_3792_);
v_res_3793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3793_, 0, _res.v0);
}
lean_dec(v_x_3792_);
return v_res_3793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2(lean_object* v_j_3794_, lean_object* v_k_3795_){
_start:
{
lean_object* v___x_3796_; lean_object* v___y_3797_; uint8_t v___y_3798_; 
v___x_3796_ = l_Lean_Json_getObjValD(v_j_3794_, v_k_3795_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2_spec__3(v___x_3796_);
v___y_3797_ = _res.v0;
v___y_3798_ = _res.v1;
}
lean_dec(v___x_3796_);
struct lean_results_1 _res = {v___y_3797_, v___y_3798_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2___boxed(lean_object* v_j_3799_, lean_object* v_k_3800_){
_start:
{
lean_object* v_res_3801_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2(v_j_3799_, v_k_3800_);
v_res_3801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3801_, 0, _res.v0);
}
lean_dec_ref(v_k_3800_);
lean_dec(v_j_3799_);
return v_res_3801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0(lean_object* v_x_3804_){
_start:
{
if (lean_obj_tag(v_x_3804_) == 0)
{
lean_object* v___x_3805_; 
v___x_3805_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3805_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3805_);
lean_dec_ref(v___x_3805_);
return _res;
}
else
{
lean_object* v___y_3806_; uint8_t v___y_3807_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v_x_3804_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
if (v___y_3807_ == 0)
{
uint8_t v_tag_3808_; 
v_tag_3808_ = 0;
struct lean_results_1 _res = {v___y_3806_, v_tag_3808_};
return _res;
}
else
{
lean_object* v___x_3809_; uint8_t v_tag_3810_; 
v___x_3809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3809_, 0, v___y_3806_);
v_tag_3810_ = 1;
struct lean_results_1 _res = {v___x_3809_, v_tag_3810_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0___boxed(lean_object* v_x_3811_){
_start:
{
lean_object* v_res_3812_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0(v_x_3811_);
v_res_3812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3812_, 0, _res.v0);
}
lean_dec(v_x_3811_);
return v_res_3812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0(lean_object* v_j_3813_, lean_object* v_k_3814_){
_start:
{
lean_object* v___x_3815_; lean_object* v___y_3816_; uint8_t v___y_3817_; 
v___x_3815_ = l_Lean_Json_getObjValD(v_j_3813_, v_k_3814_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0_spec__0(v___x_3815_);
v___y_3816_ = _res.v0;
v___y_3817_ = _res.v1;
}
lean_dec(v___x_3815_);
struct lean_results_1 _res = {v___y_3816_, v___y_3817_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0___boxed(lean_object* v_j_3818_, lean_object* v_k_3819_){
_start:
{
lean_object* v_res_3820_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0(v_j_3818_, v_k_3819_);
v_res_3820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3820_, 0, _res.v0);
}
lean_dec_ref(v_k_3819_);
lean_dec(v_j_3818_);
return v_res_3820_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
v___x_3827_ = 1;
v___x_3828_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__2));
v___x_3829_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3828_, v___x_3827_);
return v___x_3829_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3830_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__6));
v___x_3831_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__3);
v___x_3832_ = lean_string_append(v___x_3831_, v___x_3830_);
return v___x_3832_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7(void){
_start:
{
uint8_t v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; 
v___x_3836_ = 1;
v___x_3837_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__6));
v___x_3838_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3837_, v___x_3836_);
return v___x_3838_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v___x_3839_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__7);
v___x_3840_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3841_ = lean_string_append(v___x_3840_, v___x_3839_);
return v___x_3841_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9(void){
_start:
{
lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3842_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3843_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__8);
v___x_3844_ = lean_string_append(v___x_3843_, v___x_3842_);
return v___x_3844_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12(void){
_start:
{
uint8_t v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3848_ = 1;
v___x_3849_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__11));
v___x_3850_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3849_, v___x_3848_);
return v___x_3850_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; 
v___x_3851_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__12);
v___x_3852_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3853_ = lean_string_append(v___x_3852_, v___x_3851_);
return v___x_3853_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14(void){
_start:
{
lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3854_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3855_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__13);
v___x_3856_ = lean_string_append(v___x_3855_, v___x_3854_);
return v___x_3856_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17(void){
_start:
{
uint8_t v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3860_ = 1;
v___x_3861_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__16));
v___x_3862_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3861_, v___x_3860_);
return v___x_3862_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18(void){
_start:
{
lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3863_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__17);
v___x_3864_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3865_ = lean_string_append(v___x_3864_, v___x_3863_);
return v___x_3865_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19(void){
_start:
{
lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; 
v___x_3866_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3867_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__18);
v___x_3868_ = lean_string_append(v___x_3867_, v___x_3866_);
return v___x_3868_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22(void){
_start:
{
uint8_t v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3872_ = 1;
v___x_3873_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__21));
v___x_3874_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3873_, v___x_3872_);
return v___x_3874_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23(void){
_start:
{
lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; 
v___x_3875_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__22);
v___x_3876_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3877_ = lean_string_append(v___x_3876_, v___x_3875_);
return v___x_3877_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24(void){
_start:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3878_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3879_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__23);
v___x_3880_ = lean_string_append(v___x_3879_, v___x_3878_);
return v___x_3880_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28(void){
_start:
{
uint8_t v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3885_ = 1;
v___x_3886_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__27));
v___x_3887_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3886_, v___x_3885_);
return v___x_3887_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3888_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__28);
v___x_3889_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3890_ = lean_string_append(v___x_3889_, v___x_3888_);
return v___x_3890_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30(void){
_start:
{
lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3891_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3892_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__29);
v___x_3893_ = lean_string_append(v___x_3892_, v___x_3891_);
return v___x_3893_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33(void){
_start:
{
uint8_t v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; 
v___x_3897_ = 1;
v___x_3898_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__32));
v___x_3899_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3898_, v___x_3897_);
return v___x_3899_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34(void){
_start:
{
lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3900_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__33);
v___x_3901_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__4);
v___x_3902_ = lean_string_append(v___x_3901_, v___x_3900_);
return v___x_3902_;
}
}
static lean_object* _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35(void){
_start:
{
lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; 
v___x_3903_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson___closed__11));
v___x_3904_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__34);
v___x_3905_ = lean_string_append(v___x_3904_, v___x_3903_);
return v___x_3905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson(lean_object* v_json_3906_){
_start:
{
lean_object* v___x_3907_; lean_object* v___y_3908_; uint8_t v___y_3909_; 
v___x_3907_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__0(v_json_3906_, v___x_3907_);
v___y_3908_ = _res.v0;
v___y_3909_ = _res.v1;
}
if (v___y_3909_ == 0)
{
lean_object* v___x_3910_; lean_object* v___x_3911_; uint8_t v_tag_3912_; 
v___x_3910_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__9);
v___x_3911_ = lean_string_append(v___x_3910_, v___y_3908_);
lean_dec(v___y_3908_);
v_tag_3912_ = 0;
struct lean_results_1 _res = {v___x_3911_, v_tag_3912_};
return _res;
}
else
{
lean_object* v___x_3913_; lean_object* v___y_3914_; uint8_t v___y_3915_; 
v___x_3913_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanStaleDependencyParams_fromJson_spec__0(v_json_3906_, v___x_3913_);
v___y_3914_ = _res.v0;
v___y_3915_ = _res.v1;
}
if (v___y_3915_ == 0)
{
lean_object* v___x_3916_; lean_object* v___x_3917_; uint8_t v_tag_3918_; 
lean_dec(v___y_3908_);
v___x_3916_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__14);
v___x_3917_ = lean_string_append(v___x_3916_, v___y_3914_);
lean_dec(v___y_3914_);
v_tag_3918_ = 0;
struct lean_results_1 _res = {v___x_3917_, v_tag_3918_};
return _res;
}
else
{
lean_object* v___x_3919_; lean_object* v___y_3920_; uint8_t v___y_3921_; 
v___x_3919_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1(v_json_3906_, v___x_3919_);
v___y_3920_ = _res.v0;
v___y_3921_ = _res.v1;
}
if (v___y_3921_ == 0)
{
lean_object* v___x_3922_; lean_object* v___x_3923_; uint8_t v_tag_3924_; 
lean_dec(v___y_3914_);
lean_dec(v___y_3908_);
v___x_3922_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__19);
v___x_3923_ = lean_string_append(v___x_3922_, v___y_3920_);
lean_dec(v___y_3920_);
v_tag_3924_ = 0;
struct lean_results_1 _res = {v___x_3923_, v_tag_3924_};
return _res;
}
else
{
lean_object* v___x_3925_; lean_object* v___y_3926_; uint8_t v___y_3927_; 
v___x_3925_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__1(v_json_3906_, v___x_3925_);
v___y_3926_ = _res.v0;
v___y_3927_ = _res.v1;
}
if (v___y_3927_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; uint8_t v_tag_3930_; 
lean_dec(v___y_3920_);
lean_dec(v___y_3914_);
lean_dec(v___y_3908_);
v___x_3928_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__24);
v___x_3929_ = lean_string_append(v___x_3928_, v___y_3926_);
lean_dec(v___y_3926_);
v_tag_3930_ = 0;
struct lean_results_1 _res = {v___x_3929_, v_tag_3930_};
return _res;
}
else
{
lean_object* v___x_3931_; lean_object* v___y_3932_; uint8_t v___y_3933_; 
v___x_3931_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__25));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanLocationLink_fromJson_spec__2(v_json_3906_, v___x_3931_);
v___y_3932_ = _res.v0;
v___y_3933_ = _res.v1;
}
if (v___y_3933_ == 0)
{
lean_object* v___x_3934_; lean_object* v___x_3935_; uint8_t v_tag_3936_; 
lean_dec(v___y_3926_);
lean_dec(v___y_3920_);
lean_dec(v___y_3914_);
lean_dec(v___y_3908_);
v___x_3934_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__30);
v___x_3935_ = lean_string_append(v___x_3934_, v___y_3932_);
lean_dec(v___y_3932_);
v_tag_3936_ = 0;
struct lean_results_1 _res = {v___x_3935_, v_tag_3936_};
return _res;
}
else
{
lean_object* v___x_3937_; lean_object* v___y_3938_; uint8_t v___y_3939_; 
v___x_3937_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams_fromJson_spec__1(v_json_3906_, v___x_3937_);
v___y_3938_ = _res.v0;
v___y_3939_ = _res.v1;
}
if (v___y_3939_ == 0)
{
lean_object* v___x_3940_; lean_object* v___x_3941_; uint8_t v_tag_3942_; 
lean_dec(v___y_3932_);
lean_dec(v___y_3926_);
lean_dec(v___y_3920_);
lean_dec(v___y_3914_);
lean_dec(v___y_3908_);
v___x_3940_ = lean_obj_once(&l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35, &l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35_once, _init_l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__35);
v___x_3941_ = lean_string_append(v___x_3940_, v___y_3938_);
lean_dec(v___y_3938_);
v_tag_3942_ = 0;
struct lean_results_1 _res = {v___x_3941_, v_tag_3942_};
return _res;
}
else
{
lean_object* v___x_3943_; lean_object* v___x_3944_; uint8_t v___x_3945_; uint8_t v_tag_3946_; 
v___x_3943_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3943_, 0, v___y_3908_);
lean_ctor_set(v___x_3943_, 1, v___y_3914_);
lean_ctor_set(v___x_3943_, 2, v___y_3920_);
lean_ctor_set(v___x_3943_, 3, v___y_3926_);
v___x_3944_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3944_, 0, v___x_3943_);
lean_ctor_set(v___x_3944_, 1, v___y_3932_);
v___x_3945_ = lean_unbox(v___y_3938_);
lean_dec(v___y_3938_);
lean_ctor_set_uint8(v___x_3944_, sizeof(void*)*2, v___x_3945_);
v_tag_3946_ = 1;
struct lean_results_1 _res = {v___x_3944_, v_tag_3946_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___boxed(lean_object* v_json_3947_){
_start:
{
lean_object* v_res_3948_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson(v_json_3947_);
v_res_3948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3948_, 0, _res.v0);
}
lean_dec(v_json_3947_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__0(lean_object* v_k_3951_, lean_object* v_x_3952_){
_start:
{
if (!lean_is_scalar(v_x_3952_))
{
lean_object* v_val_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v_val_3954_ = lean_ctor_get(v_x_3952_, 0);
lean_inc(v_val_3954_);
lean_dec_ref_known(v_x_3952_, 1);
v___x_3955_ = l_Lean_Lsp_instToJsonRange_toJson(v_val_3954_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v_k_3951_);
lean_ctor_set(v___x_3956_, 1, v___x_3955_);
v___x_3957_ = lean_box(0);
v___x_3958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3956_);
lean_ctor_set(v___x_3958_, 1, v___x_3957_);
return v___x_3958_;
}
else
{
lean_object* v___x_3953_; 
lean_dec_ref(v_k_3951_);
v___x_3953_ = lean_box(0);
return v___x_3953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__1(lean_object* v_k_3959_, lean_object* v_x_3960_){
_start:
{
if (!lean_is_scalar(v_x_3960_))
{
lean_object* v_val_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v_val_3962_ = lean_ctor_get(v_x_3960_, 0);
lean_inc(v_val_3962_);
lean_dec_ref_known(v_x_3960_, 1);
v___x_3963_ = l_Lean_Lsp_instToJsonLeanDeclIdent_toJson(v_val_3962_);
v___x_3964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3964_, 0, v_k_3959_);
lean_ctor_set(v___x_3964_, 1, v___x_3963_);
v___x_3965_ = lean_box(0);
v___x_3966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3964_);
lean_ctor_set(v___x_3966_, 1, v___x_3965_);
return v___x_3966_;
}
else
{
lean_object* v___x_3961_; 
lean_dec_ref(v_k_3959_);
v___x_3961_ = lean_box(0);
return v___x_3961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonLeanLocationLink_toJson(lean_object* v_x_3967_){
_start:
{
lean_object* v_toLocationLink_3968_; lean_object* v_ident_x3f_3969_; uint8_t v_isDefault_3970_; lean_object* v_originSelectionRange_x3f_3971_; lean_object* v_targetUri_3972_; lean_object* v_targetRange_3973_; lean_object* v_targetSelectionRange_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; 
v_toLocationLink_3968_ = lean_ctor_get(v_x_3967_, 0);
lean_inc_ref(v_toLocationLink_3968_);
v_ident_x3f_3969_ = lean_ctor_get(v_x_3967_, 1);
lean_inc(v_ident_x3f_3969_);
v_isDefault_3970_ = lean_ctor_get_uint8(v_x_3967_, sizeof(void*)*2);
lean_dec_ref(v_x_3967_);
v_originSelectionRange_x3f_3971_ = lean_ctor_get(v_toLocationLink_3968_, 0);
lean_inc(v_originSelectionRange_x3f_3971_);
v_targetUri_3972_ = lean_ctor_get(v_toLocationLink_3968_, 1);
lean_inc_ref(v_targetUri_3972_);
v_targetRange_3973_ = lean_ctor_get(v_toLocationLink_3968_, 2);
lean_inc_ref(v_targetRange_3973_);
v_targetSelectionRange_3974_ = lean_ctor_get(v_toLocationLink_3968_, 3);
lean_inc_ref(v_targetSelectionRange_3974_);
lean_dec_ref(v_toLocationLink_3968_);
v___x_3975_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__0));
v___x_3976_ = l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__0(v___x_3975_, v_originSelectionRange_x3f_3971_);
v___x_3977_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__10));
v___x_3978_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3978_, 0, v_targetUri_3972_);
v___x_3979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3977_);
lean_ctor_set(v___x_3979_, 1, v___x_3978_);
v___x_3980_ = lean_box(0);
v___x_3981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3981_, 0, v___x_3979_);
lean_ctor_set(v___x_3981_, 1, v___x_3980_);
v___x_3982_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__15));
v___x_3983_ = l_Lean_Lsp_instToJsonRange_toJson(v_targetRange_3973_);
v___x_3984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3984_, 0, v___x_3982_);
lean_ctor_set(v___x_3984_, 1, v___x_3983_);
v___x_3985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3985_, 0, v___x_3984_);
lean_ctor_set(v___x_3985_, 1, v___x_3980_);
v___x_3986_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__20));
v___x_3987_ = l_Lean_Lsp_instToJsonRange_toJson(v_targetSelectionRange_3974_);
v___x_3988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3986_);
lean_ctor_set(v___x_3988_, 1, v___x_3987_);
v___x_3989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3988_);
lean_ctor_set(v___x_3989_, 1, v___x_3980_);
v___x_3990_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__25));
v___x_3991_ = l_Lean_Json_opt___at___00Lean_Lsp_instToJsonLeanLocationLink_toJson_spec__1(v___x_3990_, v_ident_x3f_3969_);
v___x_3992_ = ((lean_object*)(l_Lean_Lsp_instFromJsonLeanLocationLink_fromJson___closed__31));
v___x_3993_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_3993_, 0, v_isDefault_3970_);
v___x_3994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3992_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
v___x_3995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3995_, 0, v___x_3994_);
lean_ctor_set(v___x_3995_, 1, v___x_3980_);
v___x_3996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3995_);
lean_ctor_set(v___x_3996_, 1, v___x_3980_);
v___x_3997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3997_, 0, v___x_3991_);
lean_ctor_set(v___x_3997_, 1, v___x_3996_);
v___x_3998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3989_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v___x_3999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3999_, 0, v___x_3985_);
lean_ctor_set(v___x_3999_, 1, v___x_3998_);
v___x_4000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4000_, 0, v___x_3981_);
lean_ctor_set(v___x_4000_, 1, v___x_3999_);
v___x_4001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_3976_);
lean_ctor_set(v___x_4001_, 1, v___x_4000_);
v___x_4002_ = ((lean_object*)(l_Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson___closed__0));
v___x_4003_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanILeanHeaderSetupInfoParams_toJson_spec__1(v___x_4001_, v___x_4002_);
v___x_4004_ = l_Lean_Json_mkObj(v___x_4003_);
lean_dec(v___x_4003_);
return v___x_4004_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_JsonRpc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_DeclarationRange(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Lsp_instEmptyCollectionDecls___aux__1 = _init_l_Lean_Lsp_instEmptyCollectionDecls___aux__1();
lean_mark_persistent(l_Lean_Lsp_instEmptyCollectionDecls___aux__1);
l_Lean_Lsp_instEmptyCollectionDecls = _init_l_Lean_Lsp_instEmptyCollectionDecls();
lean_mark_persistent(l_Lean_Lsp_instEmptyCollectionDecls);
l_Lean_Lsp_instEmptyCollectionModuleRefs___aux__1 = _init_l_Lean_Lsp_instEmptyCollectionModuleRefs___aux__1();
lean_mark_persistent(l_Lean_Lsp_instEmptyCollectionModuleRefs___aux__1);
l_Lean_Lsp_instEmptyCollectionModuleRefs = _init_l_Lean_Lsp_instEmptyCollectionModuleRefs();
lean_mark_persistent(l_Lean_Lsp_instEmptyCollectionModuleRefs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Lsp_Internal(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Basic(uint8_t builtin);
lean_object* initialize_Lean_Data_JsonRpc(uint8_t builtin);
lean_object* initialize_Lean_Data_DeclarationRange(uint8_t builtin);
lean_object* initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Lsp_Internal(builtin);
}
#ifdef __cplusplus
}
#endif
