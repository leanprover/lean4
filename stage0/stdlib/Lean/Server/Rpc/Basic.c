// Lean compiler output
// Module: Lean.Server.Rpc.Basic
// Imports: public import Init.Dynamic public import Lean.Data.Json.FromToJson.Basic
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
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_USize_fromJson_x3f___boxed(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Prod_toJson___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
struct lean_results_1 l_Lean_Prod_fromJson_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfExceptTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_MonadExcept_ofExcept___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_of_nat(lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_instDecidableEqUSize___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_USize_toUInt64___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_bignumToJson(lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Option_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Option_toJson___redArg(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Lsp_instInhabitedRpcRef_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Lsp_instInhabitedRpcRef_default___closed__0;
LEAN_EXPORT size_t l_Lean_Lsp_instInhabitedRpcRef_default;
LEAN_EXPORT size_t l_Lean_Lsp_instInhabitedRpcRef;
LEAN_EXPORT uint8_t l_Lean_Lsp_instBEqRpcRef_beq(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_instBEqRpcRef_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_instBEqRpcRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instBEqRpcRef_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instBEqRpcRef___closed__0 = (const lean_object*)&l_Lean_Lsp_instBEqRpcRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instBEqRpcRef = (const lean_object*)&l_Lean_Lsp_instBEqRpcRef___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Lsp_instHashableRpcRef_hash(size_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_instHashableRpcRef_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instHashableRpcRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instHashableRpcRef_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instHashableRpcRef___closed__0 = (const lean_object*)&l_Lean_Lsp_instHashableRpcRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instHashableRpcRef = (const lean_object*)&l_Lean_Lsp_instHashableRpcRef___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToStringRpcRef___lam__0(size_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToStringRpcRef___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToStringRpcRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToStringRpcRef___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToStringRpcRef___closed__0 = (const lean_object*)&l_Lean_Lsp_instToStringRpcRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToStringRpcRef = (const lean_object*)&l_Lean_Lsp_instToStringRpcRef___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__0_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__1_value;
static const lean_string_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "v1"};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__2_value;
static const lean_string_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "v0"};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__3 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__3_value;
static const lean_string_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__4 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__4_value)}};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__6 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__7 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instFromJsonRpcWireFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat___closed__0 = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat = (const lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__3_value)}};
static const lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__2_value)}};
static const lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__1 = (const lean_object*)&l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_instToJsonRpcWireFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_instToJsonRpcWireFormat_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_instToJsonRpcWireFormat___closed__0 = (const lean_object*)&l_Lean_Lsp_instToJsonRpcWireFormat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_instToJsonRpcWireFormat = (const lean_object*)&l_Lean_Lsp_instToJsonRpcWireFormat___closed__0_value;
static const lean_string_object l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0 = (const lean_object*)&l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0_value;
static const lean_string_object l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "__rpcref"};
static const lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1 = (const lean_object*)&l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn___boxed__const__1_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(1ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn___boxed__const__1_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn___boxed__const__1_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_freshWithRpcRefId;
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_rpcStoreRef___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__0;
static const lean_closure_object l_Lean_Server_rpcStoreRef___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_USize_toUInt64___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__1 = (const lean_object*)&l_Lean_Server_rpcStoreRef___redArg___closed__1_value;
static const lean_string_object l_Lean_Server_rpcStoreRef___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Server.Rpc.Basic"};
static const lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__2 = (const lean_object*)&l_Lean_Server_rpcStoreRef___redArg___closed__2_value;
static const lean_string_object l_Lean_Server_rpcStoreRef___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Server.rpcStoreRef"};
static const lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__3 = (const lean_object*)&l_Lean_Server_rpcStoreRef___redArg___closed__3_value;
static const lean_string_object l_Lean_Server_rpcStoreRef___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "Found object ID in `refsById` but not in `aliveRefs`."};
static const lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__4 = (const lean_object*)&l_Lean_Server_rpcStoreRef___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Server_rpcStoreRef___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_rpcStoreRef___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "RPC call type mismatch in reference '"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__0 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "'\nexpected '"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__1 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__1_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "', "};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__2 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__2_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "got '"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__3 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__3_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__4 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__4_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "RPC reference '"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__5 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__5_value;
static const lean_string_object l_Lean_Server_rpcGetRef___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "' is not valid"};
static const lean_object* l_Lean_Server_rpcGetRef___redArg___closed__6 = (const lean_object*)&l_Lean_Server_rpcGetRef___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_rpcGetRef___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcGetRef___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_rpcGetRef(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcGetRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcReleaseRef(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_rpcReleaseRef___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__0 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__0_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__1 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__1_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__2 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__2_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__3 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__3_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__4 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__4_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__5 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__5_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__6 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__0_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__1_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__7 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__7_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__2_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__3_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__4_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__5_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__8 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__8_value),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__6_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9 = (const lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20;
static lean_once_cell_t l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21;
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_instRpcEncodableOption___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_instRpcEncodableOption___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Server_instRpcEncodableOption___redArg___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableOption___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instRpcEncodableOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Server_instRpcEncodableOption___redArg___closed__0 = (const lean_object*)&l_Lean_Server_instRpcEncodableOption___redArg___closed__0_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableOption___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableOption___redArg___closed__1 = (const lean_object*)&l_Lean_Server_instRpcEncodableOption___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableArray___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__0 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__0_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__4, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__1 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__1_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__2 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__2_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__9, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__3 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__3_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_map, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__4 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableArray___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__4_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__0_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__5 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__5_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_pure, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__6 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableArray___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__5_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__6_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__1_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__2_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__3_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__7 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__7_value;
static const lean_closure_object l_Lean_Server_instRpcEncodableArray___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9_value)} };
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__8 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Server_instRpcEncodableArray___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__7_value),((lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__8_value)}};
static const lean_object* l_Lean_Server_instRpcEncodableArray___redArg___closed__9 = (const lean_object*)&l_Lean_Server_instRpcEncodableArray___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableProd___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_USize_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___closed__0 = (const lean_object*)&l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName(lean_object*, lean_object*);
static size_t _init_l_Lean_Lsp_instInhabitedRpcRef_default___closed__0(void){
_start:
{
lean_object* v___x_1_; size_t v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_usize_of_nat(v___x_1_);
return v___x_2_;
}
}
static size_t _init_l_Lean_Lsp_instInhabitedRpcRef_default(void){
_start:
{
size_t v___x_3_; 
v___x_3_ = lean_usize_once(&l_Lean_Lsp_instInhabitedRpcRef_default___closed__0, &l_Lean_Lsp_instInhabitedRpcRef_default___closed__0_once, _init_l_Lean_Lsp_instInhabitedRpcRef_default___closed__0);
return v___x_3_;
}
}
static size_t _init_l_Lean_Lsp_instInhabitedRpcRef(void){
_start:
{
size_t v___x_4_; 
v___x_4_ = l_Lean_Lsp_instInhabitedRpcRef_default;
return v___x_4_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_instBEqRpcRef_beq(size_t v_x_5_, size_t v_x_6_){
_start:
{
uint8_t v___x_7_; 
v___x_7_ = lean_usize_dec_eq(v_x_5_, v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instBEqRpcRef_beq___boxed(lean_object* v_x_8_, lean_object* v_x_9_){
_start:
{
size_t v_x_38__boxed_10_; size_t v_x_39__boxed_11_; uint8_t v_res_12_; lean_object* v_r_13_; 
v_x_38__boxed_10_ = lean_unbox_usize(v_x_8_);
lean_dec(v_x_8_);
v_x_39__boxed_11_ = lean_unbox_usize(v_x_9_);
lean_dec(v_x_9_);
v_res_12_ = l_Lean_Lsp_instBEqRpcRef_beq(v_x_38__boxed_10_, v_x_39__boxed_11_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT uint64_t l_Lean_Lsp_instHashableRpcRef_hash(size_t v_t_16_){
_start:
{
uint64_t v___x_17_; 
v___x_17_ = lean_usize_to_uint64(v_t_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instHashableRpcRef_hash___boxed(lean_object* v_t_18_){
_start:
{
size_t v_t_boxed_19_; uint64_t v_res_20_; lean_object* v_r_21_; 
v_t_boxed_19_ = lean_unbox_usize(v_t_18_);
lean_dec(v_t_18_);
v_res_20_ = l_Lean_Lsp_instHashableRpcRef_hash(v_t_boxed_19_);
v_r_21_ = lean_box_uint64(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToStringRpcRef___lam__0(size_t v_r_24_){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = lean_usize_to_nat(v_r_24_);
v___x_26_ = l_Nat_reprFast(v___x_25_);
lean_dec(v___x_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToStringRpcRef___lam__0___boxed(lean_object* v_r_27_){
_start:
{
size_t v_r_boxed_28_; lean_object* v_res_29_; 
v_r_boxed_28_ = lean_unbox_usize(v_r_27_);
lean_dec(v_r_27_);
v_res_29_ = l_Lean_Lsp_instToStringRpcRef___lam__0(v_r_boxed_28_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorIdx___impl(uint8_t v_x_32_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lean_box(v_x_32_);
v___x_34_ = lean_obj_tag_nat(v___x_33_);
lean_dec(v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorIdx___impl___boxed(lean_object* v_x_35_){
_start:
{
uint8_t v_x_4__boxed_36_; lean_object* v_res_37_; 
v_x_4__boxed_36_ = lean_unbox(v_x_35_);
v_res_37_ = l_Lean_Lsp_RpcWireFormat_ctorIdx___impl(v_x_4__boxed_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___redArg(lean_object* v_k_38_){
_start:
{
lean_inc(v_k_38_);
return v_k_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___redArg___boxed(lean_object* v_k_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_Lsp_RpcWireFormat_ctorElim___redArg(v_k_39_);
lean_dec(v_k_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim(lean_object* v_motive_41_, lean_object* v_ctorIdx_42_, uint8_t v_t_43_, lean_object* v_h_44_, lean_object* v_k_45_){
_start:
{
lean_inc(v_k_45_);
return v_k_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_ctorElim___boxed(lean_object* v_motive_46_, lean_object* v_ctorIdx_47_, lean_object* v_t_48_, lean_object* v_h_49_, lean_object* v_k_50_){
_start:
{
uint8_t v_t_boxed_51_; lean_object* v_res_52_; 
v_t_boxed_51_ = lean_unbox(v_t_48_);
v_res_52_ = l_Lean_Lsp_RpcWireFormat_ctorElim(v_motive_46_, v_ctorIdx_47_, v_t_boxed_51_, v_h_49_, v_k_50_);
lean_dec(v_k_50_);
lean_dec(v_ctorIdx_47_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___redArg(lean_object* v_v0_53_){
_start:
{
lean_inc(v_v0_53_);
return v_v0_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___redArg___boxed(lean_object* v_v0_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Lsp_RpcWireFormat_v0_elim___redArg(v_v0_54_);
lean_dec(v_v0_54_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim(lean_object* v_motive_56_, uint8_t v_t_57_, lean_object* v_h_58_, lean_object* v_v0_59_){
_start:
{
lean_inc(v_v0_59_);
return v_v0_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v0_elim___boxed(lean_object* v_motive_60_, lean_object* v_t_61_, lean_object* v_h_62_, lean_object* v_v0_63_){
_start:
{
uint8_t v_t_boxed_64_; lean_object* v_res_65_; 
v_t_boxed_64_ = lean_unbox(v_t_61_);
v_res_65_ = l_Lean_Lsp_RpcWireFormat_v0_elim(v_motive_60_, v_t_boxed_64_, v_h_62_, v_v0_63_);
lean_dec(v_v0_63_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___redArg(lean_object* v_v1_66_){
_start:
{
lean_inc(v_v1_66_);
return v_v1_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___redArg___boxed(lean_object* v_v1_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_Lsp_RpcWireFormat_v1_elim___redArg(v_v1_67_);
lean_dec(v_v1_67_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim(lean_object* v_motive_69_, uint8_t v_t_70_, lean_object* v_h_71_, lean_object* v_v1_72_){
_start:
{
lean_inc(v_v1_72_);
return v_v1_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_v1_elim___boxed(lean_object* v_motive_73_, lean_object* v_t_74_, lean_object* v_h_75_, lean_object* v_v1_76_){
_start:
{
uint8_t v_t_boxed_77_; lean_object* v_res_78_; 
v_t_boxed_77_ = lean_unbox(v_t_74_);
v_res_78_ = l_Lean_Lsp_RpcWireFormat_v1_elim(v_motive_73_, v_t_boxed_77_, v_h_75_, v_v1_76_);
lean_dec(v_v1_76_);
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson(lean_object* v_json_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Lean_Json_getTag_x3f(v_json_93_);
if (!lean_is_scalar(v___x_94_))
{
lean_object* v_val_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_val_96_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_val_96_);
lean_dec_ref_known(v___x_94_, 1);
v___x_97_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__2));
v___x_98_ = lean_string_dec_eq(v_val_96_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__3));
v___x_100_ = lean_string_dec_eq(v_val_96_, v___x_99_);
lean_dec(v_val_96_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; 
v___x_101_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_101_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_101_);
lean_dec_ref(v___x_101_);
return _res;
}
else
{
lean_object* v___x_102_; 
v___x_102_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_102_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_102_);
lean_dec_ref(v___x_102_);
return _res;
}
}
else
{
lean_object* v___x_103_; 
lean_dec(v_val_96_);
v___x_103_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_103_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_103_);
lean_dec_ref(v___x_103_);
return _res;
}
}
else
{
lean_object* v___x_95_; 
v___x_95_ = ((lean_object*)(l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_95_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_95_);
lean_dec_ref(v___x_95_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson___boxed(lean_object* v_json_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRpcWireFormat_fromJson(v_json_104_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson(uint8_t v_x_112_){
_start:
{
if (v_x_112_ == 0)
{
lean_object* v___x_113_; 
v___x_113_ = ((lean_object*)(l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__0));
return v___x_113_;
}
else
{
lean_object* v___x_114_; 
v___x_114_ = ((lean_object*)(l_Lean_Lsp_instToJsonRpcWireFormat_toJson___closed__1));
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_instToJsonRpcWireFormat_toJson___boxed(lean_object* v_x_115_){
_start:
{
uint8_t v_x_44__boxed_116_; lean_object* v_res_117_; 
v_x_44__boxed_116_ = lean_unbox(v_x_115_);
v_res_117_ = l_Lean_Lsp_instToJsonRpcWireFormat_toJson(v_x_44__boxed_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName(uint8_t v_x_122_){
_start:
{
if (v_x_122_ == 0)
{
lean_object* v___x_123_; 
v___x_123_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0));
return v___x_123_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1));
return v___x_124_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RpcWireFormat_refFieldName___boxed(lean_object* v_x_125_){
_start:
{
uint8_t v_x_22__boxed_126_; lean_object* v_res_127_; 
v_x_22__boxed_126_ = lean_unbox(v_x_125_);
v_res_127_ = l_Lean_Lsp_RpcWireFormat_refFieldName(v_x_22__boxed_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef_default___redArg(lean_object* v_inst_128_){
_start:
{
size_t v___x_129_; lean_object* v___x_130_; 
v___x_129_ = lean_usize_once(&l_Lean_Lsp_instInhabitedRpcRef_default___closed__0, &l_Lean_Lsp_instInhabitedRpcRef_default___closed__0_once, _init_l_Lean_Lsp_instInhabitedRpcRef_default___closed__0);
v___x_130_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_130_, 0, v_inst_128_);
lean_ctor_set_usize(v___x_130_, 1, v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef_default(lean_object* v_00_u03b1_131_, lean_object* v_inst_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_Server_instInhabitedWithRpcRef_default___redArg(v_inst_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef___redArg(lean_object* v_inst_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_Server_instInhabitedWithRpcRef_default___redArg(v_inst_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedWithRpcRef(lean_object* v_a_136_, lean_object* v_inst_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_Lean_Server_instInhabitedWithRpcRef_default___redArg(v_inst_137_);
return v___x_138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v_tag_144_; 
v___x_142_ = ((lean_object*)(l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn___boxed__const__1_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2_));
v___x_143_ = lean_st_mk_ref(v___x_142_);
v_tag_144_ = 0;
struct lean_results_1 _res = {v___x_143_, v_tag_144_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2____boxed(lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2_();
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___redArg(lean_object* v_val_147_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; size_t v___x_151_; size_t v___x_152_; size_t v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; size_t v___x_157_; 
v___x_149_ = l_Lean_Server_freshWithRpcRefId;
v___x_150_ = lean_st_ref_take(v___x_149_);
v___x_151_ = ((size_t)1ULL);
v___x_152_ = lean_unbox_usize(v___x_150_);
v___x_153_ = lean_usize_add(v___x_152_, v___x_151_);
v___x_154_ = lean_box_usize(v___x_153_);
v___x_155_ = lean_st_ref_put(v___x_149_, v___x_154_);
v___x_156_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_156_, 0, v_val_147_);
v___x_157_ = lean_unbox_usize(v___x_150_);
lean_dec(v___x_150_);
lean_ctor_set_usize(v___x_156_, 1, v___x_157_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___redArg___boxed(lean_object* v_val_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_Server_WithRpcRef_mk___redArg(v_val_158_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk(lean_object* v_00_u03b1_161_, lean_object* v_val_162_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = l_Lean_Server_WithRpcRef_mk___redArg(v_val_162_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_WithRpcRef_mk___boxed(lean_object* v_00_u03b1_165_, lean_object* v_val_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Server_WithRpcRef_mk(v_00_u03b1_165_, v_val_166_);
return v_res_168_;
}
}
static lean_object* _init_l_Lean_Server_rpcStoreRef___redArg___closed__0(void){
_start:
{
lean_object* v___x_169_; lean_object* v___f_170_; 
v___x_169_ = lean_alloc_closure((void*)(l_instDecidableEqUSize___boxed), 2, 0);
v___f_170_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_170_, 0, v___x_169_);
return v___f_170_;
}
}
static lean_object* _init_l_Lean_Server_rpcStoreRef___redArg___closed__5(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_175_ = ((lean_object*)(l_Lean_Server_rpcStoreRef___redArg___closed__4));
v___x_176_ = lean_unsigned_to_nat(15u);
v___x_177_ = lean_unsigned_to_nat(132u);
v___x_178_ = ((lean_object*)(l_Lean_Server_rpcStoreRef___redArg___closed__3));
v___x_179_ = ((lean_object*)(l_Lean_Server_rpcStoreRef___redArg___closed__2));
v___x_180_ = l_mkPanicMessageWithDecl(v___x_179_, v___x_178_, v___x_177_, v___x_176_, v___x_175_);
return v___x_180_;
}
}
static lean_object* _init_l_Lean_Server_rpcStoreRef___redArg___boxed__const__1(void){
_start:
{
size_t v___x_181_; lean_object* v___x_182_; 
v___x_181_ = l_Lean_Lsp_instInhabitedRpcRef_default;
v___x_182_ = lean_box_usize(v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___redArg(lean_object* v_inst_183_, lean_object* v_obj_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_aliveRefs_186_; lean_object* v_refsById_187_; size_t v_nextRef_188_; uint8_t v_wireFormat_189_; lean_object* v_val_190_; size_t v_id_191_; lean_object* v___f_192_; lean_object* v___f_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v_aliveRefs_186_ = lean_ctor_get(v_a_185_, 0);
v_refsById_187_ = lean_ctor_get(v_a_185_, 1);
v_nextRef_188_ = lean_ctor_get_usize(v_a_185_, 2);
v_wireFormat_189_ = lean_ctor_get_uint8(v_a_185_, sizeof(void*)*3);
v_val_190_ = lean_ctor_get(v_obj_184_, 0);
v_id_191_ = lean_ctor_get_usize(v_obj_184_, 1);
v___f_192_ = lean_obj_once(&l_Lean_Server_rpcStoreRef___redArg___closed__0, &l_Lean_Server_rpcStoreRef___redArg___closed__0_once, _init_l_Lean_Server_rpcStoreRef___redArg___closed__0);
v___f_193_ = ((lean_object*)(l_Lean_Server_rpcStoreRef___redArg___closed__1));
v___x_194_ = ((lean_object*)(l_Lean_Lsp_instBEqRpcRef___closed__0));
v___x_195_ = ((lean_object*)(l_Lean_Lsp_instHashableRpcRef___closed__0));
v___x_196_ = lean_box_usize(v_id_191_);
v___x_197_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_192_, v___f_193_, v_refsById_187_, v___x_196_);
if (!lean_is_scalar(v___x_197_))
{
lean_object* v_val_219_; lean_object* v___x_220_; 
lean_dec(v_inst_183_);
v_val_219_ = lean_ctor_get(v___x_197_, 0);
lean_inc_n(v_val_219_, 2);
lean_dec_ref_known(v___x_197_, 1);
v___x_220_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_194_, v___x_195_, v_aliveRefs_186_, v_val_219_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_242_; 
lean_inc_ref(v_refsById_187_);
lean_inc_ref(v_aliveRefs_186_);
v_isSharedCheck_242_ = !lean_is_exclusive(v_a_185_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; lean_object* v_unused_244_; 
v_unused_243_ = lean_ctor_get(v_a_185_, 1);
lean_dec(v_unused_243_);
v_unused_244_ = lean_ctor_get(v_a_185_, 0);
lean_dec(v_unused_244_);
v___x_222_ = v_a_185_;
v_isShared_223_ = v_isSharedCheck_242_;
goto v_resetjp_221_;
}
else
{
lean_dec(v_a_185_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_242_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v_val_224_; lean_object* v_obj_225_; size_t v_id_226_; lean_object* v_rc_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_241_; 
v_val_224_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_224_);
lean_dec_ref_known(v___x_220_, 1);
v_obj_225_ = lean_ctor_get(v_val_224_, 0);
v_id_226_ = lean_ctor_get_usize(v_val_224_, 2);
v_rc_227_ = lean_ctor_get(v_val_224_, 1);
v_isSharedCheck_241_ = !lean_is_exclusive(v_val_224_);
if (v_isSharedCheck_241_ == 0)
{
v___x_229_ = v_val_224_;
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_rc_227_);
lean_inc(v_obj_225_);
lean_dec(v_val_224_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_rc_227_, v___x_231_);
lean_dec(v_rc_227_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 1, v___x_232_);
v___x_234_ = v___x_229_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_obj_225_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___x_232_);
lean_ctor_set_usize(v_reuseFailAlloc_240_, 2, v_id_226_);
v___x_234_ = v_reuseFailAlloc_240_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; lean_object* v___x_237_; 
lean_inc(v_val_219_);
v___x_235_ = l_Lean_PersistentHashMap_insert___redArg(v___x_194_, v___x_195_, v_aliveRefs_186_, v_val_219_, v___x_234_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v___x_235_);
v___x_237_ = v___x_222_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_refsById_187_);
lean_ctor_set_usize(v_reuseFailAlloc_239_, 2, v_nextRef_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_239_, sizeof(void*)*3, v_wireFormat_189_);
v___x_237_ = v_reuseFailAlloc_239_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
lean_object* v___x_238_; 
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v_val_219_);
lean_ctor_set(v___x_238_, 1, v___x_237_);
return v___x_238_;
}
}
}
}
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
lean_dec(v___x_220_);
lean_dec(v_val_219_);
v___x_245_ = lean_obj_once(&l_Lean_Server_rpcStoreRef___redArg___closed__5, &l_Lean_Server_rpcStoreRef___redArg___closed__5_once, _init_l_Lean_Server_rpcStoreRef___redArg___closed__5);
v___x_246_ = l_Lean_Server_rpcStoreRef___redArg___boxed__const__1;
v___x_247_ = l_panic___redArg(v___x_246_, v___x_245_);
v___x_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
lean_ctor_set(v___x_248_, 1, v_a_185_);
return v___x_248_;
}
}
else
{
lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_216_; 
lean_inc_ref(v_refsById_187_);
lean_inc_ref(v_aliveRefs_186_);
v_isSharedCheck_216_ = !lean_is_exclusive(v_a_185_);
if (v_isSharedCheck_216_ == 0)
{
lean_object* v_unused_217_; lean_object* v_unused_218_; 
v_unused_217_ = lean_ctor_get(v_a_185_, 1);
lean_dec(v_unused_217_);
v_unused_218_ = lean_ctor_get(v_a_185_, 0);
lean_dec(v_unused_218_);
v___x_199_ = v_a_185_;
v_isShared_200_ = v_isSharedCheck_216_;
goto v_resetjp_198_;
}
else
{
lean_dec(v_a_185_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_216_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; size_t v___x_209_; size_t v___x_210_; lean_object* v___x_212_; 
lean_inc(v_val_190_);
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v_inst_183_);
lean_ctor_set(v___x_201_, 1, v_val_190_);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1);
lean_ctor_set(v___x_203_, 0, v___x_201_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
lean_ctor_set_usize(v___x_203_, 2, v_id_191_);
v___x_204_ = lean_box_usize(v_nextRef_188_);
v___x_205_ = l_Lean_PersistentHashMap_insert___redArg(v___x_194_, v___x_195_, v_aliveRefs_186_, v___x_204_, v___x_203_);
v___x_206_ = lean_box_usize(v_id_191_);
v___x_207_ = lean_box_usize(v_nextRef_188_);
v___x_208_ = l_Lean_PersistentHashMap_insert___redArg(v___f_192_, v___f_193_, v_refsById_187_, v___x_206_, v___x_207_);
v___x_209_ = ((size_t)1ULL);
v___x_210_ = lean_usize_add(v_nextRef_188_, v___x_209_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 1, v___x_208_);
lean_ctor_set(v___x_199_, 0, v___x_205_);
v___x_212_ = v___x_199_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v___x_208_);
lean_ctor_set_uint8(v_reuseFailAlloc_215_, sizeof(void*)*3, v_wireFormat_189_);
v___x_212_ = v_reuseFailAlloc_215_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_ctor_set_usize(v___x_212_, 2, v___x_210_);
v___x_213_ = lean_box_usize(v_nextRef_188_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v___x_212_);
return v___x_214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___redArg___boxed(lean_object* v_inst_249_, lean_object* v_obj_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_Server_rpcStoreRef___redArg(v_inst_249_, v_obj_250_, v_a_251_);
lean_dec_ref(v_obj_250_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef(lean_object* v_00_u03b1_253_, lean_object* v_inst_254_, lean_object* v_obj_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = l_Lean_Server_rpcStoreRef___redArg(v_inst_254_, v_obj_255_, v_a_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcStoreRef___boxed(lean_object* v_00_u03b1_258_, lean_object* v_inst_259_, lean_object* v_obj_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_Server_rpcStoreRef(v_00_u03b1_258_, v_inst_259_, v_obj_260_, v_a_261_);
lean_dec_ref(v_obj_260_);
return v_res_262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_rpcGetRef___redArg(lean_object* v_inst_270_, size_t v_r_271_, lean_object* v_a_272_){
_start:
{
lean_object* v_aliveRefs_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v_aliveRefs_273_ = lean_ctor_get(v_a_272_, 0);
v___x_274_ = ((lean_object*)(l_Lean_Lsp_instBEqRpcRef___closed__0));
v___x_275_ = ((lean_object*)(l_Lean_Lsp_instHashableRpcRef___closed__0));
v___x_276_ = lean_box_usize(v_r_271_);
v___x_277_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_274_, v___x_275_, v_aliveRefs_273_, v___x_276_);
if (lean_obj_tag(v___x_277_) == 1)
{
lean_object* v_val_278_; lean_object* v_obj_279_; size_t v_id_280_; lean_object* v___x_281_; 
v_val_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v___x_277_, 1);
v_obj_279_ = lean_ctor_get(v_val_278_, 0);
lean_inc(v_obj_279_);
v_id_280_ = lean_ctor_get_usize(v_val_278_, 2);
lean_dec(v_val_278_);
v___x_281_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_obj_279_, v_inst_270_);
if (lean_obj_tag(v___x_281_) == 1)
{
lean_object* v_val_282_; lean_object* v___x_283_; uint8_t v_tag_284_; 
lean_dec(v_obj_279_);
lean_dec(v_inst_270_);
v_val_282_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_val_282_);
lean_dec_ref_known(v___x_281_, 1);
v___x_283_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_283_, 0, v_val_282_);
lean_ctor_set_usize(v___x_283_, 1, v_id_280_);
v_tag_284_ = 1;
struct lean_results_1 _res = {v___x_283_, v_tag_284_};
return _res;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v_tag_303_; 
lean_dec(v___x_281_);
v___x_285_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__0));
v___x_286_ = lean_usize_to_nat(v_r_271_);
v___x_287_ = l_Nat_reprFast(v___x_286_);
lean_dec(v___x_286_);
v___x_288_ = lean_string_append(v___x_285_, v___x_287_);
lean_dec_ref(v___x_287_);
v___x_289_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__1));
v___x_290_ = lean_string_append(v___x_288_, v___x_289_);
v___x_291_ = 1;
v___x_292_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_270_, v___x_291_);
v___x_293_ = lean_string_append(v___x_290_, v___x_292_);
lean_dec_ref(v___x_292_);
v___x_294_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__2));
v___x_295_ = lean_string_append(v___x_293_, v___x_294_);
v___x_296_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__3));
v___x_297_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_obj_279_);
lean_dec(v_obj_279_);
v___x_298_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_297_, v___x_291_);
v___x_299_ = lean_string_append(v___x_296_, v___x_298_);
lean_dec_ref(v___x_298_);
v___x_300_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__4));
v___x_301_ = lean_string_append(v___x_299_, v___x_300_);
v___x_302_ = lean_string_append(v___x_295_, v___x_301_);
lean_dec_ref(v___x_301_);
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_303_};
return _res;
}
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v_tag_310_; 
lean_dec(v___x_277_);
lean_dec(v_inst_270_);
v___x_304_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__5));
v___x_305_ = lean_usize_to_nat(v_r_271_);
v___x_306_ = l_Nat_reprFast(v___x_305_);
lean_dec(v___x_305_);
v___x_307_ = lean_string_append(v___x_304_, v___x_306_);
lean_dec_ref(v___x_306_);
v___x_308_ = ((lean_object*)(l_Lean_Server_rpcGetRef___redArg___closed__6));
v___x_309_ = lean_string_append(v___x_307_, v___x_308_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcGetRef___redArg___boxed(lean_object* v_inst_311_, lean_object* v_r_312_, lean_object* v_a_313_){
_start:
{
size_t v_r_boxed_314_; lean_object* v_res_315_; 
v_r_boxed_314_ = lean_unbox_usize(v_r_312_);
lean_dec(v_r_312_);
{
struct lean_results_1 _res = l_Lean_Server_rpcGetRef___redArg(v_inst_311_, v_r_boxed_314_, v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec_ref(v_a_313_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_rpcGetRef(lean_object* v_00_u03b1_316_, lean_object* v_inst_317_, size_t v_r_318_, lean_object* v_a_319_){
_start:
{
return l_Lean_Server_rpcGetRef___redArg(v_inst_317_, v_r_318_, v_a_319_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcGetRef___boxed(lean_object* v_00_u03b1_322_, lean_object* v_inst_323_, lean_object* v_r_324_, lean_object* v_a_325_){
_start:
{
size_t v_r_boxed_326_; lean_object* v_res_327_; 
v_r_boxed_326_ = lean_unbox_usize(v_r_324_);
lean_dec(v_r_324_);
{
struct lean_results_1 _res = l_Lean_Server_rpcGetRef(v_00_u03b1_322_, v_inst_323_, v_r_boxed_326_, v_a_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec_ref(v_a_325_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11(lean_object* v_xs_328_, size_t v_v_329_, lean_object* v_i_330_){
_start:
{
lean_object* v___x_331_; uint8_t v___x_332_; 
v___x_331_ = lean_array_get_size(v_xs_328_);
v___x_332_ = lean_nat_dec_lt(v_i_330_, v___x_331_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; 
lean_dec(v_i_330_);
v___x_333_ = lean_box(0);
return v___x_333_;
}
else
{
lean_object* v___x_334_; size_t v___x_335_; uint8_t v___x_336_; 
v___x_334_ = lean_array_fget_borrowed(v_xs_328_, v_i_330_);
v___x_335_ = lean_unbox_usize(v___x_334_);
v___x_336_ = lean_usize_dec_eq(v___x_335_, v_v_329_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = lean_unsigned_to_nat(1u);
v___x_338_ = lean_nat_add(v_i_330_, v___x_337_);
lean_dec(v_i_330_);
v_i_330_ = v___x_338_;
goto _start;
}
else
{
lean_object* v___x_340_; 
v___x_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_340_, 0, v_i_330_);
return v___x_340_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11___boxed(lean_object* v_xs_341_, lean_object* v_v_342_, lean_object* v_i_343_){
_start:
{
size_t v_v_boxed_344_; lean_object* v_res_345_; 
v_v_boxed_344_ = lean_unbox_usize(v_v_342_);
lean_dec(v_v_342_);
v_res_345_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11(v_xs_341_, v_v_boxed_344_, v_i_343_);
lean_dec_ref(v_xs_341_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8(lean_object* v_xs_346_, size_t v_v_347_){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = lean_unsigned_to_nat(0u);
v___x_349_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8_spec__11(v_xs_346_, v_v_347_, v___x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8___boxed(lean_object* v_xs_350_, lean_object* v_v_351_){
_start:
{
size_t v_v_boxed_352_; lean_object* v_res_353_; 
v_v_boxed_352_ = lean_unbox_usize(v_v_351_);
lean_dec(v_v_351_);
v_res_353_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8(v_xs_350_, v_v_boxed_352_);
lean_dec_ref(v_xs_350_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(lean_object* v_x_354_, size_t v_x_355_, size_t v_x_356_){
_start:
{
if (lean_ptr_tag(v_x_354_) == 0)
{
lean_object* v_es_357_; lean_object* v___x_358_; size_t v___x_359_; size_t v___x_360_; lean_object* v_j_361_; lean_object* v_entry_362_; 
v_es_357_ = lean_ctor_get(v_x_354_, 0);
v___x_358_ = lean_box(2);
v___x_359_ = ((size_t)31ULL);
v___x_360_ = lean_usize_land(v_x_355_, v___x_359_);
v_j_361_ = lean_usize_to_nat(v___x_360_);
v_entry_362_ = lean_array_get(v___x_358_, v_es_357_, v_j_361_);
switch(lean_obj_tag(v_entry_362_))
{
case 0:
{
lean_object* v_key_363_; size_t v___x_364_; uint8_t v___x_365_; 
v_key_363_ = lean_ctor_get(v_entry_362_, 0);
lean_inc(v_key_363_);
lean_dec_ref_known(v_entry_362_, 2);
v___x_364_ = lean_unbox_usize(v_key_363_);
lean_dec(v_key_363_);
v___x_365_ = lean_usize_dec_eq(v_x_356_, v___x_364_);
if (v___x_365_ == 0)
{
lean_dec(v_j_361_);
return v_x_354_;
}
else
{
lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_373_; 
lean_inc_ref(v_es_357_);
v_isSharedCheck_373_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_373_ == 0)
{
lean_object* v_unused_374_; 
v_unused_374_ = lean_ctor_get(v_x_354_, 0);
lean_dec(v_unused_374_);
v___x_367_ = v_x_354_;
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
else
{
lean_dec(v_x_354_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = lean_array_set(v_es_357_, v_j_361_, v___x_358_);
lean_dec(v_j_361_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 0, v___x_369_);
v___x_371_ = v___x_367_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
case 1:
{
lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_409_; 
lean_inc_ref(v_es_357_);
v_isSharedCheck_409_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_409_ == 0)
{
lean_object* v_unused_410_; 
v_unused_410_ = lean_ctor_get(v_x_354_, 0);
lean_dec(v_unused_410_);
v___x_376_ = v_x_354_;
v_isShared_377_ = v_isSharedCheck_409_;
goto v_resetjp_375_;
}
else
{
lean_dec(v_x_354_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_409_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v_node_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_408_; 
v_node_378_ = lean_ctor_get(v_entry_362_, 0);
v_isSharedCheck_408_ = !lean_is_exclusive(v_entry_362_);
if (v_isSharedCheck_408_ == 0)
{
v___x_380_ = v_entry_362_;
v_isShared_381_ = v_isSharedCheck_408_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_node_378_);
lean_dec(v_entry_362_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_408_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
size_t v___x_382_; lean_object* v_entries_383_; size_t v___x_384_; lean_object* v_newNode_385_; lean_object* v___x_386_; 
v___x_382_ = ((size_t)5ULL);
v_entries_383_ = lean_array_set(v_es_357_, v_j_361_, v___x_358_);
v___x_384_ = lean_usize_shift_right(v_x_355_, v___x_382_);
v_newNode_385_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(v_node_378_, v___x_384_, v_x_356_);
lean_inc_ref(v_newNode_385_);
v___x_386_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_385_);
if (!lean_is_scalar(v___x_386_))
{
lean_object* v_val_394_; lean_object* v_fst_395_; lean_object* v_snd_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_407_; 
lean_dec_ref(v_newNode_385_);
lean_del_object(v___x_380_);
v_val_394_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_val_394_);
lean_dec_ref_known(v___x_386_, 1);
v_fst_395_ = lean_ctor_get(v_val_394_, 0);
v_snd_396_ = lean_ctor_get(v_val_394_, 1);
v_isSharedCheck_407_ = !lean_is_exclusive(v_val_394_);
if (v_isSharedCheck_407_ == 0)
{
v___x_398_ = v_val_394_;
v_isShared_399_ = v_isSharedCheck_407_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_snd_396_);
lean_inc(v_fst_395_);
lean_dec(v_val_394_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_407_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_401_; 
if (v_isShared_399_ == 0)
{
v___x_401_ = v___x_398_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_fst_395_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_snd_396_);
v___x_401_ = v_reuseFailAlloc_406_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_402_ = lean_array_set(v_entries_383_, v_j_361_, v___x_401_);
lean_dec(v_j_361_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 0, v___x_402_);
v___x_404_ = v___x_376_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
}
}
}
}
else
{
lean_object* v___x_388_; 
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v_newNode_385_);
v___x_388_ = v___x_380_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_newNode_385_);
v___x_388_ = v_reuseFailAlloc_393_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_389_ = lean_array_set(v_entries_383_, v_j_361_, v___x_388_);
lean_dec(v_j_361_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 0, v___x_389_);
v___x_391_ = v___x_376_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 1, 0);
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
}
}
}
case 2:
{
lean_dec(v_j_361_);
return v_x_354_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_411_; lean_object* v_vs_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_426_; 
v_ks_411_ = lean_ctor_get(v_x_354_, 0);
v_vs_412_ = lean_ctor_get(v_x_354_, 1);
v_isSharedCheck_426_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_426_ == 0)
{
v___x_414_ = v_x_354_;
v_isShared_415_ = v_isSharedCheck_426_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_vs_412_);
lean_inc(v_ks_411_);
lean_dec(v_x_354_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_426_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_416_; 
v___x_416_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4_spec__8(v_ks_411_, v_x_356_);
if (!lean_is_scalar(v___x_416_))
{
lean_object* v_val_420_; lean_object* v_keys_x27_421_; lean_object* v_vals_x27_422_; lean_object* v___x_424_; 
v_val_420_ = lean_ctor_get(v___x_416_, 0);
lean_inc_n(v_val_420_, 2);
lean_dec_ref_known(v___x_416_, 1);
v_keys_x27_421_ = l_Array_eraseIdx___redArg(v_ks_411_, v_val_420_);
v_vals_x27_422_ = l_Array_eraseIdx___redArg(v_vs_412_, v_val_420_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v_vals_x27_422_);
lean_ctor_set(v___x_414_, 0, v_keys_x27_421_);
v___x_424_ = v___x_414_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_keys_x27_421_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_vals_x27_422_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
else
{
lean_object* v___x_418_; 
if (v_isShared_415_ == 0)
{
v___x_418_ = v___x_414_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_ks_411_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_vs_412_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg___boxed(lean_object* v_x_427_, lean_object* v_x_428_, lean_object* v_x_429_){
_start:
{
size_t v_x_1162__boxed_430_; size_t v_x_1163__boxed_431_; lean_object* v_res_432_; 
v_x_1162__boxed_430_ = lean_unbox_usize(v_x_428_);
lean_dec(v_x_428_);
v_x_1163__boxed_431_ = lean_unbox_usize(v_x_429_);
lean_dec(v_x_429_);
v_res_432_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(v_x_427_, v_x_1162__boxed_430_, v_x_1163__boxed_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg(lean_object* v_x_433_, size_t v_x_434_){
_start:
{
uint64_t v___x_435_; size_t v_h_436_; lean_object* v___x_437_; 
v___x_435_ = lean_usize_to_uint64(v_x_434_);
v_h_436_ = lean_uint64_to_usize(v___x_435_);
v___x_437_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(v_x_433_, v_h_436_, v_x_434_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg___boxed(lean_object* v_x_438_, lean_object* v_x_439_){
_start:
{
size_t v_x_1300__boxed_440_; lean_object* v_res_441_; 
v_x_1300__boxed_440_ = lean_unbox_usize(v_x_439_);
lean_dec(v_x_439_);
v_res_441_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg(v_x_438_, v_x_1300__boxed_440_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_442_, lean_object* v_vals_443_, size_t v_k_444_, lean_object* v_miss_445_, size_t v_i_446_){
_start:
{
size_t v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_array_size(v_keys_442_);
v___x_448_ = lean_usize_dec_lt(v_i_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_inc(v_miss_445_);
return v_miss_445_;
}
else
{
lean_object* v_key_449_; size_t v___x_450_; uint8_t v___x_451_; 
v_key_449_ = lean_array_uget_borrowed(v_keys_442_, v_i_446_);
v___x_450_ = lean_unbox_usize(v_key_449_);
v___x_451_ = lean_usize_dec_eq(v_k_444_, v___x_450_);
if (v___x_451_ == 0)
{
size_t v___x_452_; size_t v___x_453_; 
v___x_452_ = ((size_t)1ULL);
v___x_453_ = lean_usize_add(v_i_446_, v___x_452_);
v_i_446_ = v___x_453_;
goto _start;
}
else
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = lean_array_uget_borrowed(v_vals_443_, v_i_446_);
lean_inc(v___x_455_);
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
return v___x_456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_457_, lean_object* v_vals_458_, lean_object* v_k_459_, lean_object* v_miss_460_, lean_object* v_i_461_){
_start:
{
size_t v_k_boxed_462_; size_t v_i_boxed_463_; lean_object* v_res_464_; 
v_k_boxed_462_ = lean_unbox_usize(v_k_459_);
lean_dec(v_k_459_);
v_i_boxed_463_ = lean_unbox_usize(v_i_461_);
lean_dec(v_i_461_);
v_res_464_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg(v_keys_457_, v_vals_458_, v_k_boxed_462_, v_miss_460_, v_i_boxed_463_);
lean_dec(v_miss_460_);
lean_dec_ref(v_vals_458_);
lean_dec_ref(v_keys_457_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg(lean_object* v_x_465_, size_t v_x_466_, size_t v_x_467_){
_start:
{
if (lean_ptr_tag(v_x_465_) == 0)
{
lean_object* v_es_468_; lean_object* v___x_469_; size_t v___x_470_; size_t v___x_471_; lean_object* v_j_472_; lean_object* v___x_473_; 
v_es_468_ = lean_ctor_get(v_x_465_, 0);
v___x_469_ = lean_box(2);
v___x_470_ = ((size_t)31ULL);
v___x_471_ = lean_usize_land(v_x_466_, v___x_470_);
v_j_472_ = lean_usize_to_nat(v___x_471_);
v___x_473_ = lean_array_get_borrowed(v___x_469_, v_es_468_, v_j_472_);
lean_dec(v_j_472_);
switch(lean_obj_tag(v___x_473_))
{
case 0:
{
lean_object* v_key_474_; lean_object* v_val_475_; size_t v___x_476_; uint8_t v___x_477_; 
v_key_474_ = lean_ctor_get(v___x_473_, 0);
v_val_475_ = lean_ctor_get(v___x_473_, 1);
v___x_476_ = lean_unbox_usize(v_key_474_);
v___x_477_ = lean_usize_dec_eq(v_x_467_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; 
v___x_478_ = lean_box(0);
return v___x_478_;
}
else
{
lean_object* v___x_479_; 
lean_inc(v_val_475_);
v___x_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_479_, 0, v_val_475_);
return v___x_479_;
}
}
case 1:
{
lean_object* v_node_480_; size_t v___x_481_; size_t v___x_482_; 
v_node_480_ = lean_ctor_get(v___x_473_, 0);
v___x_481_ = ((size_t)5ULL);
v___x_482_ = lean_usize_shift_right(v_x_466_, v___x_481_);
v_x_465_ = v_node_480_;
v_x_466_ = v___x_482_;
goto _start;
}
case 2:
{
lean_object* v___x_484_; 
v___x_484_ = lean_box(0);
return v___x_484_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_485_; lean_object* v_vs_486_; lean_object* v___x_487_; size_t v_i_488_; lean_object* v___x_489_; 
v_ks_485_ = lean_ctor_get(v_x_465_, 0);
v_vs_486_ = lean_ctor_get(v_x_465_, 1);
v___x_487_ = lean_box(0);
v_i_488_ = ((size_t)0ULL);
v___x_489_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg(v_ks_485_, v_vs_486_, v_x_467_, v___x_487_, v_i_488_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg___boxed(lean_object* v_x_490_, lean_object* v_x_491_, lean_object* v_x_492_){
_start:
{
size_t v_x_1328__boxed_493_; size_t v_x_1329__boxed_494_; lean_object* v_res_495_; 
v_x_1328__boxed_493_ = lean_unbox_usize(v_x_491_);
lean_dec(v_x_491_);
v_x_1329__boxed_494_ = lean_unbox_usize(v_x_492_);
lean_dec(v_x_492_);
v_res_495_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg(v_x_490_, v_x_1328__boxed_493_, v_x_1329__boxed_494_);
lean_dec_ref(v_x_490_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg(lean_object* v_x_496_, size_t v_x_497_){
_start:
{
uint64_t v___x_498_; size_t v___x_499_; lean_object* v___x_500_; 
v___x_498_ = lean_usize_to_uint64(v_x_497_);
v___x_499_ = lean_uint64_to_usize(v___x_498_);
v___x_500_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg(v_x_496_, v___x_499_, v_x_497_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg___boxed(lean_object* v_x_501_, lean_object* v_x_502_){
_start:
{
size_t v_x_1377__boxed_503_; lean_object* v_res_504_; 
v_x_1377__boxed_503_ = lean_unbox_usize(v_x_502_);
lean_dec(v_x_502_);
v_res_504_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg(v_x_501_, v_x_1377__boxed_503_);
lean_dec_ref(v_x_501_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14(lean_object* v_xs_505_, size_t v_v_506_, lean_object* v_i_507_){
_start:
{
lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_508_ = lean_array_get_size(v_xs_505_);
v___x_509_ = lean_nat_dec_lt(v_i_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; 
lean_dec(v_i_507_);
v___x_510_ = lean_box(0);
return v___x_510_;
}
else
{
lean_object* v___x_511_; size_t v___x_512_; uint8_t v___x_513_; 
v___x_511_ = lean_array_fget_borrowed(v_xs_505_, v_i_507_);
v___x_512_ = lean_unbox_usize(v___x_511_);
v___x_513_ = lean_usize_dec_eq(v___x_512_, v_v_506_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_add(v_i_507_, v___x_514_);
lean_dec(v_i_507_);
v_i_507_ = v___x_515_;
goto _start;
}
else
{
lean_object* v___x_517_; 
v___x_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_517_, 0, v_i_507_);
return v___x_517_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14___boxed(lean_object* v_xs_518_, lean_object* v_v_519_, lean_object* v_i_520_){
_start:
{
size_t v_v_boxed_521_; lean_object* v_res_522_; 
v_v_boxed_521_ = lean_unbox_usize(v_v_519_);
lean_dec(v_v_519_);
v_res_522_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14(v_xs_518_, v_v_boxed_521_, v_i_520_);
lean_dec_ref(v_xs_518_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11(lean_object* v_xs_523_, size_t v_v_524_){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_unsigned_to_nat(0u);
v___x_526_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11_spec__14(v_xs_523_, v_v_524_, v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11___boxed(lean_object* v_xs_527_, lean_object* v_v_528_){
_start:
{
size_t v_v_boxed_529_; lean_object* v_res_530_; 
v_v_boxed_529_ = lean_unbox_usize(v_v_528_);
lean_dec(v_v_528_);
v_res_530_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11(v_xs_527_, v_v_boxed_529_);
lean_dec_ref(v_xs_527_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(lean_object* v_x_531_, size_t v_x_532_, size_t v_x_533_){
_start:
{
if (lean_ptr_tag(v_x_531_) == 0)
{
lean_object* v_es_534_; lean_object* v___x_535_; size_t v___x_536_; size_t v___x_537_; lean_object* v_j_538_; lean_object* v_entry_539_; 
v_es_534_ = lean_ctor_get(v_x_531_, 0);
v___x_535_ = lean_box(2);
v___x_536_ = ((size_t)31ULL);
v___x_537_ = lean_usize_land(v_x_532_, v___x_536_);
v_j_538_ = lean_usize_to_nat(v___x_537_);
v_entry_539_ = lean_array_get(v___x_535_, v_es_534_, v_j_538_);
switch(lean_obj_tag(v_entry_539_))
{
case 0:
{
lean_object* v_key_540_; size_t v___x_541_; uint8_t v___x_542_; 
v_key_540_ = lean_ctor_get(v_entry_539_, 0);
lean_inc(v_key_540_);
lean_dec_ref_known(v_entry_539_, 2);
v___x_541_ = lean_unbox_usize(v_key_540_);
lean_dec(v_key_540_);
v___x_542_ = lean_usize_dec_eq(v_x_533_, v___x_541_);
if (v___x_542_ == 0)
{
lean_dec(v_j_538_);
return v_x_531_;
}
else
{
lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_550_; 
lean_inc_ref(v_es_534_);
v_isSharedCheck_550_ = !lean_is_exclusive(v_x_531_);
if (v_isSharedCheck_550_ == 0)
{
lean_object* v_unused_551_; 
v_unused_551_ = lean_ctor_get(v_x_531_, 0);
lean_dec(v_unused_551_);
v___x_544_ = v_x_531_;
v_isShared_545_ = v_isSharedCheck_550_;
goto v_resetjp_543_;
}
else
{
lean_dec(v_x_531_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_550_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_546_ = lean_array_set(v_es_534_, v_j_538_, v___x_535_);
lean_dec(v_j_538_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 0, v___x_546_);
v___x_548_ = v___x_544_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_546_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
return v___x_548_;
}
}
}
}
case 1:
{
lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_586_; 
lean_inc_ref(v_es_534_);
v_isSharedCheck_586_ = !lean_is_exclusive(v_x_531_);
if (v_isSharedCheck_586_ == 0)
{
lean_object* v_unused_587_; 
v_unused_587_ = lean_ctor_get(v_x_531_, 0);
lean_dec(v_unused_587_);
v___x_553_ = v_x_531_;
v_isShared_554_ = v_isSharedCheck_586_;
goto v_resetjp_552_;
}
else
{
lean_dec(v_x_531_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_586_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v_node_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_585_; 
v_node_555_ = lean_ctor_get(v_entry_539_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v_entry_539_);
if (v_isSharedCheck_585_ == 0)
{
v___x_557_ = v_entry_539_;
v_isShared_558_ = v_isSharedCheck_585_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_node_555_);
lean_dec(v_entry_539_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_585_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
size_t v___x_559_; lean_object* v_entries_560_; size_t v___x_561_; lean_object* v_newNode_562_; lean_object* v___x_563_; 
v___x_559_ = ((size_t)5ULL);
v_entries_560_ = lean_array_set(v_es_534_, v_j_538_, v___x_535_);
v___x_561_ = lean_usize_shift_right(v_x_532_, v___x_559_);
v_newNode_562_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(v_node_555_, v___x_561_, v_x_533_);
lean_inc_ref(v_newNode_562_);
v___x_563_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_562_);
if (!lean_is_scalar(v___x_563_))
{
lean_object* v_val_571_; lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_584_; 
lean_dec_ref(v_newNode_562_);
lean_del_object(v___x_557_);
v_val_571_ = lean_ctor_get(v___x_563_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v___x_563_, 1);
v_fst_572_ = lean_ctor_get(v_val_571_, 0);
v_snd_573_ = lean_ctor_get(v_val_571_, 1);
v_isSharedCheck_584_ = !lean_is_exclusive(v_val_571_);
if (v_isSharedCheck_584_ == 0)
{
v___x_575_ = v_val_571_;
v_isShared_576_ = v_isSharedCheck_584_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_snd_573_);
lean_inc(v_fst_572_);
lean_dec(v_val_571_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_584_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_fst_572_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_snd_573_);
v___x_578_ = v_reuseFailAlloc_583_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_579_ = lean_array_set(v_entries_560_, v_j_538_, v___x_578_);
lean_dec(v_j_538_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_579_);
v___x_581_ = v___x_553_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
else
{
lean_object* v___x_565_; 
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 0, v_newNode_562_);
v___x_565_ = v___x_557_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_newNode_562_);
v___x_565_ = v_reuseFailAlloc_570_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_566_; lean_object* v___x_568_; 
v___x_566_ = lean_array_set(v_entries_560_, v_j_538_, v___x_565_);
lean_dec(v_j_538_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_566_);
v___x_568_ = v___x_553_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_538_);
return v_x_531_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_588_; lean_object* v_vs_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_603_; 
v_ks_588_ = lean_ctor_get(v_x_531_, 0);
v_vs_589_ = lean_ctor_get(v_x_531_, 1);
v_isSharedCheck_603_ = !lean_is_exclusive(v_x_531_);
if (v_isSharedCheck_603_ == 0)
{
v___x_591_ = v_x_531_;
v_isShared_592_ = v_isSharedCheck_603_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_vs_589_);
lean_inc(v_ks_588_);
lean_dec(v_x_531_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_603_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; 
v___x_593_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6_spec__11(v_ks_588_, v_x_533_);
if (!lean_is_scalar(v___x_593_))
{
lean_object* v_val_597_; lean_object* v_keys_x27_598_; lean_object* v_vals_x27_599_; lean_object* v___x_601_; 
v_val_597_ = lean_ctor_get(v___x_593_, 0);
lean_inc_n(v_val_597_, 2);
lean_dec_ref_known(v___x_593_, 1);
v_keys_x27_598_ = l_Array_eraseIdx___redArg(v_ks_588_, v_val_597_);
v_vals_x27_599_ = l_Array_eraseIdx___redArg(v_vs_589_, v_val_597_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 1, v_vals_x27_599_);
lean_ctor_set(v___x_591_, 0, v_keys_x27_598_);
v___x_601_ = v___x_591_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_keys_x27_598_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_vals_x27_599_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
else
{
lean_object* v___x_595_; 
if (v_isShared_592_ == 0)
{
v___x_595_ = v___x_591_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v_ks_588_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_vs_589_);
v___x_595_ = v_reuseFailAlloc_596_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
return v___x_595_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg___boxed(lean_object* v_x_604_, lean_object* v_x_605_, lean_object* v_x_606_){
_start:
{
size_t v_x_1413__boxed_607_; size_t v_x_1414__boxed_608_; lean_object* v_res_609_; 
v_x_1413__boxed_607_ = lean_unbox_usize(v_x_605_);
lean_dec(v_x_605_);
v_x_1414__boxed_608_ = lean_unbox_usize(v_x_606_);
lean_dec(v_x_606_);
v_res_609_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(v_x_604_, v_x_1413__boxed_607_, v_x_1414__boxed_608_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg(lean_object* v_x_610_, size_t v_x_611_){
_start:
{
uint64_t v___x_612_; size_t v_h_613_; lean_object* v___x_614_; 
v___x_612_ = lean_usize_to_uint64(v_x_611_);
v_h_613_ = lean_uint64_to_usize(v___x_612_);
v___x_614_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(v_x_610_, v_h_613_, v_x_611_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg___boxed(lean_object* v_x_615_, lean_object* v_x_616_){
_start:
{
size_t v_x_1551__boxed_617_; lean_object* v_res_618_; 
v_x_1551__boxed_617_ = lean_unbox_usize(v_x_616_);
lean_dec(v_x_616_);
v_res_618_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg(v_x_615_, v_x_1551__boxed_617_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_x_619_, lean_object* v_x_620_, size_t v_x_621_, lean_object* v_x_622_){
_start:
{
lean_object* v_ks_623_; lean_object* v_vs_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_651_; 
v_ks_623_ = lean_ctor_get(v_x_619_, 0);
v_vs_624_ = lean_ctor_get(v_x_619_, 1);
v_isSharedCheck_651_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_651_ == 0)
{
v___x_626_ = v_x_619_;
v_isShared_627_ = v_isSharedCheck_651_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_vs_624_);
lean_inc(v_ks_623_);
lean_dec(v_x_619_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_651_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_628_ = lean_array_get_size(v_ks_623_);
v___x_629_ = lean_nat_dec_lt(v_x_620_, v___x_628_);
if (v___x_629_ == 0)
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_634_; 
lean_dec(v_x_620_);
v___x_630_ = lean_box_usize(v_x_621_);
v___x_631_ = lean_array_push(v_ks_623_, v___x_630_);
v___x_632_ = lean_array_push(v_vs_624_, v_x_622_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v___x_632_);
lean_ctor_set(v___x_626_, 0, v___x_631_);
v___x_634_ = v___x_626_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v___x_632_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
else
{
lean_object* v_k_x27_636_; size_t v___x_637_; uint8_t v___x_638_; 
v_k_x27_636_ = lean_array_fget_borrowed(v_ks_623_, v_x_620_);
v___x_637_ = lean_unbox_usize(v_k_x27_636_);
v___x_638_ = lean_usize_dec_eq(v_x_621_, v___x_637_);
if (v___x_638_ == 0)
{
lean_object* v___x_640_; 
if (v_isShared_627_ == 0)
{
v___x_640_ = v___x_626_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_ks_623_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_vs_624_);
v___x_640_ = v_reuseFailAlloc_644_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_add(v_x_620_, v___x_641_);
lean_dec(v_x_620_);
v_x_619_ = v___x_640_;
v_x_620_ = v___x_642_;
goto _start;
}
}
else
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_645_ = lean_box_usize(v_x_621_);
v___x_646_ = lean_array_fset(v_ks_623_, v_x_620_, v___x_645_);
v___x_647_ = lean_array_fset(v_vs_624_, v_x_620_, v_x_622_);
lean_dec(v_x_620_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v___x_647_);
lean_ctor_set(v___x_626_, 0, v___x_646_);
v___x_649_ = v___x_626_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_x_652_, lean_object* v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
size_t v_x_1562__boxed_656_; lean_object* v_res_657_; 
v_x_1562__boxed_656_ = lean_unbox_usize(v_x_654_);
lean_dec(v_x_654_);
v_res_657_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg(v_x_652_, v_x_653_, v_x_1562__boxed_656_, v_x_655_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg(lean_object* v_n_658_, size_t v_k_659_, lean_object* v_v_660_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_unsigned_to_nat(0u);
v___x_662_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg(v_n_658_, v___x_661_, v_k_659_, v_v_660_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_n_663_, lean_object* v_k_664_, lean_object* v_v_665_){
_start:
{
size_t v_k_boxed_666_; lean_object* v_res_667_; 
v_k_boxed_666_ = lean_unbox_usize(v_k_664_);
lean_dec(v_k_664_);
v_res_667_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg(v_n_663_, v_k_boxed_666_, v_v_665_);
return v_res_667_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(lean_object* v_x_669_, size_t v_x_670_, size_t v_x_671_, size_t v_x_672_, lean_object* v_x_673_){
_start:
{
if (lean_ptr_tag(v_x_669_) == 0)
{
lean_object* v_es_674_; size_t v___x_675_; size_t v___x_676_; lean_object* v_j_677_; lean_object* v___x_678_; uint8_t v___x_679_; 
v_es_674_ = lean_ctor_get(v_x_669_, 0);
v___x_675_ = ((size_t)31ULL);
v___x_676_ = lean_usize_land(v_x_670_, v___x_675_);
v_j_677_ = lean_usize_to_nat(v___x_676_);
v___x_678_ = lean_array_get_size(v_es_674_);
v___x_679_ = lean_nat_dec_lt(v_j_677_, v___x_678_);
if (v___x_679_ == 0)
{
lean_dec(v_j_677_);
lean_dec(v_x_673_);
return v_x_669_;
}
else
{
lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_723_; 
lean_inc_ref(v_es_674_);
v_isSharedCheck_723_ = !lean_is_exclusive(v_x_669_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; 
v_unused_724_ = lean_ctor_get(v_x_669_, 0);
lean_dec(v_unused_724_);
v___x_681_ = v_x_669_;
v_isShared_682_ = v_isSharedCheck_723_;
goto v_resetjp_680_;
}
else
{
lean_dec(v_x_669_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_723_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v_xs_683_; lean_object* v_v_684_; lean_object* v___x_685_; lean_object* v_xs_x27_686_; lean_object* v___y_688_; 
v_xs_683_ = lean_ensure_exclusive_array(v_es_674_);
v_v_684_ = lean_array_fget_borrowed(v_xs_683_, v_j_677_);
v___x_685_ = lean_box(0);
v_xs_x27_686_ = lean_array_fset_exclusive_no_dec(v_xs_683_, v_j_677_, v___x_685_);
switch(lean_obj_tag(v_v_684_))
{
case 0:
{
lean_object* v_key_693_; lean_object* v_val_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_707_; 
v_key_693_ = lean_ctor_get(v_v_684_, 0);
v_val_694_ = lean_ctor_get(v_v_684_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v_v_684_);
if (v_isSharedCheck_707_ == 0)
{
v___x_696_ = v_v_684_;
v_isShared_697_ = v_isSharedCheck_707_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_val_694_);
lean_inc(v_key_693_);
lean_dec(v_v_684_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_707_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
size_t v___x_698_; uint8_t v___x_699_; 
v___x_698_ = lean_unbox_usize(v_key_693_);
v___x_699_ = lean_usize_dec_eq(v_x_672_, v___x_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
lean_del_object(v___x_696_);
v___x_700_ = lean_box_usize(v_x_672_);
v___x_701_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_693_, v_val_694_, v___x_700_, v_x_673_);
v___x_702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
v___y_688_ = v___x_702_;
goto v___jp_687_;
}
else
{
lean_object* v___x_703_; lean_object* v___x_705_; 
lean_dec(v_val_694_);
lean_dec(v_key_693_);
v___x_703_ = lean_box_usize(v_x_672_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 1, v_x_673_);
lean_ctor_set(v___x_696_, 0, v___x_703_);
v___x_705_ = v___x_696_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_703_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_x_673_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
v___y_688_ = v___x_705_;
goto v___jp_687_;
}
}
}
}
case 1:
{
lean_object* v_node_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_720_; 
v_node_708_ = lean_ctor_get(v_v_684_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v_v_684_);
if (v_isSharedCheck_720_ == 0)
{
v___x_710_ = v_v_684_;
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_node_708_);
lean_dec(v_v_684_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
size_t v___x_712_; size_t v___x_713_; size_t v___x_714_; size_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_712_ = ((size_t)5ULL);
v___x_713_ = lean_usize_shift_right(v_x_670_, v___x_712_);
v___x_714_ = ((size_t)1ULL);
v___x_715_ = lean_usize_add(v_x_671_, v___x_714_);
v___x_716_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(v_node_708_, v___x_713_, v___x_715_, v_x_672_, v_x_673_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_716_);
v___x_718_ = v___x_710_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
v___y_688_ = v___x_718_;
goto v___jp_687_;
}
}
}
case 2:
{
lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_721_ = lean_box_usize(v_x_672_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v_x_673_);
v___y_688_ = v___x_722_;
goto v___jp_687_;
}
default: LEAN_UNREACHABLE();
}
v___jp_687_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_689_ = lean_array_fset(v_xs_x27_686_, v_j_677_, v___y_688_);
lean_dec(v_j_677_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 0, v___x_689_);
v___x_691_ = v___x_681_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
}
}
else
{
lean_object* v_ks_725_; lean_object* v_vs_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_744_; 
v_ks_725_ = lean_ctor_get(v_x_669_, 0);
v_vs_726_ = lean_ctor_get(v_x_669_, 1);
v_isSharedCheck_744_ = !lean_is_exclusive(v_x_669_);
if (v_isSharedCheck_744_ == 0)
{
v___x_728_ = v_x_669_;
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_vs_726_);
lean_inc(v_ks_725_);
lean_dec(v_x_669_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_ks_725_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_vs_726_);
v___x_731_ = v_reuseFailAlloc_743_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v_newNode_732_; size_t v___x_733_; uint8_t v___x_734_; 
v_newNode_732_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg(v___x_731_, v_x_672_, v_x_673_);
v___x_733_ = ((size_t)7ULL);
v___x_734_ = lean_usize_dec_le(v___x_733_, v_x_671_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v___x_735_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_732_);
v___x_736_ = lean_unsigned_to_nat(4u);
v___x_737_ = lean_nat_dec_lt(v___x_735_, v___x_736_);
lean_dec(v___x_735_);
if (v___x_737_ == 0)
{
lean_object* v_ks_738_; lean_object* v_vs_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v_ks_738_ = lean_ctor_get(v_newNode_732_, 0);
lean_inc_ref(v_ks_738_);
v_vs_739_ = lean_ctor_get(v_newNode_732_, 1);
lean_inc_ref(v_vs_739_);
lean_dec_ref(v_newNode_732_);
v___x_740_ = lean_unsigned_to_nat(0u);
v___x_741_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___closed__0);
v___x_742_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg(v_x_671_, v_ks_738_, v_vs_739_, v___x_740_, v___x_741_);
lean_dec_ref(v_vs_739_);
lean_dec_ref(v_ks_738_);
return v___x_742_;
}
else
{
return v_newNode_732_;
}
}
else
{
return v_newNode_732_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg(size_t v_depth_745_, lean_object* v_keys_746_, lean_object* v_vals_747_, lean_object* v_i_748_, lean_object* v_entries_749_){
_start:
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = lean_array_get_size(v_keys_746_);
v___x_751_ = lean_nat_dec_lt(v_i_748_, v___x_750_);
if (v___x_751_ == 0)
{
lean_dec(v_i_748_);
return v_entries_749_;
}
else
{
lean_object* v_k_752_; lean_object* v_v_753_; size_t v___x_754_; uint64_t v___x_755_; size_t v_h_756_; size_t v___x_757_; lean_object* v___x_758_; size_t v___x_759_; size_t v___x_760_; size_t v___x_761_; size_t v_h_762_; lean_object* v___x_763_; size_t v___x_764_; lean_object* v___x_765_; 
v_k_752_ = lean_array_fget_borrowed(v_keys_746_, v_i_748_);
v_v_753_ = lean_array_fget_borrowed(v_vals_747_, v_i_748_);
v___x_754_ = lean_unbox_usize(v_k_752_);
v___x_755_ = lean_usize_to_uint64(v___x_754_);
v_h_756_ = lean_uint64_to_usize(v___x_755_);
v___x_757_ = ((size_t)5ULL);
v___x_758_ = lean_unsigned_to_nat(1u);
v___x_759_ = ((size_t)1ULL);
v___x_760_ = lean_usize_sub(v_depth_745_, v___x_759_);
v___x_761_ = lean_usize_mul(v___x_757_, v___x_760_);
v_h_762_ = lean_usize_shift_right(v_h_756_, v___x_761_);
v___x_763_ = lean_nat_add(v_i_748_, v___x_758_);
lean_dec(v_i_748_);
v___x_764_ = lean_unbox_usize(v_k_752_);
lean_inc(v_v_753_);
v___x_765_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(v_entries_749_, v_h_762_, v_depth_745_, v___x_764_, v_v_753_);
v_i_748_ = v___x_763_;
v_entries_749_ = v___x_765_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_767_, lean_object* v_keys_768_, lean_object* v_vals_769_, lean_object* v_i_770_, lean_object* v_entries_771_){
_start:
{
size_t v_depth_boxed_772_; lean_object* v_res_773_; 
v_depth_boxed_772_ = lean_unbox_usize(v_depth_767_);
lean_dec(v_depth_767_);
v_res_773_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg(v_depth_boxed_772_, v_keys_768_, v_vals_769_, v_i_770_, v_entries_771_);
lean_dec_ref(v_vals_769_);
lean_dec_ref(v_keys_768_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg___boxed(lean_object* v_x_774_, lean_object* v_x_775_, lean_object* v_x_776_, lean_object* v_x_777_, lean_object* v_x_778_){
_start:
{
size_t v_x_1647__boxed_779_; size_t v_x_1648__boxed_780_; size_t v_x_1649__boxed_781_; lean_object* v_res_782_; 
v_x_1647__boxed_779_ = lean_unbox_usize(v_x_775_);
lean_dec(v_x_775_);
v_x_1648__boxed_780_ = lean_unbox_usize(v_x_776_);
lean_dec(v_x_776_);
v_x_1649__boxed_781_ = lean_unbox_usize(v_x_777_);
lean_dec(v_x_777_);
v_res_782_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(v_x_774_, v_x_1647__boxed_779_, v_x_1648__boxed_780_, v_x_1649__boxed_781_, v_x_778_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg(lean_object* v_x_783_, size_t v_x_784_, lean_object* v_x_785_){
_start:
{
uint64_t v___x_786_; size_t v___x_787_; size_t v___x_788_; lean_object* v___x_789_; 
v___x_786_ = lean_usize_to_uint64(v_x_784_);
v___x_787_ = lean_uint64_to_usize(v___x_786_);
v___x_788_ = ((size_t)1ULL);
v___x_789_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(v_x_783_, v___x_787_, v___x_788_, v_x_784_, v_x_785_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg___boxed(lean_object* v_x_790_, lean_object* v_x_791_, lean_object* v_x_792_){
_start:
{
size_t v_x_1813__boxed_793_; lean_object* v_res_794_; 
v_x_1813__boxed_793_ = lean_unbox_usize(v_x_791_);
lean_dec(v_x_791_);
v_res_794_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg(v_x_790_, v_x_1813__boxed_793_, v_x_792_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcReleaseRef(size_t v_r_795_, lean_object* v_a_796_){
_start:
{
lean_object* v___y_798_; lean_object* v_aliveRefs_802_; lean_object* v_refsById_803_; size_t v_nextRef_804_; uint8_t v_wireFormat_805_; lean_object* v___x_806_; 
v_aliveRefs_802_ = lean_ctor_get(v_a_796_, 0);
v_refsById_803_ = lean_ctor_get(v_a_796_, 1);
v_nextRef_804_ = lean_ctor_get_usize(v_a_796_, 2);
v_wireFormat_805_ = lean_ctor_get_uint8(v_a_796_, sizeof(void*)*3);
v___x_806_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg(v_aliveRefs_802_, v_r_795_);
if (lean_obj_tag(v___x_806_) == 1)
{
lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_834_; 
lean_inc_ref(v_refsById_803_);
lean_inc_ref(v_aliveRefs_802_);
v_isSharedCheck_834_ = !lean_is_exclusive(v_a_796_);
if (v_isSharedCheck_834_ == 0)
{
lean_object* v_unused_835_; lean_object* v_unused_836_; 
v_unused_835_ = lean_ctor_get(v_a_796_, 1);
lean_dec(v_unused_835_);
v_unused_836_ = lean_ctor_get(v_a_796_, 0);
lean_dec(v_unused_836_);
v___x_808_ = v_a_796_;
v_isShared_809_ = v_isSharedCheck_834_;
goto v_resetjp_807_;
}
else
{
lean_dec(v_a_796_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_834_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v_val_810_; lean_object* v_obj_811_; size_t v_id_812_; lean_object* v_rc_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_833_; 
v_val_810_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_val_810_);
lean_dec_ref_known(v___x_806_, 1);
v_obj_811_ = lean_ctor_get(v_val_810_, 0);
v_id_812_ = lean_ctor_get_usize(v_val_810_, 2);
v_rc_813_ = lean_ctor_get(v_val_810_, 1);
v_isSharedCheck_833_ = !lean_is_exclusive(v_val_810_);
if (v_isSharedCheck_833_ == 0)
{
v___x_815_ = v_val_810_;
v_isShared_816_ = v_isSharedCheck_833_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_rc_813_);
lean_inc(v_obj_811_);
lean_dec(v_val_810_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_833_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v___x_817_ = lean_unsigned_to_nat(1u);
v___x_818_ = lean_nat_sub(v_rc_813_, v___x_817_);
lean_dec(v_rc_813_);
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = lean_nat_dec_eq(v___x_818_, v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_822_; 
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v___x_818_);
v___x_822_ = v___x_815_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_obj_811_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v___x_818_);
lean_ctor_set_usize(v_reuseFailAlloc_827_, 2, v_id_812_);
v___x_822_ = v_reuseFailAlloc_827_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___x_823_; lean_object* v___x_825_; 
v___x_823_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg(v_aliveRefs_802_, v_r_795_, v___x_822_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 0, v___x_823_);
v___x_825_ = v___x_808_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_823_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_refsById_803_);
lean_ctor_set_usize(v_reuseFailAlloc_826_, 2, v_nextRef_804_);
lean_ctor_set_uint8(v_reuseFailAlloc_826_, sizeof(void*)*3, v_wireFormat_805_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
v___y_798_ = v___x_825_;
goto v___jp_797_;
}
}
}
else
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_831_; 
lean_dec(v___x_818_);
lean_del_object(v___x_815_);
lean_dec(v_obj_811_);
v___x_828_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg(v_aliveRefs_802_, v_r_795_);
v___x_829_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg(v_refsById_803_, v_id_812_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 1, v___x_829_);
lean_ctor_set(v___x_808_, 0, v___x_828_);
v___x_831_ = v___x_808_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v___x_829_);
lean_ctor_set_usize(v_reuseFailAlloc_832_, 2, v_nextRef_804_);
lean_ctor_set_uint8(v_reuseFailAlloc_832_, sizeof(void*)*3, v_wireFormat_805_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
v___y_798_ = v___x_831_;
goto v___jp_797_;
}
}
}
}
}
else
{
uint8_t v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
lean_dec(v___x_806_);
v___x_837_ = 0;
v___x_838_ = lean_box(v___x_837_);
v___x_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v_a_796_);
return v___x_839_;
}
v___jp_797_:
{
uint8_t v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_799_ = 1;
v___x_800_ = lean_box(v___x_799_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
lean_ctor_set(v___x_801_, 1, v___y_798_);
return v___x_801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_rpcReleaseRef___boxed(lean_object* v_r_840_, lean_object* v_a_841_){
_start:
{
size_t v_r_boxed_842_; lean_object* v_res_843_; 
v_r_boxed_842_ = lean_unbox_usize(v_r_840_);
lean_dec(v_r_840_);
v_res_843_ = l_Lean_Server_rpcReleaseRef(v_r_boxed_842_, v_a_841_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0(lean_object* v_00_u03b2_844_, lean_object* v_x_845_, size_t v_x_846_){
_start:
{
lean_object* v___x_847_; 
v___x_847_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___redArg(v_x_845_, v_x_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0___boxed(lean_object* v_00_u03b2_848_, lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
size_t v_x_1905__boxed_851_; lean_object* v_res_852_; 
v_x_1905__boxed_851_ = lean_unbox_usize(v_x_850_);
lean_dec(v_x_850_);
v_res_852_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0(v_00_u03b2_848_, v_x_849_, v_x_1905__boxed_851_);
lean_dec_ref(v_x_849_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1(lean_object* v_00_u03b2_853_, lean_object* v_x_854_, size_t v_x_855_, lean_object* v_x_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___redArg(v_x_854_, v_x_855_, v_x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1___boxed(lean_object* v_00_u03b2_858_, lean_object* v_x_859_, lean_object* v_x_860_, lean_object* v_x_861_){
_start:
{
size_t v_x_1913__boxed_862_; lean_object* v_res_863_; 
v_x_1913__boxed_862_ = lean_unbox_usize(v_x_860_);
lean_dec(v_x_860_);
v_res_863_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1(v_00_u03b2_858_, v_x_859_, v_x_1913__boxed_862_, v_x_861_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2(lean_object* v_00_u03b2_864_, lean_object* v_x_865_, size_t v_x_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___redArg(v_x_865_, v_x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2___boxed(lean_object* v_00_u03b2_868_, lean_object* v_x_869_, lean_object* v_x_870_){
_start:
{
size_t v_x_1924__boxed_871_; lean_object* v_res_872_; 
v_x_1924__boxed_871_ = lean_unbox_usize(v_x_870_);
lean_dec(v_x_870_);
v_res_872_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2(v_00_u03b2_868_, v_x_869_, v_x_1924__boxed_871_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3(lean_object* v_00_u03b2_873_, lean_object* v_x_874_, size_t v_x_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___redArg(v_x_874_, v_x_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3___boxed(lean_object* v_00_u03b2_877_, lean_object* v_x_878_, lean_object* v_x_879_){
_start:
{
size_t v_x_1932__boxed_880_; lean_object* v_res_881_; 
v_x_1932__boxed_880_ = lean_unbox_usize(v_x_879_);
lean_dec(v_x_879_);
v_res_881_ = l_Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3(v_00_u03b2_877_, v_x_878_, v_x_1932__boxed_880_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0(lean_object* v_00_u03b2_882_, lean_object* v_x_883_, size_t v_x_884_, size_t v_x_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___redArg(v_x_883_, v_x_884_, v_x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0___boxed(lean_object* v_00_u03b2_887_, lean_object* v_x_888_, lean_object* v_x_889_, lean_object* v_x_890_){
_start:
{
size_t v_x_1940__boxed_891_; size_t v_x_1941__boxed_892_; lean_object* v_res_893_; 
v_x_1940__boxed_891_ = lean_unbox_usize(v_x_889_);
lean_dec(v_x_889_);
v_x_1941__boxed_892_ = lean_unbox_usize(v_x_890_);
lean_dec(v_x_890_);
v_res_893_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0(v_00_u03b2_887_, v_x_888_, v_x_1940__boxed_891_, v_x_1941__boxed_892_);
lean_dec_ref(v_x_888_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2(lean_object* v_00_u03b2_894_, lean_object* v_x_895_, size_t v_x_896_, size_t v_x_897_, size_t v_x_898_, lean_object* v_x_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___redArg(v_x_895_, v_x_896_, v_x_897_, v_x_898_, v_x_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2___boxed(lean_object* v_00_u03b2_901_, lean_object* v_x_902_, lean_object* v_x_903_, lean_object* v_x_904_, lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
size_t v_x_1951__boxed_907_; size_t v_x_1952__boxed_908_; size_t v_x_1953__boxed_909_; lean_object* v_res_910_; 
v_x_1951__boxed_907_ = lean_unbox_usize(v_x_903_);
lean_dec(v_x_903_);
v_x_1952__boxed_908_ = lean_unbox_usize(v_x_904_);
lean_dec(v_x_904_);
v_x_1953__boxed_909_ = lean_unbox_usize(v_x_905_);
lean_dec(v_x_905_);
v_res_910_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2(v_00_u03b2_901_, v_x_902_, v_x_1951__boxed_907_, v_x_1952__boxed_908_, v_x_1953__boxed_909_, v_x_906_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4(lean_object* v_00_u03b2_911_, lean_object* v_x_912_, size_t v_x_913_, size_t v_x_914_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___redArg(v_x_912_, v_x_913_, v_x_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4___boxed(lean_object* v_00_u03b2_916_, lean_object* v_x_917_, lean_object* v_x_918_, lean_object* v_x_919_){
_start:
{
size_t v_x_1968__boxed_920_; size_t v_x_1969__boxed_921_; lean_object* v_res_922_; 
v_x_1968__boxed_920_ = lean_unbox_usize(v_x_918_);
lean_dec(v_x_918_);
v_x_1969__boxed_921_ = lean_unbox_usize(v_x_919_);
lean_dec(v_x_919_);
v_res_922_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__2_spec__4(v_00_u03b2_916_, v_x_917_, v_x_1968__boxed_920_, v_x_1969__boxed_921_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6(lean_object* v_00_u03b2_923_, lean_object* v_x_924_, size_t v_x_925_, size_t v_x_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___redArg(v_x_924_, v_x_925_, v_x_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6___boxed(lean_object* v_00_u03b2_928_, lean_object* v_x_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
size_t v_x_1979__boxed_932_; size_t v_x_1980__boxed_933_; lean_object* v_res_934_; 
v_x_1979__boxed_932_ = lean_unbox_usize(v_x_930_);
lean_dec(v_x_930_);
v_x_1980__boxed_933_ = lean_unbox_usize(v_x_931_);
lean_dec(v_x_931_);
v_res_934_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Server_rpcReleaseRef_spec__3_spec__6(v_00_u03b2_928_, v_x_929_, v_x_1979__boxed_932_, v_x_1980__boxed_933_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_935_, lean_object* v_keys_936_, lean_object* v_vals_937_, lean_object* v_heq_938_, size_t v_k_939_, lean_object* v_miss_940_, size_t v_i_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___redArg(v_keys_936_, v_vals_937_, v_k_939_, v_miss_940_, v_i_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_943_, lean_object* v_keys_944_, lean_object* v_vals_945_, lean_object* v_heq_946_, lean_object* v_k_947_, lean_object* v_miss_948_, lean_object* v_i_949_){
_start:
{
size_t v_k_boxed_950_; size_t v_i_boxed_951_; lean_object* v_res_952_; 
v_k_boxed_950_ = lean_unbox_usize(v_k_947_);
lean_dec(v_k_947_);
v_i_boxed_951_ = lean_unbox_usize(v_i_949_);
lean_dec(v_i_949_);
v_res_952_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_rpcReleaseRef_spec__0_spec__0_spec__1(v_00_u03b2_943_, v_keys_944_, v_vals_945_, v_heq_946_, v_k_boxed_950_, v_miss_948_, v_i_boxed_951_);
lean_dec(v_miss_948_);
lean_dec_ref(v_vals_945_);
lean_dec_ref(v_keys_944_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_953_, lean_object* v_n_954_, size_t v_k_955_, lean_object* v_v_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___redArg(v_n_954_, v_k_955_, v_v_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_958_, lean_object* v_n_959_, lean_object* v_k_960_, lean_object* v_v_961_){
_start:
{
size_t v_k_boxed_962_; lean_object* v_res_963_; 
v_k_boxed_962_ = lean_unbox_usize(v_k_960_);
lean_dec(v_k_960_);
v_res_963_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4(v_00_u03b2_958_, v_n_959_, v_k_boxed_962_, v_v_961_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_964_, size_t v_depth_965_, lean_object* v_keys_966_, lean_object* v_vals_967_, lean_object* v_heq_968_, lean_object* v_i_969_, lean_object* v_entries_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___redArg(v_depth_965_, v_keys_966_, v_vals_967_, v_i_969_, v_entries_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_972_, lean_object* v_depth_973_, lean_object* v_keys_974_, lean_object* v_vals_975_, lean_object* v_heq_976_, lean_object* v_i_977_, lean_object* v_entries_978_){
_start:
{
size_t v_depth_boxed_979_; lean_object* v_res_980_; 
v_depth_boxed_979_ = lean_unbox_usize(v_depth_973_);
lean_dec(v_depth_973_);
v_res_980_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__5(v_00_u03b2_972_, v_depth_boxed_979_, v_keys_974_, v_vals_975_, v_heq_976_, v_i_977_, v_entries_978_);
lean_dec_ref(v_vals_975_);
lean_dec_ref(v_keys_974_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_981_, lean_object* v_x_982_, lean_object* v_x_983_, size_t v_x_984_, lean_object* v_x_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___redArg(v_x_982_, v_x_983_, v_x_984_, v_x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_987_, lean_object* v_x_988_, lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_){
_start:
{
size_t v_x_1997__boxed_992_; lean_object* v_res_993_; 
v_x_1997__boxed_992_ = lean_unbox_usize(v_x_990_);
lean_dec(v_x_990_);
v_res_993_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_rpcReleaseRef_spec__1_spec__2_spec__4_spec__7(v_00_u03b2_987_, v_x_988_, v_x_989_, v_x_1997__boxed_992_, v_x_991_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__0(lean_object* v_inst_994_, lean_object* v_a_995_, lean_object* v___y_996_){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = lean_apply_1(v_inst_994_, v_a_995_);
v___x_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v___y_996_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1(lean_object* v_inst_999_, lean_object* v___x_1000_, lean_object* v___x_1001_, lean_object* v_j_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_80__overap_1005_; lean_object* v___x_1006_; 
v___x_1004_ = lean_apply_1(v_inst_999_, v_j_1002_);
v___x_80__overap_1005_ = l_MonadExcept_ofExcept___redArg(v___x_1000_, v___x_1001_, v___x_1004_);
lean_inc_ref(v___y_1003_);
v___x_1006_ = lean_apply_1(v___x_80__overap_1005_, v___y_1003_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1___boxed(lean_object* v_inst_1007_, lean_object* v___x_1008_, lean_object* v___x_1009_, lean_object* v_j_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1(v_inst_1007_, v___x_1008_, v___x_1009_, v_j_1010_, v___y_1011_);
lean_dec_ref(v___y_1011_);
return v_res_1012_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10(void){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1032_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9));
v___x_1033_ = l_ReaderT_instMonad___redArg(v___x_1032_);
return v___x_1033_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11(void){
_start:
{
lean_object* v___x_1034_; lean_object* v___f_1035_; 
v___x_1034_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___f_1035_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_1035_, 0, v___x_1034_);
return v___f_1035_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12(void){
_start:
{
lean_object* v___x_1036_; lean_object* v___f_1037_; 
v___x_1036_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___f_1037_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_1037_, 0, v___x_1036_);
return v___f_1037_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___f_1039_; 
v___x_1038_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___f_1039_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_1039_, 0, v___x_1038_);
return v___f_1039_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14(void){
_start:
{
lean_object* v___x_1040_; lean_object* v___f_1041_; 
v___x_1040_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___f_1041_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_1041_, 0, v___x_1040_);
return v___f_1041_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15(void){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___x_1043_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_1043_, 0, lean_box(0));
lean_closure_set(v___x_1043_, 1, lean_box(0));
lean_closure_set(v___x_1043_, 2, v___x_1042_);
return v___x_1043_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16(void){
_start:
{
lean_object* v___f_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___f_1044_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__11);
v___x_1045_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__15);
v___x_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1045_);
lean_ctor_set(v___x_1046_, 1, v___f_1044_);
return v___x_1046_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1047_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___x_1048_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_1048_, 0, lean_box(0));
lean_closure_set(v___x_1048_, 1, lean_box(0));
lean_closure_set(v___x_1048_, 2, v___x_1047_);
return v___x_1048_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18(void){
_start:
{
lean_object* v___f_1049_; lean_object* v___f_1050_; lean_object* v___f_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___f_1049_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__14);
v___f_1050_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__13);
v___f_1051_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__12);
v___x_1052_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__17);
v___x_1053_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__16);
v___x_1054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1053_);
lean_ctor_set(v___x_1054_, 1, v___x_1052_);
lean_ctor_set(v___x_1054_, 2, v___f_1051_);
lean_ctor_set(v___x_1054_, 3, v___f_1050_);
lean_ctor_set(v___x_1054_, 4, v___f_1049_);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___x_1056_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_1056_, 0, lean_box(0));
lean_closure_set(v___x_1056_, 1, lean_box(0));
lean_closure_set(v___x_1056_, 2, v___x_1055_);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1057_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__19);
v___x_1058_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__18);
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
lean_ctor_set(v___x_1059_, 1, v___x_1057_);
return v___x_1059_;
}
}
static lean_object* _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___x_1061_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch), 6, 3);
lean_closure_set(v___x_1061_, 0, lean_box(0));
lean_closure_set(v___x_1061_, 1, lean_box(0));
lean_closure_set(v___x_1061_, 2, v___x_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg(lean_object* v_inst_1062_, lean_object* v_inst_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v_toApplicative_1066_; lean_object* v_toPure_1067_; lean_object* v___f_1068_; lean_object* v___f_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___f_1073_; lean_object* v___x_1074_; 
v___x_1064_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__10);
v___x_1065_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20);
v_toApplicative_1066_ = lean_ctor_get(v___x_1064_, 0);
v_toPure_1067_ = lean_ctor_get(v_toApplicative_1066_, 1);
v___f_1068_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1068_, 0, v_inst_1063_);
lean_inc(v_toPure_1067_);
v___f_1069_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptTOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1069_, 0, v_toPure_1067_);
v___x_1070_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__21);
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___f_1069_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
v___x_1072_ = l_instMonadExceptOfMonadExceptOf___redArg(v___x_1071_);
v___f_1073_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1073_, 0, v_inst_1062_);
lean_closure_set(v___f_1073_, 1, v___x_1065_);
lean_closure_set(v___f_1073_, 2, v___x_1072_);
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___f_1068_);
lean_ctor_set(v___x_1074_, 1, v___f_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOfFromJsonOfToJson(lean_object* v_00_u03b1_1075_, lean_object* v_inst_1076_, lean_object* v_inst_1077_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg(v_inst_1076_, v_inst_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg___lam__0(lean_object* v_inst_1079_, lean_object* v___x_1080_, lean_object* v_v_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v_fst_1084_; lean_object* v_snd_1085_; 
if (!lean_is_scalar(v_v_1081_))
{
lean_object* v_rpcEncode_1089_; lean_object* v_val_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1100_; 
v_rpcEncode_1089_ = lean_ctor_get(v_inst_1079_, 0);
lean_inc_ref(v_rpcEncode_1089_);
lean_dec_ref(v_inst_1079_);
v_val_1090_ = lean_ctor_get(v_v_1081_, 0);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_v_1081_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1092_ = v_v_1081_;
v_isShared_1093_ = v_isSharedCheck_1100_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_val_1090_);
lean_dec(v_v_1081_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1100_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; lean_object* v_fst_1095_; lean_object* v_snd_1096_; lean_object* v___x_1098_; 
v___x_1094_ = lean_apply_2(v_rpcEncode_1089_, v_val_1090_, v___y_1082_);
v_fst_1095_ = lean_ctor_get(v___x_1094_, 0);
lean_inc(v_fst_1095_);
v_snd_1096_ = lean_ctor_get(v___x_1094_, 1);
lean_inc(v_snd_1096_);
lean_dec_ref(v___x_1094_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 0, v_fst_1095_);
v___x_1098_ = v___x_1092_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_fst_1095_);
v___x_1098_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
v_fst_1084_ = v___x_1098_;
v_snd_1085_ = v_snd_1096_;
goto v___jp_1083_;
}
}
}
else
{
lean_object* v___x_1088_; 
lean_dec_ref(v_inst_1079_);
v___x_1088_ = lean_box(0);
v_fst_1084_ = v___x_1088_;
v_snd_1085_ = v___y_1082_;
goto v___jp_1083_;
}
v___jp_1083_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1086_ = l_Lean_Option_toJson___redArg(v___x_1080_, v_fst_1084_);
v___x_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
lean_ctor_set(v___x_1087_, 1, v_snd_1085_);
return v___x_1087_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableOption___redArg___lam__1(lean_object* v___f_1103_, lean_object* v_inst_1104_, lean_object* v_j_1105_, lean_object* v___y_1106_){
_start:
{
lean_object* v___y_1107_; uint8_t v___y_1108_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___redArg(v___f_1103_, v_j_1105_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
uint8_t v_tag_1109_; 
lean_dec_ref(v_inst_1104_);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v___y_1107_, v_tag_1109_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1107_))
{
lean_object* v_rpcDecode_1111_; lean_object* v_val_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1124_; 
v_rpcDecode_1111_ = lean_ctor_get(v_inst_1104_, 1);
lean_inc_ref(v_rpcDecode_1111_);
lean_dec_ref(v_inst_1104_);
v_val_1112_ = lean_ctor_get(v___y_1107_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___y_1107_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1114_ = v___y_1107_;
v_isShared_1115_ = v_isSharedCheck_1124_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_val_1112_);
lean_dec(v___y_1107_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1124_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1116_; 
lean_inc_ref(v___y_1106_);
v___x_1116_ = lean_apply_2(v_rpcDecode_1111_, v_val_1112_, v___y_1106_);
if (lean_ptr_tag(v___x_1116_) == 0)
{
lean_object* v_a_1117_; uint8_t v_tag_1118_; 
lean_del_object(v___x_1114_);
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1117_);
lean_dec_ref_known(v___x_1116_, 1);
v_tag_1118_ = 0;
struct lean_results_1 _res = {v_a_1117_, v_tag_1118_};
return _res;
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; 
v_a_1119_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1116_, 1);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 0, v_a_1119_);
v___x_1121_ = v___x_1114_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_a_1119_);
v___x_1121_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
uint8_t v_tag_1122_; 
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___x_1121_, v_tag_1122_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1110_; 
lean_dec_ref(v_inst_1104_);
v___x_1110_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___lam__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1110_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1110_);
lean_dec_ref(v___x_1110_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg___lam__1___boxed(lean_object* v___f_1125_, lean_object* v_inst_1126_, lean_object* v_j_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableOption___redArg___lam__1(v___f_1125_, v_inst_1126_, v_j_1127_, v___y_1128_);
v_res_1129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1129_, 0, _res.v0);
}
lean_dec_ref(v___y_1128_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption___redArg(lean_object* v_inst_1132_){
_start:
{
lean_object* v___x_1133_; lean_object* v___f_1134_; lean_object* v___f_1135_; lean_object* v___f_1136_; lean_object* v___x_1137_; 
v___x_1133_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__0));
lean_inc_ref(v_inst_1132_);
v___f_1134_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableOption___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1134_, 0, v_inst_1132_);
lean_closure_set(v___f_1134_, 1, v___x_1133_);
v___f_1135_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__1));
v___f_1136_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableOption___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1136_, 0, v___f_1135_);
lean_closure_set(v___f_1136_, 1, v_inst_1132_);
v___x_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___f_1134_);
lean_ctor_set(v___x_1137_, 1, v___f_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableOption(lean_object* v_00_u03b1_1138_, lean_object* v_inst_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_Server_instRpcEncodableOption___redArg(v_inst_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg___lam__0(lean_object* v_inst_1141_, lean_object* v___x_1142_, lean_object* v___x_1143_, lean_object* v_a_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v_rpcEncode_1146_; size_t v_sz_1147_; size_t v___x_1148_; lean_object* v___x_235__overap_1149_; lean_object* v___x_1150_; lean_object* v_fst_1151_; lean_object* v_snd_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1160_; 
v_rpcEncode_1146_ = lean_ctor_get(v_inst_1141_, 0);
lean_inc_ref(v_rpcEncode_1146_);
lean_dec_ref(v_inst_1141_);
v_sz_1147_ = lean_array_size(v_a_1144_);
v___x_1148_ = ((size_t)0ULL);
v___x_235__overap_1149_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1142_, v_rpcEncode_1146_, v_sz_1147_, v___x_1148_, v_a_1144_);
v___x_1150_ = lean_apply_1(v___x_235__overap_1149_, v___y_1145_);
v_fst_1151_ = lean_ctor_get(v___x_1150_, 0);
v_snd_1152_ = lean_ctor_get(v___x_1150_, 1);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1154_ = v___x_1150_;
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_snd_1152_);
lean_inc(v_fst_1151_);
lean_dec(v___x_1150_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1156_ = l_Lean_Array_toJson___redArg(v___x_1143_, v_fst_1151_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 0, v___x_1156_);
v___x_1158_ = v___x_1154_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v_snd_1152_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableArray___redArg___lam__1(lean_object* v___f_1161_, lean_object* v_inst_1162_, lean_object* v___x_1163_, lean_object* v_b_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v___y_1166_; uint8_t v___y_1167_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___f_1161_, v_b_1164_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
uint8_t v_tag_1168_; 
lean_dec_ref(v___x_1163_);
lean_dec_ref(v_inst_1162_);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v___y_1166_, v_tag_1168_};
return _res;
}
else
{
lean_object* v_rpcDecode_1169_; size_t v_sz_1170_; size_t v___x_1171_; lean_object* v___x_249__overap_1172_; lean_object* v___x_1173_; 
v_rpcDecode_1169_ = lean_ctor_get(v_inst_1162_, 1);
lean_inc_ref(v_rpcDecode_1169_);
lean_dec_ref(v_inst_1162_);
v_sz_1170_ = lean_array_size(v___y_1166_);
v___x_1171_ = ((size_t)0ULL);
v___x_249__overap_1172_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1163_, v_rpcDecode_1169_, v_sz_1170_, v___x_1171_, v___y_1166_);
lean_inc_ref(v___y_1165_);
v___x_1173_ = lean_apply_1(v___x_249__overap_1172_, v___y_1165_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1173_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1173_);
lean_dec_ref(v___x_1173_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg___lam__1___boxed(lean_object* v___f_1174_, lean_object* v_inst_1175_, lean_object* v___x_1176_, lean_object* v_b_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v_res_1179_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableArray___redArg___lam__1(v___f_1174_, v_inst_1175_, v___x_1176_, v_b_1177_, v___y_1178_);
v_res_1179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1179_, 0, _res.v0);
}
lean_dec_ref(v___y_1178_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray___redArg(lean_object* v_inst_1206_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___f_1209_; lean_object* v___x_1210_; lean_object* v___f_1211_; lean_object* v___f_1212_; lean_object* v___x_1213_; 
v___x_1207_ = ((lean_object*)(l_Lean_Server_instRpcEncodableArray___redArg___closed__9));
v___x_1208_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__0));
lean_inc_ref(v_inst_1206_);
v___f_1209_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableArray___redArg___lam__0), 5, 3);
lean_closure_set(v___f_1209_, 0, v_inst_1206_);
lean_closure_set(v___f_1209_, 1, v___x_1207_);
lean_closure_set(v___f_1209_, 2, v___x_1208_);
v___x_1210_ = lean_obj_once(&l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20, &l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20_once, _init_l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__20);
v___f_1211_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__1));
v___f_1212_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableArray___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1212_, 0, v___f_1211_);
lean_closure_set(v___f_1212_, 1, v_inst_1206_);
lean_closure_set(v___f_1212_, 2, v___x_1210_);
v___x_1213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___f_1209_);
lean_ctor_set(v___x_1213_, 1, v___f_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableArray(lean_object* v_00_u03b1_1214_, lean_object* v_inst_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_Server_instRpcEncodableArray___redArg(v_inst_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg___lam__0(lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v___x_1219_, lean_object* v_x_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_fst_1222_; lean_object* v_snd_1223_; lean_object* v_rpcEncode_1224_; lean_object* v___x_1225_; lean_object* v_fst_1226_; lean_object* v_snd_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1246_; 
v_fst_1222_ = lean_ctor_get(v_x_1220_, 0);
lean_inc(v_fst_1222_);
v_snd_1223_ = lean_ctor_get(v_x_1220_, 1);
lean_inc(v_snd_1223_);
lean_dec_ref(v_x_1220_);
v_rpcEncode_1224_ = lean_ctor_get(v_inst_1217_, 0);
lean_inc_ref(v_rpcEncode_1224_);
lean_dec_ref(v_inst_1217_);
v___x_1225_ = lean_apply_2(v_rpcEncode_1224_, v_fst_1222_, v___y_1221_);
v_fst_1226_ = lean_ctor_get(v___x_1225_, 0);
v_snd_1227_ = lean_ctor_get(v___x_1225_, 1);
v_isSharedCheck_1246_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1229_ = v___x_1225_;
v_isShared_1230_ = v_isSharedCheck_1246_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_snd_1227_);
lean_inc(v_fst_1226_);
lean_dec(v___x_1225_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1246_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_rpcEncode_1231_; lean_object* v___x_1232_; lean_object* v_fst_1233_; lean_object* v_snd_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1245_; 
v_rpcEncode_1231_ = lean_ctor_get(v_inst_1218_, 0);
lean_inc_ref(v_rpcEncode_1231_);
lean_dec_ref(v_inst_1218_);
v___x_1232_ = lean_apply_2(v_rpcEncode_1231_, v_snd_1223_, v_snd_1227_);
v_fst_1233_ = lean_ctor_get(v___x_1232_, 0);
v_snd_1234_ = lean_ctor_get(v___x_1232_, 1);
v_isSharedCheck_1245_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1236_ = v___x_1232_;
v_isShared_1237_ = v_isSharedCheck_1245_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_snd_1234_);
lean_inc(v_fst_1233_);
lean_dec(v___x_1232_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1245_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1239_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 1, v_fst_1233_);
lean_ctor_set(v___x_1236_, 0, v_fst_1226_);
v___x_1239_ = v___x_1236_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_fst_1226_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v_fst_1233_);
v___x_1239_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
lean_object* v___x_1240_; lean_object* v___x_1242_; 
lean_inc_ref(v___x_1219_);
v___x_1240_ = l_Lean_Prod_toJson___redArg(v___x_1219_, v___x_1219_, v___x_1239_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v_snd_1234_);
lean_ctor_set(v___x_1229_, 0, v___x_1240_);
v___x_1242_ = v___x_1229_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_snd_1234_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableProd___redArg___lam__1(lean_object* v___f_1247_, lean_object* v_inst_1248_, lean_object* v_inst_1249_, lean_object* v_j_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v___y_1252_; uint8_t v___y_1253_; 
lean_inc_ref(v___f_1247_);
{
struct lean_results_1 _res = l_Lean_Prod_fromJson_x3f___redArg(v___f_1247_, v___f_1247_, v_j_1250_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
uint8_t v_tag_1254_; 
lean_dec_ref(v_inst_1249_);
lean_dec_ref(v_inst_1248_);
v_tag_1254_ = 0;
struct lean_results_1 _res = {v___y_1252_, v_tag_1254_};
return _res;
}
else
{
lean_object* v_fst_1255_; lean_object* v_snd_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1274_; 
v_fst_1255_ = lean_ctor_get(v___y_1252_, 0);
v_snd_1256_ = lean_ctor_get(v___y_1252_, 1);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___y_1252_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1258_ = v___y_1252_;
v_isShared_1259_ = v_isSharedCheck_1274_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_snd_1256_);
lean_inc(v_fst_1255_);
lean_dec(v___y_1252_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1274_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v_rpcDecode_1260_; lean_object* v___x_1261_; 
v_rpcDecode_1260_ = lean_ctor_get(v_inst_1248_, 1);
lean_inc_ref(v_rpcDecode_1260_);
lean_dec_ref(v_inst_1248_);
lean_inc_ref(v___y_1251_);
v___x_1261_ = lean_apply_2(v_rpcDecode_1260_, v_fst_1255_, v___y_1251_);
if (lean_ptr_tag(v___x_1261_) == 0)
{
lean_object* v_a_1262_; uint8_t v_tag_1263_; 
lean_del_object(v___x_1258_);
lean_dec(v_snd_1256_);
lean_dec_ref(v_inst_1249_);
v_a_1262_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_a_1262_);
lean_dec_ref_known(v___x_1261_, 1);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v_a_1262_, v_tag_1263_};
return _res;
}
else
{
lean_object* v_a_1264_; lean_object* v_rpcDecode_1265_; lean_object* v___x_1266_; 
v_a_1264_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_a_1264_);
lean_dec_ref_known(v___x_1261_, 1);
v_rpcDecode_1265_ = lean_ctor_get(v_inst_1249_, 1);
lean_inc_ref(v_rpcDecode_1265_);
lean_dec_ref(v_inst_1249_);
lean_inc_ref(v___y_1251_);
v___x_1266_ = lean_apply_2(v_rpcDecode_1265_, v_snd_1256_, v___y_1251_);
if (lean_ptr_tag(v___x_1266_) == 0)
{
lean_object* v_a_1267_; uint8_t v_tag_1268_; 
lean_dec(v_a_1264_);
lean_del_object(v___x_1258_);
v_a_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_a_1267_);
lean_dec_ref_known(v___x_1266_, 1);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v_a_1267_, v_tag_1268_};
return _res;
}
else
{
lean_object* v_a_1269_; lean_object* v___x_1271_; 
v_a_1269_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___x_1266_, 1);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v_a_1269_);
lean_ctor_set(v___x_1258_, 0, v_a_1264_);
v___x_1271_ = v___x_1258_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1264_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_a_1269_);
v___x_1271_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
uint8_t v_tag_1272_; 
v_tag_1272_ = 1;
struct lean_results_1 _res = {v___x_1271_, v_tag_1272_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg___lam__1___boxed(lean_object* v___f_1275_, lean_object* v_inst_1276_, lean_object* v_inst_1277_, lean_object* v_j_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v_res_1280_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableProd___redArg___lam__1(v___f_1275_, v_inst_1276_, v_inst_1277_, v_j_1278_, v___y_1279_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec_ref(v___y_1279_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd___redArg(lean_object* v_inst_1281_, lean_object* v_inst_1282_){
_start:
{
lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___f_1285_; lean_object* v___f_1286_; lean_object* v___x_1287_; 
v___x_1283_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__0));
lean_inc_ref(v_inst_1282_);
lean_inc_ref(v_inst_1281_);
v___f_1284_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableProd___redArg___lam__0), 5, 3);
lean_closure_set(v___f_1284_, 0, v_inst_1281_);
lean_closure_set(v___f_1284_, 1, v_inst_1282_);
lean_closure_set(v___f_1284_, 2, v___x_1283_);
v___f_1285_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOption___redArg___closed__1));
v___f_1286_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableProd___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1286_, 0, v___f_1285_);
lean_closure_set(v___f_1286_, 1, v_inst_1281_);
lean_closure_set(v___f_1286_, 2, v_inst_1282_);
v___x_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___f_1284_);
lean_ctor_set(v___x_1287_, 1, v___f_1286_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableProd(lean_object* v_00_u03b1_1288_, lean_object* v_00_u03b2_1289_, lean_object* v_inst_1290_, lean_object* v_inst_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_Server_instRpcEncodableProd___redArg(v_inst_1290_, v_inst_1291_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__0(lean_object* v_inst_1293_, lean_object* v_fn_1294_, lean_object* v___y_1295_){
_start:
{
lean_object* v_rpcEncode_1296_; lean_object* v___x_1297_; lean_object* v_fst_1298_; lean_object* v_snd_1299_; lean_object* v___x_1300_; 
v_rpcEncode_1296_ = lean_ctor_get(v_inst_1293_, 0);
lean_inc_ref(v_rpcEncode_1296_);
lean_dec_ref(v_inst_1293_);
v___x_1297_ = lean_apply_1(v_fn_1294_, v___y_1295_);
v_fst_1298_ = lean_ctor_get(v___x_1297_, 0);
lean_inc(v_fst_1298_);
v_snd_1299_ = lean_ctor_get(v___x_1297_, 1);
lean_inc(v_snd_1299_);
lean_dec_ref(v___x_1297_);
v___x_1300_ = lean_apply_2(v_rpcEncode_1296_, v_fst_1298_, v_snd_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1(lean_object* v_inst_1301_, lean_object* v___x_1302_, lean_object* v_j_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_rpcDecode_1305_; lean_object* v___x_1306_; 
v_rpcDecode_1305_ = lean_ctor_get(v_inst_1301_, 1);
lean_inc_ref(v_rpcDecode_1305_);
lean_dec_ref(v_inst_1301_);
lean_inc_ref(v___y_1304_);
v___x_1306_ = lean_apply_2(v_rpcDecode_1305_, v_j_1303_, v___y_1304_);
if (lean_ptr_tag(v___x_1306_) == 0)
{
lean_object* v_a_1307_; uint8_t v_tag_1308_; 
lean_dec_ref(v___x_1302_);
v_a_1307_ = lean_ctor_get(v___x_1306_, 0);
lean_inc(v_a_1307_);
lean_dec_ref_known(v___x_1306_, 1);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v_a_1307_, v_tag_1308_};
return _res;
}
else
{
lean_object* v_a_1309_; lean_object* v___x_1310_; uint8_t v_tag_1311_; 
v_a_1309_ = lean_ctor_get(v___x_1306_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___x_1306_, 1);
v___x_1310_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 5);
lean_closure_set(v___x_1310_, 0, lean_box(0));
lean_closure_set(v___x_1310_, 1, lean_box(0));
lean_closure_set(v___x_1310_, 2, v___x_1302_);
lean_closure_set(v___x_1310_, 3, lean_box(0));
lean_closure_set(v___x_1310_, 4, v_a_1309_);
v_tag_1311_ = 1;
struct lean_results_1 _res = {v___x_1310_, v_tag_1311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1___boxed(lean_object* v_inst_1312_, lean_object* v___x_1313_, lean_object* v_j_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1(v_inst_1312_, v___x_1313_, v_j_1314_, v___y_1315_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec_ref(v___y_1315_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg(lean_object* v_inst_1317_){
_start:
{
lean_object* v___f_1318_; lean_object* v___x_1319_; lean_object* v___f_1320_; lean_object* v___x_1321_; 
lean_inc_ref(v_inst_1317_);
v___f_1318_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1318_, 0, v_inst_1317_);
v___x_1319_ = ((lean_object*)(l_Lean_Server_instRpcEncodableOfFromJsonOfToJson___redArg___closed__9));
v___f_1320_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1320_, 0, v_inst_1317_);
lean_closure_set(v___f_1320_, 1, v___x_1319_);
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___f_1318_);
lean_ctor_set(v___x_1321_, 1, v___f_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableStateMRpcObjectStore(lean_object* v_00_u03b1_1322_, lean_object* v_inst_1323_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_Lean_Server_instRpcEncodableStateMRpcObjectStore___redArg(v_inst_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(lean_object* v_inst_1325_, lean_object* v_r_1326_, lean_object* v_a_1327_){
_start:
{
lean_object* v___x_1328_; lean_object* v_fst_1329_; lean_object* v_snd_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1349_; 
v___x_1328_ = l_Lean_Server_rpcStoreRef___redArg(v_inst_1325_, v_r_1326_, v_a_1327_);
v_fst_1329_ = lean_ctor_get(v___x_1328_, 0);
v_snd_1330_ = lean_ctor_get(v___x_1328_, 1);
v_isSharedCheck_1349_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1332_ = v___x_1328_;
v_isShared_1333_ = v_isSharedCheck_1349_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_snd_1330_);
lean_inc(v_fst_1329_);
lean_dec(v___x_1328_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1349_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___y_1335_; uint8_t v_wireFormat_1346_; 
v_wireFormat_1346_ = lean_ctor_get_uint8(v_snd_1330_, sizeof(void*)*3);
if (v_wireFormat_1346_ == 0)
{
lean_object* v___x_1347_; 
v___x_1347_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0));
v___y_1335_ = v___x_1347_;
goto v___jp_1334_;
}
else
{
lean_object* v___x_1348_; 
v___x_1348_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1));
v___y_1335_ = v___x_1348_;
goto v___jp_1334_;
}
v___jp_1334_:
{
size_t v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1340_; 
v___x_1336_ = lean_unbox_usize(v_fst_1329_);
lean_dec(v_fst_1329_);
v___x_1337_ = lean_usize_to_nat(v___x_1336_);
v___x_1338_ = l_Lean_bignumToJson(v___x_1337_);
lean_dec(v___x_1337_);
lean_inc_ref(v___y_1335_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 1, v___x_1338_);
lean_ctor_set(v___x_1332_, 0, v___y_1335_);
v___x_1340_ = v___x_1332_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___y_1335_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1341_ = lean_box(0);
v___x_1342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1340_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
v___x_1343_ = l_Lean_Json_mkObj(v___x_1342_);
lean_dec_ref_known(v___x_1342_, 2);
v___x_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
lean_ctor_set(v___x_1344_, 1, v_snd_1330_);
return v___x_1344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg___boxed(lean_object* v_inst_1350_, lean_object* v_r_1351_, lean_object* v_a_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(v_inst_1350_, v_r_1351_, v_a_1352_);
lean_dec_ref(v_r_1351_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode(lean_object* v_00_u03b1_1354_, lean_object* v_inst_1355_, lean_object* v_r_1356_, lean_object* v_a_1357_){
_start:
{
lean_object* v___x_1358_; 
v___x_1358_ = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(v_inst_1355_, v_r_1356_, v_a_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___boxed(lean_object* v_00_u03b1_1359_, lean_object* v_inst_1360_, lean_object* v_r_1361_, lean_object* v_a_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode(v_00_u03b1_1359_, v_inst_1360_, v_r_1361_, v_a_1362_);
lean_dec_ref(v_r_1361_);
return v_res_1363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(lean_object* v_inst_1365_, lean_object* v_j_1366_, lean_object* v_a_1367_){
_start:
{
uint8_t v_wireFormat_1368_; lean_object* v___x_1369_; lean_object* v___y_1371_; 
v_wireFormat_1368_ = lean_ctor_get_uint8(v_a_1367_, sizeof(void*)*3);
v___x_1369_ = ((lean_object*)(l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___closed__0));
if (v_wireFormat_1368_ == 0)
{
lean_object* v___x_1378_; 
v___x_1378_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__0));
v___y_1371_ = v___x_1378_;
goto v___jp_1370_;
}
else
{
lean_object* v___x_1379_; 
v___x_1379_ = ((lean_object*)(l_Lean_Lsp_RpcWireFormat_refFieldName___closed__1));
v___y_1371_ = v___x_1379_;
goto v___jp_1370_;
}
v___jp_1370_:
{
lean_object* v___y_1372_; uint8_t v___y_1373_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1366_, v___x_1369_, v___y_1371_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
uint8_t v_tag_1374_; 
lean_dec(v_inst_1365_);
v_tag_1374_ = 0;
struct lean_results_1 _res = {v___y_1372_, v_tag_1374_};
return _res;
}
else
{
size_t v___x_1375_; 
v___x_1375_ = lean_unbox_usize(v___y_1372_);
lean_dec(v___y_1372_);
return l_Lean_Server_rpcGetRef___redArg(v_inst_1365_, v___x_1375_, v_a_1367_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg___boxed(lean_object* v_inst_1380_, lean_object* v_j_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_res_1383_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(v_inst_1380_, v_j_1381_, v_a_1382_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec_ref(v_a_1382_);
lean_dec(v_j_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode(lean_object* v_00_u03b1_1384_, lean_object* v_inst_1385_, lean_object* v_j_1386_, lean_object* v_a_1387_){
_start:
{
return l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(v_inst_1385_, v_j_1386_, v_a_1387_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___boxed(lean_object* v_00_u03b1_1390_, lean_object* v_inst_1391_, lean_object* v_j_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v_res_1394_; 
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode(v_00_u03b1_1390_, v_inst_1391_, v_j_1392_, v_a_1393_);
v_res_1394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1394_, 0, _res.v0);
}
lean_dec_ref(v_a_1393_);
lean_dec(v_j_1392_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName___redArg(lean_object* v_inst_1395_){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
lean_inc(v_inst_1395_);
v___x_1396_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___boxed), 4, 2);
lean_closure_set(v___x_1396_, 0, lean_box(0));
lean_closure_set(v___x_1396_, 1, v_inst_1395_);
v___x_1397_ = lean_alloc_closure((void*)(l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___boxed), 4, 2);
lean_closure_set(v___x_1397_, 0, lean_box(0));
lean_closure_set(v___x_1397_, 1, v_inst_1395_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1396_);
lean_ctor_set(v___x_1398_, 1, v___x_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName(lean_object* v_00_u03b1_1399_, lean_object* v_inst_1400_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName___redArg(v_inst_1400_);
return v___x_1401_;
}
}
lean_object* runtime_initialize_Init_Dynamic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Rpc_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Dynamic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Lsp_instInhabitedRpcRef_default = _init_l_Lean_Lsp_instInhabitedRpcRef_default();
l_Lean_Lsp_instInhabitedRpcRef = _init_l_Lean_Lsp_instInhabitedRpcRef();
res = l___private_Lean_Server_Rpc_Basic_0__Lean_Server_initFn_00___x40_Lean_Server_Rpc_Basic_1605303199____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Server_freshWithRpcRefId = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Server_freshWithRpcRefId);
lean_dec_ref(res);
l_Lean_Server_rpcStoreRef___redArg___boxed__const__1 = _init_l_Lean_Server_rpcStoreRef___redArg___boxed__const__1();
lean_mark_persistent(l_Lean_Server_rpcStoreRef___redArg___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Rpc_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Dynamic(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Rpc_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Dynamic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Rpc_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
