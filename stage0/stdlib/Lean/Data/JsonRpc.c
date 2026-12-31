// Lean compiler output
// Module: Lean.Data.JsonRpc
// Imports: public import Lean.Data.Json.Stream public import Lean.Data.Json.FromToJson.Basic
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
uint8_t lean_string_compare(lean_object*, lean_object*);
uint8_t l_Lean_JsonNumber_lt(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_opt___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_Parser_strCore(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Json_Parser_num(lean_object*);
lean_object* l_Std_Internal_Parsec_String_pstring(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_writeJson(lean_object*, lean_object*);
lean_object* l_Lean_Json_Structured_toJson(lean_object*);
struct lean_results_1 l_Lean_Json_toStructured_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readJson(lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_Lean_Json_Structured_fromJson_x3f(lean_object*);
uint8_t l_Lean_instDecidableEqJsonNumber_decEq(lean_object*, lean_object*);
lean_object* l_Lean_Option_toJson___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f___boxed(lean_object*);
lean_object* l_Lean_Json_Structured_fromJson_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_toString(lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t l_Lean_instHashableJsonNumber_hash(lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_null_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_null_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedRequestID_default = (const lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedRequestID = (const lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequestID_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequestID_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instBEqRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instBEqRequestID_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instBEqRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instBEqRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instBEqRequestID = (const lean_object*)&l_Lean_JsonRpc_instBEqRequestID___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_JsonRpc_instHashableRequestID_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instHashableRequestID_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instHashableRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instHashableRequestID_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instHashableRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instHashableRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instHashableRequestID = (const lean_object*)&l_Lean_JsonRpc_instHashableRequestID___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instOrdRequestID_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instOrdRequestID_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instOrdRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instOrdRequestID_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instOrdRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instOrdRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instOrdRequestID = (const lean_object*)&l_Lean_JsonRpc_instOrdRequestID___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instOfNatRequestID(lean_object*);
static const lean_string_object l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0_value;
static const lean_string_object l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToStringRequestID___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToStringRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToStringRequestID___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToStringRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToStringRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToStringRequestID = (const lean_object*)&l_Lean_JsonRpc_instToStringRequestID___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instInhabitedErrorCode_default;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instInhabitedErrorCode;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqErrorCode_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqErrorCode_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instBEqErrorCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instBEqErrorCode_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instBEqErrorCode___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instBEqErrorCode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instBEqErrorCode = (const lean_object*)&l_Lean_JsonRpc_instBEqErrorCode___closed__0_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected error code"};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24;
static lean_once_cell_t l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(11) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__26 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__26_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__27 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__27_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__28 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__28_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__29 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__29_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__30 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__30_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__31 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__31_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__32 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__32_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__33 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__33_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__34 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__34_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__35 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__35_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__36 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__36_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__37 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__37_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonErrorCode___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instFromJsonErrorCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instFromJsonErrorCode = (const lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___closed__0_value;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22;
static lean_once_cell_t l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToJsonErrorCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToJsonErrorCode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToJsonErrorCode___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonErrorCode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToJsonErrorCode = (const lean_object*)&l_Lean_JsonRpc_instToJsonErrorCode___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_request_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_request_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_notification_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_notification_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_response_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_response_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_responseError_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_responseError_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_JsonRpc_instInhabitedMessage_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value),((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instInhabitedMessage_default___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessage_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedMessage_default = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessage_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedMessage = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessage_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequest_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequest_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_JsonRpc_Request_ofMessage_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Request_ofMessage_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqNotification_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqNotification_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Notification_ofMessage_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponse_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponse_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Response_ofMessage_x3f(lean_object*);
static const lean_ctor_object l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value),((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___redArg();
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError___redArg();
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError(lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponseError_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponseError_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage = (const lean_object*)&l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ResponseError_ofMessage_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeStringRequestID___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instCoeStringRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instCoeStringRequestID___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instCoeStringRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instCoeStringRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instCoeStringRequestID = (const lean_object*)&l_Lean_JsonRpc_instCoeStringRequestID___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeJsonNumberRequestID___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instCoeJsonNumberRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instCoeJsonNumberRequestID___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instCoeJsonNumberRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instCoeJsonNumberRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instCoeJsonNumberRequestID = (const lean_object*)&l_Lean_JsonRpc_instCoeJsonNumberRequestID___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_RequestID_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ltProp;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instLTRequestID;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instDecidableLtRequestID(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instDecidableLtRequestID___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "a request id needs to be a number or a string"};
static const lean_object* l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonRequestID___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonRequestID___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instFromJsonRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instFromJsonRequestID___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instFromJsonRequestID = (const lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonRequestID___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToJsonRequestID___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToJsonRequestID___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToJsonRequestID___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonRequestID___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToJsonRequestID = (const lean_object*)&l_Lean_JsonRpc_instToJsonRequestID___closed__0_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "jsonrpc"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "2.0"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0_value),((lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__2_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "method"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "params"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "result"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10_value;
static const lean_string_object l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "code"};
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToJsonMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_Structured_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__0_value;
static const lean_closure_object l_Lean_JsonRpc_instToJsonMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__1_value;
static const lean_closure_object l_Lean_JsonRpc_instToJsonMessage___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToJsonMessage___lam__0, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__0_value),((lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__1_value)} };
static const lean_object* l_Lean_JsonRpc_instToJsonMessage___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToJsonMessage = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessage___closed__2_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "only version 2.0 of JSON RPC is supported"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessage___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessage___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instFromJsonMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getStr_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonMessage___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__0_value;
static const lean_closure_object l_Lean_JsonRpc_instFromJsonMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_Structured_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonMessage___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__1_value;
static const lean_closure_object l_Lean_JsonRpc_instFromJsonMessage___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instFromJsonMessage___lam__0___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonRequestID___closed__0_value),((lean_object*)&l_Lean_JsonRpc_instFromJsonErrorCode___closed__0_value),((lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__0_value),((lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__1_value)} };
static const lean_object* l_Lean_JsonRpc_instFromJsonMessage___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instFromJsonMessage = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___closed__2_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "not a notification"};
static const lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_request_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_request_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_notification_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_notification_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_response_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_response_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_responseError_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_responseError_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_JsonRpc_instInhabitedMessageMetaData_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__1_value),((lean_object*)&l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instInhabitedMessageMetaData_default___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessageMetaData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedMessageMetaData_default = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessageMetaData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instInhabitedMessageMetaData = (const lean_object*)&l_Lean_JsonRpc_instInhabitedMessageMetaData_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_metaData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_toMessage(lean_object*);
static const lean_string_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "expected \""};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__0 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__0_value;
static const lean_ctor_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__0_value)}};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__1 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseRequestID(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "expected response error message kind"};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__0 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__0_value;
static const lean_ctor_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__0_value)}};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__1 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__1_value;
static const lean_string_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "expected `id`, `jsonrpc` or `error` field"};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__2 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__2_value;
static const lean_ctor_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__2_value)}};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__3 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__3_value;
static const lean_string_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "expected `method` or `result` field"};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__4 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__4_value;
static const lean_ctor_object l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__4_value)}};
static const lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__5 = (const lean_object*)&l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_parseMessageMetaData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_parseMessageMetaData___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instInhabitedMessageDirection_default;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instInhabitedMessageDirection;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__1_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "serverToClient"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__2_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "clientToServer"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__3 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__3_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__4 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__4_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__5 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__6 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__7 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instFromJsonMessageDirection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__3_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__2_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToJsonMessageDirection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToJsonMessageDirection_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToJsonMessageDirection___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageDirection___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToJsonMessageDirection = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageDirection___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__0_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__0_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "responseError"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__1_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "request"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__2_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "notification"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__3 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__3_value;
static const lean_string_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "response"};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__4 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__4_value)}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__5 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__6 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__7 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__7_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__8 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__8_value;
static const lean_ctor_object l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__9 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessageKind_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instFromJsonMessageKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instFromJsonMessageKind = (const lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__2_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__0_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__3_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__1 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__1_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__4_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__2 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__2_value;
static const lean_ctor_object l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__1_value)}};
static const lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__3 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_JsonRpc_instToJsonMessageKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonRpc_instToJsonMessageKind_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonRpc_instToJsonMessageKind___closed__0 = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonRpc_instToJsonMessageKind = (const lean_object*)&l_Lean_JsonRpc_instToJsonMessageKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_JsonRpc_MessageKind_ofMessage(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ofMessage___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "JSON '"};
static const lean_object* l_Lean_IO_FS_Stream_readMessage___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readMessage___closed__0_value;
static const lean_string_object l_Lean_IO_FS_Stream_readMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "' did not have the format of a JSON-RPC message.\n"};
static const lean_object* l_Lean_IO_FS_Stream_readMessage___closed__1 = (const lean_object*)&l_Lean_IO_FS_Stream_readMessage___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readMessage___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Expected method '"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__0_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "', got method '"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__1 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__1_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unexpected param '"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__3 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__3_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "' for method '"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__4 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__4_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "'\n"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5_value;
static const lean_string_object l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Expected JSON-RPC request, got: '"};
static const lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__6 = (const lean_object*)&l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readRequestAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readRequestAs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readRequestAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readNotificationAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected JSON-RPC notification, got: '"};
static const lean_object* l_Lean_IO_FS_Stream_readNotificationAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readNotificationAs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readNotificationAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readNotificationAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readNotificationAs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readNotificationAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Expected id "};
static const lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__0_value;
static const lean_string_object l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", got id "};
static const lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__1 = (const lean_object*)&l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__1_value;
static const lean_string_object l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Unexpected result '"};
static const lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__2 = (const lean_object*)&l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__2_value;
static const lean_string_object l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Expected JSON-RPC response, got: '"};
static const lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__3 = (const lean_object*)&l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readResponseAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readResponseAs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readResponseAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeMessage___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeRequest___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeRequest___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeRequest(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeNotification___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeNotification___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeNotification(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeNotification___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponse___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponse(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseError___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseErrorWithData(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseErrorWithData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_JsonRpc_RequestID_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 2)
{
return v_k_6_;
}
else
{
lean_object* v_s_7_; lean_object* v___x_8_; 
v_s_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_s_7_);
lean_dec(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_s_7_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_JsonRpc_RequestID_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_str_elim___redArg(lean_object* v_t_21_, lean_object* v_str_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_21_, v_str_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_str_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_str_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_25_, v_str_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_num_elim___redArg(lean_object* v_t_29_, lean_object* v_num_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_29_, v_num_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_num_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_num_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_33_, v_num_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_null_elim___redArg(lean_object* v_t_37_, lean_object* v_null_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_37_, v_null_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_null_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_null_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_JsonRpc_RequestID_ctorElim___redArg(v_t_41_, v_null_43_);
return v___x_44_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequestID_beq(lean_object* v_x_50_, lean_object* v_x_51_){
_start:
{
switch(lean_obj_tag(v_x_50_))
{
case 0:
{
if (lean_obj_tag(v_x_51_) == 0)
{
lean_object* v_s_52_; lean_object* v_s_53_; uint8_t v___x_54_; 
v_s_52_ = lean_ctor_get(v_x_50_, 0);
v_s_53_ = lean_ctor_get(v_x_51_, 0);
v___x_54_ = lean_string_dec_eq(v_s_52_, v_s_53_);
return v___x_54_;
}
else
{
uint8_t v___x_55_; 
v___x_55_ = 0;
return v___x_55_;
}
}
case 1:
{
if (lean_obj_tag(v_x_51_) == 1)
{
lean_object* v_n_56_; lean_object* v_n_57_; uint8_t v___x_58_; 
v_n_56_ = lean_ctor_get(v_x_50_, 0);
v_n_57_ = lean_ctor_get(v_x_51_, 0);
v___x_58_ = l_Lean_instDecidableEqJsonNumber_decEq(v_n_56_, v_n_57_);
return v___x_58_;
}
else
{
uint8_t v___x_59_; 
v___x_59_ = 0;
return v___x_59_;
}
}
case 2:
{
if (lean_obj_tag(v_x_51_) == 2)
{
uint8_t v___x_60_; 
v___x_60_ = 1;
return v___x_60_;
}
else
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequestID_beq___boxed(lean_object* v_x_62_, lean_object* v_x_63_){
_start:
{
uint8_t v_res_64_; lean_object* v_r_65_; 
v_res_64_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_x_62_, v_x_63_);
lean_dec(v_x_63_);
lean_dec(v_x_62_);
v_r_65_ = lean_box(v_res_64_);
return v_r_65_;
}
}
LEAN_EXPORT uint64_t l_Lean_JsonRpc_instHashableRequestID_hash(lean_object* v_t_68_){
_start:
{
switch(lean_obj_tag(v_t_68_))
{
case 0:
{
lean_object* v_s_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; 
v_s_69_ = lean_ctor_get(v_t_68_, 0);
v___x_70_ = 0ULL;
v___x_71_ = lean_string_hash(v_s_69_);
v___x_72_ = lean_uint64_mix_hash(v___x_70_, v___x_71_);
return v___x_72_;
}
case 1:
{
lean_object* v_n_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; 
v_n_73_ = lean_ctor_get(v_t_68_, 0);
v___x_74_ = 1ULL;
v___x_75_ = l_Lean_instHashableJsonNumber_hash(v_n_73_);
v___x_76_ = lean_uint64_mix_hash(v___x_74_, v___x_75_);
return v___x_76_;
}
case 2:
{
uint64_t v___x_77_; 
v___x_77_ = 2ULL;
return v___x_77_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instHashableRequestID_hash___boxed(lean_object* v_t_78_){
_start:
{
uint64_t v_res_79_; lean_object* v_r_80_; 
v_res_79_ = l_Lean_JsonRpc_instHashableRequestID_hash(v_t_78_);
lean_dec(v_t_78_);
v_r_80_ = lean_box_uint64(v_res_79_);
return v_r_80_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instOrdRequestID_ord(lean_object* v_x_83_, lean_object* v_x_84_){
_start:
{
switch(lean_obj_tag(v_x_83_))
{
case 0:
{
if (lean_obj_tag(v_x_84_) == 0)
{
lean_object* v_s_85_; lean_object* v_s_86_; uint8_t v___x_87_; 
v_s_85_ = lean_ctor_get(v_x_83_, 0);
lean_inc_ref(v_s_85_);
lean_dec_ref_known(v_x_83_, 1);
v_s_86_ = lean_ctor_get(v_x_84_, 0);
lean_inc_ref(v_s_86_);
lean_dec_ref_known(v_x_84_, 1);
v___x_87_ = lean_string_compare(v_s_85_, v_s_86_);
lean_dec_ref(v_s_86_);
lean_dec_ref(v_s_85_);
return v___x_87_;
}
else
{
uint8_t v___x_88_; 
lean_dec_ref_known(v_x_83_, 1);
lean_dec(v_x_84_);
v___x_88_ = 0;
return v___x_88_;
}
}
case 1:
{
switch(lean_obj_tag(v_x_84_))
{
case 0:
{
uint8_t v___x_89_; 
lean_dec_ref_known(v_x_84_, 1);
lean_dec_ref_known(v_x_83_, 1);
v___x_89_ = 2;
return v___x_89_;
}
case 1:
{
lean_object* v_n_90_; lean_object* v_n_91_; uint8_t v___x_92_; 
v_n_90_ = lean_ctor_get(v_x_83_, 0);
lean_inc_ref_n(v_n_90_, 2);
lean_dec_ref_known(v_x_83_, 1);
v_n_91_ = lean_ctor_get(v_x_84_, 0);
lean_inc_ref_n(v_n_91_, 2);
lean_dec_ref_known(v_x_84_, 1);
v___x_92_ = l_Lean_JsonNumber_lt(v_n_90_, v_n_91_);
if (v___x_92_ == 0)
{
uint8_t v___x_93_; 
v___x_93_ = l_Lean_JsonNumber_lt(v_n_91_, v_n_90_);
if (v___x_93_ == 0)
{
uint8_t v___x_94_; 
v___x_94_ = 1;
return v___x_94_;
}
else
{
uint8_t v___x_95_; 
v___x_95_ = 2;
return v___x_95_;
}
}
else
{
uint8_t v___x_96_; 
lean_dec_ref(v_n_91_);
lean_dec_ref(v_n_90_);
v___x_96_ = 0;
return v___x_96_;
}
}
default: 
{
uint8_t v___x_97_; 
lean_dec_ref_known(v_x_83_, 1);
lean_dec(v_x_84_);
v___x_97_ = 0;
return v___x_97_;
}
}
}
case 2:
{
if (lean_obj_tag(v_x_84_) == 2)
{
uint8_t v___x_98_; 
v___x_98_ = 1;
return v___x_98_;
}
else
{
uint8_t v___x_99_; 
lean_dec(v_x_84_);
v___x_99_ = 2;
return v___x_99_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instOrdRequestID_ord___boxed(lean_object* v_x_100_, lean_object* v_x_101_){
_start:
{
uint8_t v_res_102_; lean_object* v_r_103_; 
v_res_102_ = l_Lean_JsonRpc_instOrdRequestID_ord(v_x_100_, v_x_101_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instOfNatRequestID(lean_object* v_n_106_){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = l_Lean_JsonNumber_fromNat(v_n_106_);
v___x_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToStringRequestID___lam__0(lean_object* v_x_111_){
_start:
{
switch(lean_obj_tag(v_x_111_))
{
case 0:
{
lean_object* v_s_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v_s_112_ = lean_ctor_get(v_x_111_, 0);
lean_inc_ref(v_s_112_);
lean_dec_ref_known(v_x_111_, 1);
v___x_113_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0));
v___x_114_ = lean_string_append(v___x_113_, v_s_112_);
lean_dec_ref(v_s_112_);
v___x_115_ = lean_string_append(v___x_114_, v___x_113_);
return v___x_115_;
}
case 1:
{
lean_object* v_n_116_; lean_object* v___x_117_; 
v_n_116_ = lean_ctor_get(v_x_111_, 0);
lean_inc_ref(v_n_116_);
lean_dec_ref_known(v_x_111_, 1);
v___x_117_ = l_Lean_JsonNumber_toString(v_n_116_);
return v___x_117_;
}
case 2:
{
lean_object* v___x_118_; 
v___x_118_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1));
return v___x_118_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorIdx___impl(uint8_t v_x_121_){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_box(v_x_121_);
v___x_123_ = lean_obj_tag_nat(v___x_122_);
lean_dec(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorIdx___impl___boxed(lean_object* v_x_124_){
_start:
{
uint8_t v_x_4__boxed_125_; lean_object* v_res_126_; 
v_x_4__boxed_125_ = lean_unbox(v_x_124_);
v_res_126_ = l_Lean_JsonRpc_ErrorCode_ctorIdx___impl(v_x_4__boxed_125_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___redArg(lean_object* v_k_127_){
_start:
{
lean_inc(v_k_127_);
return v_k_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___redArg___boxed(lean_object* v_k_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_Lean_JsonRpc_ErrorCode_ctorElim___redArg(v_k_128_);
lean_dec(v_k_128_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim(lean_object* v_motive_130_, lean_object* v_ctorIdx_131_, uint8_t v_t_132_, lean_object* v_h_133_, lean_object* v_k_134_){
_start:
{
lean_inc(v_k_134_);
return v_k_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_ctorElim___boxed(lean_object* v_motive_135_, lean_object* v_ctorIdx_136_, lean_object* v_t_137_, lean_object* v_h_138_, lean_object* v_k_139_){
_start:
{
uint8_t v_t_boxed_140_; lean_object* v_res_141_; 
v_t_boxed_140_ = lean_unbox(v_t_137_);
v_res_141_ = l_Lean_JsonRpc_ErrorCode_ctorElim(v_motive_135_, v_ctorIdx_136_, v_t_boxed_140_, v_h_138_, v_k_139_);
lean_dec(v_k_139_);
lean_dec(v_ctorIdx_136_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___redArg(lean_object* v_parseError_142_){
_start:
{
lean_inc(v_parseError_142_);
return v_parseError_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___redArg___boxed(lean_object* v_parseError_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_JsonRpc_ErrorCode_parseError_elim___redArg(v_parseError_143_);
lean_dec(v_parseError_143_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim(lean_object* v_motive_145_, uint8_t v_t_146_, lean_object* v_h_147_, lean_object* v_parseError_148_){
_start:
{
lean_inc(v_parseError_148_);
return v_parseError_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_parseError_elim___boxed(lean_object* v_motive_149_, lean_object* v_t_150_, lean_object* v_h_151_, lean_object* v_parseError_152_){
_start:
{
uint8_t v_t_boxed_153_; lean_object* v_res_154_; 
v_t_boxed_153_ = lean_unbox(v_t_150_);
v_res_154_ = l_Lean_JsonRpc_ErrorCode_parseError_elim(v_motive_149_, v_t_boxed_153_, v_h_151_, v_parseError_152_);
lean_dec(v_parseError_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___redArg(lean_object* v_invalidRequest_155_){
_start:
{
lean_inc(v_invalidRequest_155_);
return v_invalidRequest_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___redArg___boxed(lean_object* v_invalidRequest_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___redArg(v_invalidRequest_156_);
lean_dec(v_invalidRequest_156_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim(lean_object* v_motive_158_, uint8_t v_t_159_, lean_object* v_h_160_, lean_object* v_invalidRequest_161_){
_start:
{
lean_inc(v_invalidRequest_161_);
return v_invalidRequest_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidRequest_elim___boxed(lean_object* v_motive_162_, lean_object* v_t_163_, lean_object* v_h_164_, lean_object* v_invalidRequest_165_){
_start:
{
uint8_t v_t_boxed_166_; lean_object* v_res_167_; 
v_t_boxed_166_ = lean_unbox(v_t_163_);
v_res_167_ = l_Lean_JsonRpc_ErrorCode_invalidRequest_elim(v_motive_162_, v_t_boxed_166_, v_h_164_, v_invalidRequest_165_);
lean_dec(v_invalidRequest_165_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___redArg(lean_object* v_methodNotFound_168_){
_start:
{
lean_inc(v_methodNotFound_168_);
return v_methodNotFound_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___redArg___boxed(lean_object* v_methodNotFound_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___redArg(v_methodNotFound_169_);
lean_dec(v_methodNotFound_169_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim(lean_object* v_motive_171_, uint8_t v_t_172_, lean_object* v_h_173_, lean_object* v_methodNotFound_174_){
_start:
{
lean_inc(v_methodNotFound_174_);
return v_methodNotFound_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_methodNotFound_elim___boxed(lean_object* v_motive_175_, lean_object* v_t_176_, lean_object* v_h_177_, lean_object* v_methodNotFound_178_){
_start:
{
uint8_t v_t_boxed_179_; lean_object* v_res_180_; 
v_t_boxed_179_ = lean_unbox(v_t_176_);
v_res_180_ = l_Lean_JsonRpc_ErrorCode_methodNotFound_elim(v_motive_175_, v_t_boxed_179_, v_h_177_, v_methodNotFound_178_);
lean_dec(v_methodNotFound_178_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___redArg(lean_object* v_invalidParams_181_){
_start:
{
lean_inc(v_invalidParams_181_);
return v_invalidParams_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___redArg___boxed(lean_object* v_invalidParams_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_JsonRpc_ErrorCode_invalidParams_elim___redArg(v_invalidParams_182_);
lean_dec(v_invalidParams_182_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim(lean_object* v_motive_184_, uint8_t v_t_185_, lean_object* v_h_186_, lean_object* v_invalidParams_187_){
_start:
{
lean_inc(v_invalidParams_187_);
return v_invalidParams_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_invalidParams_elim___boxed(lean_object* v_motive_188_, lean_object* v_t_189_, lean_object* v_h_190_, lean_object* v_invalidParams_191_){
_start:
{
uint8_t v_t_boxed_192_; lean_object* v_res_193_; 
v_t_boxed_192_ = lean_unbox(v_t_189_);
v_res_193_ = l_Lean_JsonRpc_ErrorCode_invalidParams_elim(v_motive_188_, v_t_boxed_192_, v_h_190_, v_invalidParams_191_);
lean_dec(v_invalidParams_191_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___redArg(lean_object* v_internalError_194_){
_start:
{
lean_inc(v_internalError_194_);
return v_internalError_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___redArg___boxed(lean_object* v_internalError_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_Lean_JsonRpc_ErrorCode_internalError_elim___redArg(v_internalError_195_);
lean_dec(v_internalError_195_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim(lean_object* v_motive_197_, uint8_t v_t_198_, lean_object* v_h_199_, lean_object* v_internalError_200_){
_start:
{
lean_inc(v_internalError_200_);
return v_internalError_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_internalError_elim___boxed(lean_object* v_motive_201_, lean_object* v_t_202_, lean_object* v_h_203_, lean_object* v_internalError_204_){
_start:
{
uint8_t v_t_boxed_205_; lean_object* v_res_206_; 
v_t_boxed_205_ = lean_unbox(v_t_202_);
v_res_206_ = l_Lean_JsonRpc_ErrorCode_internalError_elim(v_motive_201_, v_t_boxed_205_, v_h_203_, v_internalError_204_);
lean_dec(v_internalError_204_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___redArg(lean_object* v_serverNotInitialized_207_){
_start:
{
lean_inc(v_serverNotInitialized_207_);
return v_serverNotInitialized_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___redArg___boxed(lean_object* v_serverNotInitialized_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___redArg(v_serverNotInitialized_208_);
lean_dec(v_serverNotInitialized_208_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim(lean_object* v_motive_210_, uint8_t v_t_211_, lean_object* v_h_212_, lean_object* v_serverNotInitialized_213_){
_start:
{
lean_inc(v_serverNotInitialized_213_);
return v_serverNotInitialized_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim___boxed(lean_object* v_motive_214_, lean_object* v_t_215_, lean_object* v_h_216_, lean_object* v_serverNotInitialized_217_){
_start:
{
uint8_t v_t_boxed_218_; lean_object* v_res_219_; 
v_t_boxed_218_ = lean_unbox(v_t_215_);
v_res_219_ = l_Lean_JsonRpc_ErrorCode_serverNotInitialized_elim(v_motive_214_, v_t_boxed_218_, v_h_216_, v_serverNotInitialized_217_);
lean_dec(v_serverNotInitialized_217_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___redArg(lean_object* v_unknownErrorCode_220_){
_start:
{
lean_inc(v_unknownErrorCode_220_);
return v_unknownErrorCode_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___redArg___boxed(lean_object* v_unknownErrorCode_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___redArg(v_unknownErrorCode_221_);
lean_dec(v_unknownErrorCode_221_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim(lean_object* v_motive_223_, uint8_t v_t_224_, lean_object* v_h_225_, lean_object* v_unknownErrorCode_226_){
_start:
{
lean_inc(v_unknownErrorCode_226_);
return v_unknownErrorCode_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim___boxed(lean_object* v_motive_227_, lean_object* v_t_228_, lean_object* v_h_229_, lean_object* v_unknownErrorCode_230_){
_start:
{
uint8_t v_t_boxed_231_; lean_object* v_res_232_; 
v_t_boxed_231_ = lean_unbox(v_t_228_);
v_res_232_ = l_Lean_JsonRpc_ErrorCode_unknownErrorCode_elim(v_motive_227_, v_t_boxed_231_, v_h_229_, v_unknownErrorCode_230_);
lean_dec(v_unknownErrorCode_230_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___redArg(lean_object* v_contentModified_233_){
_start:
{
lean_inc(v_contentModified_233_);
return v_contentModified_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___redArg___boxed(lean_object* v_contentModified_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_JsonRpc_ErrorCode_contentModified_elim___redArg(v_contentModified_234_);
lean_dec(v_contentModified_234_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim(lean_object* v_motive_236_, uint8_t v_t_237_, lean_object* v_h_238_, lean_object* v_contentModified_239_){
_start:
{
lean_inc(v_contentModified_239_);
return v_contentModified_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_contentModified_elim___boxed(lean_object* v_motive_240_, lean_object* v_t_241_, lean_object* v_h_242_, lean_object* v_contentModified_243_){
_start:
{
uint8_t v_t_boxed_244_; lean_object* v_res_245_; 
v_t_boxed_244_ = lean_unbox(v_t_241_);
v_res_245_ = l_Lean_JsonRpc_ErrorCode_contentModified_elim(v_motive_240_, v_t_boxed_244_, v_h_242_, v_contentModified_243_);
lean_dec(v_contentModified_243_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___redArg(lean_object* v_requestCancelled_246_){
_start:
{
lean_inc(v_requestCancelled_246_);
return v_requestCancelled_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___redArg___boxed(lean_object* v_requestCancelled_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___redArg(v_requestCancelled_247_);
lean_dec(v_requestCancelled_247_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim(lean_object* v_motive_249_, uint8_t v_t_250_, lean_object* v_h_251_, lean_object* v_requestCancelled_252_){
_start:
{
lean_inc(v_requestCancelled_252_);
return v_requestCancelled_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_requestCancelled_elim___boxed(lean_object* v_motive_253_, lean_object* v_t_254_, lean_object* v_h_255_, lean_object* v_requestCancelled_256_){
_start:
{
uint8_t v_t_boxed_257_; lean_object* v_res_258_; 
v_t_boxed_257_ = lean_unbox(v_t_254_);
v_res_258_ = l_Lean_JsonRpc_ErrorCode_requestCancelled_elim(v_motive_253_, v_t_boxed_257_, v_h_255_, v_requestCancelled_256_);
lean_dec(v_requestCancelled_256_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___redArg(lean_object* v_rpcNeedsReconnect_259_){
_start:
{
lean_inc(v_rpcNeedsReconnect_259_);
return v_rpcNeedsReconnect_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___redArg___boxed(lean_object* v_rpcNeedsReconnect_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___redArg(v_rpcNeedsReconnect_260_);
lean_dec(v_rpcNeedsReconnect_260_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim(lean_object* v_motive_262_, uint8_t v_t_263_, lean_object* v_h_264_, lean_object* v_rpcNeedsReconnect_265_){
_start:
{
lean_inc(v_rpcNeedsReconnect_265_);
return v_rpcNeedsReconnect_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim___boxed(lean_object* v_motive_266_, lean_object* v_t_267_, lean_object* v_h_268_, lean_object* v_rpcNeedsReconnect_269_){
_start:
{
uint8_t v_t_boxed_270_; lean_object* v_res_271_; 
v_t_boxed_270_ = lean_unbox(v_t_267_);
v_res_271_ = l_Lean_JsonRpc_ErrorCode_rpcNeedsReconnect_elim(v_motive_266_, v_t_boxed_270_, v_h_268_, v_rpcNeedsReconnect_269_);
lean_dec(v_rpcNeedsReconnect_269_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___redArg(lean_object* v_workerExited_272_){
_start:
{
lean_inc(v_workerExited_272_);
return v_workerExited_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___redArg___boxed(lean_object* v_workerExited_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_JsonRpc_ErrorCode_workerExited_elim___redArg(v_workerExited_273_);
lean_dec(v_workerExited_273_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim(lean_object* v_motive_275_, uint8_t v_t_276_, lean_object* v_h_277_, lean_object* v_workerExited_278_){
_start:
{
lean_inc(v_workerExited_278_);
return v_workerExited_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerExited_elim___boxed(lean_object* v_motive_279_, lean_object* v_t_280_, lean_object* v_h_281_, lean_object* v_workerExited_282_){
_start:
{
uint8_t v_t_boxed_283_; lean_object* v_res_284_; 
v_t_boxed_283_ = lean_unbox(v_t_280_);
v_res_284_ = l_Lean_JsonRpc_ErrorCode_workerExited_elim(v_motive_279_, v_t_boxed_283_, v_h_281_, v_workerExited_282_);
lean_dec(v_workerExited_282_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___redArg(lean_object* v_workerCrashed_285_){
_start:
{
lean_inc(v_workerCrashed_285_);
return v_workerCrashed_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___redArg___boxed(lean_object* v_workerCrashed_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___redArg(v_workerCrashed_286_);
lean_dec(v_workerCrashed_286_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim(lean_object* v_motive_288_, uint8_t v_t_289_, lean_object* v_h_290_, lean_object* v_workerCrashed_291_){
_start:
{
lean_inc(v_workerCrashed_291_);
return v_workerCrashed_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ErrorCode_workerCrashed_elim___boxed(lean_object* v_motive_292_, lean_object* v_t_293_, lean_object* v_h_294_, lean_object* v_workerCrashed_295_){
_start:
{
uint8_t v_t_boxed_296_; lean_object* v_res_297_; 
v_t_boxed_296_ = lean_unbox(v_t_293_);
v_res_297_ = l_Lean_JsonRpc_ErrorCode_workerCrashed_elim(v_motive_292_, v_t_boxed_296_, v_h_294_, v_workerCrashed_295_);
lean_dec(v_workerCrashed_295_);
return v_res_297_;
}
}
static uint8_t _init_l_Lean_JsonRpc_instInhabitedErrorCode_default(void){
_start:
{
uint8_t v___x_298_; 
v___x_298_ = 0;
return v___x_298_;
}
}
static uint8_t _init_l_Lean_JsonRpc_instInhabitedErrorCode(void){
_start:
{
uint8_t v___x_299_; 
v___x_299_ = 0;
return v___x_299_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqErrorCode_beq(uint8_t v_x_300_, uint8_t v_y_301_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_302_ = lean_box(v_x_300_);
v___x_303_ = lean_obj_tag_nat(v___x_302_);
lean_dec(v___x_302_);
v___x_304_ = lean_box(v_y_301_);
v___x_305_ = lean_obj_tag_nat(v___x_304_);
lean_dec(v___x_304_);
v___x_306_ = lean_nat_dec_eq(v___x_303_, v___x_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqErrorCode_beq___boxed(lean_object* v_x_307_, lean_object* v_y_308_){
_start:
{
uint8_t v_x_24__boxed_309_; uint8_t v_y_25__boxed_310_; uint8_t v_res_311_; lean_object* v_r_312_; 
v_x_24__boxed_309_ = lean_unbox(v_x_307_);
v_y_25__boxed_310_ = lean_unbox(v_y_308_);
v_res_311_ = l_Lean_JsonRpc_instBEqErrorCode_beq(v_x_24__boxed_309_, v_y_25__boxed_310_);
v_r_312_ = lean_box(v_res_311_);
return v_r_312_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_unsigned_to_nat(32700u);
v___x_319_ = lean_nat_to_int(v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__2);
v___x_321_ = lean_int_neg(v___x_320_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = lean_unsigned_to_nat(32600u);
v___x_323_ = lean_nat_to_int(v___x_322_);
return v___x_323_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_324_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__4);
v___x_325_ = lean_int_neg(v___x_324_);
return v___x_325_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_unsigned_to_nat(32601u);
v___x_327_ = lean_nat_to_int(v___x_326_);
return v___x_327_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__6);
v___x_329_ = lean_int_neg(v___x_328_);
return v___x_329_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_330_ = lean_unsigned_to_nat(32602u);
v___x_331_ = lean_nat_to_int(v___x_330_);
return v___x_331_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__8);
v___x_333_ = lean_int_neg(v___x_332_);
return v___x_333_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_unsigned_to_nat(32603u);
v___x_335_ = lean_nat_to_int(v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11(void){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_336_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__10);
v___x_337_ = lean_int_neg(v___x_336_);
return v___x_337_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = lean_unsigned_to_nat(32002u);
v___x_339_ = lean_nat_to_int(v___x_338_);
return v___x_339_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__12);
v___x_341_ = lean_int_neg(v___x_340_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = lean_unsigned_to_nat(32001u);
v___x_343_ = lean_nat_to_int(v___x_342_);
return v___x_343_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__14);
v___x_345_ = lean_int_neg(v___x_344_);
return v___x_345_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16(void){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(32801u);
v___x_347_ = lean_nat_to_int(v___x_346_);
return v___x_347_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__16);
v___x_349_ = lean_int_neg(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18(void){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = lean_unsigned_to_nat(32800u);
v___x_351_ = lean_nat_to_int(v___x_350_);
return v___x_351_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__18);
v___x_353_ = lean_int_neg(v___x_352_);
return v___x_353_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = lean_unsigned_to_nat(32900u);
v___x_355_ = lean_nat_to_int(v___x_354_);
return v___x_355_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21(void){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__20);
v___x_357_ = lean_int_neg(v___x_356_);
return v___x_357_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = lean_unsigned_to_nat(32901u);
v___x_359_ = lean_nat_to_int(v___x_358_);
return v___x_359_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__22);
v___x_361_ = lean_int_neg(v___x_360_);
return v___x_361_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24(void){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = lean_unsigned_to_nat(32902u);
v___x_363_ = lean_nat_to_int(v___x_362_);
return v___x_363_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__24);
v___x_365_ = lean_int_neg(v___x_364_);
return v___x_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonErrorCode___lam__0(lean_object* v_x_402_){
_start:
{
if (lean_obj_tag(v_x_402_) == 2)
{
lean_object* v_n_405_; lean_object* v_mantissa_406_; lean_object* v_exponent_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v_n_405_ = lean_ctor_get(v_x_402_, 0);
v_mantissa_406_ = lean_ctor_get(v_n_405_, 0);
v_exponent_407_ = lean_ctor_get(v_n_405_, 1);
v___x_408_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3);
v___x_409_ = lean_int_dec_eq(v_mantissa_406_, v___x_408_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5);
v___x_411_ = lean_int_dec_eq(v_mantissa_406_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7);
v___x_413_ = lean_int_dec_eq(v_mantissa_406_, v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_414_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9);
v___x_415_ = lean_int_dec_eq(v_mantissa_406_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_416_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11);
v___x_417_ = lean_int_dec_eq(v_mantissa_406_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13);
v___x_419_ = lean_int_dec_eq(v_mantissa_406_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15);
v___x_421_ = lean_int_dec_eq(v_mantissa_406_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_422_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17);
v___x_423_ = lean_int_dec_eq(v_mantissa_406_, v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19);
v___x_425_ = lean_int_dec_eq(v_mantissa_406_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_426_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21);
v___x_427_ = lean_int_dec_eq(v_mantissa_406_, v___x_426_);
if (v___x_427_ == 0)
{
lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_428_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23);
v___x_429_ = lean_int_dec_eq(v_mantissa_406_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_430_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25);
v___x_431_ = lean_int_dec_eq(v_mantissa_406_, v___x_430_);
if (v___x_431_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_nat_dec_eq(v_exponent_407_, v___x_432_);
if (v___x_433_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_434_; 
v___x_434_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__26));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_434_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_434_);
lean_dec_ref(v___x_434_);
return _res;
}
}
}
else
{
lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = lean_nat_dec_eq(v_exponent_407_, v___x_435_);
if (v___x_436_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_437_; 
v___x_437_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__27));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_437_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_437_);
lean_dec_ref(v___x_437_);
return _res;
}
}
}
else
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = lean_unsigned_to_nat(0u);
v___x_439_ = lean_nat_dec_eq(v_exponent_407_, v___x_438_);
if (v___x_439_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_440_; 
v___x_440_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__28));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_440_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_440_);
lean_dec_ref(v___x_440_);
return _res;
}
}
}
else
{
lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_441_ = lean_unsigned_to_nat(0u);
v___x_442_ = lean_nat_dec_eq(v_exponent_407_, v___x_441_);
if (v___x_442_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_443_; 
v___x_443_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__29));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_443_);
lean_dec_ref(v___x_443_);
return _res;
}
}
}
else
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = lean_unsigned_to_nat(0u);
v___x_445_ = lean_nat_dec_eq(v_exponent_407_, v___x_444_);
if (v___x_445_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_446_; 
v___x_446_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__30));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_446_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_446_);
lean_dec_ref(v___x_446_);
return _res;
}
}
}
else
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_unsigned_to_nat(0u);
v___x_448_ = lean_nat_dec_eq(v_exponent_407_, v___x_447_);
if (v___x_448_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_449_; 
v___x_449_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__31));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_449_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_449_);
lean_dec_ref(v___x_449_);
return _res;
}
}
}
else
{
lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = lean_unsigned_to_nat(0u);
v___x_451_ = lean_nat_dec_eq(v_exponent_407_, v___x_450_);
if (v___x_451_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_452_; 
v___x_452_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__32));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_452_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_452_);
lean_dec_ref(v___x_452_);
return _res;
}
}
}
else
{
lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = lean_nat_dec_eq(v_exponent_407_, v___x_453_);
if (v___x_454_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_455_; 
v___x_455_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__33));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_455_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_455_);
lean_dec_ref(v___x_455_);
return _res;
}
}
}
else
{
lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_456_ = lean_unsigned_to_nat(0u);
v___x_457_ = lean_nat_dec_eq(v_exponent_407_, v___x_456_);
if (v___x_457_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_458_; 
v___x_458_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__34));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_458_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_458_);
lean_dec_ref(v___x_458_);
return _res;
}
}
}
else
{
lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_459_ = lean_unsigned_to_nat(0u);
v___x_460_ = lean_nat_dec_eq(v_exponent_407_, v___x_459_);
if (v___x_460_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_461_; 
v___x_461_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__35));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_461_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_461_);
lean_dec_ref(v___x_461_);
return _res;
}
}
}
else
{
lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_462_ = lean_unsigned_to_nat(0u);
v___x_463_ = lean_nat_dec_eq(v_exponent_407_, v___x_462_);
if (v___x_463_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_464_; 
v___x_464_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__36));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_464_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_464_);
lean_dec_ref(v___x_464_);
return _res;
}
}
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = lean_nat_dec_eq(v_exponent_407_, v___x_465_);
if (v___x_466_ == 0)
{
goto v___jp_403_;
}
else
{
lean_object* v___x_467_; 
v___x_467_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__37));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_467_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_467_);
lean_dec_ref(v___x_467_);
return _res;
}
}
}
else
{
goto v___jp_403_;
}
v___jp_403_:
{
lean_object* v___x_404_; 
v___x_404_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_404_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_404_);
lean_dec_ref(v___x_404_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___boxed(lean_object* v_x_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonErrorCode___lam__0(v_x_468_);
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
lean_dec(v_x_468_);
return v_res_469_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3);
v___x_473_ = l_Lean_JsonNumber_fromInt(v___x_472_);
return v___x_473_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1(void){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__0);
v___x_475_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
return v___x_475_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5);
v___x_477_ = l_Lean_JsonNumber_fromInt(v___x_476_);
return v___x_477_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__2);
v___x_479_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7);
v___x_481_ = l_Lean_JsonNumber_fromInt(v___x_480_);
return v___x_481_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5(void){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__4);
v___x_483_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
return v___x_483_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6(void){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9);
v___x_485_ = l_Lean_JsonNumber_fromInt(v___x_484_);
return v___x_485_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__6);
v___x_487_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
return v___x_487_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8(void){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11);
v___x_489_ = l_Lean_JsonNumber_fromInt(v___x_488_);
return v___x_489_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__8);
v___x_491_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
return v___x_491_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10(void){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13);
v___x_493_ = l_Lean_JsonNumber_fromInt(v___x_492_);
return v___x_493_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__10);
v___x_495_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15);
v___x_497_ = l_Lean_JsonNumber_fromInt(v___x_496_);
return v___x_497_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13(void){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_498_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__12);
v___x_499_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_499_, 0, v___x_498_);
return v___x_499_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_500_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17);
v___x_501_ = l_Lean_JsonNumber_fromInt(v___x_500_);
return v___x_501_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__14);
v___x_503_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19);
v___x_505_ = l_Lean_JsonNumber_fromInt(v___x_504_);
return v___x_505_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__16);
v___x_507_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21);
v___x_509_ = l_Lean_JsonNumber_fromInt(v___x_508_);
return v___x_509_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19(void){
_start:
{
lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_510_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__18);
v___x_511_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
return v___x_511_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20(void){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23);
v___x_513_ = l_Lean_JsonNumber_fromInt(v___x_512_);
return v___x_513_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21(void){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__20);
v___x_515_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
return v___x_515_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25);
v___x_517_ = l_Lean_JsonNumber_fromInt(v___x_516_);
return v___x_517_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23(void){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__22);
v___x_519_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0(uint8_t v_x_520_){
_start:
{
switch(v_x_520_)
{
case 0:
{
lean_object* v___x_521_; 
v___x_521_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
return v___x_521_;
}
case 1:
{
lean_object* v___x_522_; 
v___x_522_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
return v___x_522_;
}
case 2:
{
lean_object* v___x_523_; 
v___x_523_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
return v___x_523_;
}
case 3:
{
lean_object* v___x_524_; 
v___x_524_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
return v___x_524_;
}
case 4:
{
lean_object* v___x_525_; 
v___x_525_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
return v___x_525_;
}
case 5:
{
lean_object* v___x_526_; 
v___x_526_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
return v___x_526_;
}
case 6:
{
lean_object* v___x_527_; 
v___x_527_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
return v___x_527_;
}
case 7:
{
lean_object* v___x_528_; 
v___x_528_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
return v___x_528_;
}
case 8:
{
lean_object* v___x_529_; 
v___x_529_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
return v___x_529_;
}
case 9:
{
lean_object* v___x_530_; 
v___x_530_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
return v___x_530_;
}
case 10:
{
lean_object* v___x_531_; 
v___x_531_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
return v___x_531_;
}
case 11:
{
lean_object* v___x_532_; 
v___x_532_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
return v___x_532_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonErrorCode___lam__0___boxed(lean_object* v_x_533_){
_start:
{
uint8_t v_x_474__boxed_534_; lean_object* v_res_535_; 
v_x_474__boxed_534_ = lean_unbox(v_x_533_);
v_res_535_ = l_Lean_JsonRpc_instToJsonErrorCode___lam__0(v_x_474__boxed_534_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorIdx___impl(lean_object* v_x_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = lean_obj_tag_nat(v_x_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorIdx___impl___boxed(lean_object* v_x_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_JsonRpc_Message_ctorIdx___impl(v_x_540_);
lean_dec_ref(v_x_540_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim___redArg(lean_object* v_t_542_, lean_object* v_k_543_){
_start:
{
switch(lean_ptr_tag(v_t_542_))
{
case 0:
{
lean_object* v_id_544_; lean_object* v_method_545_; lean_object* v_params_x3f_546_; lean_object* v___x_547_; 
v_id_544_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_id_544_);
v_method_545_ = lean_ctor_get(v_t_542_, 1);
lean_inc_ref(v_method_545_);
v_params_x3f_546_ = lean_ctor_get(v_t_542_, 2);
lean_inc(v_params_x3f_546_);
lean_dec_ref_known(v_t_542_, 3);
v___x_547_ = lean_apply_3(v_k_543_, v_id_544_, v_method_545_, v_params_x3f_546_);
return v___x_547_;
}
case 1:
{
lean_object* v_method_548_; lean_object* v_params_x3f_549_; lean_object* v___x_550_; 
v_method_548_ = lean_ctor_get(v_t_542_, 0);
lean_inc_ref(v_method_548_);
v_params_x3f_549_ = lean_ctor_get(v_t_542_, 1);
lean_inc(v_params_x3f_549_);
lean_dec_ref_known(v_t_542_, 2);
v___x_550_ = lean_apply_2(v_k_543_, v_method_548_, v_params_x3f_549_);
return v___x_550_;
}
case 2:
{
lean_object* v_id_551_; lean_object* v_result_552_; lean_object* v___x_553_; 
v_id_551_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_id_551_);
v_result_552_ = lean_ctor_get(v_t_542_, 1);
lean_inc(v_result_552_);
lean_dec_ref_known(v_t_542_, 2);
v___x_553_ = lean_apply_2(v_k_543_, v_id_551_, v_result_552_);
return v___x_553_;
}
case 3:
{
lean_object* v_id_554_; uint8_t v_code_555_; lean_object* v_message_556_; lean_object* v_data_x3f_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_id_554_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_id_554_);
v_code_555_ = lean_ctor_get_uint8(v_t_542_, sizeof(void*)*3);
v_message_556_ = lean_ctor_get(v_t_542_, 1);
lean_inc_ref(v_message_556_);
v_data_x3f_557_ = lean_ctor_get(v_t_542_, 2);
lean_inc(v_data_x3f_557_);
lean_dec_ref_known(v_t_542_, 3);
v___x_558_ = lean_box(v_code_555_);
v___x_559_ = lean_apply_4(v_k_543_, v_id_554_, v___x_558_, v_message_556_, v_data_x3f_557_);
return v___x_559_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim(lean_object* v_motive_560_, lean_object* v_ctorIdx_561_, lean_object* v_t_562_, lean_object* v_h_563_, lean_object* v_k_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_562_, v_k_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_ctorElim___boxed(lean_object* v_motive_566_, lean_object* v_ctorIdx_567_, lean_object* v_t_568_, lean_object* v_h_569_, lean_object* v_k_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l_Lean_JsonRpc_Message_ctorElim(v_motive_566_, v_ctorIdx_567_, v_t_568_, v_h_569_, v_k_570_);
lean_dec(v_ctorIdx_567_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_request_elim___redArg(lean_object* v_t_572_, lean_object* v_request_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_572_, v_request_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_request_elim(lean_object* v_motive_575_, lean_object* v_t_576_, lean_object* v_h_577_, lean_object* v_request_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_576_, v_request_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_notification_elim___redArg(lean_object* v_t_580_, lean_object* v_notification_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_580_, v_notification_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_notification_elim(lean_object* v_motive_583_, lean_object* v_t_584_, lean_object* v_h_585_, lean_object* v_notification_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_584_, v_notification_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_response_elim___redArg(lean_object* v_t_588_, lean_object* v_response_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_588_, v_response_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_response_elim(lean_object* v_motive_591_, lean_object* v_t_592_, lean_object* v_h_593_, lean_object* v_response_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_592_, v_response_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_responseError_elim___redArg(lean_object* v_t_596_, lean_object* v_responseError_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_596_, v_responseError_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_responseError_elim(lean_object* v_motive_599_, lean_object* v_t_600_, lean_object* v_h_601_, lean_object* v_responseError_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l_Lean_JsonRpc_Message_ctorElim___redArg(v_t_600_, v_responseError_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest_default___redArg(lean_object* v_inst_610_){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_611_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedRequestID_default));
v___x_612_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0));
v___x_613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_613_, 0, v___x_611_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
lean_ctor_set(v___x_613_, 2, v_inst_610_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest_default(lean_object* v_00_u03b1_614_, lean_object* v_inst_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_JsonRpc_instInhabitedRequest_default___redArg(v_inst_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest___redArg(lean_object* v_inst_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l_Lean_JsonRpc_instInhabitedRequest_default___redArg(v_inst_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedRequest(lean_object* v_a_619_, lean_object* v_inst_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_Lean_JsonRpc_instInhabitedRequest_default___redArg(v_inst_620_);
return v___x_621_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequest_beq___redArg(lean_object* v_inst_622_, lean_object* v_x_623_, lean_object* v_x_624_){
_start:
{
lean_object* v_id_625_; lean_object* v_method_626_; lean_object* v_param_627_; lean_object* v_id_628_; lean_object* v_method_629_; lean_object* v_param_630_; uint8_t v___x_631_; 
v_id_625_ = lean_ctor_get(v_x_623_, 0);
lean_inc(v_id_625_);
v_method_626_ = lean_ctor_get(v_x_623_, 1);
lean_inc_ref(v_method_626_);
v_param_627_ = lean_ctor_get(v_x_623_, 2);
lean_inc(v_param_627_);
lean_dec_ref(v_x_623_);
v_id_628_ = lean_ctor_get(v_x_624_, 0);
lean_inc(v_id_628_);
v_method_629_ = lean_ctor_get(v_x_624_, 1);
lean_inc_ref(v_method_629_);
v_param_630_ = lean_ctor_get(v_x_624_, 2);
lean_inc(v_param_630_);
lean_dec_ref(v_x_624_);
v___x_631_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_625_, v_id_628_);
lean_dec(v_id_628_);
lean_dec(v_id_625_);
if (v___x_631_ == 0)
{
lean_dec(v_param_630_);
lean_dec_ref(v_method_629_);
lean_dec(v_param_627_);
lean_dec_ref(v_method_626_);
lean_dec_ref(v_inst_622_);
return v___x_631_;
}
else
{
uint8_t v___x_632_; 
v___x_632_ = lean_string_dec_eq(v_method_626_, v_method_629_);
lean_dec_ref(v_method_629_);
lean_dec_ref(v_method_626_);
if (v___x_632_ == 0)
{
lean_dec(v_param_630_);
lean_dec(v_param_627_);
lean_dec_ref(v_inst_622_);
return v___x_632_;
}
else
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = lean_apply_2(v_inst_622_, v_param_627_, v_param_630_);
v___x_634_ = lean_unbox(v___x_633_);
return v___x_634_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest_beq___redArg___boxed(lean_object* v_inst_635_, lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
uint8_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l_Lean_JsonRpc_instBEqRequest_beq___redArg(v_inst_635_, v_x_636_, v_x_637_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqRequest_beq(lean_object* v_00_u03b1_640_, lean_object* v_inst_641_, lean_object* v_x_642_, lean_object* v_x_643_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = l_Lean_JsonRpc_instBEqRequest_beq___redArg(v_inst_641_, v_x_642_, v_x_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest_beq___boxed(lean_object* v_00_u03b1_645_, lean_object* v_inst_646_, lean_object* v_x_647_, lean_object* v_x_648_){
_start:
{
uint8_t v_res_649_; lean_object* v_r_650_; 
v_res_649_ = l_Lean_JsonRpc_instBEqRequest_beq(v_00_u03b1_645_, v_inst_646_, v_x_647_, v_x_648_);
v_r_650_ = lean_box(v_res_649_);
return v_r_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest___redArg(lean_object* v_inst_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqRequest_beq___boxed), 4, 2);
lean_closure_set(v___x_652_, 0, lean_box(0));
lean_closure_set(v___x_652_, 1, v_inst_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqRequest(lean_object* v_00_u03b1_653_, lean_object* v_inst_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqRequest_beq___boxed), 4, 2);
lean_closure_set(v___x_655_, 0, lean_box(0));
lean_closure_set(v___x_655_, 1, v_inst_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg___lam__0(lean_object* v_inst_656_, lean_object* v_r_657_){
_start:
{
lean_object* v_id_658_; lean_object* v_method_659_; lean_object* v_param_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_674_; 
v_id_658_ = lean_ctor_get(v_r_657_, 0);
v_method_659_ = lean_ctor_get(v_r_657_, 1);
v_param_660_ = lean_ctor_get(v_r_657_, 2);
v_isSharedCheck_674_ = !lean_is_exclusive(v_r_657_);
if (v_isSharedCheck_674_ == 0)
{
v___x_662_ = v_r_657_;
v_isShared_663_ = v_isSharedCheck_674_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_param_660_);
lean_inc(v_method_659_);
lean_inc(v_id_658_);
lean_dec(v_r_657_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_674_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___y_664_; uint8_t v___y_665_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_656_, v_param_660_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v___x_666_; lean_object* v___x_668_; 
lean_dec(v___y_664_);
v___x_666_ = lean_box(0);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 2, v___x_666_);
v___x_668_ = v___x_662_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_id_658_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_method_659_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v___x_666_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
else
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_670_, 0, v___y_664_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 2, v___x_670_);
v___x_672_ = v___x_662_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_id_658_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_method_659_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v___x_670_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg(lean_object* v_inst_675_){
_start:
{
lean_object* v___f_676_; 
v___f_676_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_676_, 0, v_inst_675_);
return v___f_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson(lean_object* v_00_u03b1_677_, lean_object* v_inst_678_){
_start:
{
lean_object* v___f_679_; 
v___f_679_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutRequestMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_679_, 0, v_inst_678_);
return v___f_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_JsonRpc_Request_ofMessage_x3f_spec__0(lean_object* v_x_680_){
_start:
{
if (!lean_is_scalar(v_x_680_))
{
lean_object* v_val_682_; lean_object* v___x_683_; 
v_val_682_ = lean_ctor_get(v_x_680_, 0);
lean_inc(v_val_682_);
lean_dec_ref_known(v_x_680_, 1);
v___x_683_ = l_Lean_Json_Structured_toJson(v_val_682_);
return v___x_683_;
}
else
{
lean_object* v___x_681_; 
v___x_681_ = lean_box(0);
return v___x_681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Request_ofMessage_x3f(lean_object* v_x_684_){
_start:
{
if (lean_ptr_tag(v_x_684_) == 0)
{
lean_object* v_id_685_; lean_object* v_method_686_; lean_object* v_params_x3f_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_696_; 
v_id_685_ = lean_ctor_get(v_x_684_, 0);
v_method_686_ = lean_ctor_get(v_x_684_, 1);
v_params_x3f_687_ = lean_ctor_get(v_x_684_, 2);
v_isSharedCheck_696_ = !lean_is_exclusive(v_x_684_);
if (v_isSharedCheck_696_ == 0)
{
v___x_689_ = v_x_684_;
v_isShared_690_ = v_isSharedCheck_696_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_params_x3f_687_);
lean_inc(v_method_686_);
lean_inc(v_id_685_);
lean_dec(v_x_684_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_696_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = l_Lean_Option_toJson___at___00Lean_JsonRpc_Request_ofMessage_x3f_spec__0(v_params_x3f_687_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 2, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_id_685_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v_method_686_);
lean_ctor_set(v_reuseFailAlloc_695_, 2, v___x_691_);
v___x_693_ = v_reuseFailAlloc_695_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_694_; 
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
}
else
{
lean_object* v___x_697_; 
lean_dec_ref(v_x_684_);
v___x_697_ = lean_box(0);
return v___x_697_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification_default___redArg(lean_object* v_inst_698_){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0));
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v_inst_698_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification_default(lean_object* v_00_u03b1_701_, lean_object* v_inst_702_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_JsonRpc_instInhabitedNotification_default___redArg(v_inst_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification___redArg(lean_object* v_inst_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Lean_JsonRpc_instInhabitedNotification_default___redArg(v_inst_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedNotification(lean_object* v_a_706_, lean_object* v_inst_707_){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = l_Lean_JsonRpc_instInhabitedNotification_default___redArg(v_inst_707_);
return v___x_708_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqNotification_beq___redArg(lean_object* v_inst_709_, lean_object* v_x_710_, lean_object* v_x_711_){
_start:
{
lean_object* v_method_712_; lean_object* v_param_713_; lean_object* v_method_714_; lean_object* v_param_715_; uint8_t v___x_716_; 
v_method_712_ = lean_ctor_get(v_x_710_, 0);
lean_inc_ref(v_method_712_);
v_param_713_ = lean_ctor_get(v_x_710_, 1);
lean_inc(v_param_713_);
lean_dec_ref(v_x_710_);
v_method_714_ = lean_ctor_get(v_x_711_, 0);
lean_inc_ref(v_method_714_);
v_param_715_ = lean_ctor_get(v_x_711_, 1);
lean_inc(v_param_715_);
lean_dec_ref(v_x_711_);
v___x_716_ = lean_string_dec_eq(v_method_712_, v_method_714_);
lean_dec_ref(v_method_714_);
lean_dec_ref(v_method_712_);
if (v___x_716_ == 0)
{
lean_dec(v_param_715_);
lean_dec(v_param_713_);
lean_dec_ref(v_inst_709_);
return v___x_716_;
}
else
{
lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_717_ = lean_apply_2(v_inst_709_, v_param_713_, v_param_715_);
v___x_718_ = lean_unbox(v___x_717_);
return v___x_718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification_beq___redArg___boxed(lean_object* v_inst_719_, lean_object* v_x_720_, lean_object* v_x_721_){
_start:
{
uint8_t v_res_722_; lean_object* v_r_723_; 
v_res_722_ = l_Lean_JsonRpc_instBEqNotification_beq___redArg(v_inst_719_, v_x_720_, v_x_721_);
v_r_723_ = lean_box(v_res_722_);
return v_r_723_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqNotification_beq(lean_object* v_00_u03b1_724_, lean_object* v_inst_725_, lean_object* v_x_726_, lean_object* v_x_727_){
_start:
{
uint8_t v___x_728_; 
v___x_728_ = l_Lean_JsonRpc_instBEqNotification_beq___redArg(v_inst_725_, v_x_726_, v_x_727_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification_beq___boxed(lean_object* v_00_u03b1_729_, lean_object* v_inst_730_, lean_object* v_x_731_, lean_object* v_x_732_){
_start:
{
uint8_t v_res_733_; lean_object* v_r_734_; 
v_res_733_ = l_Lean_JsonRpc_instBEqNotification_beq(v_00_u03b1_729_, v_inst_730_, v_x_731_, v_x_732_);
v_r_734_ = lean_box(v_res_733_);
return v_r_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification___redArg(lean_object* v_inst_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqNotification_beq___boxed), 4, 2);
lean_closure_set(v___x_736_, 0, lean_box(0));
lean_closure_set(v___x_736_, 1, v_inst_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqNotification(lean_object* v_00_u03b1_737_, lean_object* v_inst_738_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqNotification_beq___boxed), 4, 2);
lean_closure_set(v___x_739_, 0, lean_box(0));
lean_closure_set(v___x_739_, 1, v_inst_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg___lam__0(lean_object* v_inst_740_, lean_object* v_r_741_){
_start:
{
lean_object* v_method_742_; lean_object* v_param_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_757_; 
v_method_742_ = lean_ctor_get(v_r_741_, 0);
v_param_743_ = lean_ctor_get(v_r_741_, 1);
v_isSharedCheck_757_ = !lean_is_exclusive(v_r_741_);
if (v_isSharedCheck_757_ == 0)
{
v___x_745_ = v_r_741_;
v_isShared_746_ = v_isSharedCheck_757_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_param_743_);
lean_inc(v_method_742_);
lean_dec(v_r_741_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_757_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___y_747_; uint8_t v___y_748_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_740_, v_param_743_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
lean_object* v___x_749_; lean_object* v___x_751_; 
lean_dec(v___y_747_);
v___x_749_ = lean_box(0);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 1);
lean_ctor_set(v___x_745_, 1, v___x_749_);
v___x_751_ = v___x_745_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_method_742_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v___x_749_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
else
{
lean_object* v___x_753_; lean_object* v___x_755_; 
v___x_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_753_, 0, v___y_747_);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 1);
lean_ctor_set(v___x_745_, 1, v___x_753_);
v___x_755_ = v___x_745_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_method_742_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_753_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg(lean_object* v_inst_758_){
_start:
{
lean_object* v___f_759_; 
v___f_759_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_759_, 0, v_inst_758_);
return v___f_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson(lean_object* v_00_u03b1_760_, lean_object* v_inst_761_){
_start:
{
lean_object* v___f_762_; 
v___f_762_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutNotificationMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_762_, 0, v_inst_761_);
return v___f_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Notification_ofMessage_x3f(lean_object* v_x_763_){
_start:
{
if (lean_ptr_tag(v_x_763_) == 1)
{
lean_object* v_method_764_; lean_object* v_params_x3f_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_774_; 
v_method_764_ = lean_ctor_get(v_x_763_, 0);
v_params_x3f_765_ = lean_ctor_get(v_x_763_, 1);
v_isSharedCheck_774_ = !lean_is_exclusive(v_x_763_);
if (v_isSharedCheck_774_ == 0)
{
v___x_767_ = v_x_763_;
v_isShared_768_ = v_isSharedCheck_774_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_params_x3f_765_);
lean_inc(v_method_764_);
lean_dec(v_x_763_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_774_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_769_ = l_Lean_Option_toJson___at___00Lean_JsonRpc_Request_ofMessage_x3f_spec__0(v_params_x3f_765_);
if (v_isShared_768_ == 0)
{
lean_ctor_set_tag(v___x_767_, 0);
lean_ctor_set(v___x_767_, 1, v___x_769_);
v___x_771_ = v___x_767_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_method_764_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v___x_769_);
v___x_771_ = v_reuseFailAlloc_773_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_object* v___x_772_; 
v___x_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
return v___x_772_;
}
}
}
else
{
lean_object* v___x_775_; 
lean_dec_ref(v_x_763_);
v___x_775_ = lean_box(0);
return v___x_775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse_default___redArg(lean_object* v_inst_776_){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedRequestID_default));
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v_inst_776_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse_default(lean_object* v_00_u03b1_779_, lean_object* v_inst_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_Lean_JsonRpc_instInhabitedResponse_default___redArg(v_inst_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse___redArg(lean_object* v_inst_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_JsonRpc_instInhabitedResponse_default___redArg(v_inst_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponse(lean_object* v_a_784_, lean_object* v_inst_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = l_Lean_JsonRpc_instInhabitedResponse_default___redArg(v_inst_785_);
return v___x_786_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponse_beq___redArg(lean_object* v_inst_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
lean_object* v_id_790_; lean_object* v_result_791_; lean_object* v_id_792_; lean_object* v_result_793_; uint8_t v___x_794_; 
v_id_790_ = lean_ctor_get(v_x_788_, 0);
lean_inc(v_id_790_);
v_result_791_ = lean_ctor_get(v_x_788_, 1);
lean_inc(v_result_791_);
lean_dec_ref(v_x_788_);
v_id_792_ = lean_ctor_get(v_x_789_, 0);
lean_inc(v_id_792_);
v_result_793_ = lean_ctor_get(v_x_789_, 1);
lean_inc(v_result_793_);
lean_dec_ref(v_x_789_);
v___x_794_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_790_, v_id_792_);
lean_dec(v_id_792_);
lean_dec(v_id_790_);
if (v___x_794_ == 0)
{
lean_dec(v_result_793_);
lean_dec(v_result_791_);
lean_dec_ref(v_inst_787_);
return v___x_794_;
}
else
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_apply_2(v_inst_787_, v_result_791_, v_result_793_);
v___x_796_ = lean_unbox(v___x_795_);
return v___x_796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse_beq___redArg___boxed(lean_object* v_inst_797_, lean_object* v_x_798_, lean_object* v_x_799_){
_start:
{
uint8_t v_res_800_; lean_object* v_r_801_; 
v_res_800_ = l_Lean_JsonRpc_instBEqResponse_beq___redArg(v_inst_797_, v_x_798_, v_x_799_);
v_r_801_ = lean_box(v_res_800_);
return v_r_801_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponse_beq(lean_object* v_00_u03b1_802_, lean_object* v_inst_803_, lean_object* v_x_804_, lean_object* v_x_805_){
_start:
{
uint8_t v___x_806_; 
v___x_806_ = l_Lean_JsonRpc_instBEqResponse_beq___redArg(v_inst_803_, v_x_804_, v_x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse_beq___boxed(lean_object* v_00_u03b1_807_, lean_object* v_inst_808_, lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
uint8_t v_res_811_; lean_object* v_r_812_; 
v_res_811_ = l_Lean_JsonRpc_instBEqResponse_beq(v_00_u03b1_807_, v_inst_808_, v_x_809_, v_x_810_);
v_r_812_ = lean_box(v_res_811_);
return v_r_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse___redArg(lean_object* v_inst_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqResponse_beq___boxed), 4, 2);
lean_closure_set(v___x_814_, 0, lean_box(0));
lean_closure_set(v___x_814_, 1, v_inst_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponse(lean_object* v_00_u03b1_815_, lean_object* v_inst_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqResponse_beq___boxed), 4, 2);
lean_closure_set(v___x_817_, 0, lean_box(0));
lean_closure_set(v___x_817_, 1, v_inst_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg___lam__0(lean_object* v_inst_818_, lean_object* v_r_819_){
_start:
{
lean_object* v_id_820_; lean_object* v_result_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_829_; 
v_id_820_ = lean_ctor_get(v_r_819_, 0);
v_result_821_ = lean_ctor_get(v_r_819_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_r_819_);
if (v_isSharedCheck_829_ == 0)
{
v___x_823_ = v_r_819_;
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_result_821_);
lean_inc(v_id_820_);
lean_dec(v_r_819_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; lean_object* v___x_827_; 
v___x_825_ = lean_apply_1(v_inst_818_, v_result_821_);
if (v_isShared_824_ == 0)
{
lean_ctor_set_tag(v___x_823_, 2);
lean_ctor_set(v___x_823_, 1, v___x_825_);
v___x_827_ = v___x_823_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_id_820_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v___x_825_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg(lean_object* v_inst_830_){
_start:
{
lean_object* v___f_831_; 
v___f_831_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_831_, 0, v_inst_830_);
return v___f_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson(lean_object* v_00_u03b1_832_, lean_object* v_inst_833_){
_start:
{
lean_object* v___f_834_; 
v___f_834_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutResponseMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_834_, 0, v_inst_833_);
return v___f_834_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Response_ofMessage_x3f(lean_object* v_x_835_){
_start:
{
if (lean_ptr_tag(v_x_835_) == 2)
{
lean_object* v_id_836_; lean_object* v_result_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_845_; 
v_id_836_ = lean_ctor_get(v_x_835_, 0);
v_result_837_ = lean_ctor_get(v_x_835_, 1);
v_isSharedCheck_845_ = !lean_is_exclusive(v_x_835_);
if (v_isSharedCheck_845_ == 0)
{
v___x_839_ = v_x_835_;
v_isShared_840_ = v_isSharedCheck_845_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_result_837_);
lean_inc(v_id_836_);
lean_dec(v_x_835_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_845_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_842_; 
if (v_isShared_840_ == 0)
{
lean_ctor_set_tag(v___x_839_, 0);
v___x_842_ = v___x_839_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v_id_836_);
lean_ctor_set(v_reuseFailAlloc_844_, 1, v_result_837_);
v___x_842_ = v_reuseFailAlloc_844_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
lean_object* v___x_843_; 
v___x_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
return v___x_843_;
}
}
}
else
{
lean_object* v___x_846_; 
lean_dec_ref(v_x_835_);
v___x_846_ = lean_box(0);
return v___x_846_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___redArg(){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___closed__0));
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default___redArg___boxed(lean_object* v___dummy_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_Lean_JsonRpc_instInhabitedResponseError_default___redArg();
return v_res_855_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0(void){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l_Lean_JsonRpc_instInhabitedResponseError_default___redArg();
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError_default(lean_object* v_00_u03b1_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = lean_obj_once(&l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0, &l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0_once, _init_l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError___redArg(){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = lean_obj_once(&l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0, &l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0_once, _init_l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError___redArg___boxed(lean_object* v___dummy_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l_Lean_JsonRpc_instInhabitedResponseError___redArg();
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instInhabitedResponseError(lean_object* v_a_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = lean_obj_once(&l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0, &l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0_once, _init_l_Lean_JsonRpc_instInhabitedResponseError_default___closed__0);
return v___x_864_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponseError_beq___redArg(lean_object* v_inst_865_, lean_object* v_x_866_, lean_object* v_x_867_){
_start:
{
lean_object* v_id_868_; uint8_t v_code_869_; lean_object* v_message_870_; lean_object* v_data_x3f_871_; lean_object* v_id_872_; uint8_t v_code_873_; lean_object* v_message_874_; lean_object* v_data_x3f_875_; uint8_t v___x_876_; 
v_id_868_ = lean_ctor_get(v_x_866_, 0);
lean_inc(v_id_868_);
v_code_869_ = lean_ctor_get_uint8(v_x_866_, sizeof(void*)*3);
v_message_870_ = lean_ctor_get(v_x_866_, 1);
lean_inc_ref(v_message_870_);
v_data_x3f_871_ = lean_ctor_get(v_x_866_, 2);
lean_inc(v_data_x3f_871_);
lean_dec_ref(v_x_866_);
v_id_872_ = lean_ctor_get(v_x_867_, 0);
lean_inc(v_id_872_);
v_code_873_ = lean_ctor_get_uint8(v_x_867_, sizeof(void*)*3);
v_message_874_ = lean_ctor_get(v_x_867_, 1);
lean_inc_ref(v_message_874_);
v_data_x3f_875_ = lean_ctor_get(v_x_867_, 2);
lean_inc(v_data_x3f_875_);
lean_dec_ref(v_x_867_);
v___x_876_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_868_, v_id_872_);
lean_dec(v_id_872_);
lean_dec(v_id_868_);
if (v___x_876_ == 0)
{
lean_dec(v_data_x3f_875_);
lean_dec_ref(v_message_874_);
lean_dec(v_data_x3f_871_);
lean_dec_ref(v_message_870_);
lean_dec_ref(v_inst_865_);
return v___x_876_;
}
else
{
uint8_t v___x_877_; 
v___x_877_ = l_Lean_JsonRpc_instBEqErrorCode_beq(v_code_869_, v_code_873_);
if (v___x_877_ == 0)
{
lean_dec(v_data_x3f_875_);
lean_dec_ref(v_message_874_);
lean_dec(v_data_x3f_871_);
lean_dec_ref(v_message_870_);
lean_dec_ref(v_inst_865_);
return v___x_877_;
}
else
{
uint8_t v___x_878_; 
v___x_878_ = lean_string_dec_eq(v_message_870_, v_message_874_);
lean_dec_ref(v_message_874_);
lean_dec_ref(v_message_870_);
if (v___x_878_ == 0)
{
lean_dec(v_data_x3f_875_);
lean_dec(v_data_x3f_871_);
lean_dec_ref(v_inst_865_);
return v___x_878_;
}
else
{
uint8_t v___x_879_; 
v___x_879_ = l_instBEqOption_beq___redArg(v_inst_865_, v_data_x3f_871_, v_data_x3f_875_);
return v___x_879_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError_beq___redArg___boxed(lean_object* v_inst_880_, lean_object* v_x_881_, lean_object* v_x_882_){
_start:
{
uint8_t v_res_883_; lean_object* v_r_884_; 
v_res_883_ = l_Lean_JsonRpc_instBEqResponseError_beq___redArg(v_inst_880_, v_x_881_, v_x_882_);
v_r_884_ = lean_box(v_res_883_);
return v_r_884_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instBEqResponseError_beq(lean_object* v_00_u03b1_885_, lean_object* v_inst_886_, lean_object* v_x_887_, lean_object* v_x_888_){
_start:
{
uint8_t v___x_889_; 
v___x_889_ = l_Lean_JsonRpc_instBEqResponseError_beq___redArg(v_inst_886_, v_x_887_, v_x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError_beq___boxed(lean_object* v_00_u03b1_890_, lean_object* v_inst_891_, lean_object* v_x_892_, lean_object* v_x_893_){
_start:
{
uint8_t v_res_894_; lean_object* v_r_895_; 
v_res_894_ = l_Lean_JsonRpc_instBEqResponseError_beq(v_00_u03b1_890_, v_inst_891_, v_x_892_, v_x_893_);
v_r_895_ = lean_box(v_res_894_);
return v_r_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError___redArg(lean_object* v_inst_896_){
_start:
{
lean_object* v___x_897_; 
v___x_897_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqResponseError_beq___boxed), 4, 2);
lean_closure_set(v___x_897_, 0, lean_box(0));
lean_closure_set(v___x_897_, 1, v_inst_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instBEqResponseError(lean_object* v_00_u03b1_898_, lean_object* v_inst_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instBEqResponseError_beq___boxed), 4, 2);
lean_closure_set(v___x_900_, 0, lean_box(0));
lean_closure_set(v___x_900_, 1, v_inst_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg___lam__0(lean_object* v_inst_901_, lean_object* v_r_902_){
_start:
{
lean_object* v_data_x3f_903_; 
v_data_x3f_903_ = lean_ctor_get(v_r_902_, 2);
lean_inc(v_data_x3f_903_);
if (!lean_is_scalar(v_data_x3f_903_))
{
lean_object* v_id_916_; uint8_t v_code_917_; lean_object* v_message_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_934_; 
v_id_916_ = lean_ctor_get(v_r_902_, 0);
v_code_917_ = lean_ctor_get_uint8(v_r_902_, sizeof(void*)*3);
v_message_918_ = lean_ctor_get(v_r_902_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v_r_902_);
if (v_isSharedCheck_934_ == 0)
{
lean_object* v_unused_935_; 
v_unused_935_ = lean_ctor_get(v_r_902_, 2);
lean_dec(v_unused_935_);
v___x_920_ = v_r_902_;
v_isShared_921_ = v_isSharedCheck_934_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_message_918_);
lean_inc(v_id_916_);
lean_dec(v_r_902_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_934_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v_val_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_933_; 
v_val_922_ = lean_ctor_get(v_data_x3f_903_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v_data_x3f_903_);
if (v_isSharedCheck_933_ == 0)
{
v___x_924_ = v_data_x3f_903_;
v_isShared_925_ = v_isSharedCheck_933_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_val_922_);
lean_dec(v_data_x3f_903_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_933_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_apply_1(v_inst_901_, v_val_922_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 0, v___x_926_);
v___x_928_ = v___x_924_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_926_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_921_ == 0)
{
lean_ctor_set_tag(v___x_920_, 3);
lean_ctor_set(v___x_920_, 2, v___x_928_);
v___x_930_ = v___x_920_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_id_916_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_message_918_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v___x_928_);
lean_ctor_set_uint8(v_reuseFailAlloc_931_, sizeof(void*)*3, v_code_917_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
}
else
{
lean_object* v_id_904_; uint8_t v_code_905_; lean_object* v_message_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_914_; 
lean_dec_ref(v_inst_901_);
v_id_904_ = lean_ctor_get(v_r_902_, 0);
v_code_905_ = lean_ctor_get_uint8(v_r_902_, sizeof(void*)*3);
v_message_906_ = lean_ctor_get(v_r_902_, 1);
v_isSharedCheck_914_ = !lean_is_exclusive(v_r_902_);
if (v_isSharedCheck_914_ == 0)
{
lean_object* v_unused_915_; 
v_unused_915_ = lean_ctor_get(v_r_902_, 2);
lean_dec(v_unused_915_);
v___x_908_ = v_r_902_;
v_isShared_909_ = v_isSharedCheck_914_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_message_906_);
lean_inc(v_id_904_);
lean_dec(v_r_902_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_914_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_910_; lean_object* v___x_912_; 
v___x_910_ = lean_box(0);
if (v_isShared_909_ == 0)
{
lean_ctor_set_tag(v___x_908_, 3);
lean_ctor_set(v___x_908_, 2, v___x_910_);
v___x_912_ = v___x_908_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_id_904_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_message_906_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v___x_910_);
lean_ctor_set_uint8(v_reuseFailAlloc_913_, sizeof(void*)*3, v_code_905_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg(lean_object* v_inst_936_){
_start:
{
lean_object* v___f_937_; 
v___f_937_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_937_, 0, v_inst_936_);
return v___f_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson(lean_object* v_00_u03b1_938_, lean_object* v_inst_939_){
_start:
{
lean_object* v___f_940_; 
v___f_940_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instCoeOutResponseErrorMessageOfToJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_940_, 0, v_inst_939_);
return v___f_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___lam__0(lean_object* v_r_941_){
_start:
{
lean_object* v_id_942_; uint8_t v_code_943_; lean_object* v_message_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_952_; 
v_id_942_ = lean_ctor_get(v_r_941_, 0);
v_code_943_ = lean_ctor_get_uint8(v_r_941_, sizeof(void*)*3);
v_message_944_ = lean_ctor_get(v_r_941_, 1);
v_isSharedCheck_952_ = !lean_is_exclusive(v_r_941_);
if (v_isSharedCheck_952_ == 0)
{
lean_object* v_unused_953_; 
v_unused_953_ = lean_ctor_get(v_r_941_, 2);
lean_dec(v_unused_953_);
v___x_946_ = v_r_941_;
v_isShared_947_ = v_isSharedCheck_952_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_message_944_);
lean_inc(v_id_942_);
lean_dec(v_r_941_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_952_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_950_; 
v___x_948_ = lean_box(0);
if (v_isShared_947_ == 0)
{
lean_ctor_set_tag(v___x_946_, 3);
lean_ctor_set(v___x_946_, 2, v___x_948_);
v___x_950_ = v___x_946_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_id_942_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v_message_944_);
lean_ctor_set(v_reuseFailAlloc_951_, 2, v___x_948_);
lean_ctor_set_uint8(v_reuseFailAlloc_951_, sizeof(void*)*3, v_code_943_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_ResponseError_ofMessage_x3f(lean_object* v_x_956_){
_start:
{
if (lean_ptr_tag(v_x_956_) == 3)
{
lean_object* v_id_957_; uint8_t v_code_958_; lean_object* v_message_959_; lean_object* v_data_x3f_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
v_id_957_ = lean_ctor_get(v_x_956_, 0);
v_code_958_ = lean_ctor_get_uint8(v_x_956_, sizeof(void*)*3);
v_message_959_ = lean_ctor_get(v_x_956_, 1);
v_data_x3f_960_ = lean_ctor_get(v_x_956_, 2);
v_isSharedCheck_968_ = !lean_is_exclusive(v_x_956_);
if (v_isSharedCheck_968_ == 0)
{
v___x_962_ = v_x_956_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_data_x3f_960_);
lean_inc(v_message_959_);
lean_inc(v_id_957_);
lean_dec(v_x_956_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_id_957_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_message_959_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_data_x3f_960_);
lean_ctor_set_uint8(v_reuseFailAlloc_967_, sizeof(void*)*3, v_code_958_);
v___x_965_ = v_reuseFailAlloc_967_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_966_; 
v___x_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
return v___x_966_;
}
}
}
else
{
lean_object* v___x_969_; 
lean_dec_ref(v_x_956_);
v___x_969_ = lean_box(0);
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeStringRequestID___lam__0(lean_object* v_s_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_971_, 0, v_s_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instCoeJsonNumberRequestID___lam__0(lean_object* v_n_974_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_975_, 0, v_n_974_);
return v___x_975_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_RequestID_lt(lean_object* v_x_978_, lean_object* v_x_979_){
_start:
{
switch(lean_obj_tag(v_x_978_))
{
case 0:
{
if (lean_obj_tag(v_x_979_) == 0)
{
lean_object* v_s_980_; lean_object* v_s_981_; uint8_t v___x_982_; 
v_s_980_ = lean_ctor_get(v_x_978_, 0);
lean_inc_ref(v_s_980_);
lean_dec_ref_known(v_x_978_, 1);
v_s_981_ = lean_ctor_get(v_x_979_, 0);
lean_inc_ref(v_s_981_);
lean_dec_ref_known(v_x_979_, 1);
v___x_982_ = lean_string_dec_lt(v_s_980_, v_s_981_);
lean_dec_ref(v_s_981_);
lean_dec_ref(v_s_980_);
return v___x_982_;
}
else
{
uint8_t v___x_983_; 
lean_dec_ref_known(v_x_978_, 1);
lean_dec(v_x_979_);
v___x_983_ = 0;
return v___x_983_;
}
}
case 1:
{
switch(lean_obj_tag(v_x_979_))
{
case 1:
{
lean_object* v_n_984_; lean_object* v_n_985_; uint8_t v___x_986_; 
v_n_984_ = lean_ctor_get(v_x_978_, 0);
lean_inc_ref(v_n_984_);
lean_dec_ref_known(v_x_978_, 1);
v_n_985_ = lean_ctor_get(v_x_979_, 0);
lean_inc_ref(v_n_985_);
lean_dec_ref_known(v_x_979_, 1);
v___x_986_ = l_Lean_JsonNumber_lt(v_n_984_, v_n_985_);
return v___x_986_;
}
case 0:
{
uint8_t v___x_987_; 
lean_dec_ref_known(v_x_979_, 1);
lean_dec_ref_known(v_x_978_, 1);
v___x_987_ = 1;
return v___x_987_;
}
default: 
{
uint8_t v___x_988_; 
lean_dec_ref_known(v_x_978_, 1);
lean_dec(v_x_979_);
v___x_988_ = 0;
return v___x_988_;
}
}
}
case 2:
{
switch(lean_obj_tag(v_x_979_))
{
case 1:
{
uint8_t v___x_989_; 
lean_dec_ref_known(v_x_979_, 1);
v___x_989_ = 1;
return v___x_989_;
}
case 0:
{
uint8_t v___x_990_; 
lean_dec_ref_known(v_x_979_, 1);
v___x_990_ = 1;
return v___x_990_;
}
default: 
{
uint8_t v___x_991_; 
lean_dec(v_x_979_);
v___x_991_ = 0;
return v___x_991_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_RequestID_lt___boxed(lean_object* v_x_992_, lean_object* v_x_993_){
_start:
{
uint8_t v_res_994_; lean_object* v_r_995_; 
v_res_994_ = l_Lean_JsonRpc_RequestID_lt(v_x_992_, v_x_993_);
v_r_995_ = lean_box(v_res_994_);
return v_r_995_;
}
}
static lean_object* _init_l_Lean_JsonRpc_RequestID_ltProp(void){
_start:
{
lean_object* v___x_996_; 
v___x_996_ = lean_box(0);
return v___x_996_;
}
}
static lean_object* _init_l_Lean_JsonRpc_instLTRequestID(void){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = lean_box(0);
return v___x_997_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_instDecidableLtRequestID(lean_object* v_a_998_, lean_object* v_b_999_){
_start:
{
uint8_t v___x_1000_; 
v___x_1000_ = l_Lean_JsonRpc_RequestID_lt(v_a_998_, v_b_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instDecidableLtRequestID___boxed(lean_object* v_a_1001_, lean_object* v_b_1002_){
_start:
{
uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_res_1003_ = l_Lean_JsonRpc_instDecidableLtRequestID(v_a_1001_, v_b_1002_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonRequestID___lam__0(lean_object* v_j_1008_){
_start:
{
switch(lean_obj_tag(v_j_1008_))
{
case 3:
{
lean_object* v_s_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1017_; 
v_s_1009_ = lean_ctor_get(v_j_1008_, 0);
v_isSharedCheck_1017_ = !lean_is_exclusive(v_j_1008_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_1011_ = v_j_1008_;
v_isShared_1012_ = v_isSharedCheck_1017_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_s_1009_);
lean_dec(v_j_1008_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1017_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v___x_1014_; 
if (v_isShared_1012_ == 0)
{
lean_ctor_set_tag(v___x_1011_, 0);
v___x_1014_ = v___x_1011_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_s_1009_);
v___x_1014_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
uint8_t v_tag_1015_; 
v_tag_1015_ = 1;
struct lean_results_1 _res = {v___x_1014_, v_tag_1015_};
return _res;
}
}
}
case 2:
{
lean_object* v_n_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1026_; 
v_n_1018_ = lean_ctor_get(v_j_1008_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_j_1008_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1020_ = v_j_1008_;
v_isShared_1021_ = v_isSharedCheck_1026_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_n_1018_);
lean_dec(v_j_1008_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1026_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1023_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set_tag(v___x_1020_, 1);
v___x_1023_ = v___x_1020_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_n_1018_);
v___x_1023_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
uint8_t v_tag_1024_; 
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___x_1023_, v_tag_1024_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1027_; 
lean_dec(v_j_1008_);
v___x_1027_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1027_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1027_);
lean_dec_ref(v___x_1027_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonRequestID___lam__0___boxed(lean_object* v_j_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonRequestID___lam__0(v_j_1028_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonRequestID___lam__0(lean_object* v_rid_1032_){
_start:
{
switch(lean_obj_tag(v_rid_1032_))
{
case 0:
{
lean_object* v_s_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1040_; 
v_s_1033_ = lean_ctor_get(v_rid_1032_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_rid_1032_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1035_ = v_rid_1032_;
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_s_1033_);
lean_dec(v_rid_1032_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
lean_ctor_set_tag(v___x_1035_, 3);
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_s_1033_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
case 1:
{
lean_object* v_n_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1048_; 
v_n_1041_ = lean_ctor_get(v_rid_1032_, 0);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_rid_1032_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1043_ = v_rid_1032_;
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_n_1041_);
lean_dec(v_rid_1032_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1046_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set_tag(v___x_1043_, 2);
v___x_1046_ = v___x_1043_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_n_1041_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
}
case 2:
{
lean_object* v___x_1049_; 
v___x_1049_ = lean_box(0);
return v___x_1049_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessage___lam__0(lean_object* v___x_1067_, lean_object* v___x_1068_, lean_object* v_m_1069_){
_start:
{
lean_object* v___x_1070_; lean_object* v___y_1072_; 
v___x_1070_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3));
switch(lean_ptr_tag(v_m_1069_))
{
case 0:
{
lean_object* v_id_1075_; lean_object* v_method_1076_; lean_object* v_params_x3f_1077_; lean_object* v___x_1078_; lean_object* v___y_1080_; 
lean_dec_ref(v___x_1068_);
v_id_1075_ = lean_ctor_get(v_m_1069_, 0);
lean_inc(v_id_1075_);
v_method_1076_ = lean_ctor_get(v_m_1069_, 1);
lean_inc_ref(v_method_1076_);
v_params_x3f_1077_ = lean_ctor_get(v_m_1069_, 2);
lean_inc(v_params_x3f_1077_);
lean_dec_ref_known(v_m_1069_, 3);
v___x_1078_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_1075_))
{
case 0:
{
lean_object* v_s_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1098_; 
v_s_1091_ = lean_ctor_get(v_id_1075_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v_id_1075_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1093_ = v_id_1075_;
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_s_1091_);
lean_dec(v_id_1075_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1096_; 
if (v_isShared_1094_ == 0)
{
lean_ctor_set_tag(v___x_1093_, 3);
v___x_1096_ = v___x_1093_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_s_1091_);
v___x_1096_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
v___y_1080_ = v___x_1096_;
goto v___jp_1079_;
}
}
}
case 1:
{
lean_object* v_n_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
v_n_1099_ = lean_ctor_get(v_id_1075_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v_id_1075_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1101_ = v_id_1075_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_n_1099_);
lean_dec(v_id_1075_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
lean_ctor_set_tag(v___x_1101_, 2);
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_n_1099_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v___y_1080_ = v___x_1104_;
goto v___jp_1079_;
}
}
}
case 2:
{
lean_object* v___x_1107_; 
v___x_1107_ = lean_box(0);
v___y_1080_ = v___x_1107_;
goto v___jp_1079_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1079_:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1078_);
lean_ctor_set(v___x_1081_, 1, v___y_1080_);
v___x_1082_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_1083_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1083_, 0, v_method_1076_);
v___x_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1082_);
lean_ctor_set(v___x_1084_, 1, v___x_1083_);
v___x_1085_ = lean_box(0);
v___x_1086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1084_);
lean_ctor_set(v___x_1086_, 1, v___x_1085_);
v___x_1087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1081_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
v___x_1088_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_1089_ = l_Lean_Json_opt___redArg(v___x_1067_, v___x_1088_, v_params_x3f_1077_);
v___x_1090_ = l_List_appendTR___redArg(v___x_1087_, v___x_1089_);
v___y_1072_ = v___x_1090_;
goto v___jp_1071_;
}
}
case 1:
{
lean_object* v_method_1108_; lean_object* v_params_x3f_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1121_; 
lean_dec_ref(v___x_1068_);
v_method_1108_ = lean_ctor_get(v_m_1069_, 0);
v_params_x3f_1109_ = lean_ctor_get(v_m_1069_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_m_1069_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1111_ = v_m_1069_;
v_isShared_1112_ = v_isSharedCheck_1121_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_params_x3f_1109_);
lean_inc(v_method_1108_);
lean_dec(v_m_1069_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1121_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1116_; 
v___x_1113_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_1114_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1114_, 0, v_method_1108_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set_tag(v___x_1111_, 0);
lean_ctor_set(v___x_1111_, 1, v___x_1114_);
lean_ctor_set(v___x_1111_, 0, v___x_1113_);
v___x_1116_ = v___x_1111_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___x_1114_);
v___x_1116_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1117_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_1118_ = l_Lean_Json_opt___redArg(v___x_1067_, v___x_1117_, v_params_x3f_1109_);
v___x_1119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1116_);
lean_ctor_set(v___x_1119_, 1, v___x_1118_);
v___y_1072_ = v___x_1119_;
goto v___jp_1071_;
}
}
}
case 2:
{
lean_object* v_id_1122_; lean_object* v_result_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1155_; 
lean_dec_ref(v___x_1068_);
lean_dec_ref(v___x_1067_);
v_id_1122_ = lean_ctor_get(v_m_1069_, 0);
v_result_1123_ = lean_ctor_get(v_m_1069_, 1);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_m_1069_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1125_ = v_m_1069_;
v_isShared_1126_ = v_isSharedCheck_1155_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_result_1123_);
lean_inc(v_id_1122_);
lean_dec(v_m_1069_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1155_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1127_; lean_object* v___y_1129_; 
v___x_1127_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_1122_))
{
case 0:
{
lean_object* v_s_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1145_; 
v_s_1138_ = lean_ctor_get(v_id_1122_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v_id_1122_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1140_ = v_id_1122_;
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_s_1138_);
lean_dec(v_id_1122_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1143_; 
if (v_isShared_1141_ == 0)
{
lean_ctor_set_tag(v___x_1140_, 3);
v___x_1143_ = v___x_1140_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_s_1138_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
v___y_1129_ = v___x_1143_;
goto v___jp_1128_;
}
}
}
case 1:
{
lean_object* v_n_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
v_n_1146_ = lean_ctor_get(v_id_1122_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_id_1122_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v_id_1122_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_n_1146_);
lean_dec(v_id_1122_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
lean_ctor_set_tag(v___x_1148_, 2);
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_n_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
v___y_1129_ = v___x_1151_;
goto v___jp_1128_;
}
}
}
case 2:
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_box(0);
v___y_1129_ = v___x_1154_;
goto v___jp_1128_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1128_:
{
lean_object* v___x_1131_; 
if (v_isShared_1126_ == 0)
{
lean_ctor_set_tag(v___x_1125_, 0);
lean_ctor_set(v___x_1125_, 1, v___y_1129_);
lean_ctor_set(v___x_1125_, 0, v___x_1127_);
v___x_1131_ = v___x_1125_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v___y_1129_);
v___x_1131_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1132_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
lean_ctor_set(v___x_1133_, 1, v_result_1123_);
v___x_1134_ = lean_box(0);
v___x_1135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1133_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
v___x_1136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1131_);
lean_ctor_set(v___x_1136_, 1, v___x_1135_);
v___y_1072_ = v___x_1136_;
goto v___jp_1071_;
}
}
}
}
case 3:
{
lean_object* v_id_1156_; uint8_t v_code_1157_; lean_object* v_message_1158_; lean_object* v_data_x3f_1159_; lean_object* v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___x_1179_; lean_object* v___y_1181_; 
lean_dec_ref(v___x_1067_);
v_id_1156_ = lean_ctor_get(v_m_1069_, 0);
lean_inc(v_id_1156_);
v_code_1157_ = lean_ctor_get_uint8(v_m_1069_, sizeof(void*)*3);
v_message_1158_ = lean_ctor_get(v_m_1069_, 1);
lean_inc_ref(v_message_1158_);
v_data_x3f_1159_ = lean_ctor_get(v_m_1069_, 2);
lean_inc(v_data_x3f_1159_);
lean_dec_ref_known(v_m_1069_, 3);
v___x_1179_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_1156_))
{
case 0:
{
lean_object* v_s_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1204_; 
v_s_1197_ = lean_ctor_get(v_id_1156_, 0);
v_isSharedCheck_1204_ = !lean_is_exclusive(v_id_1156_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1199_ = v_id_1156_;
v_isShared_1200_ = v_isSharedCheck_1204_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_s_1197_);
lean_dec(v_id_1156_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1204_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1202_; 
if (v_isShared_1200_ == 0)
{
lean_ctor_set_tag(v___x_1199_, 3);
v___x_1202_ = v___x_1199_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v_s_1197_);
v___x_1202_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
v___y_1181_ = v___x_1202_;
goto v___jp_1180_;
}
}
}
case 1:
{
lean_object* v_n_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1212_; 
v_n_1205_ = lean_ctor_get(v_id_1156_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_id_1156_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1207_ = v_id_1156_;
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_n_1205_);
lean_dec(v_id_1156_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1210_; 
if (v_isShared_1208_ == 0)
{
lean_ctor_set_tag(v___x_1207_, 2);
v___x_1210_ = v___x_1207_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_n_1205_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
v___y_1181_ = v___x_1210_;
goto v___jp_1180_;
}
}
}
case 2:
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_box(0);
v___y_1181_ = v___x_1213_;
goto v___jp_1180_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1160_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
lean_inc(v___y_1164_);
lean_inc_ref(v___y_1163_);
v___x_1165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___y_1163_);
lean_ctor_set(v___x_1165_, 1, v___y_1164_);
v___x_1166_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
v___x_1167_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1167_, 0, v_message_1158_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
v___x_1169_ = lean_box(0);
v___x_1170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1168_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
v___x_1171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1165_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
v___x_1172_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
v___x_1173_ = l_Lean_Json_opt___redArg(v___x_1068_, v___x_1172_, v_data_x3f_1159_);
v___x_1174_ = l_List_appendTR___redArg(v___x_1171_, v___x_1173_);
v___x_1175_ = l_Lean_Json_mkObj(v___x_1174_);
lean_dec(v___x_1174_);
lean_inc_ref(v___y_1162_);
v___x_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___y_1162_);
lean_ctor_set(v___x_1176_, 1, v___x_1175_);
v___x_1177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
lean_ctor_set(v___x_1177_, 1, v___x_1169_);
v___x_1178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___y_1161_);
lean_ctor_set(v___x_1178_, 1, v___x_1177_);
v___y_1072_ = v___x_1178_;
goto v___jp_1071_;
}
v___jp_1180_:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1179_);
lean_ctor_set(v___x_1182_, 1, v___y_1181_);
v___x_1183_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_1184_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
switch(v_code_1157_)
{
case 0:
{
lean_object* v___x_1185_; 
v___x_1185_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1185_;
goto v___jp_1160_;
}
case 1:
{
lean_object* v___x_1186_; 
v___x_1186_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1186_;
goto v___jp_1160_;
}
case 2:
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1187_;
goto v___jp_1160_;
}
case 3:
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1188_;
goto v___jp_1160_;
}
case 4:
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1189_;
goto v___jp_1160_;
}
case 5:
{
lean_object* v___x_1190_; 
v___x_1190_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1190_;
goto v___jp_1160_;
}
case 6:
{
lean_object* v___x_1191_; 
v___x_1191_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1191_;
goto v___jp_1160_;
}
case 7:
{
lean_object* v___x_1192_; 
v___x_1192_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1192_;
goto v___jp_1160_;
}
case 8:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1193_;
goto v___jp_1160_;
}
case 9:
{
lean_object* v___x_1194_; 
v___x_1194_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1194_;
goto v___jp_1160_;
}
case 10:
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1195_;
goto v___jp_1160_;
}
case 11:
{
lean_object* v___x_1196_; 
v___x_1196_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
v___y_1161_ = v___x_1182_;
v___y_1162_ = v___x_1183_;
v___y_1163_ = v___x_1184_;
v___y_1164_ = v___x_1196_;
goto v___jp_1160_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1071_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1070_);
lean_ctor_set(v___x_1073_, 1, v___y_1072_);
v___x_1074_ = l_Lean_Json_mkObj(v___x_1073_);
lean_dec_ref_known(v___x_1073_, 2);
return v___x_1074_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessage___lam__0(lean_object* v___f_1223_, lean_object* v___f_1224_, lean_object* v___x_1225_, lean_object* v___x_1226_, lean_object* v_j_1227_){
_start:
{
uint8_t v___y_1231_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___x_1242_; lean_object* v___y_1243_; uint8_t v___y_1244_; 
v___x_1242_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1227_, v___x_1242_);
v___y_1243_ = _res.v0;
v___y_1244_ = _res.v1;
}
if (v___y_1244_ == 0)
{
uint8_t v_tag_1245_; 
lean_dec_ref(v___x_1226_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
lean_dec_ref(v___f_1223_);
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___y_1243_, v_tag_1245_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1243_) == 3)
{
lean_object* v_s_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1304_; 
v_s_1246_ = lean_ctor_get(v___y_1243_, 0);
v_isSharedCheck_1304_ = !lean_is_exclusive(v___y_1243_);
if (v_isSharedCheck_1304_ == 0)
{
v___x_1248_ = v___y_1243_;
v_isShared_1249_ = v_isSharedCheck_1304_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_s_1246_);
lean_dec(v___y_1243_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1304_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1250_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1));
v___x_1251_ = lean_string_dec_eq(v_s_1246_, v___x_1250_);
lean_dec_ref(v_s_1246_);
if (v___x_1251_ == 0)
{
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1226_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
lean_dec_ref(v___f_1223_);
goto v___jp_1228_;
}
else
{
lean_object* v___x_1252_; lean_object* v___y_1253_; uint8_t v___y_1254_; 
v___x_1252_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1227_, v___f_1223_, v___x_1252_);
v___y_1253_ = _res.v0;
v___y_1254_ = _res.v1;
}
if (v___y_1254_ == 0)
{
goto v___jp_1278_;
}
else
{
lean_object* v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
v___x_1292_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
lean_inc_ref(v___x_1225_);
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1227_, v___x_1225_, v___x_1292_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
lean_dec(v___y_1293_);
goto v___jp_1278_;
}
else
{
lean_object* v___y_1296_; lean_object* v___x_1299_; lean_object* v___y_1300_; uint8_t v___y_1301_; 
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
v___x_1299_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1227_, v___x_1226_, v___x_1299_);
v___y_1300_ = _res.v0;
v___y_1301_ = _res.v1;
}
if (v___y_1301_ == 0)
{
lean_object* v___x_1302_; 
lean_dec(v___y_1300_);
v___x_1302_ = lean_box(0);
v___y_1296_ = v___x_1302_;
goto v___jp_1295_;
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1303_, 0, v___y_1300_);
v___y_1296_ = v___x_1303_;
goto v___jp_1295_;
}
v___jp_1295_:
{
lean_object* v___x_1297_; uint8_t v_tag_1298_; 
v___x_1297_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1297_, 0, v___y_1253_);
lean_ctor_set(v___x_1297_, 1, v___y_1293_);
lean_ctor_set(v___x_1297_, 2, v___y_1296_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___x_1297_, v_tag_1298_};
return _res;
}
}
}
v___jp_1255_:
{
if (v___y_1254_ == 0)
{
uint8_t v_tag_1256_; 
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
v_tag_1256_ = 0;
struct lean_results_1 _res = {v___y_1253_, v_tag_1256_};
return _res;
}
else
{
lean_object* v___x_1257_; lean_object* v___y_1258_; uint8_t v___y_1259_; 
v___x_1257_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1227_, v___x_1257_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
uint8_t v_tag_1260_; 
lean_dec(v___y_1253_);
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___y_1258_, v_tag_1260_};
return _res;
}
else
{
lean_object* v___x_1261_; lean_object* v___y_1262_; uint8_t v___y_1263_; 
v___x_1261_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___y_1258_, v___f_1224_, v___x_1261_);
v___y_1262_ = _res.v0;
v___y_1263_ = _res.v1;
}
if (v___y_1263_ == 0)
{
uint8_t v_tag_1264_; 
lean_dec(v___y_1258_);
lean_dec(v___y_1253_);
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___y_1262_, v_tag_1264_};
return _res;
}
else
{
lean_object* v___x_1265_; lean_object* v___y_1266_; uint8_t v___y_1267_; 
v___x_1265_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___y_1258_, v___x_1225_, v___x_1265_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
if (v___y_1267_ == 0)
{
uint8_t v_tag_1268_; 
lean_dec(v___y_1262_);
lean_dec(v___y_1258_);
lean_dec(v___y_1253_);
lean_del_object(v___x_1248_);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v___y_1266_, v_tag_1268_};
return _res;
}
else
{
lean_object* v___x_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v___x_1269_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_1258_, v___x_1269_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
lean_dec(v___y_1258_);
if (v___y_1271_ == 0)
{
lean_object* v___x_1272_; uint8_t v___x_1273_; 
lean_dec(v___y_1270_);
lean_del_object(v___x_1248_);
v___x_1272_ = lean_box(0);
v___x_1273_ = lean_unbox(v___y_1262_);
lean_dec(v___y_1262_);
v___y_1231_ = v___x_1273_;
v___y_1232_ = v___y_1253_;
v___y_1233_ = v___y_1266_;
v___y_1234_ = v___x_1272_;
goto v___jp_1230_;
}
else
{
lean_object* v___x_1275_; 
if (v_isShared_1249_ == 0)
{
lean_ctor_set_tag(v___x_1248_, 1);
lean_ctor_set(v___x_1248_, 0, v___y_1270_);
v___x_1275_ = v___x_1248_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___y_1270_);
v___x_1275_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
uint8_t v___x_1276_; 
v___x_1276_ = lean_unbox(v___y_1262_);
lean_dec(v___y_1262_);
v___y_1231_ = v___x_1276_;
v___y_1232_ = v___y_1253_;
v___y_1233_ = v___y_1266_;
v___y_1234_ = v___x_1275_;
goto v___jp_1230_;
}
}
}
}
}
}
}
v___jp_1278_:
{
lean_object* v___x_1279_; lean_object* v___y_1280_; uint8_t v___y_1281_; 
v___x_1279_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
lean_inc_ref(v___x_1225_);
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1227_, v___x_1225_, v___x_1279_);
v___y_1280_ = _res.v0;
v___y_1281_ = _res.v1;
}
if (v___y_1281_ == 0)
{
lean_dec(v___y_1280_);
lean_dec_ref(v___x_1226_);
if (v___y_1254_ == 0)
{
goto v___jp_1255_;
}
else
{
lean_object* v___x_1282_; lean_object* v___y_1283_; uint8_t v___y_1284_; 
v___x_1282_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1227_, v___x_1282_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
if (v___y_1284_ == 0)
{
lean_dec(v___y_1283_);
goto v___jp_1255_;
}
else
{
lean_object* v___x_1285_; uint8_t v_tag_1286_; 
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
v___x_1285_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___y_1253_);
lean_ctor_set(v___x_1285_, 1, v___y_1283_);
v_tag_1286_ = 1;
struct lean_results_1 _res = {v___x_1285_, v_tag_1286_};
return _res;
}
}
}
else
{
lean_object* v___x_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
lean_dec(v___y_1253_);
lean_del_object(v___x_1248_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
v___x_1287_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1227_, v___x_1226_, v___x_1287_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
if (v___y_1289_ == 0)
{
lean_object* v___x_1290_; 
lean_dec(v___y_1288_);
v___x_1290_ = lean_box(0);
v___y_1238_ = v___y_1280_;
v___y_1239_ = v___x_1290_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1291_, 0, v___y_1288_);
v___y_1238_ = v___y_1280_;
v___y_1239_ = v___x_1291_;
goto v___jp_1237_;
}
}
}
}
}
}
else
{
lean_dec(v___y_1243_);
lean_dec_ref(v___x_1226_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___f_1224_);
lean_dec_ref(v___f_1223_);
goto v___jp_1228_;
}
}
v___jp_1228_:
{
lean_object* v___x_1229_; 
v___x_1229_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1229_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1229_);
lean_dec_ref(v___x_1229_);
return _res;
}
v___jp_1230_:
{
lean_object* v___x_1235_; uint8_t v_tag_1236_; 
v___x_1235_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_1235_, 0, v___y_1232_);
lean_ctor_set(v___x_1235_, 1, v___y_1233_);
lean_ctor_set(v___x_1235_, 2, v___y_1234_);
lean_ctor_set_uint8(v___x_1235_, sizeof(void*)*3, v___y_1231_);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___x_1235_, v_tag_1236_};
return _res;
}
v___jp_1237_:
{
lean_object* v___x_1240_; uint8_t v_tag_1241_; 
v___x_1240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___y_1238_);
lean_ctor_set(v___x_1240_, 1, v___y_1239_);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___x_1240_, v_tag_1241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessage___lam__0___boxed(lean_object* v___f_1305_, lean_object* v___f_1306_, lean_object* v___x_1307_, lean_object* v___x_1308_, lean_object* v_j_1309_){
_start:
{
lean_object* v_res_1310_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonMessage___lam__0(v___f_1305_, v___f_1306_, v___x_1307_, v___x_1308_, v_j_1309_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v_j_1309_);
return v_res_1310_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0(lean_object* v___x_1324_, lean_object* v_inst_1325_, lean_object* v_j_1326_){
_start:
{
lean_object* v_method_1330_; lean_object* v_params_x3f_1331_; lean_object* v___x_1341_; lean_object* v___y_1342_; uint8_t v___y_1343_; 
v___x_1341_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1326_, v___x_1341_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
uint8_t v_tag_1344_; 
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v___x_1324_);
v_tag_1344_ = 0;
struct lean_results_1 _res = {v___y_1342_, v_tag_1344_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1342_) == 3)
{
lean_object* v_s_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1389_; 
v_s_1345_ = lean_ctor_get(v___y_1342_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___y_1342_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1347_ = v___y_1342_;
v_isShared_1348_ = v_isSharedCheck_1389_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_s_1345_);
lean_dec(v___y_1342_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1389_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v___x_1349_; uint8_t v___x_1350_; 
v___x_1349_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1));
v___x_1350_ = lean_string_dec_eq(v_s_1345_, v___x_1349_);
lean_dec_ref(v_s_1345_);
if (v___x_1350_ == 0)
{
lean_del_object(v___x_1347_);
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v___x_1324_);
goto v___jp_1339_;
}
else
{
lean_object* v___f_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___f_1354_; lean_object* v___x_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; 
v___f_1351_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonRequestID___closed__0));
v___x_1352_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessage___closed__0));
v___x_1353_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessage___closed__1));
v___f_1354_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___closed__0));
v___x_1355_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1326_, v___f_1351_, v___x_1355_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
if (v___y_1357_ == 0)
{
goto v___jp_1372_;
}
else
{
lean_object* v___x_1386_; lean_object* v___y_1387_; uint8_t v___y_1388_; 
v___x_1386_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1326_, v___x_1352_, v___x_1386_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
lean_dec(v___y_1387_);
if (v___y_1388_ == 0)
{
goto v___jp_1372_;
}
else
{
lean_dec(v___y_1356_);
lean_del_object(v___x_1347_);
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v___x_1324_);
goto v___jp_1327_;
}
}
v___jp_1358_:
{
if (v___y_1357_ == 0)
{
uint8_t v_tag_1359_; 
v_tag_1359_ = 0;
struct lean_results_1 _res = {v___y_1356_, v_tag_1359_};
return _res;
}
else
{
lean_object* v___x_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
lean_dec(v___y_1356_);
v___x_1360_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1326_, v___x_1360_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
uint8_t v_tag_1363_; 
v_tag_1363_ = 0;
struct lean_results_1 _res = {v___y_1361_, v_tag_1363_};
return _res;
}
else
{
lean_object* v___x_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; 
v___x_1364_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___y_1361_, v___f_1354_, v___x_1364_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
uint8_t v_tag_1367_; 
lean_dec(v___y_1361_);
v_tag_1367_ = 0;
struct lean_results_1 _res = {v___y_1365_, v_tag_1367_};
return _res;
}
else
{
lean_object* v___x_1368_; lean_object* v___y_1369_; uint8_t v___y_1370_; 
lean_dec(v___y_1365_);
v___x_1368_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v___y_1361_, v___x_1352_, v___x_1368_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
lean_dec(v___y_1361_);
if (v___y_1370_ == 0)
{
uint8_t v_tag_1371_; 
v_tag_1371_ = 0;
struct lean_results_1 _res = {v___y_1369_, v_tag_1371_};
return _res;
}
else
{
lean_dec(v___y_1369_);
goto v___jp_1327_;
}
}
}
}
}
v___jp_1372_:
{
lean_object* v___x_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; 
v___x_1373_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1326_, v___x_1352_, v___x_1373_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
lean_dec(v___y_1374_);
lean_del_object(v___x_1347_);
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v___x_1324_);
if (v___y_1357_ == 0)
{
goto v___jp_1358_;
}
else
{
lean_object* v___x_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; 
v___x_1376_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1326_, v___x_1376_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
lean_dec(v___y_1377_);
if (v___y_1378_ == 0)
{
goto v___jp_1358_;
}
else
{
lean_dec(v___y_1356_);
goto v___jp_1327_;
}
}
}
else
{
lean_object* v___x_1379_; lean_object* v___y_1380_; uint8_t v___y_1381_; 
lean_dec(v___y_1356_);
v___x_1379_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_1326_, v___x_1353_, v___x_1379_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___x_1382_; 
lean_dec(v___y_1380_);
lean_del_object(v___x_1347_);
v___x_1382_ = lean_box(0);
v_method_1330_ = v___y_1374_;
v_params_x3f_1331_ = v___x_1382_;
goto v___jp_1329_;
}
else
{
lean_object* v___x_1384_; 
if (v_isShared_1348_ == 0)
{
lean_ctor_set_tag(v___x_1347_, 1);
lean_ctor_set(v___x_1347_, 0, v___y_1380_);
v___x_1384_ = v___x_1347_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___y_1380_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
v_method_1330_ = v___y_1374_;
v_params_x3f_1331_ = v___x_1384_;
goto v___jp_1329_;
}
}
}
}
}
}
}
else
{
lean_dec(v___y_1342_);
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v___x_1324_);
goto v___jp_1339_;
}
}
v___jp_1327_:
{
lean_object* v___x_1328_; 
v___x_1328_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1328_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1328_);
lean_dec_ref(v___x_1328_);
return _res;
}
v___jp_1329_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = l_Lean_Option_toJson___redArg(v___x_1324_, v_params_x3f_1331_);
v___x_1333_ = lean_apply_1(v_inst_1325_, v___x_1332_);
if (lean_ptr_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; uint8_t v_tag_1335_; 
lean_dec_ref(v_method_1330_);
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1334_);
lean_dec_ref_known(v___x_1333_, 1);
v_tag_1335_ = 0;
struct lean_results_1 _res = {v_a_1334_, v_tag_1335_};
return _res;
}
else
{
lean_object* v_a_1336_; lean_object* v___x_1337_; uint8_t v_tag_1338_; 
v_a_1336_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1336_);
lean_dec_ref_known(v___x_1333_, 1);
v___x_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1337_, 0, v_method_1330_);
lean_ctor_set(v___x_1337_, 1, v_a_1336_);
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___x_1337_, v_tag_1338_};
return _res;
}
}
v___jp_1339_:
{
lean_object* v___x_1340_; 
v___x_1340_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1340_);
lean_dec_ref(v___x_1340_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___boxed(lean_object* v___x_1390_, lean_object* v_inst_1391_, lean_object* v_j_1392_){
_start:
{
lean_object* v_res_1393_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0(v___x_1390_, v_inst_1391_, v_j_1392_);
v_res_1393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1393_, 0, _res.v0);
}
lean_dec(v_j_1392_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification___redArg(lean_object* v_inst_1394_){
_start:
{
lean_object* v___x_1395_; lean_object* v___f_1396_; 
v___x_1395_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__0));
v___f_1396_ = lean_alloc_closure((void*)(l_Lean_JsonRpc_instFromJsonNotification___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1396_, 0, v___x_1395_);
lean_closure_set(v___f_1396_, 1, v_inst_1394_);
return v___f_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonNotification(lean_object* v_00_u03b1_1397_, lean_object* v_inst_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_Lean_JsonRpc_instFromJsonNotification___redArg(v_inst_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorIdx___impl(lean_object* v_x_1400_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_obj_tag_nat(v_x_1400_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorIdx___impl___boxed(lean_object* v_x_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_Lean_JsonRpc_MessageMetaData_ctorIdx___impl(v_x_1402_);
lean_dec_ref(v_x_1402_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(lean_object* v_t_1404_, lean_object* v_k_1405_){
_start:
{
switch(lean_ptr_tag(v_t_1404_))
{
case 0:
{
lean_object* v_id_1406_; lean_object* v_method_1407_; lean_object* v___x_1408_; 
v_id_1406_ = lean_ctor_get(v_t_1404_, 0);
lean_inc(v_id_1406_);
v_method_1407_ = lean_ctor_get(v_t_1404_, 1);
lean_inc_ref(v_method_1407_);
lean_dec_ref_known(v_t_1404_, 2);
v___x_1408_ = lean_apply_2(v_k_1405_, v_id_1406_, v_method_1407_);
return v___x_1408_;
}
case 1:
{
lean_object* v_method_1409_; lean_object* v___x_1410_; 
v_method_1409_ = lean_ctor_get(v_t_1404_, 0);
lean_inc_ref(v_method_1409_);
lean_dec_ref_known(v_t_1404_, 1);
v___x_1410_ = lean_apply_1(v_k_1405_, v_method_1409_);
return v___x_1410_;
}
case 2:
{
lean_object* v_id_1411_; lean_object* v___x_1412_; 
v_id_1411_ = lean_ctor_get(v_t_1404_, 0);
lean_inc(v_id_1411_);
lean_dec_ref_known(v_t_1404_, 1);
v___x_1412_ = lean_apply_1(v_k_1405_, v_id_1411_);
return v___x_1412_;
}
case 3:
{
lean_object* v_id_1413_; uint8_t v_code_1414_; lean_object* v_message_1415_; lean_object* v_data_x3f_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v_id_1413_ = lean_ctor_get(v_t_1404_, 0);
lean_inc(v_id_1413_);
v_code_1414_ = lean_ctor_get_uint8(v_t_1404_, sizeof(void*)*3);
v_message_1415_ = lean_ctor_get(v_t_1404_, 1);
lean_inc_ref(v_message_1415_);
v_data_x3f_1416_ = lean_ctor_get(v_t_1404_, 2);
lean_inc(v_data_x3f_1416_);
lean_dec_ref_known(v_t_1404_, 3);
v___x_1417_ = lean_box(v_code_1414_);
v___x_1418_ = lean_apply_4(v_k_1405_, v_id_1413_, v___x_1417_, v_message_1415_, v_data_x3f_1416_);
return v___x_1418_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim(lean_object* v_motive_1419_, lean_object* v_ctorIdx_1420_, lean_object* v_t_1421_, lean_object* v_h_1422_, lean_object* v_k_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1421_, v_k_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_ctorElim___boxed(lean_object* v_motive_1425_, lean_object* v_ctorIdx_1426_, lean_object* v_t_1427_, lean_object* v_h_1428_, lean_object* v_k_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Lean_JsonRpc_MessageMetaData_ctorElim(v_motive_1425_, v_ctorIdx_1426_, v_t_1427_, v_h_1428_, v_k_1429_);
lean_dec(v_ctorIdx_1426_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_request_elim___redArg(lean_object* v_t_1431_, lean_object* v_request_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1431_, v_request_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_request_elim(lean_object* v_motive_1434_, lean_object* v_t_1435_, lean_object* v_h_1436_, lean_object* v_request_1437_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1435_, v_request_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_notification_elim___redArg(lean_object* v_t_1439_, lean_object* v_notification_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1439_, v_notification_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_notification_elim(lean_object* v_motive_1442_, lean_object* v_t_1443_, lean_object* v_h_1444_, lean_object* v_notification_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1443_, v_notification_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_response_elim___redArg(lean_object* v_t_1447_, lean_object* v_response_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1447_, v_response_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_response_elim(lean_object* v_motive_1450_, lean_object* v_t_1451_, lean_object* v_h_1452_, lean_object* v_response_1453_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1451_, v_response_1453_);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_responseError_elim___redArg(lean_object* v_t_1455_, lean_object* v_responseError_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1455_, v_responseError_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_responseError_elim(lean_object* v_motive_1458_, lean_object* v_t_1459_, lean_object* v_h_1460_, lean_object* v_responseError_1461_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_JsonRpc_MessageMetaData_ctorElim___redArg(v_t_1459_, v_responseError_1461_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_Message_metaData(lean_object* v_x_1468_){
_start:
{
switch(lean_ptr_tag(v_x_1468_))
{
case 0:
{
lean_object* v_id_1469_; lean_object* v_method_1470_; lean_object* v___x_1471_; 
v_id_1469_ = lean_ctor_get(v_x_1468_, 0);
lean_inc(v_id_1469_);
v_method_1470_ = lean_ctor_get(v_x_1468_, 1);
lean_inc_ref(v_method_1470_);
lean_dec_ref_known(v_x_1468_, 3);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v_id_1469_);
lean_ctor_set(v___x_1471_, 1, v_method_1470_);
return v___x_1471_;
}
case 1:
{
lean_object* v_method_1472_; lean_object* v___x_1473_; 
v_method_1472_ = lean_ctor_get(v_x_1468_, 0);
lean_inc_ref(v_method_1472_);
lean_dec_ref_known(v_x_1468_, 2);
v___x_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1473_, 0, v_method_1472_);
return v___x_1473_;
}
case 2:
{
lean_object* v_id_1474_; lean_object* v___x_1475_; 
v_id_1474_ = lean_ctor_get(v_x_1468_, 0);
lean_inc(v_id_1474_);
lean_dec_ref_known(v_x_1468_, 2);
v___x_1475_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1475_, 0, v_id_1474_);
return v___x_1475_;
}
case 3:
{
lean_object* v_id_1476_; uint8_t v_code_1477_; lean_object* v_message_1478_; lean_object* v_data_x3f_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
v_id_1476_ = lean_ctor_get(v_x_1468_, 0);
v_code_1477_ = lean_ctor_get_uint8(v_x_1468_, sizeof(void*)*3);
v_message_1478_ = lean_ctor_get(v_x_1468_, 1);
v_data_x3f_1479_ = lean_ctor_get(v_x_1468_, 2);
v_isSharedCheck_1486_ = !lean_is_exclusive(v_x_1468_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v_x_1468_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_data_x3f_1479_);
lean_inc(v_message_1478_);
lean_inc(v_id_1476_);
lean_dec(v_x_1468_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_id_1476_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_message_1478_);
lean_ctor_set(v_reuseFailAlloc_1485_, 2, v_data_x3f_1479_);
lean_ctor_set_uint8(v_reuseFailAlloc_1485_, sizeof(void*)*3, v_code_1477_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageMetaData_toMessage(lean_object* v_x_1487_){
_start:
{
switch(lean_ptr_tag(v_x_1487_))
{
case 0:
{
lean_object* v_id_1488_; lean_object* v_method_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v_id_1488_ = lean_ctor_get(v_x_1487_, 0);
lean_inc(v_id_1488_);
v_method_1489_ = lean_ctor_get(v_x_1487_, 1);
lean_inc_ref(v_method_1489_);
lean_dec_ref_known(v_x_1487_, 2);
v___x_1490_ = lean_box(0);
v___x_1491_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1491_, 0, v_id_1488_);
lean_ctor_set(v___x_1491_, 1, v_method_1489_);
lean_ctor_set(v___x_1491_, 2, v___x_1490_);
return v___x_1491_;
}
case 1:
{
lean_object* v_method_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v_method_1492_ = lean_ctor_get(v_x_1487_, 0);
lean_inc_ref(v_method_1492_);
lean_dec_ref_known(v_x_1487_, 1);
v___x_1493_ = lean_box(0);
v___x_1494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1494_, 0, v_method_1492_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
return v___x_1494_;
}
case 2:
{
lean_object* v_id_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v_id_1495_ = lean_ctor_get(v_x_1487_, 0);
lean_inc(v_id_1495_);
lean_dec_ref_known(v_x_1487_, 1);
v___x_1496_ = lean_box(0);
v___x_1497_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1497_, 0, v_id_1495_);
lean_ctor_set(v___x_1497_, 1, v___x_1496_);
return v___x_1497_;
}
case 3:
{
lean_object* v_id_1498_; uint8_t v_code_1499_; lean_object* v_message_1500_; lean_object* v_data_x3f_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1508_; 
v_id_1498_ = lean_ctor_get(v_x_1487_, 0);
v_code_1499_ = lean_ctor_get_uint8(v_x_1487_, sizeof(void*)*3);
v_message_1500_ = lean_ctor_get(v_x_1487_, 1);
v_data_x3f_1501_ = lean_ctor_get(v_x_1487_, 2);
v_isSharedCheck_1508_ = !lean_is_exclusive(v_x_1487_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1503_ = v_x_1487_;
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_data_x3f_1501_);
lean_inc(v_message_1500_);
lean_inc(v_id_1498_);
lean_dec(v_x_1487_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_id_1498_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v_message_1500_);
lean_ctor_set(v_reuseFailAlloc_1507_, 2, v_data_x3f_1501_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*3, v_code_1499_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(lean_object* v_a_1512_){
_start:
{
lean_object* v_fst_1513_; lean_object* v_snd_1514_; lean_object* v___x_1515_; uint8_t v_decide_1516_; 
v_fst_1513_ = lean_ctor_get(v_a_1512_, 0);
v_snd_1514_ = lean_ctor_get(v_a_1512_, 1);
v___x_1515_ = lean_string_utf8_byte_size(v_fst_1513_);
v_decide_1516_ = lean_nat_dec_eq(v_snd_1514_, v___x_1515_);
if (v_decide_1516_ == 0)
{
uint32_t v___x_1517_; uint32_t v___x_1518_; uint8_t v___x_1519_; 
v___x_1517_ = lean_string_utf8_get_fast(v_fst_1513_, v_snd_1514_);
v___x_1518_ = 34;
v___x_1519_ = lean_uint32_dec_eq(v___x_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = ((lean_object*)(l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr___closed__1));
v___x_1521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1521_, 0, v_a_1512_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
return v___x_1521_;
}
else
{
lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1538_; 
lean_inc(v_snd_1514_);
lean_inc(v_fst_1513_);
v_isSharedCheck_1538_ = !lean_is_exclusive(v_a_1512_);
if (v_isSharedCheck_1538_ == 0)
{
lean_object* v_unused_1539_; lean_object* v_unused_1540_; 
v_unused_1539_ = lean_ctor_get(v_a_1512_, 1);
lean_dec(v_unused_1539_);
v_unused_1540_ = lean_ctor_get(v_a_1512_, 0);
lean_dec(v_unused_1540_);
v___x_1523_ = v_a_1512_;
v_isShared_1524_ = v_isSharedCheck_1538_;
goto v_resetjp_1522_;
}
else
{
lean_dec(v_a_1512_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1538_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1525_; lean_object* v_stop_1526_; uint8_t v_decide_1527_; 
v___x_1525_ = lean_string_utf8_next_fast(v_fst_1513_, v_snd_1514_);
lean_dec(v_snd_1514_);
v_stop_1526_ = l___private_Lean_Data_Json_Parser_0__Lean_Json_Parser_strPrefixEnd(v_fst_1513_, v___x_1525_);
v_decide_1527_ = lean_nat_dec_eq(v_stop_1526_, v___x_1525_);
if (v_decide_1527_ == 0)
{
lean_object* v___x_1528_; lean_object* v___x_1530_; 
v___x_1528_ = lean_string_utf8_extract_fast(v_fst_1513_, v___x_1525_, v_stop_1526_);
if (v_isShared_1524_ == 0)
{
lean_ctor_set(v___x_1523_, 1, v_stop_1526_);
v___x_1530_ = v___x_1523_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_fst_1513_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v_stop_1526_);
v___x_1530_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_Json_Parser_strCore(v___x_1528_, v___x_1530_);
return v___x_1531_;
}
}
else
{
lean_object* v___x_1534_; 
lean_dec(v_stop_1526_);
if (v_isShared_1524_ == 0)
{
lean_ctor_set(v___x_1523_, 1, v___x_1525_);
v___x_1534_ = v___x_1523_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_fst_1513_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v___x_1525_);
v___x_1534_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = ((lean_object*)(l_Lean_JsonRpc_instInhabitedRequestID_default___closed__0));
v___x_1536_ = l_Lean_Json_Parser_strCore(v___x_1535_, v___x_1534_);
return v___x_1536_;
}
}
}
}
}
else
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1541_ = lean_box(0);
v___x_1542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1542_, 0, v_a_1512_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
return v___x_1542_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseRequestID(lean_object* v_a_1543_){
_start:
{
lean_object* v___x_1544_; 
lean_inc_ref(v_a_1543_);
v___x_1544_ = l_Lean_Json_Parser_num(v_a_1543_);
if (lean_ptr_tag(v___x_1544_) == 0)
{
lean_object* v_pos_1545_; lean_object* v_res_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1554_; 
lean_dec_ref(v_a_1543_);
v_pos_1545_ = lean_ctor_get(v___x_1544_, 0);
v_res_1546_ = lean_ctor_get(v___x_1544_, 1);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1548_ = v___x_1544_;
v_isShared_1549_ = v_isSharedCheck_1554_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_res_1546_);
lean_inc(v_pos_1545_);
lean_dec(v___x_1544_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1554_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1550_, 0, v_res_1546_);
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 1, v___x_1550_);
v___x_1552_ = v___x_1548_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_pos_1545_);
lean_ctor_set(v_reuseFailAlloc_1553_, 1, v___x_1550_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
else
{
lean_object* v_pos_1555_; lean_object* v_err_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1609_; 
v_pos_1555_ = lean_ctor_get(v___x_1544_, 0);
v_err_1556_ = lean_ctor_get(v___x_1544_, 1);
v_isSharedCheck_1609_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1558_ = v___x_1544_;
v_isShared_1559_ = v_isSharedCheck_1609_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_err_1556_);
lean_inc(v_pos_1555_);
lean_dec(v___x_1544_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1609_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v_snd_1560_; lean_object* v_snd_1561_; uint8_t v_decide_1562_; 
v_snd_1560_ = lean_ctor_get(v_a_1543_, 1);
lean_inc(v_snd_1560_);
lean_dec_ref(v_a_1543_);
v_snd_1561_ = lean_ctor_get(v_pos_1555_, 1);
v_decide_1562_ = lean_nat_dec_eq(v_snd_1560_, v_snd_1561_);
lean_dec(v_snd_1560_);
if (v_decide_1562_ == 0)
{
lean_object* v___x_1564_; 
if (v_isShared_1559_ == 0)
{
v___x_1564_ = v___x_1558_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_pos_1555_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_err_1556_);
v___x_1564_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
return v___x_1564_;
}
}
else
{
lean_object* v___x_1566_; 
lean_inc(v_snd_1561_);
lean_del_object(v___x_1558_);
lean_dec(v_err_1556_);
v___x_1566_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v_pos_1555_);
if (lean_ptr_tag(v___x_1566_) == 0)
{
lean_object* v_pos_1567_; lean_object* v_res_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1576_; 
lean_dec(v_snd_1561_);
v_pos_1567_ = lean_ctor_get(v___x_1566_, 0);
v_res_1568_ = lean_ctor_get(v___x_1566_, 1);
v_isSharedCheck_1576_ = !lean_is_exclusive(v___x_1566_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1570_ = v___x_1566_;
v_isShared_1571_ = v_isSharedCheck_1576_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_res_1568_);
lean_inc(v_pos_1567_);
lean_dec(v___x_1566_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1576_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1572_, 0, v_res_1568_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v___x_1572_);
v___x_1574_ = v___x_1570_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_pos_1567_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v___x_1572_);
v___x_1574_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
return v___x_1574_;
}
}
}
else
{
lean_object* v_pos_1577_; lean_object* v_err_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1608_; 
v_pos_1577_ = lean_ctor_get(v___x_1566_, 0);
v_err_1578_ = lean_ctor_get(v___x_1566_, 1);
v_isSharedCheck_1608_ = !lean_is_exclusive(v___x_1566_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1580_ = v___x_1566_;
v_isShared_1581_ = v_isSharedCheck_1608_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_err_1578_);
lean_inc(v_pos_1577_);
lean_dec(v___x_1566_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1608_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v_snd_1582_; uint8_t v_decide_1583_; 
v_snd_1582_ = lean_ctor_get(v_pos_1577_, 1);
v_decide_1583_ = lean_nat_dec_eq(v_snd_1561_, v_snd_1582_);
lean_dec(v_snd_1561_);
if (v_decide_1583_ == 0)
{
lean_object* v___x_1585_; 
if (v_isShared_1581_ == 0)
{
v___x_1585_ = v___x_1580_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v_pos_1577_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_err_1578_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
return v___x_1585_;
}
}
else
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
lean_del_object(v___x_1580_);
lean_dec(v_err_1578_);
v___x_1587_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1));
v___x_1588_ = l_Std_Internal_Parsec_String_pstring(v___x_1587_, v_pos_1577_);
if (lean_ptr_tag(v___x_1588_) == 0)
{
lean_object* v_pos_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1597_; 
v_pos_1589_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1597_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1597_ == 0)
{
lean_object* v_unused_1598_; 
v_unused_1598_ = lean_ctor_get(v___x_1588_, 1);
lean_dec(v_unused_1598_);
v___x_1591_ = v___x_1588_;
v_isShared_1592_ = v_isSharedCheck_1597_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_pos_1589_);
lean_dec(v___x_1588_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1597_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1593_; lean_object* v___x_1595_; 
v___x_1593_ = lean_box(2);
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 1, v___x_1593_);
v___x_1595_ = v___x_1591_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_pos_1589_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v___x_1593_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
return v___x_1595_;
}
}
}
else
{
lean_object* v_pos_1599_; lean_object* v_err_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
v_pos_1599_ = lean_ctor_get(v___x_1588_, 0);
v_err_1600_ = lean_ctor_get(v___x_1588_, 1);
v_isSharedCheck_1607_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1602_ = v___x_1588_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_err_1600_);
lean_inc(v_pos_1599_);
lean_dec(v___x_1588_);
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
v_reuseFailAlloc_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_pos_1599_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_err_1600_);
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
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0(lean_object* v_j_1610_, lean_object* v_k_1611_){
_start:
{
lean_object* v___x_1612_; 
v___x_1612_ = l_Lean_Json_getObjValD(v_j_1610_, v_k_1611_);
switch(lean_obj_tag(v___x_1612_))
{
case 3:
{
lean_object* v_s_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1621_; 
v_s_1613_ = lean_ctor_get(v___x_1612_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1615_ = v___x_1612_;
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_s_1613_);
lean_dec(v___x_1612_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1618_; 
if (v_isShared_1616_ == 0)
{
lean_ctor_set_tag(v___x_1615_, 0);
v___x_1618_ = v___x_1615_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v_s_1613_);
v___x_1618_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
uint8_t v_tag_1619_; 
v_tag_1619_ = 1;
struct lean_results_1 _res = {v___x_1618_, v_tag_1619_};
return _res;
}
}
}
case 2:
{
lean_object* v_n_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1630_; 
v_n_1622_ = lean_ctor_get(v___x_1612_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1624_ = v___x_1612_;
v_isShared_1625_ = v_isSharedCheck_1630_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_n_1622_);
lean_dec(v___x_1612_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1630_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set_tag(v___x_1624_, 1);
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_n_1622_);
v___x_1627_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
uint8_t v_tag_1628_; 
v_tag_1628_ = 1;
struct lean_results_1 _res = {v___x_1627_, v_tag_1628_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1631_; 
lean_dec(v___x_1612_);
v___x_1631_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonRequestID___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1631_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1631_);
lean_dec_ref(v___x_1631_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0___boxed(lean_object* v_j_1632_, lean_object* v_k_1633_){
_start:
{
lean_object* v_res_1634_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0(v_j_1632_, v_k_1633_);
v_res_1634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1634_, 0, _res.v0);
}
lean_dec_ref(v_k_1633_);
lean_dec(v_j_1632_);
return v_res_1634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1(lean_object* v_j_1635_, lean_object* v_k_1636_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_Json_getObjValD(v_j_1635_, v_k_1636_);
if (lean_obj_tag(v___x_1639_) == 2)
{
lean_object* v_n_1640_; lean_object* v_mantissa_1641_; lean_object* v_exponent_1642_; lean_object* v___x_1643_; uint8_t v___x_1644_; 
v_n_1640_ = lean_ctor_get(v___x_1639_, 0);
lean_inc_ref(v_n_1640_);
lean_dec_ref_known(v___x_1639_, 1);
v_mantissa_1641_ = lean_ctor_get(v_n_1640_, 0);
lean_inc(v_mantissa_1641_);
v_exponent_1642_ = lean_ctor_get(v_n_1640_, 1);
lean_inc(v_exponent_1642_);
lean_dec_ref(v_n_1640_);
v___x_1643_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__3);
v___x_1644_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1643_);
if (v___x_1644_ == 0)
{
lean_object* v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__5);
v___x_1646_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1645_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__7);
v___x_1648_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__9);
v___x_1650_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__11);
v___x_1652_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1651_);
if (v___x_1652_ == 0)
{
lean_object* v___x_1653_; uint8_t v___x_1654_; 
v___x_1653_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__13);
v___x_1654_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1653_);
if (v___x_1654_ == 0)
{
lean_object* v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__15);
v___x_1656_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1655_);
if (v___x_1656_ == 0)
{
lean_object* v___x_1657_; uint8_t v___x_1658_; 
v___x_1657_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__17);
v___x_1658_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1657_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; uint8_t v___x_1660_; 
v___x_1659_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__19);
v___x_1660_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1659_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1661_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__21);
v___x_1662_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__23);
v___x_1664_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = lean_obj_once(&l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25, &l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25_once, _init_l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__25);
v___x_1666_ = lean_int_dec_eq(v_mantissa_1641_, v___x_1665_);
lean_dec(v_mantissa_1641_);
if (v___x_1666_ == 0)
{
lean_dec(v_exponent_1642_);
goto v___jp_1637_;
}
else
{
lean_object* v___x_1667_; uint8_t v___x_1668_; 
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1668_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1667_);
lean_dec(v_exponent_1642_);
if (v___x_1668_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1669_; 
v___x_1669_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__26));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1669_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1669_);
lean_dec_ref(v___x_1669_);
return _res;
}
}
}
else
{
lean_object* v___x_1670_; uint8_t v___x_1671_; 
lean_dec(v_mantissa_1641_);
v___x_1670_ = lean_unsigned_to_nat(0u);
v___x_1671_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1670_);
lean_dec(v_exponent_1642_);
if (v___x_1671_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1672_; 
v___x_1672_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__27));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1672_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1672_);
lean_dec_ref(v___x_1672_);
return _res;
}
}
}
else
{
lean_object* v___x_1673_; uint8_t v___x_1674_; 
lean_dec(v_mantissa_1641_);
v___x_1673_ = lean_unsigned_to_nat(0u);
v___x_1674_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1673_);
lean_dec(v_exponent_1642_);
if (v___x_1674_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1675_; 
v___x_1675_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__28));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1675_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1675_);
lean_dec_ref(v___x_1675_);
return _res;
}
}
}
else
{
lean_object* v___x_1676_; uint8_t v___x_1677_; 
lean_dec(v_mantissa_1641_);
v___x_1676_ = lean_unsigned_to_nat(0u);
v___x_1677_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1676_);
lean_dec(v_exponent_1642_);
if (v___x_1677_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1678_; 
v___x_1678_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__29));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1678_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1678_);
lean_dec_ref(v___x_1678_);
return _res;
}
}
}
else
{
lean_object* v___x_1679_; uint8_t v___x_1680_; 
lean_dec(v_mantissa_1641_);
v___x_1679_ = lean_unsigned_to_nat(0u);
v___x_1680_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1679_);
lean_dec(v_exponent_1642_);
if (v___x_1680_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1681_; 
v___x_1681_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__30));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1681_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1681_);
lean_dec_ref(v___x_1681_);
return _res;
}
}
}
else
{
lean_object* v___x_1682_; uint8_t v___x_1683_; 
lean_dec(v_mantissa_1641_);
v___x_1682_ = lean_unsigned_to_nat(0u);
v___x_1683_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1682_);
lean_dec(v_exponent_1642_);
if (v___x_1683_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1684_; 
v___x_1684_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__31));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1684_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1684_);
lean_dec_ref(v___x_1684_);
return _res;
}
}
}
else
{
lean_object* v___x_1685_; uint8_t v___x_1686_; 
lean_dec(v_mantissa_1641_);
v___x_1685_ = lean_unsigned_to_nat(0u);
v___x_1686_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1685_);
lean_dec(v_exponent_1642_);
if (v___x_1686_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1687_; 
v___x_1687_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__32));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1687_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1687_);
lean_dec_ref(v___x_1687_);
return _res;
}
}
}
else
{
lean_object* v___x_1688_; uint8_t v___x_1689_; 
lean_dec(v_mantissa_1641_);
v___x_1688_ = lean_unsigned_to_nat(0u);
v___x_1689_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1688_);
lean_dec(v_exponent_1642_);
if (v___x_1689_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1690_; 
v___x_1690_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__33));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1690_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1690_);
lean_dec_ref(v___x_1690_);
return _res;
}
}
}
else
{
lean_object* v___x_1691_; uint8_t v___x_1692_; 
lean_dec(v_mantissa_1641_);
v___x_1691_ = lean_unsigned_to_nat(0u);
v___x_1692_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1691_);
lean_dec(v_exponent_1642_);
if (v___x_1692_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1693_; 
v___x_1693_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__34));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1693_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1693_);
lean_dec_ref(v___x_1693_);
return _res;
}
}
}
else
{
lean_object* v___x_1694_; uint8_t v___x_1695_; 
lean_dec(v_mantissa_1641_);
v___x_1694_ = lean_unsigned_to_nat(0u);
v___x_1695_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1694_);
lean_dec(v_exponent_1642_);
if (v___x_1695_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1696_; 
v___x_1696_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__35));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1696_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1696_);
lean_dec_ref(v___x_1696_);
return _res;
}
}
}
else
{
lean_object* v___x_1697_; uint8_t v___x_1698_; 
lean_dec(v_mantissa_1641_);
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1697_);
lean_dec(v_exponent_1642_);
if (v___x_1698_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1699_; 
v___x_1699_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__36));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1699_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1699_);
lean_dec_ref(v___x_1699_);
return _res;
}
}
}
else
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
lean_dec(v_mantissa_1641_);
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = lean_nat_dec_eq(v_exponent_1642_, v___x_1700_);
lean_dec(v_exponent_1642_);
if (v___x_1701_ == 0)
{
goto v___jp_1637_;
}
else
{
lean_object* v___x_1702_; 
v___x_1702_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__37));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1702_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1702_);
lean_dec_ref(v___x_1702_);
return _res;
}
}
}
else
{
lean_dec(v___x_1639_);
goto v___jp_1637_;
}
v___jp_1637_:
{
lean_object* v___x_1638_; 
v___x_1638_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1638_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1638_);
lean_dec_ref(v___x_1638_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1___boxed(lean_object* v_j_1703_, lean_object* v_k_1704_){
_start:
{
lean_object* v_res_1705_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1(v_j_1703_, v_k_1704_);
v_res_1705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1705_, 0, _res.v0);
}
lean_dec_ref(v_k_1704_);
lean_dec(v_j_1703_);
return v_res_1705_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(lean_object* v_j_1706_, lean_object* v_k_1707_){
_start:
{
lean_object* v___x_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
v___x_1708_ = l_Lean_Json_getObjValD(v_j_1706_, v_k_1707_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1708_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
lean_dec(v___x_1708_);
struct lean_results_1 _res = {v___y_1709_, v___y_1710_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2___boxed(lean_object* v_j_1711_, lean_object* v_k_1712_){
_start:
{
lean_object* v_res_1713_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v_j_1711_, v_k_1712_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
lean_dec_ref(v_k_1712_);
lean_dec(v_j_1711_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser(lean_object* v_input_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v_fst_1725_; lean_object* v_snd_1726_; lean_object* v___x_1727_; uint8_t v_decide_1728_; 
v_fst_1725_ = lean_ctor_get(v_a_1724_, 0);
v_snd_1726_ = lean_ctor_get(v_a_1724_, 1);
v___x_1727_ = lean_string_utf8_byte_size(v_fst_1725_);
v_decide_1728_ = lean_nat_dec_eq(v_snd_1726_, v___x_1727_);
if (v_decide_1728_ == 0)
{
lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_2095_; 
lean_inc(v_snd_1726_);
lean_inc(v_fst_1725_);
v_isSharedCheck_2095_ = !lean_is_exclusive(v_a_1724_);
if (v_isSharedCheck_2095_ == 0)
{
lean_object* v_unused_2096_; lean_object* v_unused_2097_; 
v_unused_2096_ = lean_ctor_get(v_a_1724_, 1);
lean_dec(v_unused_2096_);
v_unused_2097_ = lean_ctor_get(v_a_1724_, 0);
lean_dec(v_unused_2097_);
v___x_1730_ = v_a_1724_;
v_isShared_1731_ = v_isSharedCheck_2095_;
goto v_resetjp_1729_;
}
else
{
lean_dec(v_a_1724_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_2095_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1732_; lean_object* v___x_1734_; 
v___x_1732_ = lean_string_utf8_next_fast(v_fst_1725_, v_snd_1726_);
lean_dec(v_snd_1726_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 1, v___x_1732_);
v___x_1734_ = v___x_1730_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_fst_1725_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v___x_1732_);
v___x_1734_ = v_reuseFailAlloc_2094_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
lean_object* v___x_1735_; 
v___x_1735_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1734_);
if (lean_ptr_tag(v___x_1735_) == 0)
{
lean_object* v_pos_1736_; lean_object* v_res_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_2084_; 
v_pos_1736_ = lean_ctor_get(v___x_1735_, 0);
v_res_1737_ = lean_ctor_get(v___x_1735_, 1);
v_isSharedCheck_2084_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_1739_ = v___x_1735_;
v_isShared_1740_ = v_isSharedCheck_2084_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_res_1737_);
lean_inc(v_pos_1736_);
lean_dec(v___x_1735_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_2084_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v_fst_1741_; lean_object* v_snd_1742_; lean_object* v___x_1743_; uint8_t v_decide_1744_; 
v_fst_1741_ = lean_ctor_get(v_pos_1736_, 0);
v_snd_1742_ = lean_ctor_get(v_pos_1736_, 1);
v___x_1743_ = lean_string_utf8_byte_size(v_fst_1741_);
v_decide_1744_ = lean_nat_dec_eq(v_snd_1742_, v___x_1743_);
if (v_decide_1744_ == 0)
{
lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_2077_; 
lean_inc(v_snd_1742_);
lean_inc(v_fst_1741_);
v_isSharedCheck_2077_ = !lean_is_exclusive(v_pos_1736_);
if (v_isSharedCheck_2077_ == 0)
{
lean_object* v_unused_2078_; lean_object* v_unused_2079_; 
v_unused_2078_ = lean_ctor_get(v_pos_1736_, 1);
lean_dec(v_unused_2078_);
v_unused_2079_ = lean_ctor_get(v_pos_1736_, 0);
lean_dec(v_unused_2079_);
v___x_1746_ = v_pos_1736_;
v_isShared_1747_ = v_isSharedCheck_2077_;
goto v_resetjp_1745_;
}
else
{
lean_dec(v_pos_1736_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_2077_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1750_; 
v___x_1748_ = lean_string_utf8_next_fast(v_fst_1741_, v_snd_1742_);
lean_dec(v_snd_1742_);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 1, v___x_1748_);
v___x_1750_ = v___x_1746_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v_fst_1741_);
lean_ctor_set(v_reuseFailAlloc_2076_, 1, v___x_1748_);
v___x_1750_ = v_reuseFailAlloc_2076_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
lean_object* v_a_1752_; lean_object* v_id_1760_; uint8_t v_code_1761_; lean_object* v_message_1762_; lean_object* v_data_x3f_1763_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
v___x_1770_ = lean_string_dec_eq(v_res_1737_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; uint8_t v___x_1772_; 
v___x_1771_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0));
v___x_1772_ = lean_string_dec_eq(v_res_1737_, v___x_1771_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; uint8_t v___x_1774_; 
v___x_1773_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_1774_ = lean_string_dec_eq(v_res_1737_, v___x_1773_);
lean_dec(v_res_1737_);
if (v___x_1774_ == 0)
{
lean_object* v___x_1775_; lean_object* v___x_1776_; 
lean_del_object(v___x_1739_);
lean_dec_ref(v_input_1723_);
v___x_1775_ = ((lean_object*)(l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__3));
v___x_1776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1750_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
return v___x_1776_;
}
else
{
lean_object* v___y_1777_; uint8_t v___y_1778_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_input_1723_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_del_object(v___x_1739_);
v___x_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1779_, 0, v___y_1777_);
v___x_1780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1750_);
lean_ctor_set(v___x_1780_, 1, v___x_1779_);
return v___x_1780_;
}
else
{
lean_object* v___y_1781_; uint8_t v___y_1782_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_1777_, v___x_1771_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_dec(v___y_1777_);
v_a_1752_ = v___y_1781_;
goto v___jp_1751_;
}
else
{
if (lean_obj_tag(v___y_1781_) == 3)
{
lean_object* v_s_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1819_; 
v_s_1783_ = lean_ctor_get(v___y_1781_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___y_1781_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1785_ = v___y_1781_;
v_isShared_1786_ = v_isSharedCheck_1819_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_s_1783_);
lean_dec(v___y_1781_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1819_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1787_; uint8_t v___x_1788_; 
v___x_1787_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1));
v___x_1788_ = lean_string_dec_eq(v_s_1783_, v___x_1787_);
lean_dec_ref(v_s_1783_);
if (v___x_1788_ == 0)
{
lean_del_object(v___x_1785_);
lean_dec(v___y_1777_);
goto v___jp_1757_;
}
else
{
lean_object* v___y_1789_; uint8_t v___y_1790_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0(v___y_1777_, v___x_1769_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
goto v___jp_1809_;
}
else
{
lean_object* v___x_1816_; lean_object* v___y_1817_; uint8_t v___y_1818_; 
v___x_1816_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_1777_, v___x_1816_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
lean_dec(v___y_1817_);
if (v___y_1818_ == 0)
{
goto v___jp_1809_;
}
else
{
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
lean_dec(v___y_1777_);
lean_del_object(v___x_1739_);
goto v___jp_1766_;
}
}
v___jp_1791_:
{
if (v___y_1790_ == 0)
{
lean_del_object(v___x_1785_);
lean_dec(v___y_1777_);
v_a_1752_ = v___y_1789_;
goto v___jp_1751_;
}
else
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_1777_, v___x_1773_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
lean_dec(v___y_1777_);
if (v___y_1793_ == 0)
{
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
v_a_1752_ = v___y_1792_;
goto v___jp_1751_;
}
else
{
lean_object* v___x_1794_; lean_object* v___y_1795_; uint8_t v___y_1796_; 
v___x_1794_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1(v___y_1792_, v___x_1794_);
v___y_1795_ = _res.v0;
v___y_1796_ = _res.v1;
}
if (v___y_1796_ == 0)
{
lean_dec(v___y_1792_);
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
v_a_1752_ = v___y_1795_;
goto v___jp_1751_;
}
else
{
lean_object* v___x_1797_; lean_object* v___y_1798_; uint8_t v___y_1799_; 
v___x_1797_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_1792_, v___x_1797_);
v___y_1798_ = _res.v0;
v___y_1799_ = _res.v1;
}
if (v___y_1799_ == 0)
{
lean_dec(v___y_1795_);
lean_dec(v___y_1792_);
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
v_a_1752_ = v___y_1798_;
goto v___jp_1751_;
}
else
{
lean_object* v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
lean_del_object(v___x_1739_);
v___x_1800_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_1792_, v___x_1800_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
lean_dec(v___y_1792_);
if (v___y_1802_ == 0)
{
lean_object* v___x_1803_; uint8_t v___x_1804_; 
lean_dec(v___y_1801_);
lean_del_object(v___x_1785_);
v___x_1803_ = lean_box(0);
v___x_1804_ = lean_unbox(v___y_1795_);
lean_dec(v___y_1795_);
v_id_1760_ = v___y_1789_;
v_code_1761_ = v___x_1804_;
v_message_1762_ = v___y_1798_;
v_data_x3f_1763_ = v___x_1803_;
goto v___jp_1759_;
}
else
{
lean_object* v___x_1806_; 
if (v_isShared_1786_ == 0)
{
lean_ctor_set_tag(v___x_1785_, 1);
lean_ctor_set(v___x_1785_, 0, v___y_1801_);
v___x_1806_ = v___x_1785_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___y_1801_);
v___x_1806_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
uint8_t v___x_1807_; 
v___x_1807_ = lean_unbox(v___y_1795_);
lean_dec(v___y_1795_);
v_id_1760_ = v___y_1789_;
v_code_1761_ = v___x_1807_;
v_message_1762_ = v___y_1798_;
v_data_x3f_1763_ = v___x_1806_;
goto v___jp_1759_;
}
}
}
}
}
}
}
v___jp_1809_:
{
lean_object* v___x_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; 
v___x_1810_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_1777_, v___x_1810_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
lean_dec(v___y_1811_);
if (v___y_1812_ == 0)
{
if (v___y_1790_ == 0)
{
goto v___jp_1791_;
}
else
{
lean_object* v___x_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; 
v___x_1813_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_1777_, v___x_1813_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
lean_dec(v___y_1814_);
if (v___y_1815_ == 0)
{
goto v___jp_1791_;
}
else
{
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
lean_dec(v___y_1777_);
lean_del_object(v___x_1739_);
goto v___jp_1766_;
}
}
}
else
{
lean_dec(v___y_1789_);
lean_del_object(v___x_1785_);
lean_dec(v___y_1777_);
lean_del_object(v___x_1739_);
goto v___jp_1766_;
}
}
}
}
}
else
{
lean_dec(v___y_1781_);
lean_dec(v___y_1777_);
goto v___jp_1757_;
}
}
}
}
}
else
{
lean_object* v___x_1820_; 
lean_del_object(v___x_1739_);
lean_dec(v_res_1737_);
lean_dec_ref(v_input_1723_);
v___x_1820_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1750_);
if (lean_ptr_tag(v___x_1820_) == 0)
{
lean_object* v_pos_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1897_; 
v_pos_1821_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; 
v_unused_1898_ = lean_ctor_get(v___x_1820_, 1);
lean_dec(v_unused_1898_);
v___x_1823_ = v___x_1820_;
v_isShared_1824_ = v_isSharedCheck_1897_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_pos_1821_);
lean_dec(v___x_1820_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1897_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v_fst_1825_; lean_object* v_snd_1826_; lean_object* v___x_1827_; uint8_t v_decide_1828_; 
v_fst_1825_ = lean_ctor_get(v_pos_1821_, 0);
v_snd_1826_ = lean_ctor_get(v_pos_1821_, 1);
v___x_1827_ = lean_string_utf8_byte_size(v_fst_1825_);
v_decide_1828_ = lean_nat_dec_eq(v_snd_1826_, v___x_1827_);
if (v_decide_1828_ == 0)
{
lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1890_; 
lean_inc(v_snd_1826_);
lean_inc(v_fst_1825_);
lean_del_object(v___x_1823_);
v_isSharedCheck_1890_ = !lean_is_exclusive(v_pos_1821_);
if (v_isSharedCheck_1890_ == 0)
{
lean_object* v_unused_1891_; lean_object* v_unused_1892_; 
v_unused_1891_ = lean_ctor_get(v_pos_1821_, 1);
lean_dec(v_unused_1891_);
v_unused_1892_ = lean_ctor_get(v_pos_1821_, 0);
lean_dec(v_unused_1892_);
v___x_1830_ = v_pos_1821_;
v_isShared_1831_ = v_isSharedCheck_1890_;
goto v_resetjp_1829_;
}
else
{
lean_dec(v_pos_1821_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1890_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = lean_string_utf8_next_fast(v_fst_1825_, v_snd_1826_);
lean_dec(v_snd_1826_);
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 1, v___x_1832_);
v___x_1834_ = v___x_1830_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_fst_1825_);
lean_ctor_set(v_reuseFailAlloc_1889_, 1, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1835_; 
v___x_1835_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1834_);
if (lean_ptr_tag(v___x_1835_) == 0)
{
lean_object* v_pos_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1878_; 
v_pos_1836_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1878_ == 0)
{
lean_object* v_unused_1879_; 
v_unused_1879_ = lean_ctor_get(v___x_1835_, 1);
lean_dec(v_unused_1879_);
v___x_1838_ = v___x_1835_;
v_isShared_1839_ = v_isSharedCheck_1878_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_pos_1836_);
lean_dec(v___x_1835_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1878_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v_fst_1840_; lean_object* v_snd_1841_; lean_object* v___x_1842_; uint8_t v_decide_1843_; 
v_fst_1840_ = lean_ctor_get(v_pos_1836_, 0);
v_snd_1841_ = lean_ctor_get(v_pos_1836_, 1);
v___x_1842_ = lean_string_utf8_byte_size(v_fst_1840_);
v_decide_1843_ = lean_nat_dec_eq(v_snd_1841_, v___x_1842_);
if (v_decide_1843_ == 0)
{
lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1871_; 
lean_inc(v_snd_1841_);
lean_inc(v_fst_1840_);
lean_del_object(v___x_1838_);
v_isSharedCheck_1871_ = !lean_is_exclusive(v_pos_1836_);
if (v_isSharedCheck_1871_ == 0)
{
lean_object* v_unused_1872_; lean_object* v_unused_1873_; 
v_unused_1872_ = lean_ctor_get(v_pos_1836_, 1);
lean_dec(v_unused_1872_);
v_unused_1873_ = lean_ctor_get(v_pos_1836_, 0);
lean_dec(v_unused_1873_);
v___x_1845_ = v_pos_1836_;
v_isShared_1846_ = v_isSharedCheck_1871_;
goto v_resetjp_1844_;
}
else
{
lean_dec(v_pos_1836_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1871_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1847_; lean_object* v___x_1849_; 
v___x_1847_ = lean_string_utf8_next_fast(v_fst_1840_, v_snd_1841_);
lean_dec(v_snd_1841_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 1, v___x_1847_);
v___x_1849_ = v___x_1845_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_fst_1840_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v___x_1847_);
v___x_1849_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
lean_object* v___x_1850_; 
v___x_1850_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1849_);
if (lean_ptr_tag(v___x_1850_) == 0)
{
lean_object* v_pos_1851_; lean_object* v_res_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1860_; 
v_pos_1851_ = lean_ctor_get(v___x_1850_, 0);
v_res_1852_ = lean_ctor_get(v___x_1850_, 1);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___x_1850_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1854_ = v___x_1850_;
v_isShared_1855_ = v_isSharedCheck_1860_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_res_1852_);
lean_inc(v_pos_1851_);
lean_dec(v___x_1850_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1860_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; lean_object* v___x_1858_; 
v___x_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1856_, 0, v_res_1852_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 1, v___x_1856_);
v___x_1858_ = v___x_1854_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_pos_1851_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v___x_1856_);
v___x_1858_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
return v___x_1858_;
}
}
}
else
{
lean_object* v_pos_1861_; lean_object* v_err_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1869_; 
v_pos_1861_ = lean_ctor_get(v___x_1850_, 0);
v_err_1862_ = lean_ctor_get(v___x_1850_, 1);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___x_1850_);
if (v_isSharedCheck_1869_ == 0)
{
v___x_1864_ = v___x_1850_;
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_err_1862_);
lean_inc(v_pos_1861_);
lean_dec(v___x_1850_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1867_; 
if (v_isShared_1865_ == 0)
{
v___x_1867_ = v___x_1864_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_pos_1861_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_err_1862_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
}
}
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1874_ = lean_box(0);
if (v_isShared_1839_ == 0)
{
lean_ctor_set_tag(v___x_1838_, 1);
lean_ctor_set(v___x_1838_, 1, v___x_1874_);
v___x_1876_ = v___x_1838_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_pos_1836_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v___x_1874_);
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
else
{
lean_object* v_pos_1880_; lean_object* v_err_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1888_; 
v_pos_1880_ = lean_ctor_get(v___x_1835_, 0);
v_err_1881_ = lean_ctor_get(v___x_1835_, 1);
v_isSharedCheck_1888_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1888_ == 0)
{
v___x_1883_ = v___x_1835_;
v_isShared_1884_ = v_isSharedCheck_1888_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_err_1881_);
lean_inc(v_pos_1880_);
lean_dec(v___x_1835_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1888_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v___x_1886_; 
if (v_isShared_1884_ == 0)
{
v___x_1886_ = v___x_1883_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v_pos_1880_);
lean_ctor_set(v_reuseFailAlloc_1887_, 1, v_err_1881_);
v___x_1886_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
return v___x_1886_;
}
}
}
}
}
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1895_; 
v___x_1893_ = lean_box(0);
if (v_isShared_1824_ == 0)
{
lean_ctor_set_tag(v___x_1823_, 1);
lean_ctor_set(v___x_1823_, 1, v___x_1893_);
v___x_1895_ = v___x_1823_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_pos_1821_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v___x_1893_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
}
else
{
lean_object* v_pos_1899_; lean_object* v_err_1900_; lean_object* v___x_1902_; uint8_t v_isShared_1903_; uint8_t v_isSharedCheck_1907_; 
v_pos_1899_ = lean_ctor_get(v___x_1820_, 0);
v_err_1900_ = lean_ctor_get(v___x_1820_, 1);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1902_ = v___x_1820_;
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
else
{
lean_inc(v_err_1900_);
lean_inc(v_pos_1899_);
lean_dec(v___x_1820_);
v___x_1902_ = lean_box(0);
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
v_resetjp_1901_:
{
lean_object* v___x_1905_; 
if (v_isShared_1903_ == 0)
{
v___x_1905_ = v___x_1902_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_pos_1899_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_err_1900_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
}
}
else
{
lean_object* v___x_1908_; 
lean_del_object(v___x_1739_);
lean_dec(v_res_1737_);
lean_dec_ref(v_input_1723_);
v___x_1908_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseRequestID(v___x_1750_);
if (lean_ptr_tag(v___x_1908_) == 0)
{
lean_object* v_pos_1909_; lean_object* v_res_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_2066_; 
v_pos_1909_ = lean_ctor_get(v___x_1908_, 0);
v_res_1910_ = lean_ctor_get(v___x_1908_, 1);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_1912_ = v___x_1908_;
v_isShared_1913_ = v_isSharedCheck_2066_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_res_1910_);
lean_inc(v_pos_1909_);
lean_dec(v___x_1908_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_2066_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v_fst_1914_; lean_object* v_snd_1915_; lean_object* v___x_1916_; uint8_t v_decide_1917_; 
v_fst_1914_ = lean_ctor_get(v_pos_1909_, 0);
v_snd_1915_ = lean_ctor_get(v_pos_1909_, 1);
v___x_1916_ = lean_string_utf8_byte_size(v_fst_1914_);
v_decide_1917_ = lean_nat_dec_eq(v_snd_1915_, v___x_1916_);
if (v_decide_1917_ == 0)
{
lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_2059_; 
lean_inc(v_snd_1915_);
lean_inc(v_fst_1914_);
lean_del_object(v___x_1912_);
v_isSharedCheck_2059_ = !lean_is_exclusive(v_pos_1909_);
if (v_isSharedCheck_2059_ == 0)
{
lean_object* v_unused_2060_; lean_object* v_unused_2061_; 
v_unused_2060_ = lean_ctor_get(v_pos_1909_, 1);
lean_dec(v_unused_2060_);
v_unused_2061_ = lean_ctor_get(v_pos_1909_, 0);
lean_dec(v_unused_2061_);
v___x_1919_ = v_pos_1909_;
v_isShared_1920_ = v_isSharedCheck_2059_;
goto v_resetjp_1918_;
}
else
{
lean_dec(v_pos_1909_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_2059_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = lean_string_utf8_next_fast(v_fst_1914_, v_snd_1915_);
lean_dec(v_snd_1915_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 1, v___x_1921_);
v___x_1923_ = v___x_1919_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v_fst_1914_);
lean_ctor_set(v_reuseFailAlloc_2058_, 1, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_2058_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
lean_object* v___x_1924_; 
v___x_1924_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1923_);
if (lean_ptr_tag(v___x_1924_) == 0)
{
lean_object* v_pos_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_2047_; 
v_pos_1925_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_2047_ == 0)
{
lean_object* v_unused_2048_; 
v_unused_2048_ = lean_ctor_get(v___x_1924_, 1);
lean_dec(v_unused_2048_);
v___x_1927_ = v___x_1924_;
v_isShared_1928_ = v_isSharedCheck_2047_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_pos_1925_);
lean_dec(v___x_1924_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_2047_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v_fst_1929_; lean_object* v_snd_1930_; lean_object* v___x_1931_; uint8_t v_decide_1932_; 
v_fst_1929_ = lean_ctor_get(v_pos_1925_, 0);
v_snd_1930_ = lean_ctor_get(v_pos_1925_, 1);
v___x_1931_ = lean_string_utf8_byte_size(v_fst_1929_);
v_decide_1932_ = lean_nat_dec_eq(v_snd_1930_, v___x_1931_);
if (v_decide_1932_ == 0)
{
lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_2040_; 
lean_inc(v_snd_1930_);
lean_inc(v_fst_1929_);
lean_del_object(v___x_1927_);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_pos_1925_);
if (v_isSharedCheck_2040_ == 0)
{
lean_object* v_unused_2041_; lean_object* v_unused_2042_; 
v_unused_2041_ = lean_ctor_get(v_pos_1925_, 1);
lean_dec(v_unused_2041_);
v_unused_2042_ = lean_ctor_get(v_pos_1925_, 0);
lean_dec(v_unused_2042_);
v___x_1934_ = v_pos_1925_;
v_isShared_1935_ = v_isSharedCheck_2040_;
goto v_resetjp_1933_;
}
else
{
lean_dec(v_pos_1925_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_2040_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1936_ = lean_string_utf8_next_fast(v_fst_1929_, v_snd_1930_);
lean_dec(v_snd_1930_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 1, v___x_1936_);
v___x_1938_ = v___x_1934_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_fst_1929_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_2039_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1939_; 
v___x_1939_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1938_);
if (lean_ptr_tag(v___x_1939_) == 0)
{
lean_object* v_pos_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_2028_; 
v_pos_1940_ = lean_ctor_get(v___x_1939_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_2028_ == 0)
{
lean_object* v_unused_2029_; 
v_unused_2029_ = lean_ctor_get(v___x_1939_, 1);
lean_dec(v_unused_2029_);
v___x_1942_ = v___x_1939_;
v_isShared_1943_ = v_isSharedCheck_2028_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_pos_1940_);
lean_dec(v___x_1939_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_2028_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v_fst_1944_; lean_object* v_snd_1945_; lean_object* v___x_1946_; uint8_t v_decide_1947_; 
v_fst_1944_ = lean_ctor_get(v_pos_1940_, 0);
v_snd_1945_ = lean_ctor_get(v_pos_1940_, 1);
v___x_1946_ = lean_string_utf8_byte_size(v_fst_1944_);
v_decide_1947_ = lean_nat_dec_eq(v_snd_1945_, v___x_1946_);
if (v_decide_1947_ == 0)
{
lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_2021_; 
lean_inc(v_snd_1945_);
lean_inc(v_fst_1944_);
lean_del_object(v___x_1942_);
v_isSharedCheck_2021_ = !lean_is_exclusive(v_pos_1940_);
if (v_isSharedCheck_2021_ == 0)
{
lean_object* v_unused_2022_; lean_object* v_unused_2023_; 
v_unused_2022_ = lean_ctor_get(v_pos_1940_, 1);
lean_dec(v_unused_2022_);
v_unused_2023_ = lean_ctor_get(v_pos_1940_, 0);
lean_dec(v_unused_2023_);
v___x_1949_ = v_pos_1940_;
v_isShared_1950_ = v_isSharedCheck_2021_;
goto v_resetjp_1948_;
}
else
{
lean_dec(v_pos_1940_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_2021_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1951_ = lean_string_utf8_next_fast(v_fst_1944_, v_snd_1945_);
lean_dec(v_snd_1945_);
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 1, v___x_1951_);
v___x_1953_ = v___x_1949_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_fst_1944_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_2020_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
lean_object* v___x_1954_; 
v___x_1954_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1953_);
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_object* v_pos_1955_; lean_object* v_res_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_2010_; 
v_pos_1955_ = lean_ctor_get(v___x_1954_, 0);
v_res_1956_ = lean_ctor_get(v___x_1954_, 1);
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_2010_ == 0)
{
v___x_1958_ = v___x_1954_;
v_isShared_1959_ = v_isSharedCheck_2010_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_res_1956_);
lean_inc(v_pos_1955_);
lean_dec(v___x_1954_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_2010_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1960_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_1961_ = lean_string_dec_eq(v_res_1956_, v___x_1960_);
if (v___x_1961_ == 0)
{
lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1962_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_1963_ = lean_string_dec_eq(v_res_1956_, v___x_1962_);
lean_dec(v_res_1956_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___x_1966_; 
lean_dec(v_res_1910_);
v___x_1964_ = ((lean_object*)(l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__5));
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 1);
lean_ctor_set(v___x_1958_, 1, v___x_1964_);
v___x_1966_ = v___x_1958_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_pos_1955_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v___x_1964_);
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
lean_object* v___x_1968_; lean_object* v___x_1970_; 
v___x_1968_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1968_, 0, v_res_1910_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v___x_1968_);
v___x_1970_ = v___x_1958_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_pos_1955_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v___x_1968_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
return v___x_1970_;
}
}
}
else
{
lean_object* v_fst_1972_; lean_object* v_snd_1973_; lean_object* v___x_1974_; uint8_t v_decide_1975_; 
lean_dec(v_res_1956_);
v_fst_1972_ = lean_ctor_get(v_pos_1955_, 0);
v_snd_1973_ = lean_ctor_get(v_pos_1955_, 1);
v___x_1974_ = lean_string_utf8_byte_size(v_fst_1972_);
v_decide_1975_ = lean_nat_dec_eq(v_snd_1973_, v___x_1974_);
if (v_decide_1975_ == 0)
{
lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_2003_; 
lean_inc(v_snd_1973_);
lean_inc(v_fst_1972_);
lean_del_object(v___x_1958_);
v_isSharedCheck_2003_ = !lean_is_exclusive(v_pos_1955_);
if (v_isSharedCheck_2003_ == 0)
{
lean_object* v_unused_2004_; lean_object* v_unused_2005_; 
v_unused_2004_ = lean_ctor_get(v_pos_1955_, 1);
lean_dec(v_unused_2004_);
v_unused_2005_ = lean_ctor_get(v_pos_1955_, 0);
lean_dec(v_unused_2005_);
v___x_1977_ = v_pos_1955_;
v_isShared_1978_ = v_isSharedCheck_2003_;
goto v_resetjp_1976_;
}
else
{
lean_dec(v_pos_1955_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_2003_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v___x_1979_; lean_object* v___x_1981_; 
v___x_1979_ = lean_string_utf8_next_fast(v_fst_1972_, v_snd_1973_);
lean_dec(v_snd_1973_);
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 1, v___x_1979_);
v___x_1981_ = v___x_1977_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_fst_1972_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
lean_object* v___x_1982_; 
v___x_1982_ = l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_parseStr(v___x_1981_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_pos_1983_; lean_object* v_res_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1992_; 
v_pos_1983_ = lean_ctor_get(v___x_1982_, 0);
v_res_1984_ = lean_ctor_get(v___x_1982_, 1);
v_isSharedCheck_1992_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_1992_ == 0)
{
v___x_1986_ = v___x_1982_;
v_isShared_1987_ = v_isSharedCheck_1992_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_res_1984_);
lean_inc(v_pos_1983_);
lean_dec(v___x_1982_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1992_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; lean_object* v___x_1990_; 
v___x_1988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1988_, 0, v_res_1910_);
lean_ctor_set(v___x_1988_, 1, v_res_1984_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 1, v___x_1988_);
v___x_1990_ = v___x_1986_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_pos_1983_);
lean_ctor_set(v_reuseFailAlloc_1991_, 1, v___x_1988_);
v___x_1990_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
return v___x_1990_;
}
}
}
else
{
lean_object* v_pos_1993_; lean_object* v_err_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2001_; 
lean_dec(v_res_1910_);
v_pos_1993_ = lean_ctor_get(v___x_1982_, 0);
v_err_1994_ = lean_ctor_get(v___x_1982_, 1);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1996_ = v___x_1982_;
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_err_1994_);
lean_inc(v_pos_1993_);
lean_dec(v___x_1982_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v___x_1999_; 
if (v_isShared_1997_ == 0)
{
v___x_1999_ = v___x_1996_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_pos_1993_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_err_1994_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
}
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2008_; 
lean_dec(v_res_1910_);
v___x_2006_ = lean_box(0);
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 1);
lean_ctor_set(v___x_1958_, 1, v___x_2006_);
v___x_2008_ = v___x_1958_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_pos_1955_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v___x_2006_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
return v___x_2008_;
}
}
}
}
}
else
{
lean_object* v_pos_2011_; lean_object* v_err_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec(v_res_1910_);
v_pos_2011_ = lean_ctor_get(v___x_1954_, 0);
v_err_2012_ = lean_ctor_get(v___x_1954_, 1);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_1954_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_err_2012_);
lean_inc(v_pos_2011_);
lean_dec(v___x_1954_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_pos_2011_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_err_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
}
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2026_; 
lean_dec(v_res_1910_);
v___x_2024_ = lean_box(0);
if (v_isShared_1943_ == 0)
{
lean_ctor_set_tag(v___x_1942_, 1);
lean_ctor_set(v___x_1942_, 1, v___x_2024_);
v___x_2026_ = v___x_1942_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_pos_1940_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v___x_2024_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
else
{
lean_object* v_pos_2030_; lean_object* v_err_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2038_; 
lean_dec(v_res_1910_);
v_pos_2030_ = lean_ctor_get(v___x_1939_, 0);
v_err_2031_ = lean_ctor_get(v___x_1939_, 1);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2033_ = v___x_1939_;
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_err_2031_);
lean_inc(v_pos_2030_);
lean_dec(v___x_1939_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2036_; 
if (v_isShared_2034_ == 0)
{
v___x_2036_ = v___x_2033_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_pos_2030_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_err_2031_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
}
}
}
else
{
lean_object* v___x_2043_; lean_object* v___x_2045_; 
lean_dec(v_res_1910_);
v___x_2043_ = lean_box(0);
if (v_isShared_1928_ == 0)
{
lean_ctor_set_tag(v___x_1927_, 1);
lean_ctor_set(v___x_1927_, 1, v___x_2043_);
v___x_2045_ = v___x_1927_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_pos_1925_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___x_2043_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
else
{
lean_object* v_pos_2049_; lean_object* v_err_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2057_; 
lean_dec(v_res_1910_);
v_pos_2049_ = lean_ctor_get(v___x_1924_, 0);
v_err_2050_ = lean_ctor_get(v___x_1924_, 1);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2052_ = v___x_1924_;
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_err_2050_);
lean_inc(v_pos_2049_);
lean_dec(v___x_1924_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2055_; 
if (v_isShared_2053_ == 0)
{
v___x_2055_ = v___x_2052_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_pos_2049_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_err_2050_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
}
}
else
{
lean_object* v___x_2062_; lean_object* v___x_2064_; 
lean_dec(v_res_1910_);
v___x_2062_ = lean_box(0);
if (v_isShared_1913_ == 0)
{
lean_ctor_set_tag(v___x_1912_, 1);
lean_ctor_set(v___x_1912_, 1, v___x_2062_);
v___x_2064_ = v___x_1912_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_pos_1909_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v___x_2062_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
}
}
else
{
lean_object* v_pos_2067_; lean_object* v_err_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2075_; 
v_pos_2067_ = lean_ctor_get(v___x_1908_, 0);
v_err_2068_ = lean_ctor_get(v___x_1908_, 1);
v_isSharedCheck_2075_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_2070_ = v___x_1908_;
v_isShared_2071_ = v_isSharedCheck_2075_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_err_2068_);
lean_inc(v_pos_2067_);
lean_dec(v___x_1908_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2075_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2073_; 
if (v_isShared_2071_ == 0)
{
v___x_2073_ = v___x_2070_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_pos_2067_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v_err_2068_);
v___x_2073_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
return v___x_2073_;
}
}
}
}
v___jp_1751_:
{
lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1753_, 0, v_a_1752_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 1);
lean_ctor_set(v___x_1739_, 1, v___x_1753_);
lean_ctor_set(v___x_1739_, 0, v___x_1750_);
v___x_1755_ = v___x_1739_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
v___jp_1757_:
{
lean_object* v___x_1758_; 
v___x_1758_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0));
v_a_1752_ = v___x_1758_;
goto v___jp_1751_;
}
v___jp_1759_:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1764_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_1764_, 0, v_id_1760_);
lean_ctor_set(v___x_1764_, 1, v_message_1762_);
lean_ctor_set(v___x_1764_, 2, v_data_x3f_1763_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*3, v_code_1761_);
v___x_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1750_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
return v___x_1765_;
}
v___jp_1766_:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1767_ = ((lean_object*)(l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser___closed__1));
v___x_1768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1750_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
return v___x_1768_;
}
}
}
}
else
{
lean_object* v___x_2080_; lean_object* v___x_2082_; 
lean_dec(v_res_1737_);
lean_dec_ref(v_input_1723_);
v___x_2080_ = lean_box(0);
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 1);
lean_ctor_set(v___x_1739_, 1, v___x_2080_);
v___x_2082_ = v___x_1739_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_pos_1736_);
lean_ctor_set(v_reuseFailAlloc_2083_, 1, v___x_2080_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
}
else
{
lean_object* v_pos_2085_; lean_object* v_err_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2093_; 
lean_dec_ref(v_input_1723_);
v_pos_2085_ = lean_ctor_get(v___x_1735_, 0);
v_err_2086_ = lean_ctor_get(v___x_1735_, 1);
v_isSharedCheck_2093_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2088_ = v___x_1735_;
v_isShared_2089_ = v_isSharedCheck_2093_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_err_2086_);
lean_inc(v_pos_2085_);
lean_dec(v___x_1735_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2093_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2091_; 
if (v_isShared_2089_ == 0)
{
v___x_2091_ = v___x_2088_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_pos_2085_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_err_2086_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
}
}
}
else
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
lean_dec_ref(v_input_1723_);
v___x_2098_ = lean_box(0);
v___x_2099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2099_, 0, v_a_1724_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
return v___x_2099_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_parseMessageMetaData(lean_object* v_input_2100_){
_start:
{
lean_object* v___x_2101_; 
lean_inc_ref(v_input_2100_);
v___x_2101_ = lean_alloc_closure((void*)(l___private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser), 2, 1);
lean_closure_set(v___x_2101_, 0, v_input_2100_);
return l_Std_Internal_Parsec_String_Parser_run___redArg(v___x_2101_, v_input_2100_);
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_parseMessageMetaData___boxed(lean_object* v_input_2104_){
_start:
{
lean_object* v_res_2105_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_parseMessageMetaData(v_input_2104_);
v_res_2105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2105_, 0, _res.v0);
}
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorIdx___impl(uint8_t v_x_2106_){
_start:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2107_ = lean_box(v_x_2106_);
v___x_2108_ = lean_obj_tag_nat(v___x_2107_);
lean_dec(v___x_2107_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorIdx___impl___boxed(lean_object* v_x_2109_){
_start:
{
uint8_t v_x_4__boxed_2110_; lean_object* v_res_2111_; 
v_x_4__boxed_2110_ = lean_unbox(v_x_2109_);
v_res_2111_ = l_Lean_JsonRpc_MessageDirection_ctorIdx___impl(v_x_4__boxed_2110_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___redArg(lean_object* v_k_2112_){
_start:
{
lean_inc(v_k_2112_);
return v_k_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___redArg___boxed(lean_object* v_k_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l_Lean_JsonRpc_MessageDirection_ctorElim___redArg(v_k_2113_);
lean_dec(v_k_2113_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim(lean_object* v_motive_2115_, lean_object* v_ctorIdx_2116_, uint8_t v_t_2117_, lean_object* v_h_2118_, lean_object* v_k_2119_){
_start:
{
lean_inc(v_k_2119_);
return v_k_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_ctorElim___boxed(lean_object* v_motive_2120_, lean_object* v_ctorIdx_2121_, lean_object* v_t_2122_, lean_object* v_h_2123_, lean_object* v_k_2124_){
_start:
{
uint8_t v_t_boxed_2125_; lean_object* v_res_2126_; 
v_t_boxed_2125_ = lean_unbox(v_t_2122_);
v_res_2126_ = l_Lean_JsonRpc_MessageDirection_ctorElim(v_motive_2120_, v_ctorIdx_2121_, v_t_boxed_2125_, v_h_2123_, v_k_2124_);
lean_dec(v_k_2124_);
lean_dec(v_ctorIdx_2121_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___redArg(lean_object* v_clientToServer_2127_){
_start:
{
lean_inc(v_clientToServer_2127_);
return v_clientToServer_2127_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___redArg___boxed(lean_object* v_clientToServer_2128_){
_start:
{
lean_object* v_res_2129_; 
v_res_2129_ = l_Lean_JsonRpc_MessageDirection_clientToServer_elim___redArg(v_clientToServer_2128_);
lean_dec(v_clientToServer_2128_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim(lean_object* v_motive_2130_, uint8_t v_t_2131_, lean_object* v_h_2132_, lean_object* v_clientToServer_2133_){
_start:
{
lean_inc(v_clientToServer_2133_);
return v_clientToServer_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_clientToServer_elim___boxed(lean_object* v_motive_2134_, lean_object* v_t_2135_, lean_object* v_h_2136_, lean_object* v_clientToServer_2137_){
_start:
{
uint8_t v_t_boxed_2138_; lean_object* v_res_2139_; 
v_t_boxed_2138_ = lean_unbox(v_t_2135_);
v_res_2139_ = l_Lean_JsonRpc_MessageDirection_clientToServer_elim(v_motive_2134_, v_t_boxed_2138_, v_h_2136_, v_clientToServer_2137_);
lean_dec(v_clientToServer_2137_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___redArg(lean_object* v_serverToClient_2140_){
_start:
{
lean_inc(v_serverToClient_2140_);
return v_serverToClient_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___redArg___boxed(lean_object* v_serverToClient_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l_Lean_JsonRpc_MessageDirection_serverToClient_elim___redArg(v_serverToClient_2141_);
lean_dec(v_serverToClient_2141_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim(lean_object* v_motive_2143_, uint8_t v_t_2144_, lean_object* v_h_2145_, lean_object* v_serverToClient_2146_){
_start:
{
lean_inc(v_serverToClient_2146_);
return v_serverToClient_2146_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageDirection_serverToClient_elim___boxed(lean_object* v_motive_2147_, lean_object* v_t_2148_, lean_object* v_h_2149_, lean_object* v_serverToClient_2150_){
_start:
{
uint8_t v_t_boxed_2151_; lean_object* v_res_2152_; 
v_t_boxed_2151_ = lean_unbox(v_t_2148_);
v_res_2152_ = l_Lean_JsonRpc_MessageDirection_serverToClient_elim(v_motive_2147_, v_t_boxed_2151_, v_h_2149_, v_serverToClient_2150_);
lean_dec(v_serverToClient_2150_);
return v_res_2152_;
}
}
static uint8_t _init_l_Lean_JsonRpc_instInhabitedMessageDirection_default(void){
_start:
{
uint8_t v___x_2153_; 
v___x_2153_ = 0;
return v___x_2153_;
}
}
static uint8_t _init_l_Lean_JsonRpc_instInhabitedMessageDirection(void){
_start:
{
uint8_t v___x_2154_; 
v___x_2154_ = 0;
return v___x_2154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson(lean_object* v_json_2169_){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = l_Lean_Json_getTag_x3f(v_json_2169_);
if (!lean_is_scalar(v___x_2170_))
{
lean_object* v_val_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v_val_2172_ = lean_ctor_get(v___x_2170_, 0);
lean_inc(v_val_2172_);
lean_dec_ref_known(v___x_2170_, 1);
v___x_2173_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__2));
v___x_2174_ = lean_string_dec_eq(v_val_2172_, v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__3));
v___x_2176_ = lean_string_dec_eq(v_val_2172_, v___x_2175_);
lean_dec(v_val_2172_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; 
v___x_2177_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2177_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2177_);
lean_dec_ref(v___x_2177_);
return _res;
}
else
{
lean_object* v___x_2178_; 
v___x_2178_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2178_);
lean_dec_ref(v___x_2178_);
return _res;
}
}
else
{
lean_object* v___x_2179_; 
lean_dec(v_val_2172_);
v___x_2179_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2179_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2179_);
lean_dec_ref(v___x_2179_);
return _res;
}
}
else
{
lean_object* v___x_2171_; 
v___x_2171_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2171_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2171_);
lean_dec_ref(v___x_2171_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson___boxed(lean_object* v_json_2180_){
_start:
{
lean_object* v_res_2181_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonMessageDirection_fromJson(v_json_2180_);
v_res_2181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2181_, 0, _res.v0);
}
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson(uint8_t v_x_2188_){
_start:
{
if (v_x_2188_ == 0)
{
lean_object* v___x_2189_; 
v___x_2189_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__0));
return v___x_2189_;
}
else
{
lean_object* v___x_2190_; 
v___x_2190_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageDirection_toJson___closed__1));
return v___x_2190_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageDirection_toJson___boxed(lean_object* v_x_2191_){
_start:
{
uint8_t v_x_44__boxed_2192_; lean_object* v_res_2193_; 
v_x_44__boxed_2192_ = lean_unbox(v_x_2191_);
v_res_2193_ = l_Lean_JsonRpc_instToJsonMessageDirection_toJson(v_x_44__boxed_2192_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorIdx___impl(uint8_t v_x_2196_){
_start:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2197_ = lean_box(v_x_2196_);
v___x_2198_ = lean_obj_tag_nat(v___x_2197_);
lean_dec(v___x_2197_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorIdx___impl___boxed(lean_object* v_x_2199_){
_start:
{
uint8_t v_x_4__boxed_2200_; lean_object* v_res_2201_; 
v_x_4__boxed_2200_ = lean_unbox(v_x_2199_);
v_res_2201_ = l_Lean_JsonRpc_MessageKind_ctorIdx___impl(v_x_4__boxed_2200_);
return v_res_2201_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___redArg(lean_object* v_k_2202_){
_start:
{
lean_inc(v_k_2202_);
return v_k_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___redArg___boxed(lean_object* v_k_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l_Lean_JsonRpc_MessageKind_ctorElim___redArg(v_k_2203_);
lean_dec(v_k_2203_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim(lean_object* v_motive_2205_, lean_object* v_ctorIdx_2206_, uint8_t v_t_2207_, lean_object* v_h_2208_, lean_object* v_k_2209_){
_start:
{
lean_inc(v_k_2209_);
return v_k_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ctorElim___boxed(lean_object* v_motive_2210_, lean_object* v_ctorIdx_2211_, lean_object* v_t_2212_, lean_object* v_h_2213_, lean_object* v_k_2214_){
_start:
{
uint8_t v_t_boxed_2215_; lean_object* v_res_2216_; 
v_t_boxed_2215_ = lean_unbox(v_t_2212_);
v_res_2216_ = l_Lean_JsonRpc_MessageKind_ctorElim(v_motive_2210_, v_ctorIdx_2211_, v_t_boxed_2215_, v_h_2213_, v_k_2214_);
lean_dec(v_k_2214_);
lean_dec(v_ctorIdx_2211_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___redArg(lean_object* v_request_2217_){
_start:
{
lean_inc(v_request_2217_);
return v_request_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___redArg___boxed(lean_object* v_request_2218_){
_start:
{
lean_object* v_res_2219_; 
v_res_2219_ = l_Lean_JsonRpc_MessageKind_request_elim___redArg(v_request_2218_);
lean_dec(v_request_2218_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim(lean_object* v_motive_2220_, uint8_t v_t_2221_, lean_object* v_h_2222_, lean_object* v_request_2223_){
_start:
{
lean_inc(v_request_2223_);
return v_request_2223_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_request_elim___boxed(lean_object* v_motive_2224_, lean_object* v_t_2225_, lean_object* v_h_2226_, lean_object* v_request_2227_){
_start:
{
uint8_t v_t_boxed_2228_; lean_object* v_res_2229_; 
v_t_boxed_2228_ = lean_unbox(v_t_2225_);
v_res_2229_ = l_Lean_JsonRpc_MessageKind_request_elim(v_motive_2224_, v_t_boxed_2228_, v_h_2226_, v_request_2227_);
lean_dec(v_request_2227_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___redArg(lean_object* v_notification_2230_){
_start:
{
lean_inc(v_notification_2230_);
return v_notification_2230_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___redArg___boxed(lean_object* v_notification_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lean_JsonRpc_MessageKind_notification_elim___redArg(v_notification_2231_);
lean_dec(v_notification_2231_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim(lean_object* v_motive_2233_, uint8_t v_t_2234_, lean_object* v_h_2235_, lean_object* v_notification_2236_){
_start:
{
lean_inc(v_notification_2236_);
return v_notification_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_notification_elim___boxed(lean_object* v_motive_2237_, lean_object* v_t_2238_, lean_object* v_h_2239_, lean_object* v_notification_2240_){
_start:
{
uint8_t v_t_boxed_2241_; lean_object* v_res_2242_; 
v_t_boxed_2241_ = lean_unbox(v_t_2238_);
v_res_2242_ = l_Lean_JsonRpc_MessageKind_notification_elim(v_motive_2237_, v_t_boxed_2241_, v_h_2239_, v_notification_2240_);
lean_dec(v_notification_2240_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___redArg(lean_object* v_response_2243_){
_start:
{
lean_inc(v_response_2243_);
return v_response_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___redArg___boxed(lean_object* v_response_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l_Lean_JsonRpc_MessageKind_response_elim___redArg(v_response_2244_);
lean_dec(v_response_2244_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim(lean_object* v_motive_2246_, uint8_t v_t_2247_, lean_object* v_h_2248_, lean_object* v_response_2249_){
_start:
{
lean_inc(v_response_2249_);
return v_response_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_response_elim___boxed(lean_object* v_motive_2250_, lean_object* v_t_2251_, lean_object* v_h_2252_, lean_object* v_response_2253_){
_start:
{
uint8_t v_t_boxed_2254_; lean_object* v_res_2255_; 
v_t_boxed_2254_ = lean_unbox(v_t_2251_);
v_res_2255_ = l_Lean_JsonRpc_MessageKind_response_elim(v_motive_2250_, v_t_boxed_2254_, v_h_2252_, v_response_2253_);
lean_dec(v_response_2253_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___redArg(lean_object* v_responseError_2256_){
_start:
{
lean_inc(v_responseError_2256_);
return v_responseError_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___redArg___boxed(lean_object* v_responseError_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Lean_JsonRpc_MessageKind_responseError_elim___redArg(v_responseError_2257_);
lean_dec(v_responseError_2257_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim(lean_object* v_motive_2259_, uint8_t v_t_2260_, lean_object* v_h_2261_, lean_object* v_responseError_2262_){
_start:
{
lean_inc(v_responseError_2262_);
return v_responseError_2262_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_responseError_elim___boxed(lean_object* v_motive_2263_, lean_object* v_t_2264_, lean_object* v_h_2265_, lean_object* v_responseError_2266_){
_start:
{
uint8_t v_t_boxed_2267_; lean_object* v_res_2268_; 
v_t_boxed_2267_ = lean_unbox(v_t_2264_);
v_res_2268_ = l_Lean_JsonRpc_MessageKind_responseError_elim(v_motive_2263_, v_t_boxed_2267_, v_h_2265_, v_responseError_2266_);
lean_dec(v_responseError_2266_);
return v_res_2268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_JsonRpc_instFromJsonMessageKind_fromJson(lean_object* v_json_2289_){
_start:
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Lean_Json_getTag_x3f(v_json_2289_);
if (!lean_is_scalar(v___x_2290_))
{
lean_object* v_val_2292_; lean_object* v___x_2293_; uint8_t v___x_2294_; 
v_val_2292_ = lean_ctor_get(v___x_2290_, 0);
lean_inc(v_val_2292_);
lean_dec_ref_known(v___x_2290_, 1);
v___x_2293_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__1));
v___x_2294_ = lean_string_dec_eq(v_val_2292_, v___x_2293_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; uint8_t v___x_2296_; 
v___x_2295_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__2));
v___x_2296_ = lean_string_dec_eq(v_val_2292_, v___x_2295_);
if (v___x_2296_ == 0)
{
lean_object* v___x_2297_; uint8_t v___x_2298_; 
v___x_2297_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__3));
v___x_2298_ = lean_string_dec_eq(v_val_2292_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; uint8_t v___x_2300_; 
v___x_2299_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__4));
v___x_2300_ = lean_string_dec_eq(v_val_2292_, v___x_2299_);
lean_dec(v_val_2292_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; 
v___x_2301_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2301_);
lean_dec_ref(v___x_2301_);
return _res;
}
else
{
lean_object* v___x_2302_; 
v___x_2302_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2302_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2302_);
lean_dec_ref(v___x_2302_);
return _res;
}
}
else
{
lean_object* v___x_2303_; 
lean_dec(v_val_2292_);
v___x_2303_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2303_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2303_);
lean_dec_ref(v___x_2303_);
return _res;
}
}
else
{
lean_object* v___x_2304_; 
lean_dec(v_val_2292_);
v___x_2304_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__8));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2304_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2304_);
lean_dec_ref(v___x_2304_);
return _res;
}
}
else
{
lean_object* v___x_2305_; 
lean_dec(v_val_2292_);
v___x_2305_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__9));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2305_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2305_);
lean_dec_ref(v___x_2305_);
return _res;
}
}
else
{
lean_object* v___x_2291_; 
v___x_2291_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2291_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2291_);
lean_dec_ref(v___x_2291_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instFromJsonMessageKind_fromJson___boxed(lean_object* v_json_2306_){
_start:
{
lean_object* v_res_2307_; 
{
struct lean_results_1 _res = l_Lean_JsonRpc_instFromJsonMessageKind_fromJson(v_json_2306_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson(uint8_t v_x_2318_){
_start:
{
switch(v_x_2318_)
{
case 0:
{
lean_object* v___x_2319_; 
v___x_2319_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__0));
return v___x_2319_;
}
case 1:
{
lean_object* v___x_2320_; 
v___x_2320_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__1));
return v___x_2320_;
}
case 2:
{
lean_object* v___x_2321_; 
v___x_2321_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__2));
return v___x_2321_;
}
case 3:
{
lean_object* v___x_2322_; 
v___x_2322_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessageKind_toJson___closed__3));
return v___x_2322_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_instToJsonMessageKind_toJson___boxed(lean_object* v_x_2323_){
_start:
{
uint8_t v_x_84__boxed_2324_; lean_object* v_res_2325_; 
v_x_84__boxed_2324_ = lean_unbox(v_x_2323_);
v_res_2325_ = l_Lean_JsonRpc_instToJsonMessageKind_toJson(v_x_84__boxed_2324_);
return v_res_2325_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonRpc_MessageKind_ofMessage(lean_object* v_x_2328_){
_start:
{
switch(lean_ptr_tag(v_x_2328_))
{
case 0:
{
uint8_t v___x_2329_; 
v___x_2329_ = 0;
return v___x_2329_;
}
case 1:
{
uint8_t v___x_2330_; 
v___x_2330_ = 1;
return v___x_2330_;
}
case 2:
{
uint8_t v___x_2331_; 
v___x_2331_ = 2;
return v___x_2331_;
}
case 3:
{
uint8_t v___x_2332_; 
v___x_2332_ = 3;
return v___x_2332_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonRpc_MessageKind_ofMessage___boxed(lean_object* v_x_2333_){
_start:
{
uint8_t v_res_2334_; lean_object* v_r_2335_; 
v_res_2334_ = l_Lean_JsonRpc_MessageKind_ofMessage(v_x_2333_);
lean_dec_ref(v_x_2333_);
v_r_2335_ = lean_box(v_res_2334_);
return v_r_2335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0(lean_object* v_j_2336_, lean_object* v_k_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_Json_getObjValD(v_j_2336_, v_k_2337_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_2338_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0___boxed(lean_object* v_j_2341_, lean_object* v_k_2342_){
_start:
{
lean_object* v_res_2343_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0(v_j_2341_, v_k_2342_);
v_res_2343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2343_, 0, _res.v0);
}
lean_dec_ref(v_k_2342_);
lean_dec(v_j_2341_);
return v_res_2343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readMessage(lean_object* v_h_2346_, lean_object* v_nBytes_2347_){
_start:
{
lean_object* v___y_2349_; uint8_t v___y_2350_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readJson(v_h_2346_, v_nBytes_2347_);
v___y_2349_ = _res.v0;
v___y_2350_ = _res.v1;
}
if (v___y_2350_ == 0)
{
uint8_t v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v_a_2364_; lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; 
v___x_2375_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_2349_, v___x_2375_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
v_a_2364_ = v___y_2376_;
goto v___jp_2363_;
}
else
{
if (lean_obj_tag(v___y_2376_) == 3)
{
lean_object* v_s_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2432_; 
v_s_2378_ = lean_ctor_get(v___y_2376_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___y_2376_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2380_ = v___y_2376_;
v_isShared_2381_ = v_isSharedCheck_2432_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_s_2378_);
lean_dec(v___y_2376_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2432_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; uint8_t v___x_2383_; 
v___x_2382_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__1));
v___x_2383_ = lean_string_dec_eq(v_s_2378_, v___x_2382_);
lean_dec_ref(v_s_2378_);
if (v___x_2383_ == 0)
{
lean_del_object(v___x_2380_);
goto v___jp_2373_;
}
else
{
lean_object* v___x_2384_; lean_object* v___y_2385_; uint8_t v___y_2386_; 
v___x_2384_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__0(v___y_2349_, v___x_2384_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
goto v___jp_2406_;
}
else
{
lean_object* v___x_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; 
v___x_2420_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_2349_, v___x_2420_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
if (v___y_2422_ == 0)
{
lean_dec(v___y_2421_);
goto v___jp_2406_;
}
else
{
lean_object* v___y_2424_; lean_object* v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; 
lean_del_object(v___x_2380_);
v___x_2427_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0(v___y_2349_, v___x_2427_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
lean_dec(v___y_2349_);
if (v___y_2429_ == 0)
{
lean_object* v___x_2430_; 
lean_dec(v___y_2428_);
v___x_2430_ = lean_box(0);
v___y_2424_ = v___x_2430_;
goto v___jp_2423_;
}
else
{
lean_object* v___x_2431_; 
v___x_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2431_, 0, v___y_2428_);
v___y_2424_ = v___x_2431_;
goto v___jp_2423_;
}
v___jp_2423_:
{
lean_object* v___x_2425_; uint8_t v_tag_2426_; 
v___x_2425_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2425_, 0, v___y_2385_);
lean_ctor_set(v___x_2425_, 1, v___y_2421_);
lean_ctor_set(v___x_2425_, 2, v___y_2424_);
v_tag_2426_ = 0;
struct lean_results_1 _res = {v___x_2425_, v_tag_2426_};
return _res;
}
}
}
v___jp_2387_:
{
if (v___y_2386_ == 0)
{
lean_del_object(v___x_2380_);
v_a_2364_ = v___y_2385_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; 
v___x_2388_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_2349_, v___x_2388_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
lean_dec(v___y_2385_);
lean_del_object(v___x_2380_);
v_a_2364_ = v___y_2389_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2391_; lean_object* v___y_2392_; uint8_t v___y_2393_; 
v___x_2391_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__1(v___y_2389_, v___x_2391_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
if (v___y_2393_ == 0)
{
lean_dec(v___y_2389_);
lean_dec(v___y_2385_);
lean_del_object(v___x_2380_);
v_a_2364_ = v___y_2392_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2394_; lean_object* v___y_2395_; uint8_t v___y_2396_; 
v___x_2394_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_2389_, v___x_2394_);
v___y_2395_ = _res.v0;
v___y_2396_ = _res.v1;
}
if (v___y_2396_ == 0)
{
lean_dec(v___y_2392_);
lean_dec(v___y_2389_);
lean_dec(v___y_2385_);
lean_del_object(v___x_2380_);
v_a_2364_ = v___y_2395_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2397_; lean_object* v___y_2398_; uint8_t v___y_2399_; 
lean_dec(v___y_2349_);
v___x_2397_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_2389_, v___x_2397_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
lean_dec(v___y_2389_);
if (v___y_2399_ == 0)
{
lean_object* v___x_2400_; uint8_t v___x_2401_; 
lean_dec(v___y_2398_);
lean_del_object(v___x_2380_);
v___x_2400_ = lean_box(0);
v___x_2401_ = lean_unbox(v___y_2392_);
lean_dec(v___y_2392_);
v___y_2352_ = v___x_2401_;
v___y_2353_ = v___y_2395_;
v___y_2354_ = v___y_2385_;
v___y_2355_ = v___x_2400_;
goto v___jp_2351_;
}
else
{
lean_object* v___x_2403_; 
if (v_isShared_2381_ == 0)
{
lean_ctor_set_tag(v___x_2380_, 1);
lean_ctor_set(v___x_2380_, 0, v___y_2398_);
v___x_2403_ = v___x_2380_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___y_2398_);
v___x_2403_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
uint8_t v___x_2404_; 
v___x_2404_ = lean_unbox(v___y_2392_);
lean_dec(v___y_2392_);
v___y_2352_ = v___x_2404_;
v___y_2353_ = v___y_2395_;
v___y_2354_ = v___y_2385_;
v___y_2355_ = v___x_2403_;
goto v___jp_2351_;
}
}
}
}
}
}
}
v___jp_2406_:
{
lean_object* v___x_2407_; lean_object* v___y_2408_; uint8_t v___y_2409_; 
v___x_2407_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lean_Data_JsonRpc_0__Lean_JsonRpc_messageMetaDataParser_spec__2(v___y_2349_, v___x_2407_);
v___y_2408_ = _res.v0;
v___y_2409_ = _res.v1;
}
if (v___y_2409_ == 0)
{
lean_dec(v___y_2408_);
if (v___y_2386_ == 0)
{
goto v___jp_2387_;
}
else
{
lean_object* v___x_2410_; lean_object* v___y_2411_; uint8_t v___y_2412_; 
v___x_2410_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_2349_, v___x_2410_);
v___y_2411_ = _res.v0;
v___y_2412_ = _res.v1;
}
if (v___y_2412_ == 0)
{
lean_dec(v___y_2411_);
goto v___jp_2387_;
}
else
{
lean_object* v___x_2413_; uint8_t v_tag_2414_; 
lean_del_object(v___x_2380_);
lean_dec(v___y_2349_);
v___x_2413_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___y_2385_);
lean_ctor_set(v___x_2413_, 1, v___y_2411_);
v_tag_2414_ = 0;
struct lean_results_1 _res = {v___x_2413_, v_tag_2414_};
return _res;
}
}
}
else
{
lean_object* v___x_2415_; lean_object* v___y_2416_; uint8_t v___y_2417_; 
lean_dec(v___y_2385_);
lean_del_object(v___x_2380_);
v___x_2415_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_IO_FS_Stream_readMessage_spec__0(v___y_2349_, v___x_2415_);
v___y_2416_ = _res.v0;
v___y_2417_ = _res.v1;
}
lean_dec(v___y_2349_);
if (v___y_2417_ == 0)
{
lean_object* v___x_2418_; 
lean_dec(v___y_2416_);
v___x_2418_ = lean_box(0);
v___y_2359_ = v___y_2408_;
v___y_2360_ = v___x_2418_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2419_; 
v___x_2419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___y_2416_);
v___y_2359_ = v___y_2408_;
v___y_2360_ = v___x_2419_;
goto v___jp_2358_;
}
}
}
}
}
}
else
{
lean_dec(v___y_2376_);
goto v___jp_2373_;
}
}
v___jp_2351_:
{
lean_object* v___x_2356_; uint8_t v_tag_2357_; 
v___x_2356_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_2356_, 0, v___y_2354_);
lean_ctor_set(v___x_2356_, 1, v___y_2353_);
lean_ctor_set(v___x_2356_, 2, v___y_2355_);
lean_ctor_set_uint8(v___x_2356_, sizeof(void*)*3, v___y_2352_);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v___x_2356_, v_tag_2357_};
return _res;
}
v___jp_2358_:
{
lean_object* v___x_2361_; uint8_t v_tag_2362_; 
v___x_2361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___y_2359_);
lean_ctor_set(v___x_2361_, 1, v___y_2360_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
v___jp_2363_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v_tag_2372_; 
v___x_2365_ = ((lean_object*)(l_Lean_IO_FS_Stream_readMessage___closed__0));
v___x_2366_ = l_Lean_Json_compress(v___y_2349_);
v___x_2367_ = lean_string_append(v___x_2365_, v___x_2366_);
lean_dec_ref(v___x_2366_);
v___x_2368_ = ((lean_object*)(l_Lean_IO_FS_Stream_readMessage___closed__1));
v___x_2369_ = lean_string_append(v___x_2367_, v___x_2368_);
v___x_2370_ = lean_string_append(v___x_2369_, v_a_2364_);
lean_dec_ref(v_a_2364_);
v___x_2371_ = lean_mk_io_user_error(v___x_2370_);
v_tag_2372_ = 1;
struct lean_results_1 _res = {v___x_2371_, v_tag_2372_};
return _res;
}
v___jp_2373_:
{
lean_object* v___x_2374_; 
v___x_2374_ = ((lean_object*)(l_Lean_JsonRpc_instFromJsonMessage___lam__0___closed__0));
v_a_2364_ = v___x_2374_;
goto v___jp_2363_;
}
}
else
{
uint8_t v_tag_2433_; 
v_tag_2433_ = 1;
struct lean_results_1 _res = {v___y_2349_, v_tag_2433_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readMessage___boxed(lean_object* v_h_2434_, lean_object* v_nBytes_2435_, lean_object* v_a_2436_){
_start:
{
lean_object* v_res_2437_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readMessage(v_h_2434_, v_nBytes_2435_);
v_res_2437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2437_, 0, _res.v0);
}
lean_dec(v_nBytes_2435_);
return v_res_2437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readRequestAs___redArg(lean_object* v_h_2445_, lean_object* v_nBytes_2446_, lean_object* v_expectedMethod_2447_, lean_object* v_inst_2448_){
_start:
{
lean_object* v___x_2450_; lean_object* v___y_2451_; uint8_t v___y_2452_; 
v___x_2450_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__0));
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readMessage(v_h_2445_, v_nBytes_2446_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
if (v___y_2452_ == 0)
{
if (lean_obj_tag(v___y_2451_) == 0)
{
lean_object* v_id_2453_; lean_object* v_method_2454_; lean_object* v_params_x3f_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2488_; 
v_id_2453_ = lean_ctor_get(v___y_2451_, 0);
v_method_2454_ = lean_ctor_get(v___y_2451_, 1);
v_params_x3f_2455_ = lean_ctor_get(v___y_2451_, 2);
v_isSharedCheck_2488_ = !lean_is_exclusive(v___y_2451_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2457_ = v___y_2451_;
v_isShared_2458_ = v_isSharedCheck_2488_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_params_x3f_2455_);
lean_inc(v_method_2454_);
lean_inc(v_id_2453_);
lean_dec(v___y_2451_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2488_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
uint8_t v___x_2459_; 
v___x_2459_ = lean_string_dec_eq(v_method_2454_, v_expectedMethod_2447_);
if (v___x_2459_ == 0)
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; uint8_t v_tag_2468_; 
lean_del_object(v___x_2457_);
lean_dec(v_params_x3f_2455_);
lean_dec(v_id_2453_);
lean_dec_ref(v_inst_2448_);
v___x_2460_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__0));
v___x_2461_ = lean_string_append(v___x_2460_, v_expectedMethod_2447_);
lean_dec_ref(v_expectedMethod_2447_);
v___x_2462_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__1));
v___x_2463_ = lean_string_append(v___x_2461_, v___x_2462_);
v___x_2464_ = lean_string_append(v___x_2463_, v_method_2454_);
lean_dec_ref(v_method_2454_);
v___x_2465_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2));
v___x_2466_ = lean_string_append(v___x_2464_, v___x_2465_);
v___x_2467_ = lean_mk_io_user_error(v___x_2466_);
v_tag_2468_ = 1;
struct lean_results_1 _res = {v___x_2467_, v_tag_2468_};
return _res;
}
else
{
lean_object* v___x_2469_; lean_object* v___x_2470_; 
lean_dec_ref(v_method_2454_);
v___x_2469_ = l_Lean_Option_toJson___redArg(v___x_2450_, v_params_x3f_2455_);
lean_inc(v___x_2469_);
v___x_2470_ = lean_apply_1(v_inst_2448_, v___x_2469_);
if (lean_ptr_tag(v___x_2470_) == 0)
{
lean_object* v_a_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; uint8_t v_tag_2482_; 
lean_del_object(v___x_2457_);
lean_dec(v_id_2453_);
v_a_2471_ = lean_ctor_get(v___x_2470_, 0);
lean_inc(v_a_2471_);
lean_dec_ref_known(v___x_2470_, 1);
v___x_2472_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__3));
v___x_2473_ = l_Lean_Json_compress(v___x_2469_);
v___x_2474_ = lean_string_append(v___x_2472_, v___x_2473_);
lean_dec_ref(v___x_2473_);
v___x_2475_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__4));
v___x_2476_ = lean_string_append(v___x_2474_, v___x_2475_);
v___x_2477_ = lean_string_append(v___x_2476_, v_expectedMethod_2447_);
lean_dec_ref(v_expectedMethod_2447_);
v___x_2478_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5));
v___x_2479_ = lean_string_append(v___x_2477_, v___x_2478_);
v___x_2480_ = lean_string_append(v___x_2479_, v_a_2471_);
lean_dec(v_a_2471_);
v___x_2481_ = lean_mk_io_user_error(v___x_2480_);
v_tag_2482_ = 1;
struct lean_results_1 _res = {v___x_2481_, v_tag_2482_};
return _res;
}
else
{
lean_object* v_a_2483_; lean_object* v___x_2485_; 
lean_dec(v___x_2469_);
v_a_2483_ = lean_ctor_get(v___x_2470_, 0);
lean_inc(v_a_2483_);
lean_dec_ref_known(v___x_2470_, 1);
if (v_isShared_2458_ == 0)
{
lean_ctor_set(v___x_2457_, 2, v_a_2483_);
lean_ctor_set(v___x_2457_, 1, v_expectedMethod_2447_);
v___x_2485_ = v___x_2457_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v_id_2453_);
lean_ctor_set(v_reuseFailAlloc_2487_, 1, v_expectedMethod_2447_);
lean_ctor_set(v_reuseFailAlloc_2487_, 2, v_a_2483_);
v___x_2485_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
uint8_t v_tag_2486_; 
v_tag_2486_ = 0;
struct lean_results_1 _res = {v___x_2485_, v_tag_2486_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___y_2492_; 
lean_dec_ref(v_inst_2448_);
lean_dec_ref(v_expectedMethod_2447_);
v___x_2489_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__6));
v___x_2490_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3));
switch(lean_obj_tag(v___y_2451_))
{
case 0:
{
lean_object* v_id_2501_; lean_object* v_method_2502_; lean_object* v_params_x3f_2503_; lean_object* v___x_2504_; lean_object* v___y_2506_; 
v_id_2501_ = lean_ctor_get(v___y_2451_, 0);
lean_inc(v_id_2501_);
v_method_2502_ = lean_ctor_get(v___y_2451_, 1);
lean_inc_ref(v_method_2502_);
v_params_x3f_2503_ = lean_ctor_get(v___y_2451_, 2);
lean_inc(v_params_x3f_2503_);
lean_dec_ref_known(v___y_2451_, 3);
v___x_2504_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2501_) == 0)
{
lean_object* v_s_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2524_; 
v_s_2517_ = lean_ctor_get(v_id_2501_, 0);
v_isSharedCheck_2524_ = !lean_is_exclusive(v_id_2501_);
if (v_isSharedCheck_2524_ == 0)
{
v___x_2519_ = v_id_2501_;
v_isShared_2520_ = v_isSharedCheck_2524_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_s_2517_);
lean_dec(v_id_2501_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2524_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2522_; 
if (v_isShared_2520_ == 0)
{
lean_ctor_set_tag(v___x_2519_, 3);
v___x_2522_ = v___x_2519_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v_s_2517_);
v___x_2522_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
v___y_2506_ = v___x_2522_;
goto v___jp_2505_;
}
}
}
else
{
lean_object* v_n_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2532_; 
v_n_2525_ = lean_ctor_get(v_id_2501_, 0);
v_isSharedCheck_2532_ = !lean_is_exclusive(v_id_2501_);
if (v_isSharedCheck_2532_ == 0)
{
v___x_2527_ = v_id_2501_;
v_isShared_2528_ = v_isSharedCheck_2532_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_n_2525_);
lean_dec(v_id_2501_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2532_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v___x_2530_; 
if (v_isShared_2528_ == 0)
{
lean_ctor_set_tag(v___x_2527_, 2);
v___x_2530_ = v___x_2527_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v_n_2525_);
v___x_2530_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
v___y_2506_ = v___x_2530_;
goto v___jp_2505_;
}
}
}
v___jp_2505_:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2504_);
lean_ctor_set(v___x_2507_, 1, v___y_2506_);
v___x_2508_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2509_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2509_, 0, v_method_2502_);
v___x_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2508_);
lean_ctor_set(v___x_2510_, 1, v___x_2509_);
v___x_2511_ = lean_box(0);
v___x_2512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2510_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
v___x_2513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2507_);
lean_ctor_set(v___x_2513_, 1, v___x_2512_);
v___x_2514_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2515_ = l_Lean_Json_opt___redArg(v___x_2450_, v___x_2514_, v_params_x3f_2503_);
v___x_2516_ = l_List_appendTR___redArg(v___x_2513_, v___x_2515_);
v___y_2492_ = v___x_2516_;
goto v___jp_2491_;
}
}
case 1:
{
lean_object* v_method_2533_; lean_object* v_params_x3f_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v_method_2533_ = lean_ctor_get(v___y_2451_, 0);
lean_inc_ref(v_method_2533_);
v_params_x3f_2534_ = lean_ctor_get(v___y_2451_, 1);
lean_inc(v_params_x3f_2534_);
lean_dec_ref_known(v___y_2451_, 2);
v___x_2535_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2536_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2536_, 0, v_method_2533_);
v___x_2537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2537_, 0, v___x_2535_);
lean_ctor_set(v___x_2537_, 1, v___x_2536_);
v___x_2538_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2539_ = l_Lean_Json_opt___redArg(v___x_2450_, v___x_2538_, v_params_x3f_2534_);
v___x_2540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2537_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
v___y_2492_ = v___x_2540_;
goto v___jp_2491_;
}
case 2:
{
lean_object* v_id_2541_; lean_object* v_result_2542_; lean_object* v___x_2543_; lean_object* v___y_2545_; 
v_id_2541_ = lean_ctor_get(v___y_2451_, 0);
lean_inc(v_id_2541_);
v_result_2542_ = lean_ctor_get(v___y_2451_, 1);
lean_inc(v_result_2542_);
lean_dec_ref_known(v___y_2451_, 2);
v___x_2543_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2541_) == 0)
{
lean_object* v_s_2552_; lean_object* v___x_2554_; uint8_t v_isShared_2555_; uint8_t v_isSharedCheck_2559_; 
v_s_2552_ = lean_ctor_get(v_id_2541_, 0);
v_isSharedCheck_2559_ = !lean_is_exclusive(v_id_2541_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2554_ = v_id_2541_;
v_isShared_2555_ = v_isSharedCheck_2559_;
goto v_resetjp_2553_;
}
else
{
lean_inc(v_s_2552_);
lean_dec(v_id_2541_);
v___x_2554_ = lean_box(0);
v_isShared_2555_ = v_isSharedCheck_2559_;
goto v_resetjp_2553_;
}
v_resetjp_2553_:
{
lean_object* v___x_2557_; 
if (v_isShared_2555_ == 0)
{
lean_ctor_set_tag(v___x_2554_, 3);
v___x_2557_ = v___x_2554_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v_s_2552_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
v___y_2545_ = v___x_2557_;
goto v___jp_2544_;
}
}
}
else
{
lean_object* v_n_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2567_; 
v_n_2560_ = lean_ctor_get(v_id_2541_, 0);
v_isSharedCheck_2567_ = !lean_is_exclusive(v_id_2541_);
if (v_isSharedCheck_2567_ == 0)
{
v___x_2562_ = v_id_2541_;
v_isShared_2563_ = v_isSharedCheck_2567_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_n_2560_);
lean_dec(v_id_2541_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2567_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2565_; 
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 2);
v___x_2565_ = v___x_2562_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v_n_2560_);
v___x_2565_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
v___y_2545_ = v___x_2565_;
goto v___jp_2544_;
}
}
}
v___jp_2544_:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2543_);
lean_ctor_set(v___x_2546_, 1, v___y_2545_);
v___x_2547_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_2548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
lean_ctor_set(v___x_2548_, 1, v_result_2542_);
v___x_2549_ = lean_box(0);
v___x_2550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2548_);
lean_ctor_set(v___x_2550_, 1, v___x_2549_);
v___x_2551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2551_, 0, v___x_2546_);
lean_ctor_set(v___x_2551_, 1, v___x_2550_);
v___y_2492_ = v___x_2551_;
goto v___jp_2491_;
}
}
case 3:
{
lean_object* v_id_2568_; uint8_t v_code_2569_; lean_object* v_message_2570_; lean_object* v_data_x3f_2571_; lean_object* v___x_2572_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___x_2592_; lean_object* v___y_2594_; 
v_id_2568_ = lean_ctor_get(v___y_2451_, 0);
lean_inc(v_id_2568_);
v_code_2569_ = lean_ctor_get_uint8(v___y_2451_, sizeof(void*)*3);
v_message_2570_ = lean_ctor_get(v___y_2451_, 1);
lean_inc_ref(v_message_2570_);
v_data_x3f_2571_ = lean_ctor_get(v___y_2451_, 2);
lean_inc(v_data_x3f_2571_);
lean_dec_ref_known(v___y_2451_, 3);
v___x_2572_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__1));
v___x_2592_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2568_) == 0)
{
lean_object* v_s_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2617_; 
v_s_2610_ = lean_ctor_get(v_id_2568_, 0);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_id_2568_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2612_ = v_id_2568_;
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_s_2610_);
lean_dec(v_id_2568_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2615_; 
if (v_isShared_2613_ == 0)
{
lean_ctor_set_tag(v___x_2612_, 3);
v___x_2615_ = v___x_2612_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v_s_2610_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
v___y_2594_ = v___x_2615_;
goto v___jp_2593_;
}
}
}
else
{
lean_object* v_n_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2625_; 
v_n_2618_ = lean_ctor_get(v_id_2568_, 0);
v_isSharedCheck_2625_ = !lean_is_exclusive(v_id_2568_);
if (v_isSharedCheck_2625_ == 0)
{
v___x_2620_ = v_id_2568_;
v_isShared_2621_ = v_isSharedCheck_2625_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_n_2618_);
lean_dec(v_id_2568_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2625_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2623_; 
if (v_isShared_2621_ == 0)
{
lean_ctor_set_tag(v___x_2620_, 2);
v___x_2623_ = v___x_2620_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v_n_2618_);
v___x_2623_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
v___y_2594_ = v___x_2623_;
goto v___jp_2593_;
}
}
}
v___jp_2573_:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
lean_inc(v___y_2577_);
lean_inc_ref(v___y_2575_);
v___x_2578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2578_, 0, v___y_2575_);
lean_ctor_set(v___x_2578_, 1, v___y_2577_);
v___x_2579_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
v___x_2580_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2580_, 0, v_message_2570_);
v___x_2581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2579_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
v___x_2582_ = lean_box(0);
v___x_2583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2581_);
lean_ctor_set(v___x_2583_, 1, v___x_2582_);
v___x_2584_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2578_);
lean_ctor_set(v___x_2584_, 1, v___x_2583_);
v___x_2585_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
v___x_2586_ = l_Lean_Json_opt___redArg(v___x_2572_, v___x_2585_, v_data_x3f_2571_);
v___x_2587_ = l_List_appendTR___redArg(v___x_2584_, v___x_2586_);
v___x_2588_ = l_Lean_Json_mkObj(v___x_2587_);
lean_dec(v___x_2587_);
lean_inc_ref(v___y_2576_);
v___x_2589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2589_, 0, v___y_2576_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
v___x_2590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2589_);
lean_ctor_set(v___x_2590_, 1, v___x_2582_);
v___x_2591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2591_, 0, v___y_2574_);
lean_ctor_set(v___x_2591_, 1, v___x_2590_);
v___y_2492_ = v___x_2591_;
goto v___jp_2491_;
}
v___jp_2593_:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2592_);
lean_ctor_set(v___x_2595_, 1, v___y_2594_);
v___x_2596_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_2597_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
switch(v_code_2569_)
{
case 0:
{
lean_object* v___x_2598_; 
v___x_2598_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2598_;
goto v___jp_2573_;
}
case 1:
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2599_;
goto v___jp_2573_;
}
case 2:
{
lean_object* v___x_2600_; 
v___x_2600_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2600_;
goto v___jp_2573_;
}
case 3:
{
lean_object* v___x_2601_; 
v___x_2601_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2601_;
goto v___jp_2573_;
}
case 4:
{
lean_object* v___x_2602_; 
v___x_2602_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2602_;
goto v___jp_2573_;
}
case 5:
{
lean_object* v___x_2603_; 
v___x_2603_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2603_;
goto v___jp_2573_;
}
case 6:
{
lean_object* v___x_2604_; 
v___x_2604_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2604_;
goto v___jp_2573_;
}
case 7:
{
lean_object* v___x_2605_; 
v___x_2605_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2605_;
goto v___jp_2573_;
}
case 8:
{
lean_object* v___x_2606_; 
v___x_2606_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2606_;
goto v___jp_2573_;
}
case 9:
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2607_;
goto v___jp_2573_;
}
case 10:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2608_;
goto v___jp_2573_;
}
case 11:
{
lean_object* v___x_2609_; 
v___x_2609_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
v___y_2574_ = v___x_2595_;
v___y_2575_ = v___x_2597_;
v___y_2576_ = v___x_2596_;
v___y_2577_ = v___x_2609_;
goto v___jp_2573_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2491_:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v_tag_2500_; 
v___x_2493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2490_);
lean_ctor_set(v___x_2493_, 1, v___y_2492_);
v___x_2494_ = l_Lean_Json_mkObj(v___x_2493_);
lean_dec_ref_known(v___x_2493_, 2);
v___x_2495_ = l_Lean_Json_compress(v___x_2494_);
v___x_2496_ = lean_string_append(v___x_2489_, v___x_2495_);
lean_dec_ref(v___x_2495_);
v___x_2497_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2));
v___x_2498_ = lean_string_append(v___x_2496_, v___x_2497_);
v___x_2499_ = lean_mk_io_user_error(v___x_2498_);
v_tag_2500_ = 1;
struct lean_results_1 _res = {v___x_2499_, v_tag_2500_};
return _res;
}
}
}
else
{
uint8_t v_tag_2626_; 
lean_dec_ref(v_inst_2448_);
lean_dec_ref(v_expectedMethod_2447_);
v_tag_2626_ = 1;
struct lean_results_1 _res = {v___y_2451_, v_tag_2626_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readRequestAs___redArg___boxed(lean_object* v_h_2627_, lean_object* v_nBytes_2628_, lean_object* v_expectedMethod_2629_, lean_object* v_inst_2630_, lean_object* v_a_2631_){
_start:
{
lean_object* v_res_2632_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readRequestAs___redArg(v_h_2627_, v_nBytes_2628_, v_expectedMethod_2629_, v_inst_2630_);
v_res_2632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2632_, 0, _res.v0);
}
lean_dec(v_nBytes_2628_);
return v_res_2632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readRequestAs(lean_object* v_h_2633_, lean_object* v_nBytes_2634_, lean_object* v_expectedMethod_2635_, lean_object* v_00_u03b1_2636_, lean_object* v_inst_2637_){
_start:
{
return l_Lean_IO_FS_Stream_readRequestAs___redArg(v_h_2633_, v_nBytes_2634_, v_expectedMethod_2635_, v_inst_2637_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readRequestAs___boxed(lean_object* v_h_2641_, lean_object* v_nBytes_2642_, lean_object* v_expectedMethod_2643_, lean_object* v_00_u03b1_2644_, lean_object* v_inst_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v_res_2647_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readRequestAs(v_h_2641_, v_nBytes_2642_, v_expectedMethod_2643_, v_00_u03b1_2644_, v_inst_2645_);
v_res_2647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2647_, 0, _res.v0);
}
lean_dec(v_nBytes_2642_);
return v_res_2647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readNotificationAs___redArg(lean_object* v_h_2649_, lean_object* v_nBytes_2650_, lean_object* v_expectedMethod_2651_, lean_object* v_inst_2652_){
_start:
{
lean_object* v___x_2654_; lean_object* v___y_2655_; uint8_t v___y_2656_; 
v___x_2654_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__0));
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readMessage(v_h_2649_, v_nBytes_2650_);
v___y_2655_ = _res.v0;
v___y_2656_ = _res.v1;
}
if (v___y_2656_ == 0)
{
if (lean_obj_tag(v___y_2655_) == 1)
{
lean_object* v_method_2657_; lean_object* v_params_x3f_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2691_; 
v_method_2657_ = lean_ctor_get(v___y_2655_, 0);
v_params_x3f_2658_ = lean_ctor_get(v___y_2655_, 1);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___y_2655_);
if (v_isSharedCheck_2691_ == 0)
{
v___x_2660_ = v___y_2655_;
v_isShared_2661_ = v_isSharedCheck_2691_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_params_x3f_2658_);
lean_inc(v_method_2657_);
lean_dec(v___y_2655_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2691_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
uint8_t v___x_2662_; 
v___x_2662_ = lean_string_dec_eq(v_method_2657_, v_expectedMethod_2651_);
if (v___x_2662_ == 0)
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; uint8_t v_tag_2671_; 
lean_del_object(v___x_2660_);
lean_dec(v_params_x3f_2658_);
lean_dec_ref(v_inst_2652_);
v___x_2663_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__0));
v___x_2664_ = lean_string_append(v___x_2663_, v_expectedMethod_2651_);
lean_dec_ref(v_expectedMethod_2651_);
v___x_2665_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__1));
v___x_2666_ = lean_string_append(v___x_2664_, v___x_2665_);
v___x_2667_ = lean_string_append(v___x_2666_, v_method_2657_);
lean_dec_ref(v_method_2657_);
v___x_2668_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2));
v___x_2669_ = lean_string_append(v___x_2667_, v___x_2668_);
v___x_2670_ = lean_mk_io_user_error(v___x_2669_);
v_tag_2671_ = 1;
struct lean_results_1 _res = {v___x_2670_, v_tag_2671_};
return _res;
}
else
{
lean_object* v___x_2672_; lean_object* v___x_2673_; 
lean_dec_ref(v_method_2657_);
v___x_2672_ = l_Lean_Option_toJson___redArg(v___x_2654_, v_params_x3f_2658_);
lean_inc(v___x_2672_);
v___x_2673_ = lean_apply_1(v_inst_2652_, v___x_2672_);
if (lean_ptr_tag(v___x_2673_) == 0)
{
lean_object* v_a_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; uint8_t v_tag_2685_; 
lean_del_object(v___x_2660_);
v_a_2674_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2674_);
lean_dec_ref_known(v___x_2673_, 1);
v___x_2675_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__3));
v___x_2676_ = l_Lean_Json_compress(v___x_2672_);
v___x_2677_ = lean_string_append(v___x_2675_, v___x_2676_);
lean_dec_ref(v___x_2676_);
v___x_2678_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__4));
v___x_2679_ = lean_string_append(v___x_2677_, v___x_2678_);
v___x_2680_ = lean_string_append(v___x_2679_, v_expectedMethod_2651_);
lean_dec_ref(v_expectedMethod_2651_);
v___x_2681_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5));
v___x_2682_ = lean_string_append(v___x_2680_, v___x_2681_);
v___x_2683_ = lean_string_append(v___x_2682_, v_a_2674_);
lean_dec(v_a_2674_);
v___x_2684_ = lean_mk_io_user_error(v___x_2683_);
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___x_2684_, v_tag_2685_};
return _res;
}
else
{
lean_object* v_a_2686_; lean_object* v___x_2688_; 
lean_dec(v___x_2672_);
v_a_2686_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2686_);
lean_dec_ref_known(v___x_2673_, 1);
if (v_isShared_2661_ == 0)
{
lean_ctor_set_tag(v___x_2660_, 0);
lean_ctor_set(v___x_2660_, 1, v_a_2686_);
lean_ctor_set(v___x_2660_, 0, v_expectedMethod_2651_);
v___x_2688_ = v___x_2660_;
goto v_reusejp_2687_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_expectedMethod_2651_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v_a_2686_);
v___x_2688_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2687_;
}
v_reusejp_2687_:
{
uint8_t v_tag_2689_; 
v_tag_2689_ = 0;
struct lean_results_1 _res = {v___x_2688_, v_tag_2689_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___y_2695_; 
lean_dec_ref(v_inst_2652_);
lean_dec_ref(v_expectedMethod_2651_);
v___x_2692_ = ((lean_object*)(l_Lean_IO_FS_Stream_readNotificationAs___redArg___closed__0));
v___x_2693_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3));
switch(lean_obj_tag(v___y_2655_))
{
case 0:
{
lean_object* v_id_2704_; lean_object* v_method_2705_; lean_object* v_params_x3f_2706_; lean_object* v___x_2707_; lean_object* v___y_2709_; 
v_id_2704_ = lean_ctor_get(v___y_2655_, 0);
lean_inc(v_id_2704_);
v_method_2705_ = lean_ctor_get(v___y_2655_, 1);
lean_inc_ref(v_method_2705_);
v_params_x3f_2706_ = lean_ctor_get(v___y_2655_, 2);
lean_inc(v_params_x3f_2706_);
lean_dec_ref_known(v___y_2655_, 3);
v___x_2707_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2704_) == 0)
{
lean_object* v_s_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2727_; 
v_s_2720_ = lean_ctor_get(v_id_2704_, 0);
v_isSharedCheck_2727_ = !lean_is_exclusive(v_id_2704_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2722_ = v_id_2704_;
v_isShared_2723_ = v_isSharedCheck_2727_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_s_2720_);
lean_dec(v_id_2704_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2727_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v___x_2725_; 
if (v_isShared_2723_ == 0)
{
lean_ctor_set_tag(v___x_2722_, 3);
v___x_2725_ = v___x_2722_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v_s_2720_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
v___y_2709_ = v___x_2725_;
goto v___jp_2708_;
}
}
}
else
{
lean_object* v_n_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
v_n_2728_ = lean_ctor_get(v_id_2704_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v_id_2704_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v_id_2704_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_n_2728_);
lean_dec(v_id_2704_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
lean_ctor_set_tag(v___x_2730_, 2);
v___x_2733_ = v___x_2730_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_n_2728_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
v___y_2709_ = v___x_2733_;
goto v___jp_2708_;
}
}
}
v___jp_2708_:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2707_);
lean_ctor_set(v___x_2710_, 1, v___y_2709_);
v___x_2711_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2712_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2712_, 0, v_method_2705_);
v___x_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2711_);
lean_ctor_set(v___x_2713_, 1, v___x_2712_);
v___x_2714_ = lean_box(0);
v___x_2715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2715_, 0, v___x_2713_);
lean_ctor_set(v___x_2715_, 1, v___x_2714_);
v___x_2716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2710_);
lean_ctor_set(v___x_2716_, 1, v___x_2715_);
v___x_2717_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2718_ = l_Lean_Json_opt___redArg(v___x_2654_, v___x_2717_, v_params_x3f_2706_);
v___x_2719_ = l_List_appendTR___redArg(v___x_2716_, v___x_2718_);
v___y_2695_ = v___x_2719_;
goto v___jp_2694_;
}
}
case 1:
{
lean_object* v_method_2736_; lean_object* v_params_x3f_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; 
v_method_2736_ = lean_ctor_get(v___y_2655_, 0);
lean_inc_ref(v_method_2736_);
v_params_x3f_2737_ = lean_ctor_get(v___y_2655_, 1);
lean_inc(v_params_x3f_2737_);
lean_dec_ref_known(v___y_2655_, 2);
v___x_2738_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2739_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2739_, 0, v_method_2736_);
v___x_2740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2738_);
lean_ctor_set(v___x_2740_, 1, v___x_2739_);
v___x_2741_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2742_ = l_Lean_Json_opt___redArg(v___x_2654_, v___x_2741_, v_params_x3f_2737_);
v___x_2743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2743_, 0, v___x_2740_);
lean_ctor_set(v___x_2743_, 1, v___x_2742_);
v___y_2695_ = v___x_2743_;
goto v___jp_2694_;
}
case 2:
{
lean_object* v_id_2744_; lean_object* v_result_2745_; lean_object* v___x_2746_; lean_object* v___y_2748_; 
v_id_2744_ = lean_ctor_get(v___y_2655_, 0);
lean_inc(v_id_2744_);
v_result_2745_ = lean_ctor_get(v___y_2655_, 1);
lean_inc(v_result_2745_);
lean_dec_ref_known(v___y_2655_, 2);
v___x_2746_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2744_) == 0)
{
lean_object* v_s_2755_; lean_object* v___x_2757_; uint8_t v_isShared_2758_; uint8_t v_isSharedCheck_2762_; 
v_s_2755_ = lean_ctor_get(v_id_2744_, 0);
v_isSharedCheck_2762_ = !lean_is_exclusive(v_id_2744_);
if (v_isSharedCheck_2762_ == 0)
{
v___x_2757_ = v_id_2744_;
v_isShared_2758_ = v_isSharedCheck_2762_;
goto v_resetjp_2756_;
}
else
{
lean_inc(v_s_2755_);
lean_dec(v_id_2744_);
v___x_2757_ = lean_box(0);
v_isShared_2758_ = v_isSharedCheck_2762_;
goto v_resetjp_2756_;
}
v_resetjp_2756_:
{
lean_object* v___x_2760_; 
if (v_isShared_2758_ == 0)
{
lean_ctor_set_tag(v___x_2757_, 3);
v___x_2760_ = v___x_2757_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v_s_2755_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
v___y_2748_ = v___x_2760_;
goto v___jp_2747_;
}
}
}
else
{
lean_object* v_n_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2770_; 
v_n_2763_ = lean_ctor_get(v_id_2744_, 0);
v_isSharedCheck_2770_ = !lean_is_exclusive(v_id_2744_);
if (v_isSharedCheck_2770_ == 0)
{
v___x_2765_ = v_id_2744_;
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
else
{
lean_inc(v_n_2763_);
lean_dec(v_id_2744_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
lean_object* v___x_2768_; 
if (v_isShared_2766_ == 0)
{
lean_ctor_set_tag(v___x_2765_, 2);
v___x_2768_ = v___x_2765_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v_n_2763_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
v___y_2748_ = v___x_2768_;
goto v___jp_2747_;
}
}
}
v___jp_2747_:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; 
v___x_2749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2746_);
lean_ctor_set(v___x_2749_, 1, v___y_2748_);
v___x_2750_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
lean_ctor_set(v___x_2751_, 1, v_result_2745_);
v___x_2752_ = lean_box(0);
v___x_2753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2751_);
lean_ctor_set(v___x_2753_, 1, v___x_2752_);
v___x_2754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2749_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___y_2695_ = v___x_2754_;
goto v___jp_2694_;
}
}
case 3:
{
lean_object* v_id_2771_; uint8_t v_code_2772_; lean_object* v_message_2773_; lean_object* v_data_x3f_2774_; lean_object* v___x_2775_; lean_object* v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2780_; lean_object* v___x_2795_; lean_object* v___y_2797_; 
v_id_2771_ = lean_ctor_get(v___y_2655_, 0);
lean_inc(v_id_2771_);
v_code_2772_ = lean_ctor_get_uint8(v___y_2655_, sizeof(void*)*3);
v_message_2773_ = lean_ctor_get(v___y_2655_, 1);
lean_inc_ref(v_message_2773_);
v_data_x3f_2774_ = lean_ctor_get(v___y_2655_, 2);
lean_inc(v_data_x3f_2774_);
lean_dec_ref_known(v___y_2655_, 3);
v___x_2775_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__1));
v___x_2795_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2771_) == 0)
{
lean_object* v_s_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2820_; 
v_s_2813_ = lean_ctor_get(v_id_2771_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_id_2771_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2815_ = v_id_2771_;
v_isShared_2816_ = v_isSharedCheck_2820_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_s_2813_);
lean_dec(v_id_2771_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2820_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v___x_2818_; 
if (v_isShared_2816_ == 0)
{
lean_ctor_set_tag(v___x_2815_, 3);
v___x_2818_ = v___x_2815_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_s_2813_);
v___x_2818_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
v___y_2797_ = v___x_2818_;
goto v___jp_2796_;
}
}
}
else
{
lean_object* v_n_2821_; lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2828_; 
v_n_2821_ = lean_ctor_get(v_id_2771_, 0);
v_isSharedCheck_2828_ = !lean_is_exclusive(v_id_2771_);
if (v_isSharedCheck_2828_ == 0)
{
v___x_2823_ = v_id_2771_;
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
else
{
lean_inc(v_n_2821_);
lean_dec(v_id_2771_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v___x_2826_; 
if (v_isShared_2824_ == 0)
{
lean_ctor_set_tag(v___x_2823_, 2);
v___x_2826_ = v___x_2823_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v_n_2821_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
v___y_2797_ = v___x_2826_;
goto v___jp_2796_;
}
}
}
v___jp_2776_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; 
lean_inc(v___y_2780_);
lean_inc_ref(v___y_2779_);
v___x_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2781_, 0, v___y_2779_);
lean_ctor_set(v___x_2781_, 1, v___y_2780_);
v___x_2782_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
v___x_2783_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2783_, 0, v_message_2773_);
v___x_2784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2784_, 0, v___x_2782_);
lean_ctor_set(v___x_2784_, 1, v___x_2783_);
v___x_2785_ = lean_box(0);
v___x_2786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2784_);
lean_ctor_set(v___x_2786_, 1, v___x_2785_);
v___x_2787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2781_);
lean_ctor_set(v___x_2787_, 1, v___x_2786_);
v___x_2788_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
v___x_2789_ = l_Lean_Json_opt___redArg(v___x_2775_, v___x_2788_, v_data_x3f_2774_);
v___x_2790_ = l_List_appendTR___redArg(v___x_2787_, v___x_2789_);
v___x_2791_ = l_Lean_Json_mkObj(v___x_2790_);
lean_dec(v___x_2790_);
lean_inc_ref(v___y_2778_);
v___x_2792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2792_, 0, v___y_2778_);
lean_ctor_set(v___x_2792_, 1, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2792_);
lean_ctor_set(v___x_2793_, 1, v___x_2785_);
v___x_2794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2794_, 0, v___y_2777_);
lean_ctor_set(v___x_2794_, 1, v___x_2793_);
v___y_2695_ = v___x_2794_;
goto v___jp_2694_;
}
v___jp_2796_:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2798_, 0, v___x_2795_);
lean_ctor_set(v___x_2798_, 1, v___y_2797_);
v___x_2799_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_2800_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
switch(v_code_2772_)
{
case 0:
{
lean_object* v___x_2801_; 
v___x_2801_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2801_;
goto v___jp_2776_;
}
case 1:
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2802_;
goto v___jp_2776_;
}
case 2:
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2803_;
goto v___jp_2776_;
}
case 3:
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2804_;
goto v___jp_2776_;
}
case 4:
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2805_;
goto v___jp_2776_;
}
case 5:
{
lean_object* v___x_2806_; 
v___x_2806_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2806_;
goto v___jp_2776_;
}
case 6:
{
lean_object* v___x_2807_; 
v___x_2807_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2807_;
goto v___jp_2776_;
}
case 7:
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2808_;
goto v___jp_2776_;
}
case 8:
{
lean_object* v___x_2809_; 
v___x_2809_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2809_;
goto v___jp_2776_;
}
case 9:
{
lean_object* v___x_2810_; 
v___x_2810_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2810_;
goto v___jp_2776_;
}
case 10:
{
lean_object* v___x_2811_; 
v___x_2811_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2811_;
goto v___jp_2776_;
}
case 11:
{
lean_object* v___x_2812_; 
v___x_2812_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
v___y_2777_ = v___x_2798_;
v___y_2778_ = v___x_2799_;
v___y_2779_ = v___x_2800_;
v___y_2780_ = v___x_2812_;
goto v___jp_2776_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2694_:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; uint8_t v_tag_2703_; 
v___x_2696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2693_);
lean_ctor_set(v___x_2696_, 1, v___y_2695_);
v___x_2697_ = l_Lean_Json_mkObj(v___x_2696_);
lean_dec_ref_known(v___x_2696_, 2);
v___x_2698_ = l_Lean_Json_compress(v___x_2697_);
v___x_2699_ = lean_string_append(v___x_2692_, v___x_2698_);
lean_dec_ref(v___x_2698_);
v___x_2700_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2));
v___x_2701_ = lean_string_append(v___x_2699_, v___x_2700_);
v___x_2702_ = lean_mk_io_user_error(v___x_2701_);
v_tag_2703_ = 1;
struct lean_results_1 _res = {v___x_2702_, v_tag_2703_};
return _res;
}
}
}
else
{
uint8_t v_tag_2829_; 
lean_dec_ref(v_inst_2652_);
lean_dec_ref(v_expectedMethod_2651_);
v_tag_2829_ = 1;
struct lean_results_1 _res = {v___y_2655_, v_tag_2829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readNotificationAs___redArg___boxed(lean_object* v_h_2830_, lean_object* v_nBytes_2831_, lean_object* v_expectedMethod_2832_, lean_object* v_inst_2833_, lean_object* v_a_2834_){
_start:
{
lean_object* v_res_2835_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readNotificationAs___redArg(v_h_2830_, v_nBytes_2831_, v_expectedMethod_2832_, v_inst_2833_);
v_res_2835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2835_, 0, _res.v0);
}
lean_dec(v_nBytes_2831_);
return v_res_2835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readNotificationAs(lean_object* v_h_2836_, lean_object* v_nBytes_2837_, lean_object* v_expectedMethod_2838_, lean_object* v_00_u03b1_2839_, lean_object* v_inst_2840_){
_start:
{
return l_Lean_IO_FS_Stream_readNotificationAs___redArg(v_h_2836_, v_nBytes_2837_, v_expectedMethod_2838_, v_inst_2840_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readNotificationAs___boxed(lean_object* v_h_2844_, lean_object* v_nBytes_2845_, lean_object* v_expectedMethod_2846_, lean_object* v_00_u03b1_2847_, lean_object* v_inst_2848_, lean_object* v_a_2849_){
_start:
{
lean_object* v_res_2850_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readNotificationAs(v_h_2844_, v_nBytes_2845_, v_expectedMethod_2846_, v_00_u03b1_2847_, v_inst_2848_);
v_res_2850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2850_, 0, _res.v0);
}
lean_dec(v_nBytes_2845_);
return v_res_2850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readResponseAs___redArg(lean_object* v_h_2855_, lean_object* v_nBytes_2856_, lean_object* v_expectedID_2857_, lean_object* v_inst_2858_){
_start:
{
lean_object* v___y_2860_; uint8_t v___y_2861_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readMessage(v_h_2855_, v_nBytes_2856_);
v___y_2860_ = _res.v0;
v___y_2861_ = _res.v1;
}
if (v___y_2861_ == 0)
{
lean_object* v___y_2863_; lean_object* v___y_2864_; 
if (lean_obj_tag(v___y_2860_) == 2)
{
lean_object* v_id_2868_; lean_object* v_result_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2908_; 
v_id_2868_ = lean_ctor_get(v___y_2860_, 0);
v_result_2869_ = lean_ctor_get(v___y_2860_, 1);
v_isSharedCheck_2908_ = !lean_is_exclusive(v___y_2860_);
if (v_isSharedCheck_2908_ == 0)
{
v___x_2871_ = v___y_2860_;
v_isShared_2872_ = v_isSharedCheck_2908_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_result_2869_);
lean_inc(v_id_2868_);
lean_dec(v___y_2860_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2908_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
uint8_t v___x_2873_; 
v___x_2873_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_2868_, v_expectedID_2857_);
if (v___x_2873_ == 0)
{
lean_object* v___x_2874_; lean_object* v___y_2876_; 
lean_del_object(v___x_2871_);
lean_dec(v_result_2869_);
lean_dec_ref(v_inst_2858_);
v___x_2874_ = ((lean_object*)(l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__0));
switch(lean_obj_tag(v_expectedID_2857_))
{
case 0:
{
lean_object* v_s_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v_s_2886_ = lean_ctor_get(v_expectedID_2857_, 0);
lean_inc_ref(v_s_2886_);
lean_dec_ref_known(v_expectedID_2857_, 1);
v___x_2887_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0));
v___x_2888_ = lean_string_append(v___x_2887_, v_s_2886_);
lean_dec_ref(v_s_2886_);
v___x_2889_ = lean_string_append(v___x_2888_, v___x_2887_);
v___y_2876_ = v___x_2889_;
goto v___jp_2875_;
}
case 1:
{
lean_object* v_n_2890_; lean_object* v___x_2891_; 
v_n_2890_ = lean_ctor_get(v_expectedID_2857_, 0);
lean_inc_ref(v_n_2890_);
lean_dec_ref_known(v_expectedID_2857_, 1);
v___x_2891_ = l_Lean_JsonNumber_toString(v_n_2890_);
v___y_2876_ = v___x_2891_;
goto v___jp_2875_;
}
case 2:
{
lean_object* v___x_2892_; 
v___x_2892_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__1));
v___y_2876_ = v___x_2892_;
goto v___jp_2875_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2875_:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2877_ = lean_string_append(v___x_2874_, v___y_2876_);
lean_dec_ref(v___y_2876_);
v___x_2878_ = ((lean_object*)(l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__1));
v___x_2879_ = lean_string_append(v___x_2877_, v___x_2878_);
if (lean_obj_tag(v_id_2868_) == 0)
{
lean_object* v_s_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; 
v_s_2880_ = lean_ctor_get(v_id_2868_, 0);
lean_inc_ref(v_s_2880_);
lean_dec_ref_known(v_id_2868_, 1);
v___x_2881_ = ((lean_object*)(l_Lean_JsonRpc_instToStringRequestID___lam__0___closed__0));
v___x_2882_ = lean_string_append(v___x_2881_, v_s_2880_);
lean_dec_ref(v_s_2880_);
v___x_2883_ = lean_string_append(v___x_2882_, v___x_2881_);
v___y_2863_ = v___x_2879_;
v___y_2864_ = v___x_2883_;
goto v___jp_2862_;
}
else
{
lean_object* v_n_2884_; lean_object* v___x_2885_; 
v_n_2884_ = lean_ctor_get(v_id_2868_, 0);
lean_inc_ref(v_n_2884_);
lean_dec_ref_known(v_id_2868_, 1);
v___x_2885_ = l_Lean_JsonNumber_toString(v_n_2884_);
v___y_2863_ = v___x_2879_;
v___y_2864_ = v___x_2885_;
goto v___jp_2862_;
}
}
}
else
{
lean_object* v___x_2893_; 
lean_dec(v_id_2868_);
lean_inc(v_result_2869_);
v___x_2893_ = lean_apply_1(v_inst_2858_, v_result_2869_);
if (lean_ptr_tag(v___x_2893_) == 0)
{
lean_object* v_a_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v_tag_2902_; 
lean_del_object(v___x_2871_);
lean_dec(v_expectedID_2857_);
v_a_2894_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_a_2894_);
lean_dec_ref_known(v___x_2893_, 1);
v___x_2895_ = ((lean_object*)(l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__2));
v___x_2896_ = l_Lean_Json_compress(v_result_2869_);
v___x_2897_ = lean_string_append(v___x_2895_, v___x_2896_);
lean_dec_ref(v___x_2896_);
v___x_2898_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__5));
v___x_2899_ = lean_string_append(v___x_2897_, v___x_2898_);
v___x_2900_ = lean_string_append(v___x_2899_, v_a_2894_);
lean_dec(v_a_2894_);
v___x_2901_ = lean_mk_io_user_error(v___x_2900_);
v_tag_2902_ = 1;
struct lean_results_1 _res = {v___x_2901_, v_tag_2902_};
return _res;
}
else
{
lean_object* v_a_2903_; lean_object* v___x_2905_; 
lean_dec(v_result_2869_);
v_a_2903_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2893_, 1);
if (v_isShared_2872_ == 0)
{
lean_ctor_set_tag(v___x_2871_, 0);
lean_ctor_set(v___x_2871_, 1, v_a_2903_);
lean_ctor_set(v___x_2871_, 0, v_expectedID_2857_);
v___x_2905_ = v___x_2871_;
goto v_reusejp_2904_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v_expectedID_2857_);
lean_ctor_set(v_reuseFailAlloc_2907_, 1, v_a_2903_);
v___x_2905_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2904_;
}
v_reusejp_2904_:
{
uint8_t v_tag_2906_; 
v_tag_2906_ = 0;
struct lean_results_1 _res = {v___x_2905_, v_tag_2906_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___y_2913_; 
lean_dec_ref(v_inst_2858_);
lean_dec(v_expectedID_2857_);
v___x_2909_ = ((lean_object*)(l_Lean_IO_FS_Stream_readResponseAs___redArg___closed__3));
v___x_2910_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__0));
v___x_2911_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3));
switch(lean_obj_tag(v___y_2860_))
{
case 0:
{
lean_object* v_id_2922_; lean_object* v_method_2923_; lean_object* v_params_x3f_2924_; lean_object* v___x_2925_; lean_object* v___y_2927_; 
v_id_2922_ = lean_ctor_get(v___y_2860_, 0);
lean_inc(v_id_2922_);
v_method_2923_ = lean_ctor_get(v___y_2860_, 1);
lean_inc_ref(v_method_2923_);
v_params_x3f_2924_ = lean_ctor_get(v___y_2860_, 2);
lean_inc(v_params_x3f_2924_);
lean_dec_ref_known(v___y_2860_, 3);
v___x_2925_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2922_) == 0)
{
lean_object* v_s_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2945_; 
v_s_2938_ = lean_ctor_get(v_id_2922_, 0);
v_isSharedCheck_2945_ = !lean_is_exclusive(v_id_2922_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2940_ = v_id_2922_;
v_isShared_2941_ = v_isSharedCheck_2945_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_s_2938_);
lean_dec(v_id_2922_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2945_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2943_; 
if (v_isShared_2941_ == 0)
{
lean_ctor_set_tag(v___x_2940_, 3);
v___x_2943_ = v___x_2940_;
goto v_reusejp_2942_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v_s_2938_);
v___x_2943_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2942_;
}
v_reusejp_2942_:
{
v___y_2927_ = v___x_2943_;
goto v___jp_2926_;
}
}
}
else
{
lean_object* v_n_2946_; lean_object* v___x_2948_; uint8_t v_isShared_2949_; uint8_t v_isSharedCheck_2953_; 
v_n_2946_ = lean_ctor_get(v_id_2922_, 0);
v_isSharedCheck_2953_ = !lean_is_exclusive(v_id_2922_);
if (v_isSharedCheck_2953_ == 0)
{
v___x_2948_ = v_id_2922_;
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
else
{
lean_inc(v_n_2946_);
lean_dec(v_id_2922_);
v___x_2948_ = lean_box(0);
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
v_resetjp_2947_:
{
lean_object* v___x_2951_; 
if (v_isShared_2949_ == 0)
{
lean_ctor_set_tag(v___x_2948_, 2);
v___x_2951_ = v___x_2948_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v_n_2946_);
v___x_2951_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
v___y_2927_ = v___x_2951_;
goto v___jp_2926_;
}
}
}
v___jp_2926_:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
v___x_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2928_, 0, v___x_2925_);
lean_ctor_set(v___x_2928_, 1, v___y_2927_);
v___x_2929_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2930_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2930_, 0, v_method_2923_);
v___x_2931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2929_);
lean_ctor_set(v___x_2931_, 1, v___x_2930_);
v___x_2932_ = lean_box(0);
v___x_2933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2931_);
lean_ctor_set(v___x_2933_, 1, v___x_2932_);
v___x_2934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2934_, 0, v___x_2928_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
v___x_2935_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2936_ = l_Lean_Json_opt___redArg(v___x_2910_, v___x_2935_, v_params_x3f_2924_);
v___x_2937_ = l_List_appendTR___redArg(v___x_2934_, v___x_2936_);
v___y_2913_ = v___x_2937_;
goto v___jp_2912_;
}
}
case 1:
{
lean_object* v_method_2954_; lean_object* v_params_x3f_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v_method_2954_ = lean_ctor_get(v___y_2860_, 0);
lean_inc_ref(v_method_2954_);
v_params_x3f_2955_ = lean_ctor_get(v___y_2860_, 1);
lean_inc(v_params_x3f_2955_);
lean_dec_ref_known(v___y_2860_, 2);
v___x_2956_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_2957_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2957_, 0, v_method_2954_);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_2960_ = l_Lean_Json_opt___redArg(v___x_2910_, v___x_2959_, v_params_x3f_2955_);
v___x_2961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2958_);
lean_ctor_set(v___x_2961_, 1, v___x_2960_);
v___y_2913_ = v___x_2961_;
goto v___jp_2912_;
}
case 2:
{
lean_object* v_id_2962_; lean_object* v_result_2963_; lean_object* v___x_2964_; lean_object* v___y_2966_; 
v_id_2962_ = lean_ctor_get(v___y_2860_, 0);
lean_inc(v_id_2962_);
v_result_2963_ = lean_ctor_get(v___y_2860_, 1);
lean_inc(v_result_2963_);
lean_dec_ref_known(v___y_2860_, 2);
v___x_2964_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2962_) == 0)
{
lean_object* v_s_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_2980_; 
v_s_2973_ = lean_ctor_get(v_id_2962_, 0);
v_isSharedCheck_2980_ = !lean_is_exclusive(v_id_2962_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2975_ = v_id_2962_;
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_s_2973_);
lean_dec(v_id_2962_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
lean_object* v___x_2978_; 
if (v_isShared_2976_ == 0)
{
lean_ctor_set_tag(v___x_2975_, 3);
v___x_2978_ = v___x_2975_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_s_2973_);
v___x_2978_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
v___y_2966_ = v___x_2978_;
goto v___jp_2965_;
}
}
}
else
{
lean_object* v_n_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2988_; 
v_n_2981_ = lean_ctor_get(v_id_2962_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v_id_2962_);
if (v_isSharedCheck_2988_ == 0)
{
v___x_2983_ = v_id_2962_;
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_n_2981_);
lean_dec(v_id_2962_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2986_; 
if (v_isShared_2984_ == 0)
{
lean_ctor_set_tag(v___x_2983_, 2);
v___x_2986_ = v___x_2983_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_n_2981_);
v___x_2986_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
v___y_2966_ = v___x_2986_;
goto v___jp_2965_;
}
}
}
v___jp_2965_:
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; 
v___x_2967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2964_);
lean_ctor_set(v___x_2967_, 1, v___y_2966_);
v___x_2968_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_2969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
lean_ctor_set(v___x_2969_, 1, v_result_2963_);
v___x_2970_ = lean_box(0);
v___x_2971_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2969_);
lean_ctor_set(v___x_2971_, 1, v___x_2970_);
v___x_2972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2967_);
lean_ctor_set(v___x_2972_, 1, v___x_2971_);
v___y_2913_ = v___x_2972_;
goto v___jp_2912_;
}
}
case 3:
{
lean_object* v_id_2989_; uint8_t v_code_2990_; lean_object* v_message_2991_; lean_object* v_data_x3f_2992_; lean_object* v___x_2993_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___x_3013_; lean_object* v___y_3015_; 
v_id_2989_ = lean_ctor_get(v___y_2860_, 0);
lean_inc(v_id_2989_);
v_code_2990_ = lean_ctor_get_uint8(v___y_2860_, sizeof(void*)*3);
v_message_2991_ = lean_ctor_get(v___y_2860_, 1);
lean_inc_ref(v_message_2991_);
v_data_x3f_2992_ = lean_ctor_get(v___y_2860_, 2);
lean_inc(v_data_x3f_2992_);
lean_dec_ref_known(v___y_2860_, 3);
v___x_2993_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___closed__1));
v___x_3013_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
if (lean_obj_tag(v_id_2989_) == 0)
{
lean_object* v_s_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3038_; 
v_s_3031_ = lean_ctor_get(v_id_2989_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_id_2989_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3033_ = v_id_2989_;
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_s_3031_);
lean_dec(v_id_2989_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3036_; 
if (v_isShared_3034_ == 0)
{
lean_ctor_set_tag(v___x_3033_, 3);
v___x_3036_ = v___x_3033_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_s_3031_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
v___y_3015_ = v___x_3036_;
goto v___jp_3014_;
}
}
}
else
{
lean_object* v_n_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3046_; 
v_n_3039_ = lean_ctor_get(v_id_2989_, 0);
v_isSharedCheck_3046_ = !lean_is_exclusive(v_id_2989_);
if (v_isSharedCheck_3046_ == 0)
{
v___x_3041_ = v_id_2989_;
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_n_3039_);
lean_dec(v_id_2989_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3044_; 
if (v_isShared_3042_ == 0)
{
lean_ctor_set_tag(v___x_3041_, 2);
v___x_3044_ = v___x_3041_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v_n_3039_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
v___y_3015_ = v___x_3044_;
goto v___jp_3014_;
}
}
}
v___jp_2994_:
{
lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; 
lean_inc(v___y_2998_);
lean_inc_ref(v___y_2996_);
v___x_2999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2999_, 0, v___y_2996_);
lean_ctor_set(v___x_2999_, 1, v___y_2998_);
v___x_3000_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
v___x_3001_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3001_, 0, v_message_2991_);
v___x_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3000_);
lean_ctor_set(v___x_3002_, 1, v___x_3001_);
v___x_3003_ = lean_box(0);
v___x_3004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3002_);
lean_ctor_set(v___x_3004_, 1, v___x_3003_);
v___x_3005_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___x_2999_);
lean_ctor_set(v___x_3005_, 1, v___x_3004_);
v___x_3006_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
v___x_3007_ = l_Lean_Json_opt___redArg(v___x_2993_, v___x_3006_, v_data_x3f_2992_);
v___x_3008_ = l_List_appendTR___redArg(v___x_3005_, v___x_3007_);
v___x_3009_ = l_Lean_Json_mkObj(v___x_3008_);
lean_dec(v___x_3008_);
lean_inc_ref(v___y_2995_);
v___x_3010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3010_, 0, v___y_2995_);
lean_ctor_set(v___x_3010_, 1, v___x_3009_);
v___x_3011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3010_);
lean_ctor_set(v___x_3011_, 1, v___x_3003_);
v___x_3012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3012_, 0, v___y_2997_);
lean_ctor_set(v___x_3012_, 1, v___x_3011_);
v___y_2913_ = v___x_3012_;
goto v___jp_2912_;
}
v___jp_3014_:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; 
v___x_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3016_, 0, v___x_3013_);
lean_ctor_set(v___x_3016_, 1, v___y_3015_);
v___x_3017_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_3018_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
switch(v_code_2990_)
{
case 0:
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3019_;
goto v___jp_2994_;
}
case 1:
{
lean_object* v___x_3020_; 
v___x_3020_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3020_;
goto v___jp_2994_;
}
case 2:
{
lean_object* v___x_3021_; 
v___x_3021_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3021_;
goto v___jp_2994_;
}
case 3:
{
lean_object* v___x_3022_; 
v___x_3022_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3022_;
goto v___jp_2994_;
}
case 4:
{
lean_object* v___x_3023_; 
v___x_3023_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3023_;
goto v___jp_2994_;
}
case 5:
{
lean_object* v___x_3024_; 
v___x_3024_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3024_;
goto v___jp_2994_;
}
case 6:
{
lean_object* v___x_3025_; 
v___x_3025_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3025_;
goto v___jp_2994_;
}
case 7:
{
lean_object* v___x_3026_; 
v___x_3026_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3026_;
goto v___jp_2994_;
}
case 8:
{
lean_object* v___x_3027_; 
v___x_3027_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3027_;
goto v___jp_2994_;
}
case 9:
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3028_;
goto v___jp_2994_;
}
case 10:
{
lean_object* v___x_3029_; 
v___x_3029_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3029_;
goto v___jp_2994_;
}
case 11:
{
lean_object* v___x_3030_; 
v___x_3030_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
v___y_2995_ = v___x_3017_;
v___y_2996_ = v___x_3018_;
v___y_2997_ = v___x_3016_;
v___y_2998_ = v___x_3030_;
goto v___jp_2994_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2912_:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; uint8_t v_tag_2921_; 
v___x_2914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2911_);
lean_ctor_set(v___x_2914_, 1, v___y_2913_);
v___x_2915_ = l_Lean_Json_mkObj(v___x_2914_);
lean_dec_ref_known(v___x_2914_, 2);
v___x_2916_ = l_Lean_Json_compress(v___x_2915_);
v___x_2917_ = lean_string_append(v___x_2909_, v___x_2916_);
lean_dec_ref(v___x_2916_);
v___x_2918_ = ((lean_object*)(l_Lean_IO_FS_Stream_readRequestAs___redArg___closed__2));
v___x_2919_ = lean_string_append(v___x_2917_, v___x_2918_);
v___x_2920_ = lean_mk_io_user_error(v___x_2919_);
v_tag_2921_ = 1;
struct lean_results_1 _res = {v___x_2920_, v_tag_2921_};
return _res;
}
}
v___jp_2862_:
{
lean_object* v___x_2865_; lean_object* v___x_2866_; uint8_t v_tag_2867_; 
v___x_2865_ = lean_string_append(v___y_2863_, v___y_2864_);
lean_dec_ref(v___y_2864_);
v___x_2866_ = lean_mk_io_user_error(v___x_2865_);
v_tag_2867_ = 1;
struct lean_results_1 _res = {v___x_2866_, v_tag_2867_};
return _res;
}
}
else
{
uint8_t v_tag_3047_; 
lean_dec_ref(v_inst_2858_);
lean_dec(v_expectedID_2857_);
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___y_2860_, v_tag_3047_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readResponseAs___redArg___boxed(lean_object* v_h_3048_, lean_object* v_nBytes_3049_, lean_object* v_expectedID_3050_, lean_object* v_inst_3051_, lean_object* v_a_3052_){
_start:
{
lean_object* v_res_3053_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readResponseAs___redArg(v_h_3048_, v_nBytes_3049_, v_expectedID_3050_, v_inst_3051_);
v_res_3053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3053_, 0, _res.v0);
}
lean_dec(v_nBytes_3049_);
return v_res_3053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readResponseAs(lean_object* v_h_3054_, lean_object* v_nBytes_3055_, lean_object* v_expectedID_3056_, lean_object* v_00_u03b1_3057_, lean_object* v_inst_3058_){
_start:
{
return l_Lean_IO_FS_Stream_readResponseAs___redArg(v_h_3054_, v_nBytes_3055_, v_expectedID_3056_, v_inst_3058_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readResponseAs___boxed(lean_object* v_h_3062_, lean_object* v_nBytes_3063_, lean_object* v_expectedID_3064_, lean_object* v_00_u03b1_3065_, lean_object* v_inst_3066_, lean_object* v_a_3067_){
_start:
{
lean_object* v_res_3068_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readResponseAs(v_h_3062_, v_nBytes_3063_, v_expectedID_3064_, v_00_u03b1_3065_, v_inst_3066_);
v_res_3068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3068_, 0, _res.v0);
}
lean_dec(v_nBytes_3063_);
return v_res_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__0(lean_object* v_k_3069_, lean_object* v_x_3070_){
_start:
{
if (!lean_is_scalar(v_x_3070_))
{
lean_object* v_val_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; 
v_val_3072_ = lean_ctor_get(v_x_3070_, 0);
lean_inc(v_val_3072_);
lean_dec_ref_known(v_x_3070_, 1);
v___x_3073_ = l_Lean_Json_Structured_toJson(v_val_3072_);
v___x_3074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3074_, 0, v_k_3069_);
lean_ctor_set(v___x_3074_, 1, v___x_3073_);
v___x_3075_ = lean_box(0);
v___x_3076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3074_);
lean_ctor_set(v___x_3076_, 1, v___x_3075_);
return v___x_3076_;
}
else
{
lean_object* v___x_3071_; 
lean_dec_ref(v_k_3069_);
v___x_3071_ = lean_box(0);
return v___x_3071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1(lean_object* v_k_3077_, lean_object* v_x_3078_){
_start:
{
if (!lean_is_scalar(v_x_3078_))
{
lean_object* v_val_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; 
v_val_3080_ = lean_ctor_get(v_x_3078_, 0);
lean_inc(v_val_3080_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v_k_3077_);
lean_ctor_set(v___x_3081_, 1, v_val_3080_);
v___x_3082_ = lean_box(0);
v___x_3083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3081_);
lean_ctor_set(v___x_3083_, 1, v___x_3082_);
return v___x_3083_;
}
else
{
lean_object* v___x_3079_; 
lean_dec_ref(v_k_3077_);
v___x_3079_ = lean_box(0);
return v___x_3079_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1___boxed(lean_object* v_k_3084_, lean_object* v_x_3085_){
_start:
{
lean_object* v_res_3086_; 
v_res_3086_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1(v_k_3084_, v_x_3085_);
lean_dec(v_x_3085_);
return v_res_3086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeMessage(lean_object* v_h_3087_, lean_object* v_m_3088_){
_start:
{
lean_object* v___x_3090_; lean_object* v___y_3092_; 
v___x_3090_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__3));
switch(lean_ptr_tag(v_m_3088_))
{
case 0:
{
lean_object* v_id_3097_; lean_object* v_method_3098_; lean_object* v_params_x3f_3099_; lean_object* v___x_3100_; lean_object* v___y_3102_; 
v_id_3097_ = lean_ctor_get(v_m_3088_, 0);
lean_inc(v_id_3097_);
v_method_3098_ = lean_ctor_get(v_m_3088_, 1);
lean_inc_ref(v_method_3098_);
v_params_x3f_3099_ = lean_ctor_get(v_m_3088_, 2);
lean_inc(v_params_x3f_3099_);
lean_dec_ref_known(v_m_3088_, 3);
v___x_3100_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_3097_))
{
case 0:
{
lean_object* v_s_3113_; lean_object* v___x_3115_; uint8_t v_isShared_3116_; uint8_t v_isSharedCheck_3120_; 
v_s_3113_ = lean_ctor_get(v_id_3097_, 0);
v_isSharedCheck_3120_ = !lean_is_exclusive(v_id_3097_);
if (v_isSharedCheck_3120_ == 0)
{
v___x_3115_ = v_id_3097_;
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
else
{
lean_inc(v_s_3113_);
lean_dec(v_id_3097_);
v___x_3115_ = lean_box(0);
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
v_resetjp_3114_:
{
lean_object* v___x_3118_; 
if (v_isShared_3116_ == 0)
{
lean_ctor_set_tag(v___x_3115_, 3);
v___x_3118_ = v___x_3115_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v_s_3113_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
v___y_3102_ = v___x_3118_;
goto v___jp_3101_;
}
}
}
case 1:
{
lean_object* v_n_3121_; lean_object* v___x_3123_; uint8_t v_isShared_3124_; uint8_t v_isSharedCheck_3128_; 
v_n_3121_ = lean_ctor_get(v_id_3097_, 0);
v_isSharedCheck_3128_ = !lean_is_exclusive(v_id_3097_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3123_ = v_id_3097_;
v_isShared_3124_ = v_isSharedCheck_3128_;
goto v_resetjp_3122_;
}
else
{
lean_inc(v_n_3121_);
lean_dec(v_id_3097_);
v___x_3123_ = lean_box(0);
v_isShared_3124_ = v_isSharedCheck_3128_;
goto v_resetjp_3122_;
}
v_resetjp_3122_:
{
lean_object* v___x_3126_; 
if (v_isShared_3124_ == 0)
{
lean_ctor_set_tag(v___x_3123_, 2);
v___x_3126_ = v___x_3123_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v_n_3121_);
v___x_3126_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
v___y_3102_ = v___x_3126_;
goto v___jp_3101_;
}
}
}
case 2:
{
lean_object* v___x_3129_; 
v___x_3129_ = lean_box(0);
v___y_3102_ = v___x_3129_;
goto v___jp_3101_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3101_:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___x_3103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3100_);
lean_ctor_set(v___x_3103_, 1, v___y_3102_);
v___x_3104_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_3105_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3105_, 0, v_method_3098_);
v___x_3106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3104_);
lean_ctor_set(v___x_3106_, 1, v___x_3105_);
v___x_3107_ = lean_box(0);
v___x_3108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3106_);
lean_ctor_set(v___x_3108_, 1, v___x_3107_);
v___x_3109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3109_, 0, v___x_3103_);
lean_ctor_set(v___x_3109_, 1, v___x_3108_);
v___x_3110_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_3111_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__0(v___x_3110_, v_params_x3f_3099_);
v___x_3112_ = l_List_appendTR___redArg(v___x_3109_, v___x_3111_);
v___y_3092_ = v___x_3112_;
goto v___jp_3091_;
}
}
case 1:
{
lean_object* v_method_3130_; lean_object* v_params_x3f_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3143_; 
v_method_3130_ = lean_ctor_get(v_m_3088_, 0);
v_params_x3f_3131_ = lean_ctor_get(v_m_3088_, 1);
v_isSharedCheck_3143_ = !lean_is_exclusive(v_m_3088_);
if (v_isSharedCheck_3143_ == 0)
{
v___x_3133_ = v_m_3088_;
v_isShared_3134_ = v_isSharedCheck_3143_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_params_x3f_3131_);
lean_inc(v_method_3130_);
lean_dec(v_m_3088_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3143_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3138_; 
v___x_3135_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__5));
v___x_3136_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3136_, 0, v_method_3130_);
if (v_isShared_3134_ == 0)
{
lean_ctor_set_tag(v___x_3133_, 0);
lean_ctor_set(v___x_3133_, 1, v___x_3136_);
lean_ctor_set(v___x_3133_, 0, v___x_3135_);
v___x_3138_ = v___x_3133_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v___x_3135_);
lean_ctor_set(v_reuseFailAlloc_3142_, 1, v___x_3136_);
v___x_3138_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3139_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__6));
v___x_3140_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__0(v___x_3139_, v_params_x3f_3131_);
v___x_3141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3138_);
lean_ctor_set(v___x_3141_, 1, v___x_3140_);
v___y_3092_ = v___x_3141_;
goto v___jp_3091_;
}
}
}
case 2:
{
lean_object* v_id_3144_; lean_object* v_result_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3177_; 
v_id_3144_ = lean_ctor_get(v_m_3088_, 0);
v_result_3145_ = lean_ctor_get(v_m_3088_, 1);
v_isSharedCheck_3177_ = !lean_is_exclusive(v_m_3088_);
if (v_isSharedCheck_3177_ == 0)
{
v___x_3147_ = v_m_3088_;
v_isShared_3148_ = v_isSharedCheck_3177_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_result_3145_);
lean_inc(v_id_3144_);
lean_dec(v_m_3088_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3177_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v___x_3149_; lean_object* v___y_3151_; 
v___x_3149_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_3144_))
{
case 0:
{
lean_object* v_s_3160_; lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3167_; 
v_s_3160_ = lean_ctor_get(v_id_3144_, 0);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_id_3144_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3162_ = v_id_3144_;
v_isShared_3163_ = v_isSharedCheck_3167_;
goto v_resetjp_3161_;
}
else
{
lean_inc(v_s_3160_);
lean_dec(v_id_3144_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3167_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v___x_3165_; 
if (v_isShared_3163_ == 0)
{
lean_ctor_set_tag(v___x_3162_, 3);
v___x_3165_ = v___x_3162_;
goto v_reusejp_3164_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v_s_3160_);
v___x_3165_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3164_;
}
v_reusejp_3164_:
{
v___y_3151_ = v___x_3165_;
goto v___jp_3150_;
}
}
}
case 1:
{
lean_object* v_n_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3175_; 
v_n_3168_ = lean_ctor_get(v_id_3144_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v_id_3144_);
if (v_isSharedCheck_3175_ == 0)
{
v___x_3170_ = v_id_3144_;
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_n_3168_);
lean_dec(v_id_3144_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
lean_ctor_set_tag(v___x_3170_, 2);
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v_n_3168_);
v___x_3173_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
v___y_3151_ = v___x_3173_;
goto v___jp_3150_;
}
}
}
case 2:
{
lean_object* v___x_3176_; 
v___x_3176_ = lean_box(0);
v___y_3151_ = v___x_3176_;
goto v___jp_3150_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3150_:
{
lean_object* v___x_3153_; 
if (v_isShared_3148_ == 0)
{
lean_ctor_set_tag(v___x_3147_, 0);
lean_ctor_set(v___x_3147_, 1, v___y_3151_);
lean_ctor_set(v___x_3147_, 0, v___x_3149_);
v___x_3153_ = v___x_3147_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v___y_3151_);
v___x_3153_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
v___x_3154_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__7));
v___x_3155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3155_, 0, v___x_3154_);
lean_ctor_set(v___x_3155_, 1, v_result_3145_);
v___x_3156_ = lean_box(0);
v___x_3157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3155_);
lean_ctor_set(v___x_3157_, 1, v___x_3156_);
v___x_3158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3153_);
lean_ctor_set(v___x_3158_, 1, v___x_3157_);
v___y_3092_ = v___x_3158_;
goto v___jp_3091_;
}
}
}
}
case 3:
{
lean_object* v_id_3178_; uint8_t v_code_3179_; lean_object* v_message_3180_; lean_object* v_data_x3f_3181_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v___x_3201_; lean_object* v___y_3203_; 
v_id_3178_ = lean_ctor_get(v_m_3088_, 0);
lean_inc(v_id_3178_);
v_code_3179_ = lean_ctor_get_uint8(v_m_3088_, sizeof(void*)*3);
v_message_3180_ = lean_ctor_get(v_m_3088_, 1);
lean_inc_ref(v_message_3180_);
v_data_x3f_3181_ = lean_ctor_get(v_m_3088_, 2);
lean_inc(v_data_x3f_3181_);
lean_dec_ref_known(v_m_3088_, 3);
v___x_3201_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__4));
switch(lean_obj_tag(v_id_3178_))
{
case 0:
{
lean_object* v_s_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3226_; 
v_s_3219_ = lean_ctor_get(v_id_3178_, 0);
v_isSharedCheck_3226_ = !lean_is_exclusive(v_id_3178_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_3221_ = v_id_3178_;
v_isShared_3222_ = v_isSharedCheck_3226_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_s_3219_);
lean_dec(v_id_3178_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3226_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v___x_3224_; 
if (v_isShared_3222_ == 0)
{
lean_ctor_set_tag(v___x_3221_, 3);
v___x_3224_ = v___x_3221_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_s_3219_);
v___x_3224_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3223_;
}
v_reusejp_3223_:
{
v___y_3203_ = v___x_3224_;
goto v___jp_3202_;
}
}
}
case 1:
{
lean_object* v_n_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3234_; 
v_n_3227_ = lean_ctor_get(v_id_3178_, 0);
v_isSharedCheck_3234_ = !lean_is_exclusive(v_id_3178_);
if (v_isSharedCheck_3234_ == 0)
{
v___x_3229_ = v_id_3178_;
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_n_3227_);
lean_dec(v_id_3178_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v___x_3232_; 
if (v_isShared_3230_ == 0)
{
lean_ctor_set_tag(v___x_3229_, 2);
v___x_3232_ = v___x_3229_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3233_; 
v_reuseFailAlloc_3233_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3233_, 0, v_n_3227_);
v___x_3232_ = v_reuseFailAlloc_3233_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
v___y_3203_ = v___x_3232_;
goto v___jp_3202_;
}
}
}
case 2:
{
lean_object* v___x_3235_; 
v___x_3235_ = lean_box(0);
v___y_3203_ = v___x_3235_;
goto v___jp_3202_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3182_:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; 
lean_inc(v___y_3186_);
lean_inc_ref(v___y_3183_);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___y_3183_);
lean_ctor_set(v___x_3187_, 1, v___y_3186_);
v___x_3188_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__8));
v___x_3189_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3189_, 0, v_message_3180_);
v___x_3190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3190_, 0, v___x_3188_);
lean_ctor_set(v___x_3190_, 1, v___x_3189_);
v___x_3191_ = lean_box(0);
v___x_3192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3190_);
lean_ctor_set(v___x_3192_, 1, v___x_3191_);
v___x_3193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3187_);
lean_ctor_set(v___x_3193_, 1, v___x_3192_);
v___x_3194_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__9));
v___x_3195_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeMessage_spec__1(v___x_3194_, v_data_x3f_3181_);
lean_dec(v_data_x3f_3181_);
v___x_3196_ = l_List_appendTR___redArg(v___x_3193_, v___x_3195_);
v___x_3197_ = l_Lean_Json_mkObj(v___x_3196_);
lean_dec(v___x_3196_);
lean_inc_ref(v___y_3184_);
v___x_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3198_, 0, v___y_3184_);
lean_ctor_set(v___x_3198_, 1, v___x_3197_);
v___x_3199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3198_);
lean_ctor_set(v___x_3199_, 1, v___x_3191_);
v___x_3200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3200_, 0, v___y_3185_);
lean_ctor_set(v___x_3200_, 1, v___x_3199_);
v___y_3092_ = v___x_3200_;
goto v___jp_3091_;
}
v___jp_3202_:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3201_);
lean_ctor_set(v___x_3204_, 1, v___y_3203_);
v___x_3205_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__10));
v___x_3206_ = ((lean_object*)(l_Lean_JsonRpc_instToJsonMessage___lam__0___closed__11));
switch(v_code_3179_)
{
case 0:
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__1);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3207_;
goto v___jp_3182_;
}
case 1:
{
lean_object* v___x_3208_; 
v___x_3208_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__3);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3208_;
goto v___jp_3182_;
}
case 2:
{
lean_object* v___x_3209_; 
v___x_3209_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__5);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3209_;
goto v___jp_3182_;
}
case 3:
{
lean_object* v___x_3210_; 
v___x_3210_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__7);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3210_;
goto v___jp_3182_;
}
case 4:
{
lean_object* v___x_3211_; 
v___x_3211_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__9);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3211_;
goto v___jp_3182_;
}
case 5:
{
lean_object* v___x_3212_; 
v___x_3212_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__11);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3212_;
goto v___jp_3182_;
}
case 6:
{
lean_object* v___x_3213_; 
v___x_3213_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__13);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3213_;
goto v___jp_3182_;
}
case 7:
{
lean_object* v___x_3214_; 
v___x_3214_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__15);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3214_;
goto v___jp_3182_;
}
case 8:
{
lean_object* v___x_3215_; 
v___x_3215_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__17);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3215_;
goto v___jp_3182_;
}
case 9:
{
lean_object* v___x_3216_; 
v___x_3216_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__19);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3216_;
goto v___jp_3182_;
}
case 10:
{
lean_object* v___x_3217_; 
v___x_3217_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__21);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3217_;
goto v___jp_3182_;
}
case 11:
{
lean_object* v___x_3218_; 
v___x_3218_ = lean_obj_once(&l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23, &l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23_once, _init_l_Lean_JsonRpc_instToJsonErrorCode___lam__0___closed__23);
v___y_3183_ = v___x_3206_;
v___y_3184_ = v___x_3205_;
v___y_3185_ = v___x_3204_;
v___y_3186_ = v___x_3218_;
goto v___jp_3182_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3091_:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3093_, 0, v___x_3090_);
lean_ctor_set(v___x_3093_, 1, v___y_3092_);
v___x_3094_ = l_Lean_Json_mkObj(v___x_3093_);
lean_dec_ref_known(v___x_3093_, 2);
return l_Lean_IO_FS_Stream_writeJson(v_h_3087_, v___x_3094_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeMessage___boxed(lean_object* v_h_3236_, lean_object* v_m_3237_, lean_object* v_a_3238_){
_start:
{
lean_object* v_res_3239_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeMessage(v_h_3236_, v_m_3237_);
v_res_3239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3239_, 0, _res.v0);
}
return v_res_3239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeRequest___redArg(lean_object* v_inst_3240_, lean_object* v_h_3241_, lean_object* v_r_3242_){
_start:
{
lean_object* v_id_3244_; lean_object* v_method_3245_; lean_object* v_param_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3261_; 
v_id_3244_ = lean_ctor_get(v_r_3242_, 0);
v_method_3245_ = lean_ctor_get(v_r_3242_, 1);
v_param_3246_ = lean_ctor_get(v_r_3242_, 2);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_r_3242_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3248_ = v_r_3242_;
v_isShared_3249_ = v_isSharedCheck_3261_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_param_3246_);
lean_inc(v_method_3245_);
lean_inc(v_id_3244_);
lean_dec(v_r_3242_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3261_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___y_3251_; lean_object* v___y_3257_; uint8_t v___y_3258_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_3240_, v_param_3246_);
v___y_3257_ = _res.v0;
v___y_3258_ = _res.v1;
}
if (v___y_3258_ == 0)
{
lean_object* v___x_3259_; 
lean_dec(v___y_3257_);
v___x_3259_ = lean_box(0);
v___y_3251_ = v___x_3259_;
goto v___jp_3250_;
}
else
{
lean_object* v___x_3260_; 
v___x_3260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3260_, 0, v___y_3257_);
v___y_3251_ = v___x_3260_;
goto v___jp_3250_;
}
v___jp_3250_:
{
lean_object* v___x_3253_; 
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 2, v___y_3251_);
v___x_3253_ = v___x_3248_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v_id_3244_);
lean_ctor_set(v_reuseFailAlloc_3256_, 1, v_method_3245_);
lean_ctor_set(v_reuseFailAlloc_3256_, 2, v___y_3251_);
v___x_3253_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
return l_Lean_IO_FS_Stream_writeMessage(v_h_3241_, v___x_3253_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeRequest___redArg___boxed(lean_object* v_inst_3262_, lean_object* v_h_3263_, lean_object* v_r_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeRequest___redArg(v_inst_3262_, v_h_3263_, v_r_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
return v_res_3266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeRequest(lean_object* v_00_u03b1_3267_, lean_object* v_inst_3268_, lean_object* v_h_3269_, lean_object* v_r_3270_){
_start:
{
return l_Lean_IO_FS_Stream_writeRequest___redArg(v_inst_3268_, v_h_3269_, v_r_3270_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeRequest___boxed(lean_object* v_00_u03b1_3274_, lean_object* v_inst_3275_, lean_object* v_h_3276_, lean_object* v_r_3277_, lean_object* v_a_3278_){
_start:
{
lean_object* v_res_3279_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeRequest(v_00_u03b1_3274_, v_inst_3275_, v_h_3276_, v_r_3277_);
v_res_3279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3279_, 0, _res.v0);
}
return v_res_3279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeNotification___redArg(lean_object* v_inst_3280_, lean_object* v_h_3281_, lean_object* v_n_3282_){
_start:
{
lean_object* v_method_3284_; lean_object* v_param_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3300_; 
v_method_3284_ = lean_ctor_get(v_n_3282_, 0);
v_param_3285_ = lean_ctor_get(v_n_3282_, 1);
v_isSharedCheck_3300_ = !lean_is_exclusive(v_n_3282_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3287_ = v_n_3282_;
v_isShared_3288_ = v_isSharedCheck_3300_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_param_3285_);
lean_inc(v_method_3284_);
lean_dec(v_n_3282_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3300_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v___y_3290_; lean_object* v___y_3296_; uint8_t v___y_3297_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_3280_, v_param_3285_);
v___y_3296_ = _res.v0;
v___y_3297_ = _res.v1;
}
if (v___y_3297_ == 0)
{
lean_object* v___x_3298_; 
lean_dec(v___y_3296_);
v___x_3298_ = lean_box(0);
v___y_3290_ = v___x_3298_;
goto v___jp_3289_;
}
else
{
lean_object* v___x_3299_; 
v___x_3299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3299_, 0, v___y_3296_);
v___y_3290_ = v___x_3299_;
goto v___jp_3289_;
}
v___jp_3289_:
{
lean_object* v___x_3292_; 
if (v_isShared_3288_ == 0)
{
lean_ctor_set_tag(v___x_3287_, 1);
lean_ctor_set(v___x_3287_, 1, v___y_3290_);
v___x_3292_ = v___x_3287_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_method_3284_);
lean_ctor_set(v_reuseFailAlloc_3295_, 1, v___y_3290_);
v___x_3292_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return l_Lean_IO_FS_Stream_writeMessage(v_h_3281_, v___x_3292_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeNotification___redArg___boxed(lean_object* v_inst_3301_, lean_object* v_h_3302_, lean_object* v_n_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v_res_3305_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeNotification___redArg(v_inst_3301_, v_h_3302_, v_n_3303_);
v_res_3305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3305_, 0, _res.v0);
}
return v_res_3305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeNotification(lean_object* v_00_u03b1_3306_, lean_object* v_inst_3307_, lean_object* v_h_3308_, lean_object* v_n_3309_){
_start:
{
return l_Lean_IO_FS_Stream_writeNotification___redArg(v_inst_3307_, v_h_3308_, v_n_3309_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeNotification___boxed(lean_object* v_00_u03b1_3313_, lean_object* v_inst_3314_, lean_object* v_h_3315_, lean_object* v_n_3316_, lean_object* v_a_3317_){
_start:
{
lean_object* v_res_3318_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeNotification(v_00_u03b1_3313_, v_inst_3314_, v_h_3315_, v_n_3316_);
v_res_3318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3318_, 0, _res.v0);
}
return v_res_3318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponse___redArg(lean_object* v_inst_3319_, lean_object* v_h_3320_, lean_object* v_r_3321_){
_start:
{
lean_object* v_id_3323_; lean_object* v_result_3324_; lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3334_; 
v_id_3323_ = lean_ctor_get(v_r_3321_, 0);
v_result_3324_ = lean_ctor_get(v_r_3321_, 1);
v_isSharedCheck_3334_ = !lean_is_exclusive(v_r_3321_);
if (v_isSharedCheck_3334_ == 0)
{
v___x_3326_ = v_r_3321_;
v_isShared_3327_ = v_isSharedCheck_3334_;
goto v_resetjp_3325_;
}
else
{
lean_inc(v_result_3324_);
lean_inc(v_id_3323_);
lean_dec(v_r_3321_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3334_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
lean_object* v___x_3328_; lean_object* v___x_3330_; 
v___x_3328_ = lean_apply_1(v_inst_3319_, v_result_3324_);
if (v_isShared_3327_ == 0)
{
lean_ctor_set_tag(v___x_3326_, 2);
lean_ctor_set(v___x_3326_, 1, v___x_3328_);
v___x_3330_ = v___x_3326_;
goto v_reusejp_3329_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v_id_3323_);
lean_ctor_set(v_reuseFailAlloc_3333_, 1, v___x_3328_);
v___x_3330_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3329_;
}
v_reusejp_3329_:
{
return l_Lean_IO_FS_Stream_writeMessage(v_h_3320_, v___x_3330_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponse___redArg___boxed(lean_object* v_inst_3335_, lean_object* v_h_3336_, lean_object* v_r_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeResponse___redArg(v_inst_3335_, v_h_3336_, v_r_3337_);
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
return v_res_3339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponse(lean_object* v_00_u03b1_3340_, lean_object* v_inst_3341_, lean_object* v_h_3342_, lean_object* v_r_3343_){
_start:
{
return l_Lean_IO_FS_Stream_writeResponse___redArg(v_inst_3341_, v_h_3342_, v_r_3343_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponse___boxed(lean_object* v_00_u03b1_3347_, lean_object* v_inst_3348_, lean_object* v_h_3349_, lean_object* v_r_3350_, lean_object* v_a_3351_){
_start:
{
lean_object* v_res_3352_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeResponse(v_00_u03b1_3347_, v_inst_3348_, v_h_3349_, v_r_3350_);
v_res_3352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3352_, 0, _res.v0);
}
return v_res_3352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseError(lean_object* v_h_3353_, lean_object* v_e_3354_){
_start:
{
lean_object* v_id_3356_; uint8_t v_code_3357_; lean_object* v_message_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3368_; 
v_id_3356_ = lean_ctor_get(v_e_3354_, 0);
v_code_3357_ = lean_ctor_get_uint8(v_e_3354_, sizeof(void*)*3);
v_message_3358_ = lean_ctor_get(v_e_3354_, 1);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_e_3354_);
if (v_isSharedCheck_3368_ == 0)
{
lean_object* v_unused_3369_; 
v_unused_3369_ = lean_ctor_get(v_e_3354_, 2);
lean_dec(v_unused_3369_);
v___x_3360_ = v_e_3354_;
v_isShared_3361_ = v_isSharedCheck_3368_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_message_3358_);
lean_inc(v_id_3356_);
lean_dec(v_e_3354_);
v___x_3360_ = lean_box(0);
v_isShared_3361_ = v_isSharedCheck_3368_;
goto v_resetjp_3359_;
}
v_resetjp_3359_:
{
lean_object* v___x_3362_; lean_object* v___x_3364_; 
v___x_3362_ = lean_box(0);
if (v_isShared_3361_ == 0)
{
lean_ctor_set_tag(v___x_3360_, 3);
lean_ctor_set(v___x_3360_, 2, v___x_3362_);
v___x_3364_ = v___x_3360_;
goto v_reusejp_3363_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_id_3356_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v_message_3358_);
lean_ctor_set(v_reuseFailAlloc_3367_, 2, v___x_3362_);
lean_ctor_set_uint8(v_reuseFailAlloc_3367_, sizeof(void*)*3, v_code_3357_);
v___x_3364_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3363_;
}
v_reusejp_3363_:
{
return l_Lean_IO_FS_Stream_writeMessage(v_h_3353_, v___x_3364_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseError___boxed(lean_object* v_h_3370_, lean_object* v_e_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v_res_3373_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeResponseError(v_h_3370_, v_e_3371_);
v_res_3373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3373_, 0, _res.v0);
}
return v_res_3373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg(lean_object* v_inst_3374_, lean_object* v_h_3375_, lean_object* v_e_3376_){
_start:
{
lean_object* v_id_3378_; uint8_t v_code_3379_; lean_object* v_message_3380_; lean_object* v_data_x3f_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3402_; 
v_id_3378_ = lean_ctor_get(v_e_3376_, 0);
v_code_3379_ = lean_ctor_get_uint8(v_e_3376_, sizeof(void*)*3);
v_message_3380_ = lean_ctor_get(v_e_3376_, 1);
v_data_x3f_3381_ = lean_ctor_get(v_e_3376_, 2);
v_isSharedCheck_3402_ = !lean_is_exclusive(v_e_3376_);
if (v_isSharedCheck_3402_ == 0)
{
v___x_3383_ = v_e_3376_;
v_isShared_3384_ = v_isSharedCheck_3402_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_data_x3f_3381_);
lean_inc(v_message_3380_);
lean_inc(v_id_3378_);
lean_dec(v_e_3376_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3402_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___y_3386_; 
if (!lean_is_scalar(v_data_x3f_3381_))
{
lean_object* v_val_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3401_; 
v_val_3393_ = lean_ctor_get(v_data_x3f_3381_, 0);
v_isSharedCheck_3401_ = !lean_is_exclusive(v_data_x3f_3381_);
if (v_isSharedCheck_3401_ == 0)
{
v___x_3395_ = v_data_x3f_3381_;
v_isShared_3396_ = v_isSharedCheck_3401_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_val_3393_);
lean_dec(v_data_x3f_3381_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3401_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3397_; lean_object* v___x_3399_; 
v___x_3397_ = lean_apply_1(v_inst_3374_, v_val_3393_);
if (v_isShared_3396_ == 0)
{
lean_ctor_set(v___x_3395_, 0, v___x_3397_);
v___x_3399_ = v___x_3395_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v___x_3397_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
v___y_3386_ = v___x_3399_;
goto v___jp_3385_;
}
}
}
else
{
lean_object* v___x_3392_; 
lean_dec_ref(v_inst_3374_);
v___x_3392_ = lean_box(0);
v___y_3386_ = v___x_3392_;
goto v___jp_3385_;
}
v___jp_3385_:
{
lean_object* v___x_3388_; 
if (v_isShared_3384_ == 0)
{
lean_ctor_set_tag(v___x_3383_, 3);
lean_ctor_set(v___x_3383_, 2, v___y_3386_);
v___x_3388_ = v___x_3383_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3391_; 
v_reuseFailAlloc_3391_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3391_, 0, v_id_3378_);
lean_ctor_set(v_reuseFailAlloc_3391_, 1, v_message_3380_);
lean_ctor_set(v_reuseFailAlloc_3391_, 2, v___y_3386_);
lean_ctor_set_uint8(v_reuseFailAlloc_3391_, sizeof(void*)*3, v_code_3379_);
v___x_3388_ = v_reuseFailAlloc_3391_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
return l_Lean_IO_FS_Stream_writeMessage(v_h_3375_, v___x_3388_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg___boxed(lean_object* v_inst_3403_, lean_object* v_h_3404_, lean_object* v_e_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v_res_3407_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg(v_inst_3403_, v_h_3404_, v_e_3405_);
v_res_3407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3407_, 0, _res.v0);
}
return v_res_3407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeResponseErrorWithData(lean_object* v_00_u03b1_3408_, lean_object* v_inst_3409_, lean_object* v_h_3410_, lean_object* v_e_3411_){
_start:
{
return l_Lean_IO_FS_Stream_writeResponseErrorWithData___redArg(v_inst_3409_, v_h_3410_, v_e_3411_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeResponseErrorWithData___boxed(lean_object* v_00_u03b1_3415_, lean_object* v_inst_3416_, lean_object* v_h_3417_, lean_object* v_e_3418_, lean_object* v_a_3419_){
_start:
{
lean_object* v_res_3420_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeResponseErrorWithData(v_00_u03b1_3415_, v_inst_3416_, v_h_3417_, v_e_3418_);
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
return v_res_3420_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_Stream(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_JsonRpc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_JsonRpc_instInhabitedErrorCode_default = _init_l_Lean_JsonRpc_instInhabitedErrorCode_default();
l_Lean_JsonRpc_instInhabitedErrorCode = _init_l_Lean_JsonRpc_instInhabitedErrorCode();
l_Lean_JsonRpc_RequestID_ltProp = _init_l_Lean_JsonRpc_RequestID_ltProp();
lean_mark_persistent(l_Lean_JsonRpc_RequestID_ltProp);
l_Lean_JsonRpc_instLTRequestID = _init_l_Lean_JsonRpc_instLTRequestID();
lean_mark_persistent(l_Lean_JsonRpc_instLTRequestID);
l_Lean_JsonRpc_instInhabitedMessageDirection_default = _init_l_Lean_JsonRpc_instInhabitedMessageDirection_default();
l_Lean_JsonRpc_instInhabitedMessageDirection = _init_l_Lean_JsonRpc_instInhabitedMessageDirection();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_JsonRpc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_Stream(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_JsonRpc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_JsonRpc(builtin);
}
#ifdef __cplusplus
}
#endif
