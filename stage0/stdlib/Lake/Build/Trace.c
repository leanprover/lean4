// Lean compiler output
// Module: Lake.Build.Trace
// Imports: public import Lean.Data.Json import Init.Data.Nat.Fold public import Lake.Util.String public import Init.Data.String.Search public import Init.Data.String.Extra import Init.Data.Option.Coe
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
lean_object* l_IO_FS_instReprSystemTime_repr___redArg(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint64_t lean_uint8_to_uint64(uint8_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_List_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_metadata(lean_object*);
uint8_t l_Lake_isHex(lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t l_IO_FS_instBEqSystemTime_beq(lean_object*, lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
lean_object* l_System_FilePath_pathExists___boxed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* l_String_crlfToLf(lean_object*);
uint64_t lean_string_hash(lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instCheckExistsFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_FilePath_pathExists___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instCheckExistsFilePath___closed__0 = (const lean_object*)&l_Lake_instCheckExistsFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instCheckExistsFilePath = (const lean_object*)&l_Lake_instCheckExistsFilePath___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_computeTrace___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mixTraceList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mixTraceList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mixTraceArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__0 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__0_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__1 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__1_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__2 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__2_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__3 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__3_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__4 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__4_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__5 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__5_value;
static const lean_closure_object l_Lake_mixTraceArray___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_mixTraceArray___redArg___closed__6 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__6_value;
static const lean_ctor_object l_Lake_mixTraceArray___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_mixTraceArray___redArg___closed__0_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__1_value)}};
static const lean_object* l_Lake_mixTraceArray___redArg___closed__7 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__7_value;
static const lean_ctor_object l_Lake_mixTraceArray___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_mixTraceArray___redArg___closed__7_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__2_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__3_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__4_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__5_value)}};
static const lean_object* l_Lake_mixTraceArray___redArg___closed__8 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__8_value;
static const lean_ctor_object l_Lake_mixTraceArray___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_mixTraceArray___redArg___closed__8_value),((lean_object*)&l_Lake_mixTraceArray___redArg___closed__6_value)}};
static const lean_object* l_Lake_mixTraceArray___redArg___closed__9 = (const lean_object*)&l_Lake_mixTraceArray___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lake_mixTraceArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mixTraceArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeListTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instComputeTraceListOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instComputeTraceListOfMonad___redArg___closed__0 = (const lean_object*)&l_Lake_instComputeTraceListOfMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instComputeTraceListOfMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceListOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceArrayOfMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceArrayOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprHash_repr_spec__0(lean_object*);
static const lean_string_object l_Lake_instReprHash_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__0_value;
static const lean_string_object l_Lake_instReprHash_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__2_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__3_value;
static const lean_string_object l_Lake_instReprHash_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__4 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__4_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__3_value),((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprHash_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprHash_repr___redArg___closed__7;
static const lean_string_object l_Lake_instReprHash_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lake_instReprHash_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprHash_repr___redArg___closed__9;
static lean_once_cell_t l_Lake_instReprHash_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprHash_repr___redArg___closed__10;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__11 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lake_instReprHash_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__8_value)}};
static const lean_object* l_Lake_instReprHash_repr___redArg___closed__12 = (const lean_object*)&l_Lake_instReprHash_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___redArg(uint64_t);
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprHash___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprHash_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprHash___closed__0 = (const lean_object*)&l_Lake_instReprHash___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprHash = (const lean_object*)&l_Lake_instReprHash___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instDecidableEqHash_decEq(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqHash_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqHash(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqHash___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_instHashable___lam__0(uint64_t);
LEAN_EXPORT lean_object* l_Lake_Hash_instHashable___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_Hash_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Hash_instHashable___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Hash_instHashable___closed__0 = (const lean_object*)&l_Lake_Hash_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Hash_instHashable = (const lean_object*)&l_Lake_Hash_instHashable___closed__0_value;
LEAN_EXPORT uint64_t l_Lake_Hash_nil;
LEAN_EXPORT uint64_t l_Lake_Hash_instNilTrace;
LEAN_EXPORT uint64_t l_Lake_Hash_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofNat___boxed(lean_object*);
static const lean_string_object l_Lake_Hash_ofJsonNumber_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "number is not a natural"};
static const lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__0 = (const lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__0_value;
static const lean_ctor_object l_Lake_Hash_ofJsonNumber_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__0_value)}};
static const lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__1 = (const lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__1_value;
static lean_once_cell_t l_Lake_Hash_ofJsonNumber_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__2;
static lean_once_cell_t l_Lake_Hash_ofJsonNumber_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__3;
static const lean_string_object l_Lake_Hash_ofJsonNumber_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "number too big"};
static const lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__4 = (const lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__4_value;
static const lean_ctor_object l_Lake_Hash_ofJsonNumber_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__4_value)}};
static const lean_object* l_Lake_Hash_ofJsonNumber_x3f___closed__5 = (const lean_object*)&l_Lake_Hash_ofJsonNumber_x3f___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Hash_ofJsonNumber_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofJsonNumber_x3f___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofHex(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_hex(uint64_t);
LEAN_EXPORT lean_object* l_Lake_Hash_hex___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofDecimal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofString_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_load_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_load_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_mix(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lake_Hash_mix___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Hash_instMixTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Hash_mix___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Hash_instMixTrace___closed__0 = (const lean_object*)&l_Lake_Hash_instMixTrace___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Hash_instMixTrace = (const lean_object*)&l_Lake_Hash_instMixTrace___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Hash_toString(uint64_t);
LEAN_EXPORT lean_object* l_Lake_Hash_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_Hash_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Hash_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Hash_instToString___closed__0 = (const lean_object*)&l_Lake_Hash_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Hash_instToString = (const lean_object*)&l_Lake_Hash_instToString___closed__0_value;
LEAN_EXPORT uint64_t l_Lake_Hash_ofHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofHashable___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofHashable___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofString___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofText(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofText___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofByteArray(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_ofByteArray___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lake_Hash_ofBool(uint8_t);
LEAN_EXPORT lean_object* l_Lake_Hash_ofBool___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_toJson(uint64_t);
LEAN_EXPORT lean_object* l_Lake_Hash_toJson___boxed(lean_object*);
static const lean_closure_object l_Lake_Hash_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Hash_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Hash_instToJson___closed__0 = (const lean_object*)&l_Lake_Hash_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Hash_instToJson = (const lean_object*)&l_Lake_Hash_instToJson___closed__0_value;
static const lean_string_object l_Lake_Hash_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "invalid hash: expected hexadecimal string"};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__0_value;
static const lean_ctor_object l_Lake_Hash_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Hash_fromJson_x3f___closed__0_value)}};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_Hash_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "invalid hash: expected hexadecimal string of length 16"};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__2_value;
static const lean_ctor_object l_Lake_Hash_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Hash_fromJson_x3f___closed__2_value)}};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lake_Hash_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid hash: "};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_Hash_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "invalid hash: expected string or number"};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__5_value;
static const lean_ctor_object l_Lake_Hash_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Hash_fromJson_x3f___closed__5_value)}};
static const lean_object* l_Lake_Hash_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_Hash_fromJson_x3f___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Hash_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Hash_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_Hash_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Hash_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Hash_instFromJson___closed__0 = (const lean_object*)&l_Lake_Hash_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Hash_instFromJson = (const lean_object*)&l_Lake_Hash_instFromJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_pureHash___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_pureHash___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_pureHash(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_pureHash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeHash___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeHash(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeHashIdOfHashable___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeHashIdOfHashable(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_computeBinFileHash(lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeBinFileHash___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instComputeHashFilePathIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_computeBinFileHash___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instComputeHashFilePathIO___closed__0 = (const lean_object*)&l_Lake_instComputeHashFilePathIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instComputeHashFilePathIO = (const lean_object*)&l_Lake_instComputeHashFilePathIO___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_computeTextFileHash(lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeTextFileHash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instCoeTextFilePathFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instCoeTextFilePathFilePath___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_instCoeTextFilePathFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instCoeTextFilePathFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instCoeTextFilePathFilePath___closed__0 = (const lean_object*)&l_Lake_instCoeTextFilePathFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instCoeTextFilePathFilePath = (const lean_object*)&l_Lake_instCoeTextFilePathFilePath___closed__0_value;
static const lean_closure_object l_Lake_instComputeHashTextFilePathIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_computeTextFileHash___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instComputeHashTextFilePathIO___closed__0 = (const lean_object*)&l_Lake_instComputeHashTextFilePathIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instComputeHashTextFilePathIO = (const lean_object*)&l_Lake_instComputeHashTextFilePathIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToStringTextFilePath = (const lean_object*)&l_Lake_instCoeTextFilePathFilePath___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_computeFileHash(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_computeFileHash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__0(uint64_t, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_computeArrayHash___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(187, 6, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l_Lake_computeArrayHash___redArg___boxed__const__1 = (const lean_object*)&l_Lake_computeArrayHash___redArg___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArrayHash(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeHashArrayOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instComputeHashArrayOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_MTime_instOfNat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_MTime_instOfNat___closed__0;
LEAN_EXPORT lean_object* l_Lake_MTime_instOfNat;
LEAN_EXPORT uint8_t l_Lake_MTime_instBEq___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instBEq___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_MTime_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MTime_instBEq___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MTime_instBEq___closed__0 = (const lean_object*)&l_Lake_MTime_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MTime_instBEq = (const lean_object*)&l_Lake_MTime_instBEq___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_MTime_instRepr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MTime_instRepr___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MTime_instRepr___closed__0 = (const lean_object*)&l_Lake_MTime_instRepr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MTime_instRepr = (const lean_object*)&l_Lake_MTime_instRepr___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_MTime_instOrd___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instOrd___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_MTime_instOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MTime_instOrd___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MTime_instOrd___closed__0 = (const lean_object*)&l_Lake_MTime_instOrd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MTime_instOrd = (const lean_object*)&l_Lake_MTime_instOrd___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MTime_instLT;
LEAN_EXPORT lean_object* l_Lake_MTime_instLE;
LEAN_EXPORT lean_object* l_Lake_MTime_instMin___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instMin___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_MTime_instMin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MTime_instMin___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MTime_instMin___closed__0 = (const lean_object*)&l_Lake_MTime_instMin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MTime_instMin = (const lean_object*)&l_Lake_MTime_instMin___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MTime_instMax___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_instMax___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_MTime_instMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MTime_instMax___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MTime_instMax___closed__0 = (const lean_object*)&l_Lake_MTime_instMax___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MTime_instMax = (const lean_object*)&l_Lake_MTime_instMax___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MTime_instNilTrace;
LEAN_EXPORT const lean_object* l_Lake_MTime_instMixTrace = (const lean_object*)&l_Lake_MTime_instMax___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_getFileMTime(lean_object*);
LEAN_EXPORT lean_object* l_Lake_getFileMTime___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instGetMTimeFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_getFileMTime___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instGetMTimeFilePath___closed__0 = (const lean_object*)&l_Lake_instGetMTimeFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instGetMTimeFilePath = (const lean_object*)&l_Lake_instGetMTimeFilePath___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instGetMTimeTextFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instGetMTimeTextFilePath___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instGetMTimeTextFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instGetMTimeTextFilePath___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instGetMTimeTextFilePath___closed__0 = (const lean_object*)&l_Lake_instGetMTimeTextFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instGetMTimeTextFilePath = (const lean_object*)&l_Lake_instGetMTimeTextFilePath___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprBuildTrace_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caption"};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__2_value),((lean_object*)&l_Lake_instReprHash_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lake_instReprBuildTrace_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__4;
static const lean_string_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__4_value;
static const lean_string_object l_Lake_instReprBuildTrace_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inputs"};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprBuildTrace_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__7;
static const lean_string_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__9_value;
static const lean_string_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__6_value;
static const lean_ctor_object l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lake_instReprBuildTrace_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hash"};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__8_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__9 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__9_value;
static lean_once_cell_t l_Lake_instReprBuildTrace_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__10;
static const lean_string_object l_Lake_instReprBuildTrace_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mtime"};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__11 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lake_instReprBuildTrace_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__11_value)}};
static const lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__12 = (const lean_object*)&l_Lake_instReprBuildTrace_repr___redArg___closed__12_value;
static lean_once_cell_t l_Lake_instReprBuildTrace_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildTrace_repr___redArg___closed__13;
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprBuildTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprBuildTrace_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprBuildTrace___closed__0 = (const lean_object*)&l_Lake_instReprBuildTrace___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprBuildTrace = (const lean_object*)&l_Lake_instReprBuildTrace___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_withCaption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_withoutInputs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofHash(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofHash___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_BuildTrace_instCoeHash___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "<hash>"};
static const lean_object* l_Lake_BuildTrace_instCoeHash___lam__0___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instCoeHash___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeHash___lam__0(uint64_t);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeHash___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_BuildTrace_instCoeHash___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildTrace_instCoeHash___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_BuildTrace_instCoeHash___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instCoeHash___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_BuildTrace_instCoeHash = (const lean_object*)&l_Lake_BuildTrace_instCoeHash___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofMTime(lean_object*, lean_object*);
static const lean_string_object l_Lake_BuildTrace_instCoeMTime___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<mtime>"};
static const lean_object* l_Lake_BuildTrace_instCoeMTime___lam__0___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instCoeMTime___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeMTime___lam__0(lean_object*);
static const lean_closure_object l_Lake_BuildTrace_instCoeMTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildTrace_instCoeMTime___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_BuildTrace_instCoeMTime___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instCoeMTime___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_BuildTrace_instCoeMTime = (const lean_object*)&l_Lake_BuildTrace_instCoeMTime___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_nil(lean_object*);
static const lean_string_object l_Lake_BuildTrace_instNilTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l_Lake_BuildTrace_instNilTrace___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instNilTrace___closed__0_value;
static lean_once_cell_t l_Lake_BuildTrace_instNilTrace___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuildTrace_instNilTrace___closed__1;
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instNilTrace;
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_mix(lean_object*, lean_object*);
static const lean_closure_object l_Lake_BuildTrace_instMixTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildTrace_mix, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_BuildTrace_instMixTrace___closed__0 = (const lean_object*)&l_Lake_BuildTrace_instMixTrace___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_BuildTrace_instMixTrace = (const lean_object*)&l_Lake_BuildTrace_instMixTrace___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstHash___redArg(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstHash___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstHash(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstHash___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstTime___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstTime___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstTime(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeTrace___redArg(lean_object* v_inst_3_, lean_object* v_inst_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_6_ = lean_apply_1(v_inst_3_, v_a_5_);
v___x_7_ = lean_apply_2(v_inst_4_, lean_box(0), v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeTrace(lean_object* v_00_u03b1_8_, lean_object* v_m_9_, lean_object* v_00_u03c4_10_, lean_object* v_n_11_, lean_object* v_inst_12_, lean_object* v_inst_13_, lean_object* v_a_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_apply_1(v_inst_12_, v_a_14_);
v___x_16_ = lean_apply_2(v_inst_13_, lean_box(0), v___x_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___redArg(lean_object* v_inst_17_){
_start:
{
lean_inc(v_inst_17_);
return v_inst_17_;
}
}
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___redArg___boxed(lean_object* v_inst_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l_Lake_inhabitedOfNilTrace___redArg(v_inst_18_);
lean_dec(v_inst_18_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace(lean_object* v_00_u03b1_20_, lean_object* v_inst_21_){
_start:
{
lean_inc(v_inst_21_);
return v_inst_21_;
}
}
LEAN_EXPORT lean_object* l_Lake_inhabitedOfNilTrace___boxed(lean_object* v_00_u03b1_22_, lean_object* v_inst_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lake_inhabitedOfNilTrace(v_00_u03b1_22_, v_inst_23_);
lean_dec(v_inst_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lake_mixTraceList___redArg(lean_object* v_inst_25_, lean_object* v_inst_26_, lean_object* v_traces_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_List_foldl___redArg(v_inst_25_, v_inst_26_, v_traces_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lake_mixTraceList(lean_object* v_00_u03c4_29_, lean_object* v_inst_30_, lean_object* v_inst_31_, lean_object* v_traces_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_List_foldl___redArg(v_inst_30_, v_inst_31_, v_traces_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lake_mixTraceArray___redArg___lam__0(lean_object* v_inst_34_, lean_object* v_x1_35_, lean_object* v_x2_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_apply_2(v_inst_34_, v_x1_35_, v_x2_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_mixTraceArray___redArg(lean_object* v_inst_57_, lean_object* v_inst_58_, lean_object* v_traces_59_){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v___x_60_ = lean_unsigned_to_nat(0u);
v___x_61_ = lean_array_get_size(v_traces_59_);
v___x_62_ = ((lean_object*)(l_Lake_mixTraceArray___redArg___closed__9));
v___x_63_ = lean_nat_dec_lt(v___x_60_, v___x_61_);
if (v___x_63_ == 0)
{
lean_dec_ref(v_traces_59_);
lean_dec(v_inst_57_);
return v_inst_58_;
}
else
{
lean_object* v___f_64_; size_t v___x_65_; size_t v___x_66_; lean_object* v___x_67_; 
v___f_64_ = lean_alloc_closure((void*)(l_Lake_mixTraceArray___redArg___lam__0), 3, 1);
lean_closure_set(v___f_64_, 0, v_inst_57_);
v___x_65_ = ((size_t)0ULL);
v___x_66_ = lean_usize_of_nat(v___x_61_);
v___x_67_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_62_, v___f_64_, v_traces_59_, v___x_65_, v___x_66_, v_inst_58_);
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mixTraceArray(lean_object* v_00_u03c4_68_, lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_traces_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Lake_mixTraceArray___redArg(v_inst_69_, v_inst_70_, v_traces_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg___lam__0(lean_object* v_inst_73_, lean_object* v_ts_74_, lean_object* v_toPure_75_, lean_object* v_____do__lift_76_){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_apply_2(v_inst_73_, v_ts_74_, v_____do__lift_76_);
v___x_78_ = lean_apply_2(v_toPure_75_, lean_box(0), v___x_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg___lam__1(lean_object* v_inst_79_, lean_object* v_toPure_80_, lean_object* v_inst_81_, lean_object* v_inst_82_, lean_object* v_toBind_83_, lean_object* v_ts_84_, lean_object* v_t_85_){
_start:
{
lean_object* v___f_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___f_86_ = lean_alloc_closure((void*)(l_Lake_computeListTrace___redArg___lam__0), 4, 3);
lean_closure_set(v___f_86_, 0, v_inst_79_);
lean_closure_set(v___f_86_, 1, v_ts_84_);
lean_closure_set(v___f_86_, 2, v_toPure_80_);
v___x_87_ = lean_apply_1(v_inst_81_, v_t_85_);
v___x_88_ = lean_apply_2(v_inst_82_, lean_box(0), v___x_87_);
v___x_89_ = lean_apply_4(v_toBind_83_, lean_box(0), lean_box(0), v___x_88_, v___f_86_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeListTrace___redArg(lean_object* v_inst_90_, lean_object* v_inst_91_, lean_object* v_inst_92_, lean_object* v_inst_93_, lean_object* v_inst_94_, lean_object* v_as_95_){
_start:
{
lean_object* v_toApplicative_96_; lean_object* v_toBind_97_; lean_object* v_toPure_98_; lean_object* v___f_99_; lean_object* v___x_100_; 
v_toApplicative_96_ = lean_ctor_get(v_inst_94_, 0);
v_toBind_97_ = lean_ctor_get(v_inst_94_, 1);
v_toPure_98_ = lean_ctor_get(v_toApplicative_96_, 1);
lean_inc(v_toBind_97_);
lean_inc(v_toPure_98_);
v___f_99_ = lean_alloc_closure((void*)(l_Lake_computeListTrace___redArg___lam__1), 7, 5);
lean_closure_set(v___f_99_, 0, v_inst_90_);
lean_closure_set(v___f_99_, 1, v_toPure_98_);
lean_closure_set(v___f_99_, 2, v_inst_92_);
lean_closure_set(v___f_99_, 3, v_inst_93_);
lean_closure_set(v___f_99_, 4, v_toBind_97_);
v___x_100_ = l_List_foldlM___redArg(v_inst_94_, v___f_99_, v_inst_91_, v_as_95_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeListTrace(lean_object* v_00_u03c4_101_, lean_object* v_00_u03b1_102_, lean_object* v_m_103_, lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_inst_106_, lean_object* v_n_107_, lean_object* v_inst_108_, lean_object* v_inst_109_, lean_object* v_as_110_){
_start:
{
lean_object* v_toApplicative_111_; lean_object* v_toBind_112_; lean_object* v_toPure_113_; lean_object* v___f_114_; lean_object* v___x_115_; 
v_toApplicative_111_ = lean_ctor_get(v_inst_109_, 0);
v_toBind_112_ = lean_ctor_get(v_inst_109_, 1);
v_toPure_113_ = lean_ctor_get(v_toApplicative_111_, 1);
lean_inc(v_toBind_112_);
lean_inc(v_toPure_113_);
v___f_114_ = lean_alloc_closure((void*)(l_Lake_computeListTrace___redArg___lam__1), 7, 5);
lean_closure_set(v___f_114_, 0, v_inst_104_);
lean_closure_set(v___f_114_, 1, v_toPure_113_);
lean_closure_set(v___f_114_, 2, v_inst_106_);
lean_closure_set(v___f_114_, 3, v_inst_108_);
lean_closure_set(v___f_114_, 4, v_toBind_112_);
v___x_115_ = l_List_foldlM___redArg(v_inst_109_, v___f_114_, v_inst_105_, v_as_110_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceListOfMonad___redArg(lean_object* v_inst_117_, lean_object* v_inst_118_, lean_object* v_inst_119_, lean_object* v_inst_120_){
_start:
{
lean_object* v___f_121_; lean_object* v___x_122_; 
v___f_121_ = ((lean_object*)(l_Lake_instComputeTraceListOfMonad___redArg___closed__0));
v___x_122_ = lean_alloc_closure((void*)(l_Lake_computeListTrace), 10, 9);
lean_closure_set(v___x_122_, 0, lean_box(0));
lean_closure_set(v___x_122_, 1, lean_box(0));
lean_closure_set(v___x_122_, 2, lean_box(0));
lean_closure_set(v___x_122_, 3, v_inst_117_);
lean_closure_set(v___x_122_, 4, v_inst_118_);
lean_closure_set(v___x_122_, 5, v_inst_119_);
lean_closure_set(v___x_122_, 6, lean_box(0));
lean_closure_set(v___x_122_, 7, v___f_121_);
lean_closure_set(v___x_122_, 8, v_inst_120_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceListOfMonad(lean_object* v_00_u03c4_123_, lean_object* v_00_u03b1_124_, lean_object* v_m_125_, lean_object* v_inst_126_, lean_object* v_inst_127_, lean_object* v_inst_128_, lean_object* v_inst_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lake_instComputeTraceListOfMonad___redArg(v_inst_126_, v_inst_127_, v_inst_128_, v_inst_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayTrace___redArg(lean_object* v_inst_131_, lean_object* v_inst_132_, lean_object* v_inst_133_, lean_object* v_inst_134_, lean_object* v_inst_135_, lean_object* v_as_136_){
_start:
{
lean_object* v_toApplicative_137_; lean_object* v_toBind_138_; lean_object* v_toPure_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v_toApplicative_137_ = lean_ctor_get(v_inst_135_, 0);
v_toBind_138_ = lean_ctor_get(v_inst_135_, 1);
v_toPure_139_ = lean_ctor_get(v_toApplicative_137_, 1);
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_array_get_size(v_as_136_);
v___x_142_ = lean_nat_dec_lt(v___x_140_, v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; 
lean_inc(v_toPure_139_);
lean_dec_ref(v_as_136_);
lean_dec_ref(v_inst_135_);
lean_dec(v_inst_134_);
lean_dec(v_inst_133_);
lean_dec(v_inst_131_);
v___x_143_ = lean_apply_2(v_toPure_139_, lean_box(0), v_inst_132_);
return v___x_143_;
}
else
{
lean_object* v___f_144_; size_t v___x_145_; size_t v___x_146_; lean_object* v___x_147_; 
lean_inc(v_toBind_138_);
lean_inc(v_toPure_139_);
v___f_144_ = lean_alloc_closure((void*)(l_Lake_computeListTrace___redArg___lam__1), 7, 5);
lean_closure_set(v___f_144_, 0, v_inst_131_);
lean_closure_set(v___f_144_, 1, v_toPure_139_);
lean_closure_set(v___f_144_, 2, v_inst_133_);
lean_closure_set(v___f_144_, 3, v_inst_134_);
lean_closure_set(v___f_144_, 4, v_toBind_138_);
v___x_145_ = ((size_t)0ULL);
v___x_146_ = lean_usize_of_nat(v___x_141_);
v___x_147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_135_, v___f_144_, v_as_136_, v___x_145_, v___x_146_, v_inst_132_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayTrace(lean_object* v_00_u03c4_148_, lean_object* v_00_u03b1_149_, lean_object* v_m_150_, lean_object* v_inst_151_, lean_object* v_inst_152_, lean_object* v_inst_153_, lean_object* v_n_154_, lean_object* v_inst_155_, lean_object* v_inst_156_, lean_object* v_as_157_){
_start:
{
lean_object* v_toApplicative_158_; lean_object* v_toBind_159_; lean_object* v_toPure_160_; lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_toApplicative_158_ = lean_ctor_get(v_inst_156_, 0);
v_toBind_159_ = lean_ctor_get(v_inst_156_, 1);
v_toPure_160_ = lean_ctor_get(v_toApplicative_158_, 1);
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_array_get_size(v_as_157_);
v___x_163_ = lean_nat_dec_lt(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; 
lean_inc(v_toPure_160_);
lean_dec_ref(v_as_157_);
lean_dec_ref(v_inst_156_);
lean_dec(v_inst_155_);
lean_dec(v_inst_153_);
lean_dec(v_inst_151_);
v___x_164_ = lean_apply_2(v_toPure_160_, lean_box(0), v_inst_152_);
return v___x_164_;
}
else
{
lean_object* v___f_165_; size_t v___x_166_; size_t v___x_167_; lean_object* v___x_168_; 
lean_inc(v_toBind_159_);
lean_inc(v_toPure_160_);
v___f_165_ = lean_alloc_closure((void*)(l_Lake_computeListTrace___redArg___lam__1), 7, 5);
lean_closure_set(v___f_165_, 0, v_inst_151_);
lean_closure_set(v___f_165_, 1, v_toPure_160_);
lean_closure_set(v___f_165_, 2, v_inst_153_);
lean_closure_set(v___f_165_, 3, v_inst_155_);
lean_closure_set(v___f_165_, 4, v_toBind_159_);
v___x_166_ = ((size_t)0ULL);
v___x_167_ = lean_usize_of_nat(v___x_162_);
v___x_168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_156_, v___f_165_, v_as_157_, v___x_166_, v___x_167_, v_inst_152_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceArrayOfMonad___redArg(lean_object* v_inst_169_, lean_object* v_inst_170_, lean_object* v_inst_171_, lean_object* v_inst_172_){
_start:
{
lean_object* v___f_173_; lean_object* v___x_174_; 
v___f_173_ = ((lean_object*)(l_Lake_instComputeTraceListOfMonad___redArg___closed__0));
v___x_174_ = lean_alloc_closure((void*)(l_Lake_computeArrayTrace), 10, 9);
lean_closure_set(v___x_174_, 0, lean_box(0));
lean_closure_set(v___x_174_, 1, lean_box(0));
lean_closure_set(v___x_174_, 2, lean_box(0));
lean_closure_set(v___x_174_, 3, v_inst_169_);
lean_closure_set(v___x_174_, 4, v_inst_170_);
lean_closure_set(v___x_174_, 5, v_inst_171_);
lean_closure_set(v___x_174_, 6, lean_box(0));
lean_closure_set(v___x_174_, 7, v___f_173_);
lean_closure_set(v___x_174_, 8, v_inst_172_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceArrayOfMonad(lean_object* v_00_u03c4_175_, lean_object* v_00_u03b1_176_, lean_object* v_m_177_, lean_object* v_inst_178_, lean_object* v_inst_179_, lean_object* v_inst_180_, lean_object* v_inst_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lake_instComputeTraceArrayOfMonad___redArg(v_inst_178_, v_inst_179_, v_inst_180_, v_inst_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprHash_repr_spec__0(lean_object* v_a_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_nat_to_int(v_a_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Lake_instReprHash_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_unsigned_to_nat(7u);
v___x_199_ = lean_nat_to_int(v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_Lake_instReprHash_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__0));
v___x_202_ = lean_string_length(v___x_201_);
return v___x_202_;
}
}
static lean_object* _init_l_Lake_instReprHash_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_obj_once(&l_Lake_instReprHash_repr___redArg___closed__9, &l_Lake_instReprHash_repr___redArg___closed__9_once, _init_l_Lake_instReprHash_repr___redArg___closed__9);
v___x_204_ = lean_nat_to_int(v___x_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___redArg(uint64_t v_x_209_){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_210_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__6));
v___x_211_ = lean_obj_once(&l_Lake_instReprHash_repr___redArg___closed__7, &l_Lake_instReprHash_repr___redArg___closed__7_once, _init_l_Lake_instReprHash_repr___redArg___closed__7);
v___x_212_ = lean_uint64_to_nat(v_x_209_);
v___x_213_ = l_Nat_reprFast(v___x_212_);
lean_dec(v___x_212_);
v___x_214_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
v___x_215_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_211_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
v___x_216_ = 0;
v___x_217_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_217_, 0, v___x_215_);
lean_ctor_set_uint8(v___x_217_, sizeof(void*)*1, v___x_216_);
v___x_218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_218_, 0, v___x_210_);
lean_ctor_set(v___x_218_, 1, v___x_217_);
v___x_219_ = lean_obj_once(&l_Lake_instReprHash_repr___redArg___closed__10, &l_Lake_instReprHash_repr___redArg___closed__10_once, _init_l_Lake_instReprHash_repr___redArg___closed__10);
v___x_220_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__11));
v___x_221_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v___x_218_);
v___x_222_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__12));
v___x_223_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_219_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
v___x_225_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set_uint8(v___x_225_, sizeof(void*)*1, v___x_216_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___redArg___boxed(lean_object* v_x_226_){
_start:
{
uint64_t v_x_147__boxed_227_; lean_object* v_res_228_; 
v_x_147__boxed_227_ = lean_unbox_uint64(v_x_226_);
lean_dec_ref(v_x_226_);
v_res_228_ = l_Lake_instReprHash_repr___redArg(v_x_147__boxed_227_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr(uint64_t v_x_229_, lean_object* v_prec_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Lake_instReprHash_repr___redArg(v_x_229_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprHash_repr___boxed(lean_object* v_x_232_, lean_object* v_prec_233_){
_start:
{
uint64_t v_x_206__boxed_234_; lean_object* v_res_235_; 
v_x_206__boxed_234_ = lean_unbox_uint64(v_x_232_);
lean_dec_ref(v_x_232_);
v_res_235_ = l_Lake_instReprHash_repr(v_x_206__boxed_234_, v_prec_233_);
lean_dec(v_prec_233_);
return v_res_235_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqHash_decEq(uint64_t v_x_238_, uint64_t v_x_239_){
_start:
{
uint8_t v___x_240_; 
v___x_240_ = lean_uint64_dec_eq(v_x_238_, v_x_239_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqHash_decEq___boxed(lean_object* v_x_241_, lean_object* v_x_242_){
_start:
{
uint64_t v_x_31__boxed_243_; uint64_t v_x_32__boxed_244_; uint8_t v_res_245_; lean_object* v_r_246_; 
v_x_31__boxed_243_ = lean_unbox_uint64(v_x_241_);
lean_dec_ref(v_x_241_);
v_x_32__boxed_244_ = lean_unbox_uint64(v_x_242_);
lean_dec_ref(v_x_242_);
v_res_245_ = l_Lake_instDecidableEqHash_decEq(v_x_31__boxed_243_, v_x_32__boxed_244_);
v_r_246_ = lean_box(v_res_245_);
return v_r_246_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqHash(uint64_t v_x_247_, uint64_t v_x_248_){
_start:
{
uint8_t v___x_249_; 
v___x_249_ = lean_uint64_dec_eq(v_x_247_, v_x_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqHash___boxed(lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
uint64_t v_x_6__boxed_252_; uint64_t v_x_7__boxed_253_; uint8_t v_res_254_; lean_object* v_r_255_; 
v_x_6__boxed_252_ = lean_unbox_uint64(v_x_250_);
lean_dec_ref(v_x_250_);
v_x_7__boxed_253_ = lean_unbox_uint64(v_x_251_);
lean_dec_ref(v_x_251_);
v_res_254_ = l_Lake_instDecidableEqHash(v_x_6__boxed_252_, v_x_7__boxed_253_);
v_r_255_ = lean_box(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_instHashable___lam__0(uint64_t v_self_256_){
_start:
{
return v_self_256_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_instHashable___lam__0___boxed(lean_object* v_self_257_){
_start:
{
uint64_t v_self_boxed_258_; uint64_t v_res_259_; lean_object* v_r_260_; 
v_self_boxed_258_ = lean_unbox_uint64(v_self_257_);
lean_dec_ref(v_self_257_);
v_res_259_ = l_Lake_Hash_instHashable___lam__0(v_self_boxed_258_);
v_r_260_ = lean_box_uint64(v_res_259_);
return v_r_260_;
}
}
static uint64_t _init_l_Lake_Hash_nil(void){
_start:
{
uint64_t v___x_263_; 
v___x_263_ = 1723ULL;
return v___x_263_;
}
}
static uint64_t _init_l_Lake_Hash_instNilTrace(void){
_start:
{
uint64_t v___x_264_; 
v___x_264_ = 1723ULL;
return v___x_264_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofNat(lean_object* v_n_265_){
_start:
{
uint64_t v___x_266_; 
v___x_266_ = lean_uint64_of_nat(v_n_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofNat___boxed(lean_object* v_n_267_){
_start:
{
uint64_t v_res_268_; lean_object* v_r_269_; 
v_res_268_ = l_Lake_Hash_ofNat(v_n_267_);
lean_dec(v_n_267_);
v_r_269_ = lean_box_uint64(v_res_268_);
return v_r_269_;
}
}
static lean_object* _init_l_Lake_Hash_ofJsonNumber_x3f___closed__2(void){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_nat_to_int(v___x_273_);
return v___x_274_;
}
}
static lean_object* _init_l_Lake_Hash_ofJsonNumber_x3f___closed__3(void){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = lean_cstr_to_nat("18446744073709551616");
return v___x_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Hash_ofJsonNumber_x3f(lean_object* v_n_279_){
_start:
{
lean_object* v_mantissa_282_; lean_object* v_exponent_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v_mantissa_282_ = lean_ctor_get(v_n_279_, 0);
v_exponent_283_ = lean_ctor_get(v_n_279_, 1);
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_nat_dec_eq(v_exponent_283_, v___x_284_);
if (v___x_285_ == 0)
{
goto v___jp_280_;
}
else
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = lean_obj_once(&l_Lake_Hash_ofJsonNumber_x3f___closed__2, &l_Lake_Hash_ofJsonNumber_x3f___closed__2_once, _init_l_Lake_Hash_ofJsonNumber_x3f___closed__2);
v___x_287_ = lean_int_dec_le(v___x_286_, v_mantissa_282_);
if (v___x_287_ == 0)
{
goto v___jp_280_;
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_288_ = l_Int_toNat(v_mantissa_282_);
v___x_289_ = lean_obj_once(&l_Lake_Hash_ofJsonNumber_x3f___closed__3, &l_Lake_Hash_ofJsonNumber_x3f___closed__3_once, _init_l_Lake_Hash_ofJsonNumber_x3f___closed__3);
v___x_290_ = lean_nat_dec_lt(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; 
lean_dec(v___x_288_);
v___x_291_ = ((lean_object*)(l_Lake_Hash_ofJsonNumber_x3f___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_291_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_291_);
lean_dec_ref(v___x_291_);
return _res;
}
else
{
uint64_t v___x_292_; uint8_t v_tag_293_; lean_object* v___x_294_; 
v___x_292_ = lean_uint64_of_nat(v___x_288_);
lean_dec(v___x_288_);
v_tag_293_ = 1;
v___x_294_ = lean_box_uint64(v___x_292_);
struct lean_results_1 _res = {v___x_294_, v_tag_293_};
return _res;
}
}
}
v___jp_280_:
{
lean_object* v___x_281_; 
v___x_281_ = ((lean_object*)(l_Lake_Hash_ofJsonNumber_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_281_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_281_);
lean_dec_ref(v___x_281_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofJsonNumber_x3f___boxed(lean_object* v_n_295_){
_start:
{
lean_object* v_res_296_; 
{
struct lean_results_1 _res = l_Lake_Hash_ofJsonNumber_x3f(v_n_295_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
lean_dec_ref(v_n_295_);
return v_res_296_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg(lean_object* v_s_297_, lean_object* v_n_298_, lean_object* v_j_299_, uint64_t v_a_300_){
_start:
{
lean_object* v_zero_301_; uint8_t v_isZero_302_; 
v_zero_301_ = lean_unsigned_to_nat(0u);
v_isZero_302_ = lean_nat_dec_eq(v_j_299_, v_zero_301_);
if (v_isZero_302_ == 1)
{
lean_dec(v_j_299_);
return v_a_300_;
}
else
{
lean_object* v_one_303_; lean_object* v_n_304_; lean_object* v___x_305_; uint8_t v_c_306_; uint8_t v___x_307_; uint8_t v___x_308_; 
v_one_303_ = lean_unsigned_to_nat(1u);
v_n_304_ = lean_nat_sub(v_j_299_, v_one_303_);
v___x_305_ = lean_nat_sub(v_n_298_, v_j_299_);
lean_dec(v_j_299_);
v_c_306_ = lean_string_get_byte_fast(v_s_297_, v___x_305_);
v___x_307_ = 57;
v___x_308_ = lean_uint8_dec_le(v_c_306_, v___x_307_);
if (v___x_308_ == 0)
{
uint8_t v___x_309_; uint8_t v___x_310_; 
v___x_309_ = 97;
v___x_310_ = lean_uint8_dec_le(v___x_309_, v_c_306_);
if (v___x_310_ == 0)
{
uint64_t v___x_311_; uint64_t v___x_312_; uint8_t v___x_313_; uint8_t v___x_314_; uint64_t v___x_315_; uint64_t v___x_316_; 
v___x_311_ = 4ULL;
v___x_312_ = lean_uint64_shift_left(v_a_300_, v___x_311_);
v___x_313_ = 55;
v___x_314_ = lean_uint8_sub(v_c_306_, v___x_313_);
v___x_315_ = lean_uint8_to_uint64(v___x_314_);
v___x_316_ = lean_uint64_add(v___x_312_, v___x_315_);
v_j_299_ = v_n_304_;
v_a_300_ = v___x_316_;
goto _start;
}
else
{
uint64_t v___x_318_; uint64_t v___x_319_; uint8_t v___x_320_; uint8_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; 
v___x_318_ = 4ULL;
v___x_319_ = lean_uint64_shift_left(v_a_300_, v___x_318_);
v___x_320_ = 87;
v___x_321_ = lean_uint8_sub(v_c_306_, v___x_320_);
v___x_322_ = lean_uint8_to_uint64(v___x_321_);
v___x_323_ = lean_uint64_add(v___x_319_, v___x_322_);
v_j_299_ = v_n_304_;
v_a_300_ = v___x_323_;
goto _start;
}
}
else
{
uint64_t v___x_325_; uint64_t v___x_326_; uint8_t v___x_327_; uint8_t v___x_328_; uint64_t v___x_329_; uint64_t v___x_330_; 
v___x_325_ = 4ULL;
v___x_326_ = lean_uint64_shift_left(v_a_300_, v___x_325_);
v___x_327_ = 48;
v___x_328_ = lean_uint8_sub(v_c_306_, v___x_327_);
v___x_329_ = lean_uint8_to_uint64(v___x_328_);
v___x_330_ = lean_uint64_add(v___x_326_, v___x_329_);
v_j_299_ = v_n_304_;
v_a_300_ = v___x_330_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg___boxed(lean_object* v_s_332_, lean_object* v_n_333_, lean_object* v_j_334_, lean_object* v_a_335_){
_start:
{
uint64_t v_a_246__boxed_336_; uint64_t v_res_337_; lean_object* v_r_338_; 
v_a_246__boxed_336_ = lean_unbox_uint64(v_a_335_);
lean_dec_ref(v_a_335_);
v_res_337_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg(v_s_332_, v_n_333_, v_j_334_, v_a_246__boxed_336_);
lean_dec(v_n_333_);
lean_dec_ref(v_s_332_);
v_r_338_ = lean_box_uint64(v_res_337_);
return v_r_338_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofHex(lean_object* v_s_339_){
_start:
{
lean_object* v___x_340_; uint64_t v___x_341_; uint64_t v___x_342_; 
v___x_340_ = lean_string_utf8_byte_size(v_s_339_);
v___x_341_ = 0ULL;
v___x_342_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg(v_s_339_, v___x_340_, v___x_340_, v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex___boxed(lean_object* v_s_343_){
_start:
{
uint64_t v_res_344_; lean_object* v_r_345_; 
v_res_344_ = l_Lake_Hash_ofHex(v_s_343_);
lean_dec_ref(v_s_343_);
v_r_345_ = lean_box_uint64(v_res_344_);
return v_r_345_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0(lean_object* v_s_346_, lean_object* v_n_347_, lean_object* v_j_348_, lean_object* v_a_349_, uint64_t v_a_350_){
_start:
{
uint64_t v___x_351_; 
v___x_351_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___redArg(v_s_346_, v_n_347_, v_j_348_, v_a_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0___boxed(lean_object* v_s_352_, lean_object* v_n_353_, lean_object* v_j_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
uint64_t v_a_310__boxed_357_; uint64_t v_res_358_; lean_object* v_r_359_; 
v_a_310__boxed_357_ = lean_unbox_uint64(v_a_356_);
lean_dec_ref(v_a_356_);
v_res_358_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lake_Hash_ofHex_spec__0(v_s_352_, v_n_353_, v_j_354_, v_a_355_, v_a_310__boxed_357_);
lean_dec(v_n_353_);
lean_dec_ref(v_s_352_);
v_r_359_ = lean_box_uint64(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex_x3f(lean_object* v_s_360_){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_361_ = lean_string_utf8_byte_size(v_s_360_);
v___x_362_ = lean_unsigned_to_nat(16u);
v___x_363_ = lean_nat_dec_eq(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; 
v___x_364_ = lean_box(0);
return v___x_364_;
}
else
{
uint8_t v___x_365_; 
v___x_365_ = l_Lake_isHex(v_s_360_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; 
v___x_366_ = lean_box(0);
return v___x_366_;
}
else
{
uint64_t v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_367_ = l_Lake_Hash_ofHex(v_s_360_);
v___x_368_ = lean_box_uint64(v___x_367_);
v___x_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_369_, 0, v___x_368_);
return v___x_369_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofHex_x3f___boxed(lean_object* v_s_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lake_Hash_ofHex_x3f(v_s_370_);
lean_dec_ref(v_s_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_hex(uint64_t v_self_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Lake_lowerHexUInt64(v_self_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_hex___boxed(lean_object* v_self_374_){
_start:
{
uint64_t v_self_boxed_375_; lean_object* v_res_376_; 
v_self_boxed_375_ = lean_unbox_uint64(v_self_374_);
lean_dec_ref(v_self_374_);
v_res_376_ = l_Lake_Hash_hex(v_self_boxed_375_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofDecimal_x3f(lean_object* v_s_377_){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_string_utf8_byte_size(v_s_377_);
v___x_380_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_380_, 0, v_s_377_);
lean_ctor_set(v___x_380_, 1, v___x_378_);
lean_ctor_set(v___x_380_, 2, v___x_379_);
v___x_381_ = lean_string_slice_to_nat(v___x_380_);
if (!lean_is_scalar(v___x_381_))
{
lean_object* v_val_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_392_; 
v_val_383_ = lean_ctor_get(v___x_381_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_392_ == 0)
{
v___x_385_ = v___x_381_;
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_val_383_);
lean_dec(v___x_381_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
uint64_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_387_ = lean_uint64_of_nat(v_val_383_);
lean_dec(v_val_383_);
v___x_388_ = lean_box_uint64(v___x_387_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_388_);
v___x_390_ = v___x_385_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_388_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
else
{
lean_object* v___x_382_; 
v___x_382_ = lean_box(0);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofString_x3f(lean_object* v_s_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = l_Lake_Hash_ofHex_x3f(v_s_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofString_x3f___boxed(lean_object* v_s_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lake_Hash_ofString_x3f(v_s_395_);
lean_dec_ref(v_s_395_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_load_x3f(lean_object* v_hashFile_397_){
_start:
{
lean_object* v___y_399_; uint8_t v___y_400_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_hashFile_397_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
lean_object* v___x_401_; 
v___x_401_ = l_Lake_Hash_ofHex_x3f(v___y_399_);
lean_dec(v___y_399_);
return v___x_401_;
}
else
{
lean_object* v___x_402_; 
lean_dec(v___y_399_);
v___x_402_ = lean_box(0);
return v___x_402_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_load_x3f___boxed(lean_object* v_hashFile_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Lake_Hash_load_x3f(v_hashFile_403_);
lean_dec_ref(v_hashFile_403_);
return v_res_405_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_mix(uint64_t v_h1_406_, uint64_t v_h2_407_){
_start:
{
uint64_t v___x_408_; 
v___x_408_ = lean_uint64_mix_hash(v_h1_406_, v_h2_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_mix___boxed(lean_object* v_h1_409_, lean_object* v_h2_410_){
_start:
{
uint64_t v_h1_boxed_411_; uint64_t v_h2_boxed_412_; uint64_t v_res_413_; lean_object* v_r_414_; 
v_h1_boxed_411_ = lean_unbox_uint64(v_h1_409_);
lean_dec_ref(v_h1_409_);
v_h2_boxed_412_ = lean_unbox_uint64(v_h2_410_);
lean_dec_ref(v_h2_410_);
v_res_413_ = l_Lake_Hash_mix(v_h1_boxed_411_, v_h2_boxed_412_);
v_r_414_ = lean_box_uint64(v_res_413_);
return v_r_414_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_toString(uint64_t v_self_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = l_Lake_lowerHexUInt64(v_self_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_toString___boxed(lean_object* v_self_419_){
_start:
{
uint64_t v_self_boxed_420_; lean_object* v_res_421_; 
v_self_boxed_420_ = lean_unbox_uint64(v_self_419_);
lean_dec_ref(v_self_419_);
v_res_421_ = l_Lake_Hash_toString(v_self_boxed_420_);
return v_res_421_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofHashable___redArg(lean_object* v_inst_424_, lean_object* v_a_425_){
_start:
{
uint64_t v___x_426_; lean_object* v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; 
v___x_426_ = 1723ULL;
v___x_427_ = lean_apply_1(v_inst_424_, v_a_425_);
v___x_428_ = lean_unbox_uint64(v___x_427_);
lean_dec_ref(v___x_427_);
v___x_429_ = lean_uint64_mix_hash(v___x_426_, v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofHashable___redArg___boxed(lean_object* v_inst_430_, lean_object* v_a_431_){
_start:
{
uint64_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Lake_Hash_ofHashable___redArg(v_inst_430_, v_a_431_);
v_r_433_ = lean_box_uint64(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofHashable(lean_object* v_00_u03b1_434_, lean_object* v_inst_435_, lean_object* v_a_436_){
_start:
{
uint64_t v___x_437_; lean_object* v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; 
v___x_437_ = 1723ULL;
v___x_438_ = lean_apply_1(v_inst_435_, v_a_436_);
v___x_439_ = lean_unbox_uint64(v___x_438_);
lean_dec_ref(v___x_438_);
v___x_440_ = lean_uint64_mix_hash(v___x_437_, v___x_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofHashable___boxed(lean_object* v_00_u03b1_441_, lean_object* v_inst_442_, lean_object* v_a_443_){
_start:
{
uint64_t v_res_444_; lean_object* v_r_445_; 
v_res_444_ = l_Lake_Hash_ofHashable(v_00_u03b1_441_, v_inst_442_, v_a_443_);
v_r_445_ = lean_box_uint64(v_res_444_);
return v_r_445_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofString(lean_object* v_str_446_){
_start:
{
uint64_t v___x_447_; uint64_t v___x_448_; uint64_t v___x_449_; 
v___x_447_ = 1723ULL;
v___x_448_ = lean_string_hash(v_str_446_);
v___x_449_ = lean_uint64_mix_hash(v___x_447_, v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofString___boxed(lean_object* v_str_450_){
_start:
{
uint64_t v_res_451_; lean_object* v_r_452_; 
v_res_451_ = l_Lake_Hash_ofString(v_str_450_);
lean_dec_ref(v_str_450_);
v_r_452_ = lean_box_uint64(v_res_451_);
return v_r_452_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofText(lean_object* v_str_453_){
_start:
{
lean_object* v___x_454_; uint64_t v___x_455_; uint64_t v___x_456_; uint64_t v___x_457_; 
v___x_454_ = l_String_crlfToLf(v_str_453_);
v___x_455_ = 1723ULL;
v___x_456_ = lean_string_hash(v___x_454_);
lean_dec_ref(v___x_454_);
v___x_457_ = lean_uint64_mix_hash(v___x_455_, v___x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofText___boxed(lean_object* v_str_458_){
_start:
{
uint64_t v_res_459_; lean_object* v_r_460_; 
v_res_459_ = l_Lake_Hash_ofText(v_str_458_);
lean_dec_ref(v_str_458_);
v_r_460_ = lean_box_uint64(v_res_459_);
return v_r_460_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofByteArray(lean_object* v_bytes_461_){
_start:
{
uint64_t v___x_462_; uint64_t v___x_463_; uint64_t v___x_464_; 
v___x_462_ = 1723ULL;
v___x_463_ = lean_byte_array_hash(v_bytes_461_);
v___x_464_ = lean_uint64_mix_hash(v___x_462_, v___x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofByteArray___boxed(lean_object* v_bytes_465_){
_start:
{
uint64_t v_res_466_; lean_object* v_r_467_; 
v_res_466_ = l_Lake_Hash_ofByteArray(v_bytes_465_);
lean_dec_ref(v_bytes_465_);
v_r_467_ = lean_box_uint64(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT uint64_t l_Lake_Hash_ofBool(uint8_t v_b_468_){
_start:
{
if (v_b_468_ == 0)
{
uint64_t v___x_469_; 
v___x_469_ = 18370132993254720638ULL;
return v___x_469_;
}
else
{
uint64_t v___x_470_; 
v___x_470_ = 8507242618548079515ULL;
return v___x_470_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_ofBool___boxed(lean_object* v_b_471_){
_start:
{
uint8_t v_b_boxed_472_; uint64_t v_res_473_; lean_object* v_r_474_; 
v_b_boxed_472_ = lean_unbox(v_b_471_);
v_res_473_ = l_Lake_Hash_ofBool(v_b_boxed_472_);
v_r_474_ = lean_box_uint64(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_toJson(uint64_t v_self_475_){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = l_Lake_lowerHexUInt64(v_self_475_);
v___x_477_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_toJson___boxed(lean_object* v_self_478_){
_start:
{
uint64_t v_self_boxed_479_; lean_object* v_res_480_; 
v_self_boxed_479_ = lean_unbox_uint64(v_self_478_);
lean_dec_ref(v_self_478_);
v_res_480_ = l_Lake_Hash_toJson(v_self_boxed_479_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Hash_fromJson_x3f(lean_object* v_json_493_){
_start:
{
switch(lean_obj_tag(v_json_493_))
{
case 3:
{
lean_object* v_s_494_; uint8_t v___x_495_; 
v_s_494_ = lean_ctor_get(v_json_493_, 0);
v___x_495_ = l_Lake_isHex(v_s_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; 
v___x_496_ = ((lean_object*)(l_Lake_Hash_fromJson_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_496_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_496_);
lean_dec_ref(v___x_496_);
return _res;
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_497_ = lean_string_utf8_byte_size(v_s_494_);
v___x_498_ = lean_unsigned_to_nat(16u);
v___x_499_ = lean_nat_dec_eq(v___x_497_, v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; 
v___x_500_ = ((lean_object*)(l_Lake_Hash_fromJson_x3f___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_500_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_500_);
lean_dec_ref(v___x_500_);
return _res;
}
else
{
uint64_t v___x_501_; uint8_t v_tag_502_; lean_object* v___x_503_; 
v___x_501_ = l_Lake_Hash_ofHex(v_s_494_);
v_tag_502_ = 1;
v___x_503_ = lean_box_uint64(v___x_501_);
struct lean_results_1 _res = {v___x_503_, v_tag_502_};
return _res;
}
}
}
case 2:
{
lean_object* v_n_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v_n_504_ = lean_ctor_get(v_json_493_, 0);
{
struct lean_results_1 _res = l_Lake_Hash_ofJsonNumber_x3f(v_n_504_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v_tag_509_; 
v___x_507_ = ((lean_object*)(l_Lake_Hash_fromJson_x3f___closed__4));
v___x_508_ = lean_string_append(v___x_507_, v___y_505_);
lean_dec(v___y_505_);
v_tag_509_ = 0;
struct lean_results_1 _res = {v___x_508_, v_tag_509_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_505_, v___y_506_};
return _res;
}
}
default: 
{
lean_object* v___x_510_; 
v___x_510_ = ((lean_object*)(l_Lake_Hash_fromJson_x3f___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_510_);
lean_dec_ref(v___x_510_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Hash_fromJson_x3f___boxed(lean_object* v_json_511_){
_start:
{
lean_object* v_res_512_; 
{
struct lean_results_1 _res = l_Lake_Hash_fromJson_x3f(v_json_511_);
v_res_512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_512_, 0, _res.v0);
}
lean_dec(v_json_511_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___redArg(lean_object* v_inst_515_){
_start:
{
lean_inc(v_inst_515_);
return v_inst_515_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___redArg___boxed(lean_object* v_inst_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Lake_instComputeTraceHashOfComputeHash___redArg(v_inst_516_);
lean_dec(v_inst_516_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash(lean_object* v_00_u03b1_518_, lean_object* v_m_519_, lean_object* v_inst_520_){
_start:
{
lean_inc(v_inst_520_);
return v_inst_520_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeTraceHashOfComputeHash___boxed(lean_object* v_00_u03b1_521_, lean_object* v_m_522_, lean_object* v_inst_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lake_instComputeTraceHashOfComputeHash(v_00_u03b1_521_, v_m_522_, v_inst_523_);
lean_dec(v_inst_523_);
return v_res_524_;
}
}
LEAN_EXPORT uint64_t l_Lake_pureHash___redArg(lean_object* v_inst_525_, lean_object* v_a_526_){
_start:
{
lean_object* v___x_527_; uint64_t v___x_528_; 
v___x_527_ = lean_apply_1(v_inst_525_, v_a_526_);
v___x_528_ = lean_unbox_uint64(v___x_527_);
lean_dec_ref(v___x_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lake_pureHash___redArg___boxed(lean_object* v_inst_529_, lean_object* v_a_530_){
_start:
{
uint64_t v_res_531_; lean_object* v_r_532_; 
v_res_531_ = l_Lake_pureHash___redArg(v_inst_529_, v_a_530_);
v_r_532_ = lean_box_uint64(v_res_531_);
return v_r_532_;
}
}
LEAN_EXPORT uint64_t l_Lake_pureHash(lean_object* v_00_u03b1_533_, lean_object* v_inst_534_, lean_object* v_a_535_){
_start:
{
lean_object* v___x_536_; uint64_t v___x_537_; 
v___x_536_ = lean_apply_1(v_inst_534_, v_a_535_);
v___x_537_ = lean_unbox_uint64(v___x_536_);
lean_dec_ref(v___x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lake_pureHash___boxed(lean_object* v_00_u03b1_538_, lean_object* v_inst_539_, lean_object* v_a_540_){
_start:
{
uint64_t v_res_541_; lean_object* v_r_542_; 
v_res_541_ = l_Lake_pureHash(v_00_u03b1_538_, v_inst_539_, v_a_540_);
v_r_542_ = lean_box_uint64(v_res_541_);
return v_r_542_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeHash___redArg(lean_object* v_inst_543_, lean_object* v_inst_544_, lean_object* v_a_545_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_apply_1(v_inst_543_, v_a_545_);
v___x_547_ = lean_apply_2(v_inst_544_, lean_box(0), v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeHash(lean_object* v_00_u03b1_548_, lean_object* v_m_549_, lean_object* v_n_550_, lean_object* v_inst_551_, lean_object* v_inst_552_, lean_object* v_a_553_){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = lean_apply_1(v_inst_551_, v_a_553_);
v___x_555_ = lean_apply_2(v_inst_552_, lean_box(0), v___x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeHashIdOfHashable___redArg(lean_object* v_inst_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = lean_alloc_closure((void*)(l_Lake_Hash_ofHashable___boxed), 3, 2);
lean_closure_set(v___x_557_, 0, lean_box(0));
lean_closure_set(v___x_557_, 1, v_inst_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeHashIdOfHashable(lean_object* v_00_u03b1_558_, lean_object* v_inst_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = lean_alloc_closure((void*)(l_Lake_Hash_ofHashable___boxed), 3, 2);
lean_closure_set(v___x_560_, 0, lean_box(0));
lean_closure_set(v___x_560_, 1, v_inst_559_);
return v___x_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_computeBinFileHash(lean_object* v_file_561_){
_start:
{
lean_object* v___y_563_; uint8_t v___y_564_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_file_561_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
uint64_t v___x_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint8_t v_tag_568_; lean_object* v___x_569_; 
v___x_565_ = 1723ULL;
v___x_566_ = lean_byte_array_hash(v___y_563_);
lean_dec(v___y_563_);
v___x_567_ = lean_uint64_mix_hash(v___x_565_, v___x_566_);
v_tag_568_ = 0;
v___x_569_ = lean_box_uint64(v___x_567_);
struct lean_results_1 _res = {v___x_569_, v_tag_568_};
return _res;
}
else
{
uint8_t v_tag_570_; 
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeBinFileHash___boxed(lean_object* v_file_571_, lean_object* v_a_572_){
_start:
{
lean_object* v_res_573_; 
{
struct lean_results_1 _res = l_Lake_computeBinFileHash(v_file_571_);
v_res_573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_573_, 0, _res.v0);
}
lean_dec_ref(v_file_571_);
return v_res_573_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_computeTextFileHash(lean_object* v_file_576_){
_start:
{
lean_object* v___y_578_; uint8_t v___y_579_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_576_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v___x_580_; uint64_t v___x_581_; uint64_t v___x_582_; uint64_t v___x_583_; uint8_t v_tag_584_; lean_object* v___x_585_; 
v___x_580_ = l_String_crlfToLf(v___y_578_);
lean_dec(v___y_578_);
v___x_581_ = 1723ULL;
v___x_582_ = lean_string_hash(v___x_580_);
lean_dec_ref(v___x_580_);
v___x_583_ = lean_uint64_mix_hash(v___x_581_, v___x_582_);
v_tag_584_ = 0;
v___x_585_ = lean_box_uint64(v___x_583_);
struct lean_results_1 _res = {v___x_585_, v_tag_584_};
return _res;
}
else
{
uint8_t v_tag_586_; 
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeTextFileHash___boxed(lean_object* v_file_587_, lean_object* v_a_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_file_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec_ref(v_file_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Lake_instCoeTextFilePathFilePath___lam__0(lean_object* v_x_590_){
_start:
{
lean_inc_ref(v_x_590_);
return v_x_590_;
}
}
LEAN_EXPORT lean_object* l_Lake_instCoeTextFilePathFilePath___lam__0___boxed(lean_object* v_x_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_Lake_instCoeTextFilePathFilePath___lam__0(v_x_591_);
lean_dec_ref(v_x_591_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_computeFileHash(lean_object* v_file_598_, uint8_t v_text_599_){
_start:
{
if (v_text_599_ == 0)
{
return l_Lake_computeBinFileHash(v_file_598_);
}
else
{
return l_Lake_computeTextFileHash(v_file_598_);
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeFileHash___boxed(lean_object* v_file_605_, lean_object* v_text_606_, lean_object* v_a_607_){
_start:
{
uint8_t v_text_boxed_608_; lean_object* v_res_609_; 
v_text_boxed_608_ = lean_unbox(v_text_606_);
{
struct lean_results_1 _res = l_Lake_computeFileHash(v_file_605_, v_text_boxed_608_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec_ref(v_file_605_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__0(uint64_t v_ts_610_, lean_object* v_toPure_611_, uint64_t v_____do__lift_612_){
_start:
{
uint64_t v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_uint64_mix_hash(v_ts_610_, v_____do__lift_612_);
v___x_614_ = lean_box_uint64(v___x_613_);
v___x_615_ = lean_apply_2(v_toPure_611_, lean_box(0), v___x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__0___boxed(lean_object* v_ts_616_, lean_object* v_toPure_617_, lean_object* v_____do__lift_618_){
_start:
{
uint64_t v_ts_boxed_619_; uint64_t v_____do__lift_88__boxed_620_; lean_object* v_res_621_; 
v_ts_boxed_619_ = lean_unbox_uint64(v_ts_616_);
lean_dec_ref(v_ts_616_);
v_____do__lift_88__boxed_620_ = lean_unbox_uint64(v_____do__lift_618_);
lean_dec_ref(v_____do__lift_618_);
v_res_621_ = l_Lake_computeArrayHash___redArg___lam__0(v_ts_boxed_619_, v_toPure_617_, v_____do__lift_88__boxed_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__1(lean_object* v_toPure_622_, lean_object* v_inst_623_, lean_object* v_toBind_624_, uint64_t v_ts_625_, lean_object* v_t_626_){
_start:
{
lean_object* v___x_627_; lean_object* v___f_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_627_ = lean_box_uint64(v_ts_625_);
v___f_628_ = lean_alloc_closure((void*)(l_Lake_computeArrayHash___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_628_, 0, v___x_627_);
lean_closure_set(v___f_628_, 1, v_toPure_622_);
v___x_629_ = lean_apply_1(v_inst_623_, v_t_626_);
v___x_630_ = lean_apply_4(v_toBind_624_, lean_box(0), lean_box(0), v___x_629_, v___f_628_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg___lam__1___boxed(lean_object* v_toPure_631_, lean_object* v_inst_632_, lean_object* v_toBind_633_, lean_object* v_ts_634_, lean_object* v_t_635_){
_start:
{
uint64_t v_ts_boxed_636_; lean_object* v_res_637_; 
v_ts_boxed_636_ = lean_unbox_uint64(v_ts_634_);
lean_dec_ref(v_ts_634_);
v_res_637_ = l_Lake_computeArrayHash___redArg___lam__1(v_toPure_631_, v_inst_632_, v_toBind_633_, v_ts_boxed_636_, v_t_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash___redArg(lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_as_642_){
_start:
{
lean_object* v_toApplicative_643_; lean_object* v_toBind_644_; lean_object* v_toPure_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v_toApplicative_643_ = lean_ctor_get(v_inst_641_, 0);
v_toBind_644_ = lean_ctor_get(v_inst_641_, 1);
v_toPure_645_ = lean_ctor_get(v_toApplicative_643_, 1);
v___x_646_ = lean_unsigned_to_nat(0u);
v___x_647_ = lean_array_get_size(v_as_642_);
v___x_648_ = lean_nat_dec_lt(v___x_646_, v___x_647_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_650_; 
lean_inc(v_toPure_645_);
lean_dec_ref(v_as_642_);
lean_dec_ref(v_inst_641_);
lean_dec(v_inst_640_);
v___x_649_ = ((lean_object*)(l_Lake_computeArrayHash___redArg___boxed__const__1));
v___x_650_ = lean_apply_2(v_toPure_645_, lean_box(0), v___x_649_);
return v___x_650_;
}
else
{
lean_object* v___f_651_; size_t v___x_652_; size_t v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_inc(v_toBind_644_);
lean_inc(v_toPure_645_);
v___f_651_ = lean_alloc_closure((void*)(l_Lake_computeArrayHash___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_651_, 0, v_toPure_645_);
lean_closure_set(v___f_651_, 1, v_inst_640_);
lean_closure_set(v___f_651_, 2, v_toBind_644_);
v___x_652_ = ((size_t)0ULL);
v___x_653_ = lean_usize_of_nat(v___x_647_);
v___x_654_ = ((lean_object*)(l_Lake_computeArrayHash___redArg___boxed__const__1));
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_641_, v___f_651_, v_as_642_, v___x_652_, v___x_653_, v___x_654_);
return v___x_655_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeArrayHash(lean_object* v_00_u03b1_656_, lean_object* v_m_657_, lean_object* v_inst_658_, lean_object* v_inst_659_, lean_object* v_as_660_){
_start:
{
lean_object* v_toApplicative_661_; lean_object* v_toBind_662_; lean_object* v_toPure_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v_toApplicative_661_ = lean_ctor_get(v_inst_659_, 0);
v_toBind_662_ = lean_ctor_get(v_inst_659_, 1);
v_toPure_663_ = lean_ctor_get(v_toApplicative_661_, 1);
v___x_664_ = lean_unsigned_to_nat(0u);
v___x_665_ = lean_array_get_size(v_as_660_);
v___x_666_ = lean_nat_dec_lt(v___x_664_, v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; lean_object* v___x_668_; 
lean_inc(v_toPure_663_);
lean_dec_ref(v_as_660_);
lean_dec_ref(v_inst_659_);
lean_dec(v_inst_658_);
v___x_667_ = ((lean_object*)(l_Lake_computeArrayHash___redArg___boxed__const__1));
v___x_668_ = lean_apply_2(v_toPure_663_, lean_box(0), v___x_667_);
return v___x_668_;
}
else
{
lean_object* v___f_669_; size_t v___x_670_; size_t v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
lean_inc(v_toBind_662_);
lean_inc(v_toPure_663_);
v___f_669_ = lean_alloc_closure((void*)(l_Lake_computeArrayHash___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_669_, 0, v_toPure_663_);
lean_closure_set(v___f_669_, 1, v_inst_658_);
lean_closure_set(v___f_669_, 2, v_toBind_662_);
v___x_670_ = ((size_t)0ULL);
v___x_671_ = lean_usize_of_nat(v___x_665_);
v___x_672_ = ((lean_object*)(l_Lake_computeArrayHash___redArg___boxed__const__1));
v___x_673_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_659_, v___f_669_, v_as_660_, v___x_670_, v___x_671_, v___x_672_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeHashArrayOfMonad___redArg(lean_object* v_inst_674_, lean_object* v_inst_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = lean_alloc_closure((void*)(l_Lake_computeArrayHash), 5, 4);
lean_closure_set(v___x_676_, 0, lean_box(0));
lean_closure_set(v___x_676_, 1, lean_box(0));
lean_closure_set(v___x_676_, 2, v_inst_674_);
lean_closure_set(v___x_676_, 3, v_inst_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lake_instComputeHashArrayOfMonad(lean_object* v_00_u03b1_677_, lean_object* v_m_678_, lean_object* v_inst_679_, lean_object* v_inst_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = lean_alloc_closure((void*)(l_Lake_computeArrayHash), 5, 4);
lean_closure_set(v___x_681_, 0, lean_box(0));
lean_closure_set(v___x_681_, 1, lean_box(0));
lean_closure_set(v___x_681_, 2, v_inst_679_);
lean_closure_set(v___x_681_, 3, v_inst_680_);
return v___x_681_;
}
}
static lean_object* _init_l_Lake_MTime_instOfNat___closed__0(void){
_start:
{
uint32_t v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = 0;
v___x_683_ = lean_obj_once(&l_Lake_Hash_ofJsonNumber_x3f___closed__2, &l_Lake_Hash_ofJsonNumber_x3f___closed__2_once, _init_l_Lake_Hash_ofJsonNumber_x3f___closed__2);
v___x_684_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set_uint32(v___x_684_, sizeof(void*)*1, v___x_682_);
return v___x_684_;
}
}
static lean_object* _init_l_Lake_MTime_instOfNat(void){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = lean_obj_once(&l_Lake_MTime_instOfNat___closed__0, &l_Lake_MTime_instOfNat___closed__0_once, _init_l_Lake_MTime_instOfNat___closed__0);
return v___x_685_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_instBEq___aux__1(lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
uint8_t v___x_688_; 
v___x_688_ = l_IO_FS_instBEqSystemTime_beq(v_x_686_, v_x_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instBEq___aux__1___boxed(lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
uint8_t v_res_691_; lean_object* v_r_692_; 
v_res_691_ = l_Lake_MTime_instBEq___aux__1(v_x_689_, v_x_690_);
lean_dec_ref(v_x_690_);
lean_dec_ref(v_x_689_);
v_r_692_ = lean_box(v_res_691_);
return v_r_692_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___redArg(lean_object* v_x_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = l_IO_FS_instReprSystemTime_repr___redArg(v_x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___redArg___boxed(lean_object* v_x_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Lake_MTime_instRepr___aux__1___redArg(v_x_697_);
lean_dec_ref(v_x_697_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1(lean_object* v_x_699_, lean_object* v_prec_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_IO_FS_instReprSystemTime_repr___redArg(v_x_699_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instRepr___aux__1___boxed(lean_object* v_x_702_, lean_object* v_prec_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Lake_MTime_instRepr___aux__1(v_x_702_, v_prec_703_);
lean_dec(v_prec_703_);
lean_dec_ref(v_x_702_);
return v_res_704_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_instOrd___aux__1(lean_object* v_x_707_, lean_object* v_x_708_){
_start:
{
uint8_t v___x_709_; 
v___x_709_ = l_IO_FS_instOrdSystemTime_ord(v_x_707_, v_x_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instOrd___aux__1___boxed(lean_object* v_x_710_, lean_object* v_x_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_Lake_MTime_instOrd___aux__1(v_x_710_, v_x_711_);
lean_dec_ref(v_x_711_);
lean_dec_ref(v_x_710_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
static lean_object* _init_l_Lake_MTime_instLT(void){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = lean_box(0);
return v___x_716_;
}
}
static lean_object* _init_l_Lake_MTime_instLE(void){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = lean_box(0);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instMin___lam__0(lean_object* v_x_718_, lean_object* v_y_719_){
_start:
{
uint8_t v___x_720_; 
v___x_720_ = l_IO_FS_instOrdSystemTime_ord(v_x_718_, v_y_719_);
if (v___x_720_ == 2)
{
lean_inc_ref(v_y_719_);
return v_y_719_;
}
else
{
lean_inc_ref(v_x_718_);
return v_x_718_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instMin___lam__0___boxed(lean_object* v_x_721_, lean_object* v_y_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l_Lake_MTime_instMin___lam__0(v_x_721_, v_y_722_);
lean_dec_ref(v_y_722_);
lean_dec_ref(v_x_721_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instMax___lam__0(lean_object* v_x_726_, lean_object* v_y_727_){
_start:
{
uint8_t v___x_728_; 
v___x_728_ = l_IO_FS_instOrdSystemTime_ord(v_x_726_, v_y_727_);
if (v___x_728_ == 2)
{
lean_inc_ref(v_x_726_);
return v_x_726_;
}
else
{
lean_inc_ref(v_y_727_);
return v_y_727_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_instMax___lam__0___boxed(lean_object* v_x_729_, lean_object* v_y_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Lake_MTime_instMax___lam__0(v_x_729_, v_y_730_);
lean_dec_ref(v_y_730_);
lean_dec_ref(v_x_729_);
return v_res_731_;
}
}
static lean_object* _init_l_Lake_MTime_instNilTrace(void){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = lean_obj_once(&l_Lake_MTime_instOfNat___closed__0, &l_Lake_MTime_instOfNat___closed__0_once, _init_l_Lake_MTime_instOfNat___closed__0);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___redArg(lean_object* v_inst_736_){
_start:
{
lean_inc_ref(v_inst_736_);
return v_inst_736_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___redArg___boxed(lean_object* v_inst_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___redArg(v_inst_737_);
lean_dec_ref(v_inst_737_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime(lean_object* v_00_u03b1_739_, lean_object* v_inst_740_){
_start:
{
lean_inc_ref(v_inst_740_);
return v_inst_740_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime___boxed(lean_object* v_00_u03b1_741_, lean_object* v_inst_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l___private_Lake_Build_Trace_0__Lake_instComputeTraceIOMTimeOfGetMTime(v_00_u03b1_741_, v_inst_742_);
lean_dec_ref(v_inst_742_);
return v_res_743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_getFileMTime(lean_object* v_file_744_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = lean_io_metadata(v_file_744_);
if (lean_ptr_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v_modified_748_; uint8_t v_tag_749_; 
v_a_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_746_, 1);
v_modified_748_ = lean_ctor_get(v_a_747_, 1);
lean_inc_ref(v_modified_748_);
lean_dec(v_a_747_);
v_tag_749_ = 0;
struct lean_results_1 _res = {v_modified_748_, v_tag_749_};
return _res;
}
else
{
lean_object* v_a_750_; uint8_t v_tag_751_; 
v_a_750_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_750_);
lean_dec_ref_known(v___x_746_, 1);
v_tag_751_ = 1;
struct lean_results_1 _res = {v_a_750_, v_tag_751_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_getFileMTime___boxed(lean_object* v_file_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lake_getFileMTime(v_file_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec_ref(v_file_752_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instGetMTimeTextFilePath___lam__0(lean_object* v_x_757_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = lean_io_metadata(v_x_757_);
if (lean_ptr_tag(v___x_759_) == 0)
{
lean_object* v_a_760_; lean_object* v_modified_761_; uint8_t v_tag_762_; 
v_a_760_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_760_);
lean_dec_ref_known(v___x_759_, 1);
v_modified_761_ = lean_ctor_get(v_a_760_, 1);
lean_inc_ref(v_modified_761_);
lean_dec(v_a_760_);
v_tag_762_ = 0;
struct lean_results_1 _res = {v_modified_761_, v_tag_762_};
return _res;
}
else
{
lean_object* v_a_763_; uint8_t v_tag_764_; 
v_a_763_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_759_, 1);
v_tag_764_ = 1;
struct lean_results_1 _res = {v_a_763_, v_tag_764_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instGetMTimeTextFilePath___lam__0___boxed(lean_object* v_x_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lake_instGetMTimeTextFilePath___lam__0(v_x_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec_ref(v_x_765_);
return v_res_767_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___redArg(lean_object* v_inst_770_, lean_object* v_info_771_, lean_object* v_self_772_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = lean_apply_2(v_inst_770_, v_info_771_, lean_box(0));
if (lean_ptr_tag(v___x_774_) == 0)
{
lean_object* v_a_775_; uint8_t v___x_776_; 
v_a_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_a_775_);
lean_dec_ref_known(v___x_774_, 1);
v___x_776_ = l_IO_FS_instOrdSystemTime_ord(v_self_772_, v_a_775_);
lean_dec(v_a_775_);
if (v___x_776_ == 0)
{
uint8_t v___x_777_; 
v___x_777_ = 1;
return v___x_777_;
}
else
{
uint8_t v___x_778_; 
v___x_778_ = 0;
return v___x_778_;
}
}
else
{
uint8_t v___x_779_; 
lean_dec_ref_known(v___x_774_, 1);
v___x_779_ = 0;
return v___x_779_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___redArg___boxed(lean_object* v_inst_780_, lean_object* v_info_781_, lean_object* v_self_782_, lean_object* v_a_783_){
_start:
{
uint8_t v_res_784_; lean_object* v_r_785_; 
v_res_784_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_780_, v_info_781_, v_self_782_);
lean_dec_ref(v_self_782_);
v_r_785_ = lean_box(v_res_784_);
return v_r_785_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate(lean_object* v_i_786_, lean_object* v_inst_787_, lean_object* v_info_788_, lean_object* v_self_789_){
_start:
{
uint8_t v___x_791_; 
v___x_791_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_787_, v_info_788_, v_self_789_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___boxed(lean_object* v_i_792_, lean_object* v_inst_793_, lean_object* v_info_794_, lean_object* v_self_795_, lean_object* v_a_796_){
_start:
{
uint8_t v_res_797_; lean_object* v_r_798_; 
v_res_797_ = l_Lake_MTime_checkUpToDate(v_i_792_, v_inst_793_, v_info_794_, v_self_795_);
lean_dec_ref(v_self_795_);
v_r_798_ = lean_box(v_res_797_);
return v_r_798_;
}
}
static lean_object* _init_l_Lake_instReprBuildTrace_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = lean_unsigned_to_nat(11u);
v___x_809_ = lean_nat_to_int(v___x_808_);
return v___x_809_;
}
}
static lean_object* _init_l_Lake_instReprBuildTrace_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_unsigned_to_nat(10u);
v___x_817_ = lean_nat_to_int(v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1(lean_object* v_x_824_, lean_object* v_x_825_, lean_object* v_x_826_){
_start:
{
if (!lean_is_scalar(v_x_826_))
{
lean_object* v_head_827_; lean_object* v_tail_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_838_; 
v_head_827_ = lean_ctor_get(v_x_826_, 0);
v_tail_828_ = lean_ctor_get(v_x_826_, 1);
v_isSharedCheck_838_ = !lean_is_exclusive(v_x_826_);
if (v_isSharedCheck_838_ == 0)
{
v___x_830_ = v_x_826_;
v_isShared_831_ = v_isSharedCheck_838_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_tail_828_);
lean_inc(v_head_827_);
lean_dec(v_x_826_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_838_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_833_; 
lean_inc(v_x_824_);
if (v_isShared_831_ == 0)
{
lean_ctor_set_tag(v___x_830_, 5);
lean_ctor_set(v___x_830_, 1, v_x_824_);
lean_ctor_set(v___x_830_, 0, v_x_825_);
v___x_833_ = v___x_830_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_x_825_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_x_824_);
v___x_833_ = v_reuseFailAlloc_837_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_834_ = l_Lake_instReprBuildTrace_repr___redArg(v_head_827_);
v___x_835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_833_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1_spec__2(v_x_824_, v___x_835_, v_tail_828_);
return v___x_836_;
}
}
}
else
{
lean_dec(v_x_824_);
return v_x_825_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0(lean_object* v_x_839_, lean_object* v_x_840_){
_start:
{
if (!lean_is_scalar(v_x_839_))
{
lean_object* v_tail_842_; 
v_tail_842_ = lean_ctor_get(v_x_839_, 1);
if (!lean_is_scalar(v_tail_842_))
{
lean_object* v_head_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
lean_inc_ref(v_tail_842_);
v_head_845_ = lean_ctor_get(v_x_839_, 0);
lean_inc(v_head_845_);
lean_dec_ref_known(v_x_839_, 2);
v___x_846_ = l_Lake_instReprBuildTrace_repr___redArg(v_head_845_);
v___x_847_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1(v_x_840_, v___x_846_, v_tail_842_);
return v___x_847_;
}
else
{
lean_object* v_head_843_; lean_object* v___x_844_; 
lean_dec(v_x_840_);
v_head_843_ = lean_ctor_get(v_x_839_, 0);
lean_inc(v_head_843_);
lean_dec_ref_known(v_x_839_, 2);
v___x_844_ = l_Lake_instReprBuildTrace_repr___redArg(v_head_843_);
return v___x_844_;
}
}
else
{
lean_object* v___x_841_; 
lean_dec(v_x_840_);
v___x_841_ = lean_box(0);
return v___x_841_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__2));
v___x_850_ = lean_string_length(v___x_849_);
return v___x_850_;
}
}
static lean_object* _init_l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_851_ = lean_obj_once(&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__7);
v___x_852_ = lean_nat_to_int(v___x_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg(lean_object* v_a_858_){
_start:
{
if (!lean_is_scalar(v_a_858_))
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; 
v___x_860_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__5));
v___x_861_ = l_Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0(v_a_858_, v___x_860_);
v___x_862_ = lean_obj_once(&l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__8);
v___x_863_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__9));
v___x_864_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___x_861_);
v___x_865_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__10));
v___x_866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_864_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_862_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
v___x_868_ = 0;
v___x_869_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_869_, 0, v___x_867_);
lean_ctor_set_uint8(v___x_869_, sizeof(void*)*1, v___x_868_);
return v___x_869_;
}
else
{
lean_object* v___x_859_; 
v___x_859_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__1));
return v___x_859_;
}
}
}
static lean_object* _init_l_Lake_instReprBuildTrace_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_unsigned_to_nat(8u);
v___x_874_ = lean_nat_to_int(v___x_873_);
return v___x_874_;
}
}
static lean_object* _init_l_Lake_instReprBuildTrace_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_878_ = lean_unsigned_to_nat(9u);
v___x_879_ = lean_nat_to_int(v___x_878_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr___redArg(lean_object* v_x_880_){
_start:
{
lean_object* v_caption_881_; lean_object* v_inputs_882_; uint64_t v_hash_883_; lean_object* v_mtime_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; uint8_t v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v_caption_881_ = lean_ctor_get(v_x_880_, 0);
lean_inc_ref(v_caption_881_);
v_inputs_882_ = lean_ctor_get(v_x_880_, 1);
lean_inc(v_inputs_882_);
v_hash_883_ = lean_ctor_get_uint64(v_x_880_, sizeof(void*)*3);
v_mtime_884_ = lean_ctor_get(v_x_880_, 2);
lean_inc_ref(v_mtime_884_);
lean_dec_ref(v_x_880_);
v___x_885_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__5));
v___x_886_ = ((lean_object*)(l_Lake_instReprBuildTrace_repr___redArg___closed__3));
v___x_887_ = lean_obj_once(&l_Lake_instReprBuildTrace_repr___redArg___closed__4, &l_Lake_instReprBuildTrace_repr___redArg___closed__4_once, _init_l_Lake_instReprBuildTrace_repr___redArg___closed__4);
v___x_888_ = l_String_quote(v_caption_881_);
v___x_889_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
v___x_890_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_887_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = 0;
v___x_892_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_892_, 0, v___x_890_);
lean_ctor_set_uint8(v___x_892_, sizeof(void*)*1, v___x_891_);
v___x_893_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_886_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v___x_894_ = ((lean_object*)(l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg___closed__4));
v___x_895_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
v___x_896_ = lean_box(1);
v___x_897_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_895_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = ((lean_object*)(l_Lake_instReprBuildTrace_repr___redArg___closed__6));
v___x_899_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_897_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v___x_885_);
v___x_901_ = lean_obj_once(&l_Lake_instReprBuildTrace_repr___redArg___closed__7, &l_Lake_instReprBuildTrace_repr___redArg___closed__7_once, _init_l_Lake_instReprBuildTrace_repr___redArg___closed__7);
v___x_902_ = l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg(v_inputs_882_);
v___x_903_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_901_);
lean_ctor_set(v___x_903_, 1, v___x_902_);
v___x_904_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_ctor_set_uint8(v___x_904_, sizeof(void*)*1, v___x_891_);
v___x_905_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_900_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
lean_ctor_set(v___x_906_, 1, v___x_894_);
v___x_907_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v___x_896_);
v___x_908_ = ((lean_object*)(l_Lake_instReprBuildTrace_repr___redArg___closed__9));
v___x_909_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_907_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v___x_885_);
v___x_911_ = lean_obj_once(&l_Lake_instReprBuildTrace_repr___redArg___closed__10, &l_Lake_instReprBuildTrace_repr___redArg___closed__10_once, _init_l_Lake_instReprBuildTrace_repr___redArg___closed__10);
v___x_912_ = l_Lake_instReprHash_repr___redArg(v_hash_883_);
v___x_913_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_911_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
v___x_914_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_ctor_set_uint8(v___x_914_, sizeof(void*)*1, v___x_891_);
v___x_915_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_910_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_915_);
lean_ctor_set(v___x_916_, 1, v___x_894_);
v___x_917_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v___x_896_);
v___x_918_ = ((lean_object*)(l_Lake_instReprBuildTrace_repr___redArg___closed__12));
v___x_919_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_917_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
v___x_920_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v___x_885_);
v___x_921_ = lean_obj_once(&l_Lake_instReprBuildTrace_repr___redArg___closed__13, &l_Lake_instReprBuildTrace_repr___redArg___closed__13_once, _init_l_Lake_instReprBuildTrace_repr___redArg___closed__13);
v___x_922_ = l_IO_FS_instReprSystemTime_repr___redArg(v_mtime_884_);
lean_dec_ref(v_mtime_884_);
v___x_923_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_921_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_924_, 0, v___x_923_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*1, v___x_891_);
v___x_925_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_920_);
lean_ctor_set(v___x_925_, 1, v___x_924_);
v___x_926_ = lean_obj_once(&l_Lake_instReprHash_repr___redArg___closed__10, &l_Lake_instReprHash_repr___redArg___closed__10_once, _init_l_Lake_instReprHash_repr___redArg___closed__10);
v___x_927_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__11));
v___x_928_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v___x_925_);
v___x_929_ = ((lean_object*)(l_Lake_instReprHash_repr___redArg___closed__12));
v___x_930_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_928_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v___x_931_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_926_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set_uint8(v___x_932_, sizeof(void*)*1, v___x_891_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_933_, lean_object* v_x_934_, lean_object* v_x_935_){
_start:
{
if (!lean_is_scalar(v_x_935_))
{
lean_object* v_head_936_; lean_object* v_tail_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_947_; 
v_head_936_ = lean_ctor_get(v_x_935_, 0);
v_tail_937_ = lean_ctor_get(v_x_935_, 1);
v_isSharedCheck_947_ = !lean_is_exclusive(v_x_935_);
if (v_isSharedCheck_947_ == 0)
{
v___x_939_ = v_x_935_;
v_isShared_940_ = v_isSharedCheck_947_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_tail_937_);
lean_inc(v_head_936_);
lean_dec(v_x_935_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_947_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_942_; 
lean_inc(v_x_933_);
if (v_isShared_940_ == 0)
{
lean_ctor_set_tag(v___x_939_, 5);
lean_ctor_set(v___x_939_, 1, v_x_933_);
lean_ctor_set(v___x_939_, 0, v_x_934_);
v___x_942_ = v___x_939_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v_x_934_);
lean_ctor_set(v_reuseFailAlloc_946_, 1, v_x_933_);
v___x_942_ = v_reuseFailAlloc_946_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = l_Lake_instReprBuildTrace_repr___redArg(v_head_936_);
v___x_944_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_942_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
v_x_934_ = v___x_944_;
v_x_935_ = v_tail_937_;
goto _start;
}
}
}
else
{
lean_dec(v_x_933_);
return v_x_934_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr(lean_object* v_x_948_, lean_object* v_prec_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_Lake_instReprBuildTrace_repr___redArg(v_x_948_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprBuildTrace_repr___boxed(lean_object* v_x_951_, lean_object* v_prec_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_Lake_instReprBuildTrace_repr(v_x_951_, v_prec_952_);
lean_dec(v_prec_952_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0(lean_object* v_a_954_, lean_object* v_n_955_){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___redArg(v_a_954_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0___boxed(lean_object* v_a_957_, lean_object* v_n_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l_List_repr___at___00Lake_instReprBuildTrace_repr_spec__0(v_a_957_, v_n_958_);
lean_dec(v_n_958_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_withCaption(lean_object* v_caption_962_, lean_object* v_self_963_){
_start:
{
lean_object* v_inputs_964_; uint64_t v_hash_965_; lean_object* v_mtime_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_973_; 
v_inputs_964_ = lean_ctor_get(v_self_963_, 1);
v_hash_965_ = lean_ctor_get_uint64(v_self_963_, sizeof(void*)*3);
v_mtime_966_ = lean_ctor_get(v_self_963_, 2);
v_isSharedCheck_973_ = !lean_is_exclusive(v_self_963_);
if (v_isSharedCheck_973_ == 0)
{
lean_object* v_unused_974_; 
v_unused_974_ = lean_ctor_get(v_self_963_, 0);
lean_dec(v_unused_974_);
v___x_968_ = v_self_963_;
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_mtime_966_);
lean_inc(v_inputs_964_);
lean_dec(v_self_963_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v___x_971_; 
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 0, v_caption_962_);
v___x_971_ = v___x_968_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_caption_962_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v_inputs_964_);
lean_ctor_set(v_reuseFailAlloc_972_, 2, v_mtime_966_);
lean_ctor_set_uint64(v_reuseFailAlloc_972_, sizeof(void*)*3, v_hash_965_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_withoutInputs(lean_object* v_self_975_){
_start:
{
lean_object* v_caption_976_; uint64_t v_hash_977_; lean_object* v_mtime_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_986_; 
v_caption_976_ = lean_ctor_get(v_self_975_, 0);
v_hash_977_ = lean_ctor_get_uint64(v_self_975_, sizeof(void*)*3);
v_mtime_978_ = lean_ctor_get(v_self_975_, 2);
v_isSharedCheck_986_ = !lean_is_exclusive(v_self_975_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; 
v_unused_987_ = lean_ctor_get(v_self_975_, 1);
lean_dec(v_unused_987_);
v___x_980_ = v_self_975_;
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_mtime_978_);
lean_inc(v_caption_976_);
lean_dec(v_self_975_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_982_; lean_object* v___x_984_; 
v___x_982_ = lean_box(0);
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 1, v___x_982_);
v___x_984_ = v___x_980_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_caption_976_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_982_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_mtime_978_);
lean_ctor_set_uint64(v_reuseFailAlloc_985_, sizeof(void*)*3, v_hash_977_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofHash(uint64_t v_hash_988_, lean_object* v_caption_989_){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_990_ = lean_box(0);
v___x_991_ = lean_obj_once(&l_Lake_MTime_instOfNat___closed__0, &l_Lake_MTime_instOfNat___closed__0_once, _init_l_Lake_MTime_instOfNat___closed__0);
v___x_992_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_992_, 0, v_caption_989_);
lean_ctor_set(v___x_992_, 1, v___x_990_);
lean_ctor_set(v___x_992_, 2, v___x_991_);
lean_ctor_set_uint64(v___x_992_, sizeof(void*)*3, v_hash_988_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofHash___boxed(lean_object* v_hash_993_, lean_object* v_caption_994_){
_start:
{
uint64_t v_hash_boxed_995_; lean_object* v_res_996_; 
v_hash_boxed_995_ = lean_unbox_uint64(v_hash_993_);
lean_dec_ref(v_hash_993_);
v_res_996_ = l_Lake_BuildTrace_ofHash(v_hash_boxed_995_, v_caption_994_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeHash___lam__0(uint64_t v_hash_998_){
_start:
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_999_ = ((lean_object*)(l_Lake_BuildTrace_instCoeHash___lam__0___closed__0));
v___x_1000_ = lean_box(0);
v___x_1001_ = lean_obj_once(&l_Lake_MTime_instOfNat___closed__0, &l_Lake_MTime_instOfNat___closed__0_once, _init_l_Lake_MTime_instOfNat___closed__0);
v___x_1002_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1002_, 0, v___x_999_);
lean_ctor_set(v___x_1002_, 1, v___x_1000_);
lean_ctor_set(v___x_1002_, 2, v___x_1001_);
lean_ctor_set_uint64(v___x_1002_, sizeof(void*)*3, v_hash_998_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeHash___lam__0___boxed(lean_object* v_hash_1003_){
_start:
{
uint64_t v_hash_boxed_1004_; lean_object* v_res_1005_; 
v_hash_boxed_1004_ = lean_unbox_uint64(v_hash_1003_);
lean_dec_ref(v_hash_1003_);
v_res_1005_ = l_Lake_BuildTrace_instCoeHash___lam__0(v_hash_boxed_1004_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_ofMTime(lean_object* v_mtime_1008_, lean_object* v_caption_1009_){
_start:
{
lean_object* v___x_1010_; uint64_t v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = lean_box(0);
v___x_1011_ = 1723ULL;
v___x_1012_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1012_, 0, v_caption_1009_);
lean_ctor_set(v___x_1012_, 1, v___x_1010_);
lean_ctor_set(v___x_1012_, 2, v_mtime_1008_);
lean_ctor_set_uint64(v___x_1012_, sizeof(void*)*3, v___x_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instCoeMTime___lam__0(lean_object* v_mtime_1014_){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; uint64_t v___x_1017_; lean_object* v___x_1018_; 
v___x_1015_ = ((lean_object*)(l_Lake_BuildTrace_instCoeMTime___lam__0___closed__0));
v___x_1016_ = lean_box(0);
v___x_1017_ = 1723ULL;
v___x_1018_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1018_, 0, v___x_1015_);
lean_ctor_set(v___x_1018_, 1, v___x_1016_);
lean_ctor_set(v___x_1018_, 2, v_mtime_1014_);
lean_ctor_set_uint64(v___x_1018_, sizeof(void*)*3, v___x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_nil(lean_object* v_caption_1021_){
_start:
{
lean_object* v___x_1022_; uint64_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1022_ = lean_box(0);
v___x_1023_ = 1723ULL;
v___x_1024_ = lean_obj_once(&l_Lake_MTime_instOfNat___closed__0, &l_Lake_MTime_instOfNat___closed__0_once, _init_l_Lake_MTime_instOfNat___closed__0);
v___x_1025_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1025_, 0, v_caption_1021_);
lean_ctor_set(v___x_1025_, 1, v___x_1022_);
lean_ctor_set(v___x_1025_, 2, v___x_1024_);
lean_ctor_set_uint64(v___x_1025_, sizeof(void*)*3, v___x_1023_);
return v___x_1025_;
}
}
static lean_object* _init_l_Lake_BuildTrace_instNilTrace___closed__1(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = ((lean_object*)(l_Lake_BuildTrace_instNilTrace___closed__0));
v___x_1028_ = l_Lake_BuildTrace_nil(v___x_1027_);
return v___x_1028_;
}
}
static lean_object* _init_l_Lake_BuildTrace_instNilTrace(void){
_start:
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_obj_once(&l_Lake_BuildTrace_instNilTrace___closed__1, &l_Lake_BuildTrace_instNilTrace___closed__1_once, _init_l_Lake_BuildTrace_instNilTrace___closed__1);
return v___x_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___redArg(lean_object* v_inst_1030_, lean_object* v_inst_1031_, lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_info_1034_){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
lean_inc(v_info_1034_);
v___x_1036_ = lean_apply_1(v_inst_1031_, v_info_1034_);
v___x_1037_ = lean_apply_3(v_inst_1032_, lean_box(0), v___x_1036_, lean_box(0));
if (lean_ptr_tag(v___x_1037_) == 0)
{
lean_object* v_a_1038_; lean_object* v___x_1039_; 
v_a_1038_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v___x_1037_, 1);
lean_inc(v_info_1034_);
v___x_1039_ = lean_apply_2(v_inst_1033_, v_info_1034_, lean_box(0));
if (lean_ptr_tag(v___x_1039_) == 0)
{
lean_object* v_a_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint64_t v___x_1044_; uint8_t v_tag_1045_; 
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v___x_1039_, 1);
v___x_1041_ = lean_apply_1(v_inst_1030_, v_info_1034_);
v___x_1042_ = lean_box(0);
v___x_1043_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1043_, 0, v___x_1041_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
lean_ctor_set(v___x_1043_, 2, v_a_1040_);
v___x_1044_ = lean_unbox_uint64(v_a_1038_);
lean_dec(v_a_1038_);
lean_ctor_set_uint64(v___x_1043_, sizeof(void*)*3, v___x_1044_);
v_tag_1045_ = 0;
struct lean_results_1 _res = {v___x_1043_, v_tag_1045_};
return _res;
}
else
{
lean_object* v_a_1046_; uint8_t v_tag_1047_; 
lean_dec(v_a_1038_);
lean_dec(v_info_1034_);
lean_dec_ref(v_inst_1030_);
v_a_1046_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___x_1039_, 1);
v_tag_1047_ = 1;
struct lean_results_1 _res = {v_a_1046_, v_tag_1047_};
return _res;
}
}
else
{
lean_object* v_a_1048_; uint8_t v_tag_1049_; 
lean_dec(v_info_1034_);
lean_dec_ref(v_inst_1033_);
lean_dec_ref(v_inst_1030_);
v_a_1048_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___x_1037_, 1);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v_a_1048_, v_tag_1049_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___redArg___boxed(lean_object* v_inst_1050_, lean_object* v_inst_1051_, lean_object* v_inst_1052_, lean_object* v_inst_1053_, lean_object* v_info_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute___redArg(v_inst_1050_, v_inst_1051_, v_inst_1052_, v_inst_1053_, v_info_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute(lean_object* v_00_u03b1_1057_, lean_object* v_m_1058_, lean_object* v_inst_1059_, lean_object* v_inst_1060_, lean_object* v_inst_1061_, lean_object* v_inst_1062_, lean_object* v_info_1063_){
_start:
{
return l_Lake_BuildTrace_compute___redArg(v_inst_1059_, v_inst_1060_, v_inst_1061_, v_inst_1062_, v_info_1063_);
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___boxed(lean_object* v_00_u03b1_1067_, lean_object* v_m_1068_, lean_object* v_inst_1069_, lean_object* v_inst_1070_, lean_object* v_inst_1071_, lean_object* v_inst_1072_, lean_object* v_info_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute(v_00_u03b1_1067_, v_m_1068_, v_inst_1069_, v_inst_1070_, v_inst_1071_, v_inst_1072_, v_info_1073_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime___redArg(lean_object* v_inst_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_inst_1079_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_alloc_closure((void*)(l_Lake_BuildTrace_compute___boxed), 8, 6);
lean_closure_set(v___x_1080_, 0, lean_box(0));
lean_closure_set(v___x_1080_, 1, lean_box(0));
lean_closure_set(v___x_1080_, 2, v_inst_1076_);
lean_closure_set(v___x_1080_, 3, v_inst_1077_);
lean_closure_set(v___x_1080_, 4, v_inst_1078_);
lean_closure_set(v___x_1080_, 5, v_inst_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime(lean_object* v_00_u03b1_1081_, lean_object* v_m_1082_, lean_object* v_inst_1083_, lean_object* v_inst_1084_, lean_object* v_inst_1085_, lean_object* v_inst_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_alloc_closure((void*)(l_Lake_BuildTrace_compute___boxed), 8, 6);
lean_closure_set(v___x_1087_, 0, lean_box(0));
lean_closure_set(v___x_1087_, 1, lean_box(0));
lean_closure_set(v___x_1087_, 2, v_inst_1083_);
lean_closure_set(v___x_1087_, 3, v_inst_1084_);
lean_closure_set(v___x_1087_, 4, v_inst_1085_);
lean_closure_set(v___x_1087_, 5, v_inst_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_mix(lean_object* v_t1_1088_, lean_object* v_t2_1089_){
_start:
{
lean_object* v_caption_1090_; lean_object* v_inputs_1091_; uint64_t v_hash_1092_; lean_object* v_mtime_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1108_; 
v_caption_1090_ = lean_ctor_get(v_t1_1088_, 0);
v_inputs_1091_ = lean_ctor_get(v_t1_1088_, 1);
v_hash_1092_ = lean_ctor_get_uint64(v_t1_1088_, sizeof(void*)*3);
v_mtime_1093_ = lean_ctor_get(v_t1_1088_, 2);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_t1_1088_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1095_ = v_t1_1088_;
v_isShared_1096_ = v_isSharedCheck_1108_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_mtime_1093_);
lean_inc(v_inputs_1091_);
lean_inc(v_caption_1090_);
lean_dec(v_t1_1088_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1108_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
uint64_t v_hash_1097_; lean_object* v_mtime_1098_; lean_object* v___x_1099_; uint64_t v___x_1100_; uint8_t v___x_1101_; 
v_hash_1097_ = lean_ctor_get_uint64(v_t2_1089_, sizeof(void*)*3);
v_mtime_1098_ = lean_ctor_get(v_t2_1089_, 2);
lean_inc_ref(v_mtime_1098_);
v___x_1099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1099_, 0, v_t2_1089_);
lean_ctor_set(v___x_1099_, 1, v_inputs_1091_);
v___x_1100_ = lean_uint64_mix_hash(v_hash_1092_, v_hash_1097_);
v___x_1101_ = l_IO_FS_instOrdSystemTime_ord(v_mtime_1093_, v_mtime_1098_);
if (v___x_1101_ == 2)
{
lean_object* v___x_1103_; 
lean_dec_ref(v_mtime_1098_);
if (v_isShared_1096_ == 0)
{
lean_ctor_set(v___x_1095_, 1, v___x_1099_);
v___x_1103_ = v___x_1095_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_caption_1090_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1104_, 2, v_mtime_1093_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
lean_ctor_set_uint64(v___x_1103_, sizeof(void*)*3, v___x_1100_);
return v___x_1103_;
}
}
else
{
lean_object* v___x_1106_; 
lean_dec_ref(v_mtime_1093_);
if (v_isShared_1096_ == 0)
{
lean_ctor_set(v___x_1095_, 2, v_mtime_1098_);
lean_ctor_set(v___x_1095_, 1, v___x_1099_);
v___x_1106_ = v___x_1095_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_caption_1090_);
lean_ctor_set(v_reuseFailAlloc_1107_, 1, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1107_, 2, v_mtime_1098_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
lean_ctor_set_uint64(v___x_1106_, sizeof(void*)*3, v___x_1100_);
return v___x_1106_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstHash___redArg(lean_object* v_inst_1111_, lean_object* v_info_1112_, uint64_t v_hash_1113_, lean_object* v_self_1114_){
_start:
{
uint64_t v_hash_1116_; uint8_t v___x_1117_; 
v_hash_1116_ = lean_ctor_get_uint64(v_self_1114_, sizeof(void*)*3);
v___x_1117_ = lean_uint64_dec_eq(v_hash_1113_, v_hash_1116_);
if (v___x_1117_ == 0)
{
lean_dec(v_info_1112_);
lean_dec_ref(v_inst_1111_);
return v___x_1117_;
}
else
{
lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1118_ = lean_apply_2(v_inst_1111_, v_info_1112_, lean_box(0));
v___x_1119_ = lean_unbox(v___x_1118_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstHash___redArg___boxed(lean_object* v_inst_1120_, lean_object* v_info_1121_, lean_object* v_hash_1122_, lean_object* v_self_1123_, lean_object* v_a_1124_){
_start:
{
uint64_t v_hash_boxed_1125_; uint8_t v_res_1126_; lean_object* v_r_1127_; 
v_hash_boxed_1125_ = lean_unbox_uint64(v_hash_1122_);
lean_dec_ref(v_hash_1122_);
v_res_1126_ = l_Lake_BuildTrace_checkAgainstHash___redArg(v_inst_1120_, v_info_1121_, v_hash_boxed_1125_, v_self_1123_);
lean_dec_ref(v_self_1123_);
v_r_1127_ = lean_box(v_res_1126_);
return v_r_1127_;
}
}
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstHash(lean_object* v_i_1128_, lean_object* v_inst_1129_, lean_object* v_info_1130_, uint64_t v_hash_1131_, lean_object* v_self_1132_){
_start:
{
uint8_t v___x_1134_; 
v___x_1134_ = l_Lake_BuildTrace_checkAgainstHash___redArg(v_inst_1129_, v_info_1130_, v_hash_1131_, v_self_1132_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstHash___boxed(lean_object* v_i_1135_, lean_object* v_inst_1136_, lean_object* v_info_1137_, lean_object* v_hash_1138_, lean_object* v_self_1139_, lean_object* v_a_1140_){
_start:
{
uint64_t v_hash_boxed_1141_; uint8_t v_res_1142_; lean_object* v_r_1143_; 
v_hash_boxed_1141_ = lean_unbox_uint64(v_hash_1138_);
lean_dec_ref(v_hash_1138_);
v_res_1142_ = l_Lake_BuildTrace_checkAgainstHash(v_i_1135_, v_inst_1136_, v_info_1137_, v_hash_boxed_1141_, v_self_1139_);
lean_dec_ref(v_self_1139_);
v_r_1143_ = lean_box(v_res_1142_);
return v_r_1143_;
}
}
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstTime___redArg(lean_object* v_inst_1144_, lean_object* v_info_1145_, lean_object* v_self_1146_){
_start:
{
lean_object* v_mtime_1148_; uint8_t v___x_1149_; 
v_mtime_1148_ = lean_ctor_get(v_self_1146_, 2);
v___x_1149_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_1144_, v_info_1145_, v_mtime_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstTime___redArg___boxed(lean_object* v_inst_1150_, lean_object* v_info_1151_, lean_object* v_self_1152_, lean_object* v_a_1153_){
_start:
{
uint8_t v_res_1154_; lean_object* v_r_1155_; 
v_res_1154_ = l_Lake_BuildTrace_checkAgainstTime___redArg(v_inst_1150_, v_info_1151_, v_self_1152_);
lean_dec_ref(v_self_1152_);
v_r_1155_ = lean_box(v_res_1154_);
return v_r_1155_;
}
}
LEAN_EXPORT uint8_t l_Lake_BuildTrace_checkAgainstTime(lean_object* v_i_1156_, lean_object* v_inst_1157_, lean_object* v_info_1158_, lean_object* v_self_1159_){
_start:
{
lean_object* v_mtime_1161_; uint8_t v___x_1162_; 
v_mtime_1161_ = lean_ctor_get(v_self_1159_, 2);
v___x_1162_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_1157_, v_info_1158_, v_mtime_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_checkAgainstTime___boxed(lean_object* v_i_1163_, lean_object* v_inst_1164_, lean_object* v_info_1165_, lean_object* v_self_1166_, lean_object* v_a_1167_){
_start:
{
uint8_t v_res_1168_; lean_object* v_r_1169_; 
v_res_1168_ = l_Lake_BuildTrace_checkAgainstTime(v_i_1163_, v_inst_1164_, v_info_1165_, v_self_1166_);
lean_dec_ref(v_self_1166_);
v_r_1169_ = lean_box(v_res_1168_);
return v_r_1169_;
}
}
lean_object* runtime_initialize_Lean_Data_Json(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Fold(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_String(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Trace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Hash_nil = _init_l_Lake_Hash_nil();
l_Lake_Hash_instNilTrace = _init_l_Lake_Hash_instNilTrace();
l_Lake_MTime_instOfNat = _init_l_Lake_MTime_instOfNat();
lean_mark_persistent(l_Lake_MTime_instOfNat);
l_Lake_MTime_instLT = _init_l_Lake_MTime_instLT();
lean_mark_persistent(l_Lake_MTime_instLT);
l_Lake_MTime_instLE = _init_l_Lake_MTime_instLE();
lean_mark_persistent(l_Lake_MTime_instLE);
l_Lake_MTime_instNilTrace = _init_l_Lake_MTime_instNilTrace();
lean_mark_persistent(l_Lake_MTime_instNilTrace);
l_Lake_BuildTrace_instNilTrace = _init_l_Lake_BuildTrace_instNilTrace();
lean_mark_persistent(l_Lake_BuildTrace_instNilTrace);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Trace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Fold(uint8_t builtin);
lean_object* initialize_Lake_Util_String(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Trace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Trace(builtin);
}
#ifdef __cplusplus
}
#endif
