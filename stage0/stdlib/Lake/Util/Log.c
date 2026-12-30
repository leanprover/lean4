// Lean compiler output
// Module: Lake.Util.Log
// Imports: public import Lean.Data.Json public import Lake.Util.Error public import Lake.Util.EStateT public import Lean.Message public import Lake.Util.Lift import Init.Data.String.TakeDrop import Init.Data.String.Modify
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
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_Stream_putStrLn(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_mkErrorStringWithPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lake_EResult_result_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_get_stdout();
lean_object* lean_get_stderr();
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lake_EResult_toProd(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* l_Lake_EResult_toProd_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EResult_toExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_IO_setStderr___boxed(lean_object*, lean_object*);
lean_object* l_IO_setStdout___boxed(lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* l_IO_mkRef___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_Stream_ofBuffer(lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* lean_stream_of_handle(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
lean_object* l_instMonadStateOfStateTOfMonad___redArg(lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instFunctor___redArg(lean_object*);
lean_object* l_Lake_EStateT_instPure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonadStateOfOfPure___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprVerbosity_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.Verbosity.quiet"};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__0 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprVerbosity_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerbosity_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__1 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__1_value;
static const lean_string_object l_Lake_instReprVerbosity_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.Verbosity.normal"};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__2 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__2_value;
static const lean_ctor_object l_Lake_instReprVerbosity_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerbosity_repr___closed__2_value)}};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__3 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__3_value;
static const lean_string_object l_Lake_instReprVerbosity_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lake.Verbosity.verbose"};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__4 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprVerbosity_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprVerbosity_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprVerbosity_repr___closed__5 = (const lean_object*)&l_Lake_instReprVerbosity_repr___closed__5_value;
static lean_once_cell_t l_Lake_instReprVerbosity_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerbosity_repr___closed__6;
static lean_once_cell_t l_Lake_instReprVerbosity_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprVerbosity_repr___closed__7;
LEAN_EXPORT lean_object* l_Lake_instReprVerbosity_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprVerbosity_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprVerbosity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprVerbosity_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprVerbosity___closed__0 = (const lean_object*)&l_Lake_instReprVerbosity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprVerbosity = (const lean_object*)&l_Lake_instReprVerbosity___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_Verbosity_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqVerbosity(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqVerbosity___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instOrdVerbosity_ord(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instOrdVerbosity_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instOrdVerbosity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instOrdVerbosity_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instOrdVerbosity___closed__0 = (const lean_object*)&l_Lake_instOrdVerbosity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instOrdVerbosity = (const lean_object*)&l_Lake_instOrdVerbosity___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instLTVerbosity;
LEAN_EXPORT lean_object* l_Lake_instLEVerbosity;
LEAN_EXPORT uint8_t l_Lake_instMinVerbosity___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instMinVerbosity___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMinVerbosity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMinVerbosity___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMinVerbosity___closed__0 = (const lean_object*)&l_Lake_instMinVerbosity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMinVerbosity = (const lean_object*)&l_Lake_instMinVerbosity___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instMaxVerbosity___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instMaxVerbosity___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMaxVerbosity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMaxVerbosity___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMaxVerbosity___closed__0 = (const lean_object*)&l_Lake_instMaxVerbosity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMaxVerbosity = (const lean_object*)&l_Lake_instMaxVerbosity___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instInhabitedVerbosity;
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprAnsiMode_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lake.AnsiMode.auto"};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__0 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprAnsiMode_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprAnsiMode_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__1 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__1_value;
static const lean_string_object l_Lake_instReprAnsiMode_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lake.AnsiMode.ansi"};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__2 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__2_value;
static const lean_ctor_object l_Lake_instReprAnsiMode_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprAnsiMode_repr___closed__2_value)}};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__3 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__3_value;
static const lean_string_object l_Lake_instReprAnsiMode_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.AnsiMode.noAnsi"};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__4 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprAnsiMode_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprAnsiMode_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprAnsiMode_repr___closed__5 = (const lean_object*)&l_Lake_instReprAnsiMode_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_instReprAnsiMode_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprAnsiMode_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprAnsiMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprAnsiMode_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprAnsiMode___closed__0 = (const lean_object*)&l_Lake_instReprAnsiMode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprAnsiMode = (const lean_object*)&l_Lake_instReprAnsiMode___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_AnsiMode_isEnabled(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_AnsiMode_isEnabled___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Ansi_chalk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\033[1;"};
static const lean_object* l_Lake_Ansi_chalk___closed__0 = (const lean_object*)&l_Lake_Ansi_chalk___closed__0_value;
static const lean_string_object l_Lake_Ansi_chalk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lake_Ansi_chalk___closed__1 = (const lean_object*)&l_Lake_Ansi_chalk___closed__1_value;
static const lean_string_object l_Lake_Ansi_chalk___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\033[m"};
static const lean_object* l_Lake_Ansi_chalk___closed__2 = (const lean_object*)&l_Lake_Ansi_chalk___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_Ansi_chalk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Ansi_chalk___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stdout_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stdout_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stderr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stderr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stream_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_stream_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_get(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instCoeStreamOutStream___lam__0(lean_object*);
static const lean_closure_object l_Lake_instCoeStreamOutStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instCoeStreamOutStream___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instCoeStreamOutStream___closed__0 = (const lean_object*)&l_Lake_instCoeStreamOutStream___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instCoeStreamOutStream = (const lean_object*)&l_Lake_instCoeStreamOutStream___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instCoeHandleOutStream___lam__0(lean_object*);
static const lean_closure_object l_Lake_instCoeHandleOutStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instCoeHandleOutStream___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instCoeHandleOutStream___closed__0 = (const lean_object*)&l_Lake_instCoeHandleOutStream___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instCoeHandleOutStream = (const lean_object*)&l_Lake_instCoeHandleOutStream___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instInhabitedLogLevel_default;
LEAN_EXPORT uint8_t l_Lake_instInhabitedLogLevel;
static const lean_string_object l_Lake_instReprLogLevel_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lake.LogLevel.trace"};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__0 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprLogLevel_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprLogLevel_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__1 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__1_value;
static const lean_string_object l_Lake_instReprLogLevel_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lake.LogLevel.info"};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__2 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__2_value;
static const lean_ctor_object l_Lake_instReprLogLevel_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprLogLevel_repr___closed__2_value)}};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__3 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__3_value;
static const lean_string_object l_Lake_instReprLogLevel_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.LogLevel.warning"};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__4 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprLogLevel_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprLogLevel_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__5 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__5_value;
static const lean_string_object l_Lake_instReprLogLevel_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lake.LogLevel.error"};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__6 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__6_value;
static const lean_ctor_object l_Lake_instReprLogLevel_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprLogLevel_repr___closed__6_value)}};
static const lean_object* l_Lake_instReprLogLevel_repr___closed__7 = (const lean_object*)&l_Lake_instReprLogLevel_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_instReprLogLevel_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprLogLevel_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprLogLevel_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprLogLevel___closed__0 = (const lean_object*)&l_Lake_instReprLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprLogLevel = (const lean_object*)&l_Lake_instReprLogLevel___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_LogLevel_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqLogLevel(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqLogLevel___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instOrdLogLevel_ord(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instOrdLogLevel_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instOrdLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instOrdLogLevel_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instOrdLogLevel___closed__0 = (const lean_object*)&l_Lake_instOrdLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instOrdLogLevel = (const lean_object*)&l_Lake_instOrdLogLevel___closed__0_value;
static const lean_string_object l_Lake_instToJsonLogLevel_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__0 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__0_value;
static const lean_ctor_object l_Lake_instToJsonLogLevel_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__0_value)}};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__1 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__1_value;
static const lean_string_object l_Lake_instToJsonLogLevel_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "info"};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__2 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__2_value;
static const lean_ctor_object l_Lake_instToJsonLogLevel_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__2_value)}};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__3 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__3_value;
static const lean_string_object l_Lake_instToJsonLogLevel_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "warning"};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__4 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__4_value;
static const lean_ctor_object l_Lake_instToJsonLogLevel_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__4_value)}};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__5 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__5_value;
static const lean_string_object l_Lake_instToJsonLogLevel_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__6 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__6_value;
static const lean_ctor_object l_Lake_instToJsonLogLevel_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__6_value)}};
static const lean_object* l_Lake_instToJsonLogLevel_toJson___closed__7 = (const lean_object*)&l_Lake_instToJsonLogLevel_toJson___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_instToJsonLogLevel_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lake_instToJsonLogLevel_toJson___boxed(lean_object*);
static const lean_closure_object l_Lake_instToJsonLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToJsonLogLevel_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToJsonLogLevel___closed__0 = (const lean_object*)&l_Lake_instToJsonLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonLogLevel = (const lean_object*)&l_Lake_instToJsonLogLevel___closed__0_value;
static const lean_string_object l_Lake_instFromJsonLogLevel_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__0 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__0_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__0_value)}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__1 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__1_value;
static const lean_string_object l_Lake_instFromJsonLogLevel_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__2 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__2_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__2_value)}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__3 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__3_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__4 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__4_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__5 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__5_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__6 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__6_value;
static const lean_ctor_object l_Lake_instFromJsonLogLevel_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lake_instFromJsonLogLevel_fromJson___closed__7 = (const lean_object*)&l_Lake_instFromJsonLogLevel_fromJson___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLogLevel_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instFromJsonLogLevel_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lake_instFromJsonLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instFromJsonLogLevel_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instFromJsonLogLevel___closed__0 = (const lean_object*)&l_Lake_instFromJsonLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonLogLevel = (const lean_object*)&l_Lake_instFromJsonLogLevel___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instLTLogLevel;
LEAN_EXPORT lean_object* l_Lake_instLELogLevel;
LEAN_EXPORT uint8_t l_Lake_instMinLogLevel___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instMinLogLevel___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMinLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMinLogLevel___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMinLogLevel___closed__0 = (const lean_object*)&l_Lake_instMinLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMinLogLevel = (const lean_object*)&l_Lake_instMinLogLevel___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instMaxLogLevel___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instMaxLogLevel___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMaxLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMaxLogLevel___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMaxLogLevel___closed__0 = (const lean_object*)&l_Lake_instMaxLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMaxLogLevel = (const lean_object*)&l_Lake_instMaxLogLevel___closed__0_value;
LEAN_EXPORT uint32_t l_Lake_LogLevel_icon(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_icon___boxed(lean_object*);
static const lean_string_object l_Lake_LogLevel_ansiColor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "33"};
static const lean_object* l_Lake_LogLevel_ansiColor___closed__0 = (const lean_object*)&l_Lake_LogLevel_ansiColor___closed__0_value;
static const lean_string_object l_Lake_LogLevel_ansiColor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "31"};
static const lean_object* l_Lake_LogLevel_ansiColor___closed__1 = (const lean_object*)&l_Lake_LogLevel_ansiColor___closed__1_value;
static const lean_string_object l_Lake_LogLevel_ansiColor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "34"};
static const lean_object* l_Lake_LogLevel_ansiColor___closed__2 = (const lean_object*)&l_Lake_LogLevel_ansiColor___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_LogLevel_ansiColor(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ansiColor___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00Lake_LogLevel_ofString_x3f_spec__0(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_LogLevel_ofString_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__0 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__0_value;
static const lean_ctor_object l_Lake_LogLevel_ofString_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__1 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__1_value;
static const lean_string_object l_Lake_LogLevel_ofString_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "information"};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__2 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__2_value;
static const lean_string_object l_Lake_LogLevel_ofString_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "warn"};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__3 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__3_value;
static const lean_ctor_object l_Lake_LogLevel_ofString_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__4 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__4_value;
static const lean_ctor_object l_Lake_LogLevel_ofString_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_LogLevel_ofString_x3f___closed__5 = (const lean_object*)&l_Lake_LogLevel_ofString_x3f___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogLevel_toString(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_toString___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Util_Log_0__Lake_instToStringLogLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LogLevel_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Util_Log_0__Lake_instToStringLogLevel___closed__0 = (const lean_object*)&l___private_Lake_Util_Log_0__Lake_instToStringLogLevel___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Util_Log_0__Lake_instToStringLogLevel = (const lean_object*)&l___private_Lake_Util_Log_0__Lake_instToStringLogLevel___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_LogLevel_ofMessageSeverity(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofMessageSeverity___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_LogLevel_toMessageSeverity(uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogLevel_toMessageSeverity___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Verbosity_minLogLv(uint8_t);
LEAN_EXPORT lean_object* l_Lake_Verbosity_minLogLv___boxed(lean_object*);
static const lean_string_object l_Lake_instInhabitedLogEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedLogEntry_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedLogEntry_default___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedLogEntry_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedLogEntry_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_instInhabitedLogEntry_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedLogEntry_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedLogEntry_default = (const lean_object*)&l_Lake_instInhabitedLogEntry_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedLogEntry = (const lean_object*)&l_Lake_instInhabitedLogEntry_default___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lake_instToJsonLogEntry_toJson_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lake_instToJsonLogEntry_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "level"};
static const lean_object* l_Lake_instToJsonLogEntry_toJson___closed__0 = (const lean_object*)&l_Lake_instToJsonLogEntry_toJson___closed__0_value;
static const lean_string_object l_Lake_instToJsonLogEntry_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lake_instToJsonLogEntry_toJson___closed__1 = (const lean_object*)&l_Lake_instToJsonLogEntry_toJson___closed__1_value;
static const lean_array_object l_Lake_instToJsonLogEntry_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_instToJsonLogEntry_toJson___closed__2 = (const lean_object*)&l_Lake_instToJsonLogEntry_toJson___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_instToJsonLogEntry_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToJsonLogEntry_toJson___boxed(lean_object*);
static const lean_closure_object l_Lake_instToJsonLogEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToJsonLogEntry_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToJsonLogEntry___closed__0 = (const lean_object*)&l_Lake_instToJsonLogEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonLogEntry = (const lean_object*)&l_Lake_instToJsonLogEntry___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_instFromJsonLogEntry_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__0 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__0_value;
static const lean_string_object l_Lake_instFromJsonLogEntry_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "LogEntry"};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__1 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__1_value;
static const lean_ctor_object l_Lake_instFromJsonLogEntry_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_instFromJsonLogEntry_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 96, 108, 55, 70, 212, 138, 58)}};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__2 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__2_value;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__3;
static const lean_string_object l_Lake_instFromJsonLogEntry_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__4 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__4_value;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__5;
static const lean_ctor_object l_Lake_instFromJsonLogEntry_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instToJsonLogEntry_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 87, 114, 95, 43, 103, 70, 253)}};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__6 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__6_value;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__7;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__8;
static const lean_string_object l_Lake_instFromJsonLogEntry_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__9 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__9_value;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__10;
static const lean_ctor_object l_Lake_instFromJsonLogEntry_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instToJsonLogEntry_toJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 62, 76, 216, 222, 7, 163, 13)}};
static const lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__11 = (const lean_object*)&l_Lake_instFromJsonLogEntry_fromJson___closed__11_value;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__12;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__13;
static lean_once_cell_t l_Lake_instFromJsonLogEntry_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instFromJsonLogEntry_fromJson___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLogEntry_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instFromJsonLogEntry_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lake_instFromJsonLogEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instFromJsonLogEntry_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instFromJsonLogEntry___closed__0 = (const lean_object*)&l_Lake_instFromJsonLogEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonLogEntry = (const lean_object*)&l_Lake_instFromJsonLogEntry___closed__0_value;
static const lean_string_object l_Lake_LogEntry_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lake_LogEntry_toString___closed__0 = (const lean_object*)&l_Lake_LogEntry_toString___closed__0_value;
static const lean_string_object l_Lake_LogEntry_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lake_LogEntry_toString___closed__1 = (const lean_object*)&l_Lake_LogEntry_toString___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_LogEntry_toString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_LogEntry_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToStringLogEntry___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToStringLogEntry___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_instToStringLogEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToStringLogEntry___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToStringLogEntry___closed__0 = (const lean_object*)&l_Lake_instToStringLogEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToStringLogEntry = (const lean_object*)&l_Lake_instToStringLogEntry___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LogEntry_trace(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogEntry_info(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogEntry_warning(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogEntry_error(lean_object*);
static const lean_string_object l_Lake_LogEntry_ofSerialMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":\n"};
static const lean_object* l_Lake_LogEntry_ofSerialMessage___closed__0 = (const lean_object*)&l_Lake_LogEntry_ofSerialMessage___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofSerialMessage(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofMessage(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofMessage___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logVerbose___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logVerbose(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logVerbose___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logInfo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logInfo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logWarning___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logWarning(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logError___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logError(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logSerialMessage___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logSerialMessage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logMessage___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logMessage___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logMessage(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logToStream(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_logToStream___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_instInhabitedOfPure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_instInhabitedOfPure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_error___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_error___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_error(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_logEntry(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutStream_logEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___redArg(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_ignoreLog___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLogT_ignoreLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_instInhabitedLog_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_instInhabitedLog_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedLog_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedLog_default = (const lean_object*)&l_Lake_instInhabitedLog_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedLog = (const lean_object*)&l_Lake_instInhabitedLog_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instToJsonLog___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instToJsonLog___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToJsonLog___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_instToJsonLogEntry___closed__0_value)} };
static const lean_object* l_Lake_instToJsonLog___closed__0 = (const lean_object*)&l_Lake_instToJsonLog___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonLog = (const lean_object*)&l_Lake_instToJsonLog___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLog___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instFromJsonLog___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instFromJsonLog___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instFromJsonLog___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_instFromJsonLogEntry___closed__0_value)} };
static const lean_object* l_Lake_instFromJsonLog___closed__0 = (const lean_object*)&l_Lake_instFromJsonLog___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonLog = (const lean_object*)&l_Lake_instFromJsonLog___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Log_instInhabitedPos_default;
LEAN_EXPORT lean_object* l_Lake_Log_instInhabitedPos;
LEAN_EXPORT uint8_t l_Lake_Log_instDecidableEqPos_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_instDecidableEqPos_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_instDecidableEqPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_instDecidableEqPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instOfNatPos;
LEAN_EXPORT uint8_t l_Lake_instOrdPos___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instOrdPos___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instOrdPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instOrdPos___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instOrdPos___closed__0 = (const lean_object*)&l_Lake_instOrdPos___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instOrdPos = (const lean_object*)&l_Lake_instOrdPos___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instLTPos;
LEAN_EXPORT uint8_t l_Lake_instDecidableRelPosLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableRelPosLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instLEPos;
LEAN_EXPORT uint8_t l_Lake_instDecidableRelPosLe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableRelPosLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMinPos___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMinPos___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMinPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMinPos___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMinPos___closed__0 = (const lean_object*)&l_Lake_instMinPos___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMinPos = (const lean_object*)&l_Lake_instMinPos___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instMaxPos___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMaxPos___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMaxPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMaxPos___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMaxPos___closed__0 = (const lean_object*)&l_Lake_instMaxPos___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMaxPos = (const lean_object*)&l_Lake_instMaxPos___closed__0_value;
static const lean_array_object l_Lake_Log_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Log_empty___closed__0 = (const lean_object*)&l_Lake_Log_empty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Log_empty = (const lean_object*)&l_Lake_Log_empty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Log_instEmptyCollection = (const lean_object*)&l_Lake_Log_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Log_size(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_size___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_hasEntries(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_hasEntries___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_endPos(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_endPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_push(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_append___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Log_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Log_append___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_instAppend___closed__0 = (const lean_object*)&l_Lake_Log_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Log_instAppend = (const lean_object*)&l_Lake_Log_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Log_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_dropFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_dropFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_takeFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_takeFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_split(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_Log_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Log_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_instToString___closed__0 = (const lean_object*)&l_Lake_Log_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Log_instToString = (const lean_object*)&l_Lake_Log_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Log_replay___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_replay___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_replay(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_filter___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Log_filter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__0 = (const lean_object*)&l_Lake_Log_filter___closed__0_value;
static const lean_closure_object l_Lake_Log_filter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__1 = (const lean_object*)&l_Lake_Log_filter___closed__1_value;
static const lean_closure_object l_Lake_Log_filter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__2 = (const lean_object*)&l_Lake_Log_filter___closed__2_value;
static const lean_closure_object l_Lake_Log_filter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__3 = (const lean_object*)&l_Lake_Log_filter___closed__3_value;
static const lean_closure_object l_Lake_Log_filter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__4 = (const lean_object*)&l_Lake_Log_filter___closed__4_value;
static const lean_closure_object l_Lake_Log_filter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__5 = (const lean_object*)&l_Lake_Log_filter___closed__5_value;
static const lean_closure_object l_Lake_Log_filter___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Log_filter___closed__6 = (const lean_object*)&l_Lake_Log_filter___closed__6_value;
static const lean_ctor_object l_Lake_Log_filter___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Log_filter___closed__0_value),((lean_object*)&l_Lake_Log_filter___closed__1_value)}};
static const lean_object* l_Lake_Log_filter___closed__7 = (const lean_object*)&l_Lake_Log_filter___closed__7_value;
static const lean_ctor_object l_Lake_Log_filter___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Log_filter___closed__7_value),((lean_object*)&l_Lake_Log_filter___closed__2_value),((lean_object*)&l_Lake_Log_filter___closed__3_value),((lean_object*)&l_Lake_Log_filter___closed__4_value),((lean_object*)&l_Lake_Log_filter___closed__5_value)}};
static const lean_object* l_Lake_Log_filter___closed__8 = (const lean_object*)&l_Lake_Log_filter___closed__8_value;
static const lean_ctor_object l_Lake_Log_filter___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Log_filter___closed__8_value),((lean_object*)&l_Lake_Log_filter___closed__6_value)}};
static const lean_object* l_Lake_Log_filter___closed__9 = (const lean_object*)&l_Lake_Log_filter___closed__9_value;
LEAN_EXPORT lean_object* l_Lake_Log_filter(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_any___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_any___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_any(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_any___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0(lean_object*, size_t, size_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Log_maxLv(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Log_maxLv___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_pushLogEntry___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_pushLogEntry___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_pushLogEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_ofMonadState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadLog_ofMonadState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLog___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLog___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLog(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLog___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_getLogPos___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_getLogPos___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_getLogPos___redArg___closed__0 = (const lean_object*)&l_Lake_getLogPos___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getLogPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_takeLog___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lake_takeLog___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_takeLog___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_takeLog___redArg___closed__0 = (const lean_object*)&l_Lake_takeLog___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_takeLog___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_takeLog(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_takeLogFrom___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_takeLogFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_takeLogFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_dropLogFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_extractLog(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withExtractLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_throwIfLogs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_errorWithLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_withLoggedIO___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "stdout/stderr:\n"};
static const lean_object* l_Lake_withLoggedIO___redArg___lam__3___closed__0 = (const lean_object*)&l_Lake_withLoggedIO___redArg___lam__3___closed__0_value;
static const lean_string_object l_Lake_withLoggedIO___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_Lake_withLoggedIO___redArg___lam__3___closed__1 = (const lean_object*)&l_Lake_withLoggedIO___redArg___lam__3___closed__1_value;
static const lean_string_object l_Lake_withLoggedIO___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_Lake_withLoggedIO___redArg___lam__3___closed__2 = (const lean_object*)&l_Lake_withLoggedIO___redArg___lam__3___closed__2_value;
static const lean_string_object l_Lake_withLoggedIO___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_Lake_withLoggedIO___redArg___lam__3___closed__3 = (const lean_object*)&l_Lake_withLoggedIO___redArg___lam__3___closed__3_value;
static lean_once_cell_t l_Lake_withLoggedIO___redArg___lam__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_withLoggedIO___redArg___lam__3___closed__4;
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_withLoggedIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_withLoggedIO___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_withLoggedIO___redArg___closed__0 = (const lean_object*)&l_Lake_withLoggedIO___redArg___closed__0_value;
static lean_once_cell_t l_Lake_withLoggedIO___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_withLoggedIO___redArg___closed__1;
static lean_once_cell_t l_Lake_withLoggedIO___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_withLoggedIO___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLoggedIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_error___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_error___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_error(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_monadError___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_monadError___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_monadError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_failure___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_failure___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_failure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELog_alternative(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLogLogTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLogLogTOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_LogT_run_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LogT_run_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LogT_run_x27___redArg___closed__0 = (const lean_object*)&l_Lake_LogT_run_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLogELogTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLogELogTOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadErrorELogTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadErrorELogTOfMonad___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___closed__0 = (const lean_object*)&l_Lake_instMonadErrorELogTOfMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ELogT_run_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_EResult_toExcept___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_ELogT_run_x27___redArg___closed__0 = (const lean_object*)&l_Lake_ELogT_run_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ELogT_toLogT___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_EResult_toProd, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_ELogT_toLogT___redArg___closed__0 = (const lean_object*)&l_Lake_ELogT_toLogT___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ELogT_toLogT_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_EResult_toProd_x3f, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_ELogT_toLogT_x3f___redArg___closed__0 = (const lean_object*)&l_Lake_ELogT_toLogT_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ELogT_run_x3f_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_EResult_result_x3f___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_ELogT_run_x3f_x27___redArg___closed__0 = (const lean_object*)&l_Lake_ELogT_run_x3f_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_instMonadLiftIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_instMonadLiftIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LogIO_instMonadLiftIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LogIO_instMonadLiftIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LogIO_instMonadLiftIO___closed__0 = (const lean_object*)&l_Lake_LogIO_instMonadLiftIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_LogIO_instMonadLiftIO = (const lean_object*)&l_Lake_LogIO_instMonadLiftIO___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_captureLog___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LogIO_captureLog(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadError___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadError___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LoggerIO_instMonadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LoggerIO_instMonadError___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LoggerIO_instMonadError___closed__0 = (const lean_object*)&l_Lake_LoggerIO_instMonadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_LoggerIO_instMonadError = (const lean_object*)&l_Lake_LoggerIO_instMonadError___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LoggerIO_instMonadLiftIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LoggerIO_instMonadLiftIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LoggerIO_instMonadLiftIO___closed__0 = (const lean_object*)&l_Lake_LoggerIO_instMonadLiftIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_LoggerIO_instMonadLiftIO = (const lean_object*)&l_Lake_LoggerIO_instMonadLiftIO___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftLogIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftLogIO___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LoggerIO_instMonadLiftLogIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LoggerIO_instMonadLiftLogIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___closed__0 = (const lean_object*)&l_Lake_LoggerIO_instMonadLiftLogIO___closed__0_value;
static lean_once_cell_t l_Lake_LoggerIO_instMonadLiftLogIO___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___closed__1;
static lean_once_cell_t l_Lake_LoggerIO_instMonadLiftLogIO___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___closed__2;
static lean_once_cell_t l_Lake_LoggerIO_instMonadLiftLogIO___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___closed__3;
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftLogIO;
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lake_Verbosity_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lake_Verbosity_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lake_Verbosity_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___redArg(lean_object* v_quiet_22_){
_start:
{
lean_inc(v_quiet_22_);
return v_quiet_22_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___redArg___boxed(lean_object* v_quiet_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lake_Verbosity_quiet_elim___redArg(v_quiet_23_);
lean_dec(v_quiet_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_quiet_28_){
_start:
{
lean_inc(v_quiet_28_);
return v_quiet_28_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_quiet_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_quiet_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lake_Verbosity_quiet_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_quiet_32_);
lean_dec(v_quiet_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___redArg(lean_object* v_normal_35_){
_start:
{
lean_inc(v_normal_35_);
return v_normal_35_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___redArg___boxed(lean_object* v_normal_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lake_Verbosity_normal_elim___redArg(v_normal_36_);
lean_dec(v_normal_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_normal_41_){
_start:
{
lean_inc(v_normal_41_);
return v_normal_41_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_normal_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_normal_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lake_Verbosity_normal_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_normal_45_);
lean_dec(v_normal_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___redArg(lean_object* v_verbose_48_){
_start:
{
lean_inc(v_verbose_48_);
return v_verbose_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___redArg___boxed(lean_object* v_verbose_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lake_Verbosity_verbose_elim___redArg(v_verbose_49_);
lean_dec(v_verbose_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_verbose_54_){
_start:
{
lean_inc(v_verbose_54_);
return v_verbose_54_;
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_verbose_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_verbose_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lake_Verbosity_verbose_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_verbose_58_);
lean_dec(v_verbose_58_);
return v_res_60_;
}
}
static lean_object* _init_l_Lake_instReprVerbosity_repr___closed__6(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_unsigned_to_nat(2u);
v___x_71_ = lean_nat_to_int(v___x_70_);
return v___x_71_;
}
}
static lean_object* _init_l_Lake_instReprVerbosity_repr___closed__7(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = lean_nat_to_int(v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerbosity_repr(uint8_t v_x_74_, lean_object* v_prec_75_){
_start:
{
lean_object* v___y_77_; lean_object* v___y_84_; lean_object* v___y_91_; 
switch(v_x_74_)
{
case 0:
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_unsigned_to_nat(1024u);
v___x_98_ = lean_nat_dec_le(v___x_97_, v_prec_75_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_77_ = v___x_99_;
goto v___jp_76_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_77_ = v___x_100_;
goto v___jp_76_;
}
}
case 1:
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = lean_unsigned_to_nat(1024u);
v___x_102_ = lean_nat_dec_le(v___x_101_, v_prec_75_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; 
v___x_103_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_84_ = v___x_103_;
goto v___jp_83_;
}
else
{
lean_object* v___x_104_; 
v___x_104_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_84_ = v___x_104_;
goto v___jp_83_;
}
}
case 2:
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1024u);
v___x_106_ = lean_nat_dec_le(v___x_105_, v_prec_75_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_91_ = v___x_107_;
goto v___jp_90_;
}
else
{
lean_object* v___x_108_; 
v___x_108_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_91_ = v___x_108_;
goto v___jp_90_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_76_:
{
lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_78_ = ((lean_object*)(l_Lake_instReprVerbosity_repr___closed__1));
lean_inc(v___y_77_);
v___x_79_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_79_, 0, v___y_77_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
v___x_80_ = 0;
v___x_81_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_81_, 0, v___x_79_);
lean_ctor_set_uint8(v___x_81_, sizeof(void*)*1, v___x_80_);
v___x_82_ = l_Repr_addAppParen(v___x_81_, v_prec_75_);
return v___x_82_;
}
v___jp_83_:
{
lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_85_ = ((lean_object*)(l_Lake_instReprVerbosity_repr___closed__3));
lean_inc(v___y_84_);
v___x_86_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_86_, 0, v___y_84_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = 0;
v___x_88_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_88_, 0, v___x_86_);
lean_ctor_set_uint8(v___x_88_, sizeof(void*)*1, v___x_87_);
v___x_89_ = l_Repr_addAppParen(v___x_88_, v_prec_75_);
return v___x_89_;
}
v___jp_90_:
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_92_ = ((lean_object*)(l_Lake_instReprVerbosity_repr___closed__5));
lean_inc(v___y_91_);
v___x_93_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_93_, 0, v___y_91_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
v___x_94_ = 0;
v___x_95_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_95_, 0, v___x_93_);
lean_ctor_set_uint8(v___x_95_, sizeof(void*)*1, v___x_94_);
v___x_96_ = l_Repr_addAppParen(v___x_95_, v_prec_75_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprVerbosity_repr___boxed(lean_object* v_x_109_, lean_object* v_prec_110_){
_start:
{
uint8_t v_x_171__boxed_111_; lean_object* v_res_112_; 
v_x_171__boxed_111_ = lean_unbox(v_x_109_);
v_res_112_ = l_Lake_instReprVerbosity_repr(v_x_171__boxed_111_, v_prec_110_);
lean_dec(v_prec_110_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l_Lake_Verbosity_ofNat(lean_object* v_n_115_){
_start:
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_nat_dec_le(v_n_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_dec_le(v_n_115_, v___x_118_);
if (v___x_119_ == 0)
{
uint8_t v___x_120_; 
v___x_120_ = 2;
return v___x_120_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 1;
return v___x_121_;
}
}
else
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_ofNat___boxed(lean_object* v_n_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l_Lake_Verbosity_ofNat(v_n_123_);
lean_dec(v_n_123_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqVerbosity(uint8_t v_x_126_, uint8_t v_y_127_){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_128_ = lean_box(v_x_126_);
v___x_129_ = lean_obj_tag_nat(v___x_128_);
lean_dec(v___x_128_);
v___x_130_ = lean_box(v_y_127_);
v___x_131_ = lean_obj_tag_nat(v___x_130_);
lean_dec(v___x_130_);
v___x_132_ = lean_nat_dec_eq(v___x_129_, v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqVerbosity___boxed(lean_object* v_x_133_, lean_object* v_y_134_){
_start:
{
uint8_t v_x_23__boxed_135_; uint8_t v_y_24__boxed_136_; uint8_t v_res_137_; lean_object* v_r_138_; 
v_x_23__boxed_135_ = lean_unbox(v_x_133_);
v_y_24__boxed_136_ = lean_unbox(v_y_134_);
v_res_137_ = l_Lake_instDecidableEqVerbosity(v_x_23__boxed_135_, v_y_24__boxed_136_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT uint8_t l_Lake_instOrdVerbosity_ord(uint8_t v_x_139_, uint8_t v_y_140_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_141_ = lean_box(v_x_139_);
v___x_142_ = lean_obj_tag_nat(v___x_141_);
lean_dec(v___x_141_);
v___x_143_ = lean_box(v_y_140_);
v___x_144_ = lean_obj_tag_nat(v___x_143_);
lean_dec(v___x_143_);
v___x_145_ = lean_nat_dec_lt(v___x_142_, v___x_144_);
if (v___x_145_ == 0)
{
uint8_t v___x_146_; 
v___x_146_ = lean_nat_dec_eq(v___x_142_, v___x_144_);
if (v___x_146_ == 0)
{
uint8_t v___x_147_; 
v___x_147_ = 2;
return v___x_147_;
}
else
{
uint8_t v___x_148_; 
v___x_148_ = 1;
return v___x_148_;
}
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instOrdVerbosity_ord___boxed(lean_object* v_x_150_, lean_object* v_y_151_){
_start:
{
uint8_t v_x_33__boxed_152_; uint8_t v_y_34__boxed_153_; uint8_t v_res_154_; lean_object* v_r_155_; 
v_x_33__boxed_152_ = lean_unbox(v_x_150_);
v_y_34__boxed_153_ = lean_unbox(v_y_151_);
v_res_154_ = l_Lake_instOrdVerbosity_ord(v_x_33__boxed_152_, v_y_34__boxed_153_);
v_r_155_ = lean_box(v_res_154_);
return v_r_155_;
}
}
static lean_object* _init_l_Lake_instLTVerbosity(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_box(0);
return v___x_158_;
}
}
static lean_object* _init_l_Lake_instLEVerbosity(void){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = lean_box(0);
return v___x_159_;
}
}
LEAN_EXPORT uint8_t l_Lake_instMinVerbosity___lam__0(uint8_t v_x_160_, uint8_t v_y_161_){
_start:
{
uint8_t v___x_162_; 
v___x_162_ = l_Lake_instOrdVerbosity_ord(v_x_160_, v_y_161_);
if (v___x_162_ == 2)
{
return v_y_161_;
}
else
{
return v_x_160_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMinVerbosity___lam__0___boxed(lean_object* v_x_163_, lean_object* v_y_164_){
_start:
{
uint8_t v_x_boxed_165_; uint8_t v_y_boxed_166_; uint8_t v_res_167_; lean_object* v_r_168_; 
v_x_boxed_165_ = lean_unbox(v_x_163_);
v_y_boxed_166_ = lean_unbox(v_y_164_);
v_res_167_ = l_Lake_instMinVerbosity___lam__0(v_x_boxed_165_, v_y_boxed_166_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT uint8_t l_Lake_instMaxVerbosity___lam__0(uint8_t v_x_171_, uint8_t v_y_172_){
_start:
{
uint8_t v___x_173_; 
v___x_173_ = l_Lake_instOrdVerbosity_ord(v_x_171_, v_y_172_);
if (v___x_173_ == 2)
{
return v_x_171_;
}
else
{
return v_y_172_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMaxVerbosity___lam__0___boxed(lean_object* v_x_174_, lean_object* v_y_175_){
_start:
{
uint8_t v_x_boxed_176_; uint8_t v_y_boxed_177_; uint8_t v_res_178_; lean_object* v_r_179_; 
v_x_boxed_176_ = lean_unbox(v_x_174_);
v_y_boxed_177_ = lean_unbox(v_y_175_);
v_res_178_ = l_Lake_instMaxVerbosity___lam__0(v_x_boxed_176_, v_y_boxed_177_);
v_r_179_ = lean_box(v_res_178_);
return v_r_179_;
}
}
static uint8_t _init_l_Lake_instInhabitedVerbosity(void){
_start:
{
uint8_t v___x_182_; 
v___x_182_ = 1;
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorIdx___impl(uint8_t v_x_183_){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_box(v_x_183_);
v___x_185_ = lean_obj_tag_nat(v___x_184_);
lean_dec(v___x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorIdx___impl___boxed(lean_object* v_x_186_){
_start:
{
uint8_t v_x_4__boxed_187_; lean_object* v_res_188_; 
v_x_4__boxed_187_ = lean_unbox(v_x_186_);
v_res_188_ = l_Lake_AnsiMode_ctorIdx___impl(v_x_4__boxed_187_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___redArg(lean_object* v_k_189_){
_start:
{
lean_inc(v_k_189_);
return v_k_189_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___redArg___boxed(lean_object* v_k_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_Lake_AnsiMode_ctorElim___redArg(v_k_190_);
lean_dec(v_k_190_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim(lean_object* v_motive_192_, lean_object* v_ctorIdx_193_, uint8_t v_t_194_, lean_object* v_h_195_, lean_object* v_k_196_){
_start:
{
lean_inc(v_k_196_);
return v_k_196_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ctorElim___boxed(lean_object* v_motive_197_, lean_object* v_ctorIdx_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_k_201_){
_start:
{
uint8_t v_t_boxed_202_; lean_object* v_res_203_; 
v_t_boxed_202_ = lean_unbox(v_t_199_);
v_res_203_ = l_Lake_AnsiMode_ctorElim(v_motive_197_, v_ctorIdx_198_, v_t_boxed_202_, v_h_200_, v_k_201_);
lean_dec(v_k_201_);
lean_dec(v_ctorIdx_198_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___redArg(lean_object* v_auto_204_){
_start:
{
lean_inc(v_auto_204_);
return v_auto_204_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___redArg___boxed(lean_object* v_auto_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_Lake_AnsiMode_auto_elim___redArg(v_auto_205_);
lean_dec(v_auto_205_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim(lean_object* v_motive_207_, uint8_t v_t_208_, lean_object* v_h_209_, lean_object* v_auto_210_){
_start:
{
lean_inc(v_auto_210_);
return v_auto_210_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_auto_elim___boxed(lean_object* v_motive_211_, lean_object* v_t_212_, lean_object* v_h_213_, lean_object* v_auto_214_){
_start:
{
uint8_t v_t_boxed_215_; lean_object* v_res_216_; 
v_t_boxed_215_ = lean_unbox(v_t_212_);
v_res_216_ = l_Lake_AnsiMode_auto_elim(v_motive_211_, v_t_boxed_215_, v_h_213_, v_auto_214_);
lean_dec(v_auto_214_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___redArg(lean_object* v_ansi_217_){
_start:
{
lean_inc(v_ansi_217_);
return v_ansi_217_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___redArg___boxed(lean_object* v_ansi_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Lake_AnsiMode_ansi_elim___redArg(v_ansi_218_);
lean_dec(v_ansi_218_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim(lean_object* v_motive_220_, uint8_t v_t_221_, lean_object* v_h_222_, lean_object* v_ansi_223_){
_start:
{
lean_inc(v_ansi_223_);
return v_ansi_223_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_ansi_elim___boxed(lean_object* v_motive_224_, lean_object* v_t_225_, lean_object* v_h_226_, lean_object* v_ansi_227_){
_start:
{
uint8_t v_t_boxed_228_; lean_object* v_res_229_; 
v_t_boxed_228_ = lean_unbox(v_t_225_);
v_res_229_ = l_Lake_AnsiMode_ansi_elim(v_motive_224_, v_t_boxed_228_, v_h_226_, v_ansi_227_);
lean_dec(v_ansi_227_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___redArg(lean_object* v_noAnsi_230_){
_start:
{
lean_inc(v_noAnsi_230_);
return v_noAnsi_230_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___redArg___boxed(lean_object* v_noAnsi_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lake_AnsiMode_noAnsi_elim___redArg(v_noAnsi_231_);
lean_dec(v_noAnsi_231_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim(lean_object* v_motive_233_, uint8_t v_t_234_, lean_object* v_h_235_, lean_object* v_noAnsi_236_){
_start:
{
lean_inc(v_noAnsi_236_);
return v_noAnsi_236_;
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_noAnsi_elim___boxed(lean_object* v_motive_237_, lean_object* v_t_238_, lean_object* v_h_239_, lean_object* v_noAnsi_240_){
_start:
{
uint8_t v_t_boxed_241_; lean_object* v_res_242_; 
v_t_boxed_241_ = lean_unbox(v_t_238_);
v_res_242_ = l_Lake_AnsiMode_noAnsi_elim(v_motive_237_, v_t_boxed_241_, v_h_239_, v_noAnsi_240_);
lean_dec(v_noAnsi_240_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprAnsiMode_repr(uint8_t v_x_252_, lean_object* v_prec_253_){
_start:
{
lean_object* v___y_255_; lean_object* v___y_262_; lean_object* v___y_269_; 
switch(v_x_252_)
{
case 0:
{
lean_object* v___x_275_; uint8_t v___x_276_; 
v___x_275_ = lean_unsigned_to_nat(1024u);
v___x_276_ = lean_nat_dec_le(v___x_275_, v_prec_253_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; 
v___x_277_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_255_ = v___x_277_;
goto v___jp_254_;
}
else
{
lean_object* v___x_278_; 
v___x_278_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_255_ = v___x_278_;
goto v___jp_254_;
}
}
case 1:
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(1024u);
v___x_280_ = lean_nat_dec_le(v___x_279_, v_prec_253_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; 
v___x_281_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_262_ = v___x_281_;
goto v___jp_261_;
}
else
{
lean_object* v___x_282_; 
v___x_282_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_262_ = v___x_282_;
goto v___jp_261_;
}
}
case 2:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(1024u);
v___x_284_ = lean_nat_dec_le(v___x_283_, v_prec_253_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; 
v___x_285_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_269_ = v___x_285_;
goto v___jp_268_;
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_269_ = v___x_286_;
goto v___jp_268_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_254_:
{
lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_256_ = ((lean_object*)(l_Lake_instReprAnsiMode_repr___closed__1));
lean_inc(v___y_255_);
v___x_257_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_257_, 0, v___y_255_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = 0;
v___x_259_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_259_, 0, v___x_257_);
lean_ctor_set_uint8(v___x_259_, sizeof(void*)*1, v___x_258_);
v___x_260_ = l_Repr_addAppParen(v___x_259_, v_prec_253_);
return v___x_260_;
}
v___jp_261_:
{
lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_263_ = ((lean_object*)(l_Lake_instReprAnsiMode_repr___closed__3));
lean_inc(v___y_262_);
v___x_264_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_264_, 0, v___y_262_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
v___x_265_ = 0;
v___x_266_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_266_, 0, v___x_264_);
lean_ctor_set_uint8(v___x_266_, sizeof(void*)*1, v___x_265_);
v___x_267_ = l_Repr_addAppParen(v___x_266_, v_prec_253_);
return v___x_267_;
}
v___jp_268_:
{
lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_270_ = ((lean_object*)(l_Lake_instReprAnsiMode_repr___closed__5));
lean_inc(v___y_269_);
v___x_271_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_271_, 0, v___y_269_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
v___x_272_ = 0;
v___x_273_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_273_, 0, v___x_271_);
lean_ctor_set_uint8(v___x_273_, sizeof(void*)*1, v___x_272_);
v___x_274_ = l_Repr_addAppParen(v___x_273_, v_prec_253_);
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprAnsiMode_repr___boxed(lean_object* v_x_287_, lean_object* v_prec_288_){
_start:
{
uint8_t v_x_167__boxed_289_; lean_object* v_res_290_; 
v_x_167__boxed_289_ = lean_unbox(v_x_287_);
v_res_290_ = l_Lake_instReprAnsiMode_repr(v_x_167__boxed_289_, v_prec_288_);
lean_dec(v_prec_288_);
return v_res_290_;
}
}
LEAN_EXPORT uint8_t l_Lake_AnsiMode_isEnabled(lean_object* v_out_293_, uint8_t v_x_294_){
_start:
{
switch(v_x_294_)
{
case 0:
{
lean_object* v_isTty_296_; lean_object* v___x_297_; uint8_t v___x_298_; 
v_isTty_296_ = lean_ctor_get(v_out_293_, 5);
lean_inc_ref(v_isTty_296_);
lean_dec_ref(v_out_293_);
v___x_297_ = lean_apply_1(v_isTty_296_, lean_box(0));
v___x_298_ = lean_unbox(v___x_297_);
return v___x_298_;
}
case 1:
{
uint8_t v___x_299_; 
lean_dec_ref(v_out_293_);
v___x_299_ = 1;
return v___x_299_;
}
case 2:
{
uint8_t v___x_300_; 
lean_dec_ref(v_out_293_);
v___x_300_ = 0;
return v___x_300_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_AnsiMode_isEnabled___boxed(lean_object* v_out_301_, lean_object* v_x_302_, lean_object* v_a_303_){
_start:
{
uint8_t v_x_69__boxed_304_; uint8_t v_res_305_; lean_object* v_r_306_; 
v_x_69__boxed_304_ = lean_unbox(v_x_302_);
v_res_305_ = l_Lake_AnsiMode_isEnabled(v_out_301_, v_x_69__boxed_304_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l_Lake_Ansi_chalk(lean_object* v_colorCode_310_, lean_object* v_text_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_312_ = ((lean_object*)(l_Lake_Ansi_chalk___closed__0));
v___x_313_ = lean_string_append(v___x_312_, v_colorCode_310_);
v___x_314_ = ((lean_object*)(l_Lake_Ansi_chalk___closed__1));
v___x_315_ = lean_string_append(v___x_313_, v___x_314_);
v___x_316_ = lean_string_append(v___x_315_, v_text_311_);
v___x_317_ = ((lean_object*)(l_Lake_Ansi_chalk___closed__2));
v___x_318_ = lean_string_append(v___x_316_, v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lake_Ansi_chalk___boxed(lean_object* v_colorCode_319_, lean_object* v_text_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lake_Ansi_chalk(v_colorCode_319_, v_text_320_);
lean_dec_ref(v_text_320_);
lean_dec_ref(v_colorCode_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorIdx___impl(lean_object* v_x_322_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = lean_obj_tag_nat(v_x_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorIdx___impl___boxed(lean_object* v_x_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l_Lake_OutStream_ctorIdx___impl(v_x_324_);
lean_dec(v_x_324_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim___redArg(lean_object* v_t_326_, lean_object* v_k_327_){
_start:
{
if (lean_obj_tag(v_t_326_) == 2)
{
lean_object* v_s_328_; lean_object* v___x_329_; 
v_s_328_ = lean_ctor_get(v_t_326_, 0);
lean_inc_ref(v_s_328_);
lean_dec_ref_known(v_t_326_, 1);
v___x_329_ = lean_apply_1(v_k_327_, v_s_328_);
return v___x_329_;
}
else
{
lean_dec(v_t_326_);
return v_k_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim(lean_object* v_motive_330_, lean_object* v_ctorIdx_331_, lean_object* v_t_332_, lean_object* v_h_333_, lean_object* v_k_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Lake_OutStream_ctorElim___redArg(v_t_332_, v_k_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_ctorElim___boxed(lean_object* v_motive_336_, lean_object* v_ctorIdx_337_, lean_object* v_t_338_, lean_object* v_h_339_, lean_object* v_k_340_){
_start:
{
lean_object* v_res_341_; 
v_res_341_ = l_Lake_OutStream_ctorElim(v_motive_336_, v_ctorIdx_337_, v_t_338_, v_h_339_, v_k_340_);
lean_dec(v_ctorIdx_337_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stdout_elim___redArg(lean_object* v_t_342_, lean_object* v_stdout_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lake_OutStream_ctorElim___redArg(v_t_342_, v_stdout_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stdout_elim(lean_object* v_motive_345_, lean_object* v_t_346_, lean_object* v_h_347_, lean_object* v_stdout_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Lake_OutStream_ctorElim___redArg(v_t_346_, v_stdout_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stderr_elim___redArg(lean_object* v_t_350_, lean_object* v_stderr_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Lake_OutStream_ctorElim___redArg(v_t_350_, v_stderr_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stderr_elim(lean_object* v_motive_353_, lean_object* v_t_354_, lean_object* v_h_355_, lean_object* v_stderr_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Lake_OutStream_ctorElim___redArg(v_t_354_, v_stderr_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stream_elim___redArg(lean_object* v_t_358_, lean_object* v_stream_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lake_OutStream_ctorElim___redArg(v_t_358_, v_stream_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_stream_elim(lean_object* v_motive_361_, lean_object* v_t_362_, lean_object* v_h_363_, lean_object* v_stream_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lake_OutStream_ctorElim___redArg(v_t_362_, v_stream_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_get(lean_object* v_x_366_){
_start:
{
if (!lean_is_scalar(v_x_366_))
{
lean_object* v_s_370_; 
v_s_370_ = lean_ctor_get(v_x_366_, 0);
lean_inc_ref(v_s_370_);
return v_s_370_;
}
else
switch(lean_unbox(v_x_366_))
{
case 0:
{
lean_object* v___x_368_; 
v___x_368_ = lean_get_stdout();
return v___x_368_;
}
case 1:
{
lean_object* v___x_369_; 
v___x_369_ = lean_get_stderr();
return v___x_369_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_get___boxed(lean_object* v_x_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lake_OutStream_get(v_x_371_);
lean_dec(v_x_371_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lake_instCoeStreamOutStream___lam__0(lean_object* v_s_374_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_375_, 0, v_s_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lake_instCoeHandleOutStream___lam__0(lean_object* v_h_378_){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_stream_of_handle(v_h_378_);
v___x_380_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorIdx___impl(uint8_t v_x_383_){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_box(v_x_383_);
v___x_385_ = lean_obj_tag_nat(v___x_384_);
lean_dec(v___x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorIdx___impl___boxed(lean_object* v_x_386_){
_start:
{
uint8_t v_x_4__boxed_387_; lean_object* v_res_388_; 
v_x_4__boxed_387_ = lean_unbox(v_x_386_);
v_res_388_ = l_Lake_LogLevel_ctorIdx___impl(v_x_4__boxed_387_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___redArg(lean_object* v_k_389_){
_start:
{
lean_inc(v_k_389_);
return v_k_389_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___redArg___boxed(lean_object* v_k_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lake_LogLevel_ctorElim___redArg(v_k_390_);
lean_dec(v_k_390_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim(lean_object* v_motive_392_, lean_object* v_ctorIdx_393_, uint8_t v_t_394_, lean_object* v_h_395_, lean_object* v_k_396_){
_start:
{
lean_inc(v_k_396_);
return v_k_396_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ctorElim___boxed(lean_object* v_motive_397_, lean_object* v_ctorIdx_398_, lean_object* v_t_399_, lean_object* v_h_400_, lean_object* v_k_401_){
_start:
{
uint8_t v_t_boxed_402_; lean_object* v_res_403_; 
v_t_boxed_402_ = lean_unbox(v_t_399_);
v_res_403_ = l_Lake_LogLevel_ctorElim(v_motive_397_, v_ctorIdx_398_, v_t_boxed_402_, v_h_400_, v_k_401_);
lean_dec(v_k_401_);
lean_dec(v_ctorIdx_398_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___redArg(lean_object* v_trace_404_){
_start:
{
lean_inc(v_trace_404_);
return v_trace_404_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___redArg___boxed(lean_object* v_trace_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lake_LogLevel_trace_elim___redArg(v_trace_405_);
lean_dec(v_trace_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim(lean_object* v_motive_407_, uint8_t v_t_408_, lean_object* v_h_409_, lean_object* v_trace_410_){
_start:
{
lean_inc(v_trace_410_);
return v_trace_410_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_trace_elim___boxed(lean_object* v_motive_411_, lean_object* v_t_412_, lean_object* v_h_413_, lean_object* v_trace_414_){
_start:
{
uint8_t v_t_boxed_415_; lean_object* v_res_416_; 
v_t_boxed_415_ = lean_unbox(v_t_412_);
v_res_416_ = l_Lake_LogLevel_trace_elim(v_motive_411_, v_t_boxed_415_, v_h_413_, v_trace_414_);
lean_dec(v_trace_414_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___redArg(lean_object* v_info_417_){
_start:
{
lean_inc(v_info_417_);
return v_info_417_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___redArg___boxed(lean_object* v_info_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l_Lake_LogLevel_info_elim___redArg(v_info_418_);
lean_dec(v_info_418_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim(lean_object* v_motive_420_, uint8_t v_t_421_, lean_object* v_h_422_, lean_object* v_info_423_){
_start:
{
lean_inc(v_info_423_);
return v_info_423_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_info_elim___boxed(lean_object* v_motive_424_, lean_object* v_t_425_, lean_object* v_h_426_, lean_object* v_info_427_){
_start:
{
uint8_t v_t_boxed_428_; lean_object* v_res_429_; 
v_t_boxed_428_ = lean_unbox(v_t_425_);
v_res_429_ = l_Lake_LogLevel_info_elim(v_motive_424_, v_t_boxed_428_, v_h_426_, v_info_427_);
lean_dec(v_info_427_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___redArg(lean_object* v_warning_430_){
_start:
{
lean_inc(v_warning_430_);
return v_warning_430_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___redArg___boxed(lean_object* v_warning_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lake_LogLevel_warning_elim___redArg(v_warning_431_);
lean_dec(v_warning_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim(lean_object* v_motive_433_, uint8_t v_t_434_, lean_object* v_h_435_, lean_object* v_warning_436_){
_start:
{
lean_inc(v_warning_436_);
return v_warning_436_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_warning_elim___boxed(lean_object* v_motive_437_, lean_object* v_t_438_, lean_object* v_h_439_, lean_object* v_warning_440_){
_start:
{
uint8_t v_t_boxed_441_; lean_object* v_res_442_; 
v_t_boxed_441_ = lean_unbox(v_t_438_);
v_res_442_ = l_Lake_LogLevel_warning_elim(v_motive_437_, v_t_boxed_441_, v_h_439_, v_warning_440_);
lean_dec(v_warning_440_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___redArg(lean_object* v_error_443_){
_start:
{
lean_inc(v_error_443_);
return v_error_443_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___redArg___boxed(lean_object* v_error_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_Lake_LogLevel_error_elim___redArg(v_error_444_);
lean_dec(v_error_444_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim(lean_object* v_motive_446_, uint8_t v_t_447_, lean_object* v_h_448_, lean_object* v_error_449_){
_start:
{
lean_inc(v_error_449_);
return v_error_449_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_error_elim___boxed(lean_object* v_motive_450_, lean_object* v_t_451_, lean_object* v_h_452_, lean_object* v_error_453_){
_start:
{
uint8_t v_t_boxed_454_; lean_object* v_res_455_; 
v_t_boxed_454_ = lean_unbox(v_t_451_);
v_res_455_ = l_Lake_LogLevel_error_elim(v_motive_450_, v_t_boxed_454_, v_h_452_, v_error_453_);
lean_dec(v_error_453_);
return v_res_455_;
}
}
static uint8_t _init_l_Lake_instInhabitedLogLevel_default(void){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = 0;
return v___x_456_;
}
}
static uint8_t _init_l_Lake_instInhabitedLogLevel(void){
_start:
{
uint8_t v___x_457_; 
v___x_457_ = 0;
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprLogLevel_repr(uint8_t v_x_470_, lean_object* v_prec_471_){
_start:
{
lean_object* v___y_473_; lean_object* v___y_480_; lean_object* v___y_487_; lean_object* v___y_494_; 
switch(v_x_470_)
{
case 0:
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = lean_unsigned_to_nat(1024u);
v___x_501_ = lean_nat_dec_le(v___x_500_, v_prec_471_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; 
v___x_502_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_473_ = v___x_502_;
goto v___jp_472_;
}
else
{
lean_object* v___x_503_; 
v___x_503_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_473_ = v___x_503_;
goto v___jp_472_;
}
}
case 1:
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_unsigned_to_nat(1024u);
v___x_505_ = lean_nat_dec_le(v___x_504_, v_prec_471_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
v___x_506_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_480_ = v___x_506_;
goto v___jp_479_;
}
else
{
lean_object* v___x_507_; 
v___x_507_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_480_ = v___x_507_;
goto v___jp_479_;
}
}
case 2:
{
lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_508_ = lean_unsigned_to_nat(1024u);
v___x_509_ = lean_nat_dec_le(v___x_508_, v_prec_471_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_487_ = v___x_510_;
goto v___jp_486_;
}
else
{
lean_object* v___x_511_; 
v___x_511_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_487_ = v___x_511_;
goto v___jp_486_;
}
}
case 3:
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = lean_unsigned_to_nat(1024u);
v___x_513_ = lean_nat_dec_le(v___x_512_, v_prec_471_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; 
v___x_514_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__6, &l_Lake_instReprVerbosity_repr___closed__6_once, _init_l_Lake_instReprVerbosity_repr___closed__6);
v___y_494_ = v___x_514_;
goto v___jp_493_;
}
else
{
lean_object* v___x_515_; 
v___x_515_ = lean_obj_once(&l_Lake_instReprVerbosity_repr___closed__7, &l_Lake_instReprVerbosity_repr___closed__7_once, _init_l_Lake_instReprVerbosity_repr___closed__7);
v___y_494_ = v___x_515_;
goto v___jp_493_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_472_:
{
lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_474_ = ((lean_object*)(l_Lake_instReprLogLevel_repr___closed__1));
lean_inc(v___y_473_);
v___x_475_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_475_, 0, v___y_473_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
v___x_476_ = 0;
v___x_477_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_477_, 0, v___x_475_);
lean_ctor_set_uint8(v___x_477_, sizeof(void*)*1, v___x_476_);
v___x_478_ = l_Repr_addAppParen(v___x_477_, v_prec_471_);
return v___x_478_;
}
v___jp_479_:
{
lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_481_ = ((lean_object*)(l_Lake_instReprLogLevel_repr___closed__3));
lean_inc(v___y_480_);
v___x_482_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_482_, 0, v___y_480_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = 0;
v___x_484_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_484_, 0, v___x_482_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*1, v___x_483_);
v___x_485_ = l_Repr_addAppParen(v___x_484_, v_prec_471_);
return v___x_485_;
}
v___jp_486_:
{
lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_488_ = ((lean_object*)(l_Lake_instReprLogLevel_repr___closed__5));
lean_inc(v___y_487_);
v___x_489_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_489_, 0, v___y_487_);
lean_ctor_set(v___x_489_, 1, v___x_488_);
v___x_490_ = 0;
v___x_491_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_491_, 0, v___x_489_);
lean_ctor_set_uint8(v___x_491_, sizeof(void*)*1, v___x_490_);
v___x_492_ = l_Repr_addAppParen(v___x_491_, v_prec_471_);
return v___x_492_;
}
v___jp_493_:
{
lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_495_ = ((lean_object*)(l_Lake_instReprLogLevel_repr___closed__7));
lean_inc(v___y_494_);
v___x_496_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_496_, 0, v___y_494_);
lean_ctor_set(v___x_496_, 1, v___x_495_);
v___x_497_ = 0;
v___x_498_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_498_, 0, v___x_496_);
lean_ctor_set_uint8(v___x_498_, sizeof(void*)*1, v___x_497_);
v___x_499_ = l_Repr_addAppParen(v___x_498_, v_prec_471_);
return v___x_499_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprLogLevel_repr___boxed(lean_object* v_x_516_, lean_object* v_prec_517_){
_start:
{
uint8_t v_x_221__boxed_518_; lean_object* v_res_519_; 
v_x_221__boxed_518_ = lean_unbox(v_x_516_);
v_res_519_ = l_Lake_instReprLogLevel_repr(v_x_221__boxed_518_, v_prec_517_);
lean_dec(v_prec_517_);
return v_res_519_;
}
}
LEAN_EXPORT uint8_t l_Lake_LogLevel_ofNat(lean_object* v_n_522_){
_start:
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_unsigned_to_nat(1u);
v___x_524_ = lean_nat_dec_le(v_n_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = lean_unsigned_to_nat(2u);
v___x_526_ = lean_nat_dec_le(v_n_522_, v___x_525_);
if (v___x_526_ == 0)
{
uint8_t v___x_527_; 
v___x_527_ = 3;
return v___x_527_;
}
else
{
uint8_t v___x_528_; 
v___x_528_ = 2;
return v___x_528_;
}
}
else
{
lean_object* v___x_529_; uint8_t v___x_530_; 
v___x_529_ = lean_unsigned_to_nat(0u);
v___x_530_ = lean_nat_dec_le(v_n_522_, v___x_529_);
if (v___x_530_ == 0)
{
uint8_t v___x_531_; 
v___x_531_ = 1;
return v___x_531_;
}
else
{
uint8_t v___x_532_; 
v___x_532_ = 0;
return v___x_532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofNat___boxed(lean_object* v_n_533_){
_start:
{
uint8_t v_res_534_; lean_object* v_r_535_; 
v_res_534_ = l_Lake_LogLevel_ofNat(v_n_533_);
lean_dec(v_n_533_);
v_r_535_ = lean_box(v_res_534_);
return v_r_535_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqLogLevel(uint8_t v_x_536_, uint8_t v_y_537_){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v___x_538_ = lean_box(v_x_536_);
v___x_539_ = lean_obj_tag_nat(v___x_538_);
lean_dec(v___x_538_);
v___x_540_ = lean_box(v_y_537_);
v___x_541_ = lean_obj_tag_nat(v___x_540_);
lean_dec(v___x_540_);
v___x_542_ = lean_nat_dec_eq(v___x_539_, v___x_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqLogLevel___boxed(lean_object* v_x_543_, lean_object* v_y_544_){
_start:
{
uint8_t v_x_23__boxed_545_; uint8_t v_y_24__boxed_546_; uint8_t v_res_547_; lean_object* v_r_548_; 
v_x_23__boxed_545_ = lean_unbox(v_x_543_);
v_y_24__boxed_546_ = lean_unbox(v_y_544_);
v_res_547_ = l_Lake_instDecidableEqLogLevel(v_x_23__boxed_545_, v_y_24__boxed_546_);
v_r_548_ = lean_box(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT uint8_t l_Lake_instOrdLogLevel_ord(uint8_t v_x_549_, uint8_t v_y_550_){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_551_ = lean_box(v_x_549_);
v___x_552_ = lean_obj_tag_nat(v___x_551_);
lean_dec(v___x_551_);
v___x_553_ = lean_box(v_y_550_);
v___x_554_ = lean_obj_tag_nat(v___x_553_);
lean_dec(v___x_553_);
v___x_555_ = lean_nat_dec_lt(v___x_552_, v___x_554_);
if (v___x_555_ == 0)
{
uint8_t v___x_556_; 
v___x_556_ = lean_nat_dec_eq(v___x_552_, v___x_554_);
if (v___x_556_ == 0)
{
uint8_t v___x_557_; 
v___x_557_ = 2;
return v___x_557_;
}
else
{
uint8_t v___x_558_; 
v___x_558_ = 1;
return v___x_558_;
}
}
else
{
uint8_t v___x_559_; 
v___x_559_ = 0;
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instOrdLogLevel_ord___boxed(lean_object* v_x_560_, lean_object* v_y_561_){
_start:
{
uint8_t v_x_33__boxed_562_; uint8_t v_y_34__boxed_563_; uint8_t v_res_564_; lean_object* v_r_565_; 
v_x_33__boxed_562_ = lean_unbox(v_x_560_);
v_y_34__boxed_563_ = lean_unbox(v_y_561_);
v_res_564_ = l_Lake_instOrdLogLevel_ord(v_x_33__boxed_562_, v_y_34__boxed_563_);
v_r_565_ = lean_box(v_res_564_);
return v_r_565_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonLogLevel_toJson(uint8_t v_x_580_){
_start:
{
switch(v_x_580_)
{
case 0:
{
lean_object* v___x_581_; 
v___x_581_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__1));
return v___x_581_;
}
case 1:
{
lean_object* v___x_582_; 
v___x_582_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__3));
return v___x_582_;
}
case 2:
{
lean_object* v___x_583_; 
v___x_583_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__5));
return v___x_583_;
}
case 3:
{
lean_object* v___x_584_; 
v___x_584_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__7));
return v___x_584_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonLogLevel_toJson___boxed(lean_object* v_x_585_){
_start:
{
uint8_t v_x_88__boxed_586_; lean_object* v_res_587_; 
v_x_88__boxed_586_ = lean_unbox(v_x_585_);
v_res_587_ = l_Lake_instToJsonLogLevel_toJson(v_x_88__boxed_586_);
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLogLevel_fromJson(lean_object* v_json_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_Json_getTag_x3f(v_json_608_);
if (!lean_is_scalar(v___x_609_))
{
lean_object* v_val_611_; lean_object* v___x_612_; uint8_t v___x_613_; 
v_val_611_ = lean_ctor_get(v___x_609_, 0);
lean_inc(v_val_611_);
lean_dec_ref_known(v___x_609_, 1);
v___x_612_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__6));
v___x_613_ = lean_string_dec_eq(v_val_611_, v___x_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__0));
v___x_615_ = lean_string_dec_eq(v_val_611_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__2));
v___x_617_ = lean_string_dec_eq(v_val_611_, v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; uint8_t v___x_619_; 
v___x_618_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__4));
v___x_619_ = lean_string_dec_eq(v_val_611_, v___x_618_);
lean_dec(v_val_611_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; 
v___x_620_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_620_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_620_);
lean_dec_ref(v___x_620_);
return _res;
}
else
{
lean_object* v___x_621_; 
v___x_621_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_621_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_621_);
lean_dec_ref(v___x_621_);
return _res;
}
}
else
{
lean_object* v___x_622_; 
lean_dec(v_val_611_);
v___x_622_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_622_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_622_);
lean_dec_ref(v___x_622_);
return _res;
}
}
else
{
lean_object* v___x_623_; 
lean_dec(v_val_611_);
v___x_623_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_623_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_623_);
lean_dec_ref(v___x_623_);
return _res;
}
}
else
{
lean_object* v___x_624_; 
lean_dec(v_val_611_);
v___x_624_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_624_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_624_);
lean_dec_ref(v___x_624_);
return _res;
}
}
else
{
lean_object* v___x_610_; 
v___x_610_ = ((lean_object*)(l_Lake_instFromJsonLogLevel_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_610_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_610_);
lean_dec_ref(v___x_610_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instFromJsonLogLevel_fromJson___boxed(lean_object* v_json_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lake_instFromJsonLogLevel_fromJson(v_json_625_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
return v_res_626_;
}
}
static lean_object* _init_l_Lake_instLTLogLevel(void){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = lean_box(0);
return v___x_629_;
}
}
static lean_object* _init_l_Lake_instLELogLevel(void){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = lean_box(0);
return v___x_630_;
}
}
LEAN_EXPORT uint8_t l_Lake_instMinLogLevel___lam__0(uint8_t v_x_631_, uint8_t v_y_632_){
_start:
{
uint8_t v___x_633_; 
v___x_633_ = l_Lake_instOrdLogLevel_ord(v_x_631_, v_y_632_);
if (v___x_633_ == 2)
{
return v_y_632_;
}
else
{
return v_x_631_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMinLogLevel___lam__0___boxed(lean_object* v_x_634_, lean_object* v_y_635_){
_start:
{
uint8_t v_x_boxed_636_; uint8_t v_y_boxed_637_; uint8_t v_res_638_; lean_object* v_r_639_; 
v_x_boxed_636_ = lean_unbox(v_x_634_);
v_y_boxed_637_ = lean_unbox(v_y_635_);
v_res_638_ = l_Lake_instMinLogLevel___lam__0(v_x_boxed_636_, v_y_boxed_637_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT uint8_t l_Lake_instMaxLogLevel___lam__0(uint8_t v_x_642_, uint8_t v_y_643_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = l_Lake_instOrdLogLevel_ord(v_x_642_, v_y_643_);
if (v___x_644_ == 2)
{
return v_x_642_;
}
else
{
return v_y_643_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMaxLogLevel___lam__0___boxed(lean_object* v_x_645_, lean_object* v_y_646_){
_start:
{
uint8_t v_x_boxed_647_; uint8_t v_y_boxed_648_; uint8_t v_res_649_; lean_object* v_r_650_; 
v_x_boxed_647_ = lean_unbox(v_x_645_);
v_y_boxed_648_ = lean_unbox(v_y_646_);
v_res_649_ = l_Lake_instMaxLogLevel___lam__0(v_x_boxed_647_, v_y_boxed_648_);
v_r_650_ = lean_box(v_res_649_);
return v_r_650_;
}
}
LEAN_EXPORT uint32_t l_Lake_LogLevel_icon(uint8_t v_x_653_){
_start:
{
switch(v_x_653_)
{
case 2:
{
uint32_t v___x_654_; 
v___x_654_ = 9888;
return v___x_654_;
}
case 3:
{
uint32_t v___x_655_; 
v___x_655_ = 10006;
return v___x_655_;
}
default: 
{
uint32_t v___x_656_; 
v___x_656_ = 8505;
return v___x_656_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_icon___boxed(lean_object* v_x_657_){
_start:
{
uint8_t v_x_35__boxed_658_; uint32_t v_res_659_; lean_object* v_r_660_; 
v_x_35__boxed_658_ = lean_unbox(v_x_657_);
v_res_659_ = l_Lake_LogLevel_icon(v_x_35__boxed_658_);
v_r_660_ = lean_box_uint32(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ansiColor(uint8_t v_x_664_){
_start:
{
switch(v_x_664_)
{
case 2:
{
lean_object* v___x_665_; 
v___x_665_ = ((lean_object*)(l_Lake_LogLevel_ansiColor___closed__0));
return v___x_665_;
}
case 3:
{
lean_object* v___x_666_; 
v___x_666_ = ((lean_object*)(l_Lake_LogLevel_ansiColor___closed__1));
return v___x_666_;
}
default: 
{
lean_object* v___x_667_; 
v___x_667_ = ((lean_object*)(l_Lake_LogLevel_ansiColor___closed__2));
return v___x_667_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ansiColor___boxed(lean_object* v_x_668_){
_start:
{
uint8_t v_x_36__boxed_669_; lean_object* v_res_670_; 
v_x_36__boxed_669_ = lean_unbox(v_x_668_);
v_res_670_ = l_Lake_LogLevel_ansiColor(v_x_36__boxed_669_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00Lake_LogLevel_ofString_x3f_spec__0(lean_object* v_s_671_, lean_object* v_p_672_){
_start:
{
lean_object* v___y_674_; lean_object* v___y_675_; uint32_t v___y_679_; lean_object* v___x_691_; uint8_t v_decide_692_; 
v___x_691_ = lean_string_utf8_byte_size(v_s_671_);
v_decide_692_ = lean_nat_dec_eq(v_p_672_, v___x_691_);
if (v_decide_692_ == 0)
{
uint32_t v___x_693_; uint32_t v___x_694_; uint8_t v___x_695_; 
v___x_693_ = lean_string_utf8_get_fast(v_s_671_, v_p_672_);
v___x_694_ = 65;
v___x_695_ = lean_uint32_dec_le(v___x_694_, v___x_693_);
if (v___x_695_ == 0)
{
v___y_679_ = v___x_693_;
goto v___jp_678_;
}
else
{
uint32_t v___x_696_; uint8_t v___x_697_; 
v___x_696_ = 90;
v___x_697_ = lean_uint32_dec_le(v___x_693_, v___x_696_);
if (v___x_697_ == 0)
{
v___y_679_ = v___x_693_;
goto v___jp_678_;
}
else
{
uint32_t v___x_698_; uint32_t v___x_699_; 
v___x_698_ = 32;
v___x_699_ = lean_uint32_add(v___x_693_, v___x_698_);
v___y_679_ = v___x_699_;
goto v___jp_678_;
}
}
}
else
{
lean_dec(v_p_672_);
return v_s_671_;
}
v___jp_673_:
{
lean_object* v___x_676_; 
v___x_676_ = lean_nat_add(v_p_672_, v___y_675_);
lean_dec(v_p_672_);
v_s_671_ = v___y_674_;
v_p_672_ = v___x_676_;
goto _start;
}
v___jp_678_:
{
lean_object* v___x_680_; uint32_t v___x_681_; uint8_t v___x_682_; 
lean_inc(v_p_672_);
v___x_680_ = lean_string_utf8_set(v_s_671_, v_p_672_, v___y_679_);
v___x_681_ = 127;
v___x_682_ = lean_uint32_dec_le(v___y_679_, v___x_681_);
if (v___x_682_ == 0)
{
uint32_t v___x_683_; uint8_t v___x_684_; 
v___x_683_ = 2047;
v___x_684_ = lean_uint32_dec_le(v___y_679_, v___x_683_);
if (v___x_684_ == 0)
{
uint32_t v___x_685_; uint8_t v___x_686_; 
v___x_685_ = 65535;
v___x_686_ = lean_uint32_dec_le(v___y_679_, v___x_685_);
if (v___x_686_ == 0)
{
lean_object* v___x_687_; 
v___x_687_ = lean_unsigned_to_nat(4u);
v___y_674_ = v___x_680_;
v___y_675_ = v___x_687_;
goto v___jp_673_;
}
else
{
lean_object* v___x_688_; 
v___x_688_ = lean_unsigned_to_nat(3u);
v___y_674_ = v___x_680_;
v___y_675_ = v___x_688_;
goto v___jp_673_;
}
}
else
{
lean_object* v___x_689_; 
v___x_689_ = lean_unsigned_to_nat(2u);
v___y_674_ = v___x_680_;
v___y_675_ = v___x_689_;
goto v___jp_673_;
}
}
else
{
lean_object* v___x_690_; 
v___x_690_ = lean_unsigned_to_nat(1u);
v___y_674_ = v___x_680_;
v___y_675_ = v___x_690_;
goto v___jp_673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofString_x3f(lean_object* v_s_714_){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_719_ = lean_unsigned_to_nat(0u);
v___x_720_ = l_String_mapAux___at___00Lake_LogLevel_ofString_x3f_spec__0(v_s_714_, v___x_719_);
v___x_721_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__0));
v___x_722_ = lean_string_dec_eq(v___x_720_, v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__2));
v___x_724_ = lean_string_dec_eq(v___x_720_, v___x_723_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_725_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__2));
v___x_726_ = lean_string_dec_eq(v___x_720_, v___x_725_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_727_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__3));
v___x_728_ = lean_string_dec_eq(v___x_720_, v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_729_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__4));
v___x_730_ = lean_string_dec_eq(v___x_720_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__6));
v___x_732_ = lean_string_dec_eq(v___x_720_, v___x_731_);
lean_dec_ref(v___x_720_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; 
v___x_733_ = lean_box(0);
return v___x_733_;
}
else
{
lean_object* v___x_734_; 
v___x_734_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__4));
return v___x_734_;
}
}
else
{
lean_dec_ref(v___x_720_);
goto v___jp_717_;
}
}
else
{
lean_dec_ref(v___x_720_);
goto v___jp_717_;
}
}
else
{
lean_dec_ref(v___x_720_);
goto v___jp_715_;
}
}
else
{
lean_dec_ref(v___x_720_);
goto v___jp_715_;
}
}
else
{
lean_object* v___x_735_; 
lean_dec_ref(v___x_720_);
v___x_735_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__5));
return v___x_735_;
}
v___jp_715_:
{
lean_object* v___x_716_; 
v___x_716_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__0));
return v___x_716_;
}
v___jp_717_:
{
lean_object* v___x_718_; 
v___x_718_ = ((lean_object*)(l_Lake_LogLevel_ofString_x3f___closed__1));
return v___x_718_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_toString(uint8_t v_x_736_){
_start:
{
switch(v_x_736_)
{
case 0:
{
lean_object* v___x_737_; 
v___x_737_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__0));
return v___x_737_;
}
case 1:
{
lean_object* v___x_738_; 
v___x_738_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__2));
return v___x_738_;
}
case 2:
{
lean_object* v___x_739_; 
v___x_739_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__4));
return v___x_739_;
}
case 3:
{
lean_object* v___x_740_; 
v___x_740_ = ((lean_object*)(l_Lake_instToJsonLogLevel_toJson___closed__6));
return v___x_740_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_toString___boxed(lean_object* v_x_741_){
_start:
{
uint8_t v_x_36__boxed_742_; lean_object* v_res_743_; 
v_x_36__boxed_742_ = lean_unbox(v_x_741_);
v_res_743_ = l_Lake_LogLevel_toString(v_x_36__boxed_742_);
return v_res_743_;
}
}
LEAN_EXPORT uint8_t l_Lake_LogLevel_ofMessageSeverity(uint8_t v_x_746_){
_start:
{
switch(v_x_746_)
{
case 0:
{
uint8_t v___x_747_; 
v___x_747_ = 1;
return v___x_747_;
}
case 1:
{
uint8_t v___x_748_; 
v___x_748_ = 2;
return v___x_748_;
}
case 2:
{
uint8_t v___x_749_; 
v___x_749_ = 3;
return v___x_749_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_ofMessageSeverity___boxed(lean_object* v_x_750_){
_start:
{
uint8_t v_x_25__boxed_751_; uint8_t v_res_752_; lean_object* v_r_753_; 
v_x_25__boxed_751_ = lean_unbox(v_x_750_);
v_res_752_ = l_Lake_LogLevel_ofMessageSeverity(v_x_25__boxed_751_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT uint8_t l_Lake_LogLevel_toMessageSeverity(uint8_t v_x_754_){
_start:
{
switch(v_x_754_)
{
case 2:
{
uint8_t v___x_755_; 
v___x_755_ = 1;
return v___x_755_;
}
case 3:
{
uint8_t v___x_756_; 
v___x_756_ = 2;
return v___x_756_;
}
default: 
{
uint8_t v___x_757_; 
v___x_757_ = 0;
return v___x_757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogLevel_toMessageSeverity___boxed(lean_object* v_x_758_){
_start:
{
uint8_t v_x_30__boxed_759_; uint8_t v_res_760_; lean_object* v_r_761_; 
v_x_30__boxed_759_ = lean_unbox(v_x_758_);
v_res_760_ = l_Lake_LogLevel_toMessageSeverity(v_x_30__boxed_759_);
v_r_761_ = lean_box(v_res_760_);
return v_r_761_;
}
}
LEAN_EXPORT uint8_t l_Lake_Verbosity_minLogLv(uint8_t v_x_762_){
_start:
{
switch(v_x_762_)
{
case 0:
{
uint8_t v___x_763_; 
v___x_763_ = 2;
return v___x_763_;
}
case 1:
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
case 2:
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_Verbosity_minLogLv___boxed(lean_object* v_x_766_){
_start:
{
uint8_t v_x_25__boxed_767_; uint8_t v_res_768_; lean_object* v_r_769_; 
v_x_25__boxed_767_ = lean_unbox(v_x_766_);
v_res_768_ = l_Lake_Verbosity_minLogLv(v_x_25__boxed_767_);
v_r_769_ = lean_box(v_res_768_);
return v_r_769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lake_instToJsonLogEntry_toJson_spec__0(lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
if (!lean_is_scalar(v_a_776_))
{
lean_object* v_head_779_; lean_object* v_tail_780_; lean_object* v___x_781_; 
v_head_779_ = lean_ctor_get(v_a_776_, 0);
lean_inc(v_head_779_);
v_tail_780_ = lean_ctor_get(v_a_776_, 1);
lean_inc(v_tail_780_);
lean_dec_ref_known(v_a_776_, 2);
v___x_781_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_777_, v_head_779_);
v_a_776_ = v_tail_780_;
v_a_777_ = v___x_781_;
goto _start;
}
else
{
lean_object* v___x_778_; 
v___x_778_ = lean_array_to_list(v_a_777_);
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonLogEntry_toJson(lean_object* v_x_787_){
_start:
{
uint8_t v_level_788_; lean_object* v_message_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v_level_788_ = lean_ctor_get_uint8(v_x_787_, sizeof(void*)*1);
v_message_789_ = lean_ctor_get(v_x_787_, 0);
v___x_790_ = ((lean_object*)(l_Lake_instToJsonLogEntry_toJson___closed__0));
v___x_791_ = l_Lake_instToJsonLogLevel_toJson(v_level_788_);
v___x_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_792_, 0, v___x_790_);
lean_ctor_set(v___x_792_, 1, v___x_791_);
v___x_793_ = lean_box(0);
v___x_794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_792_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
v___x_795_ = ((lean_object*)(l_Lake_instToJsonLogEntry_toJson___closed__1));
lean_inc_ref(v_message_789_);
v___x_796_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_796_, 0, v_message_789_);
v___x_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_797_, 0, v___x_795_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
v___x_798_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
lean_ctor_set(v___x_798_, 1, v___x_793_);
v___x_799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
lean_ctor_set(v___x_799_, 1, v___x_793_);
v___x_800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_794_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
v___x_801_ = ((lean_object*)(l_Lake_instToJsonLogEntry_toJson___closed__2));
v___x_802_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lake_instToJsonLogEntry_toJson_spec__0(v___x_800_, v___x_801_);
v___x_803_ = l_Lean_Json_mkObj(v___x_802_);
lean_dec(v___x_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonLogEntry_toJson___boxed(lean_object* v_x_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_Lake_instToJsonLogEntry_toJson(v_x_804_);
lean_dec_ref(v_x_804_);
return v_res_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0(lean_object* v_j_808_, lean_object* v_k_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = l_Lean_Json_getObjValD(v_j_808_, v_k_809_);
return l_Lake_instFromJsonLogLevel_fromJson(v___x_810_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0___boxed(lean_object* v_j_813_, lean_object* v_k_814_){
_start:
{
lean_object* v_res_815_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0(v_j_813_, v_k_814_);
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
lean_dec_ref(v_k_814_);
lean_dec(v_j_813_);
return v_res_815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1(lean_object* v_j_816_, lean_object* v_k_817_){
_start:
{
lean_object* v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v___x_818_ = l_Lean_Json_getObjValD(v_j_816_, v_k_817_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_818_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
lean_dec(v___x_818_);
struct lean_results_1 _res = {v___y_819_, v___y_820_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1___boxed(lean_object* v_j_821_, lean_object* v_k_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1(v_j_821_, v_k_822_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec_ref(v_k_822_);
lean_dec(v_j_821_);
return v_res_823_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__3(void){
_start:
{
uint8_t v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = 1;
v___x_830_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__2));
v___x_831_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_830_, v___x_829_);
return v___x_831_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__5(void){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_833_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__4));
v___x_834_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__3, &l_Lake_instFromJsonLogEntry_fromJson___closed__3_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__3);
v___x_835_ = lean_string_append(v___x_834_, v___x_833_);
return v___x_835_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__7(void){
_start:
{
uint8_t v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = 1;
v___x_839_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__6));
v___x_840_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_839_, v___x_838_);
return v___x_840_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__8(void){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_841_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__7, &l_Lake_instFromJsonLogEntry_fromJson___closed__7_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__7);
v___x_842_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__5, &l_Lake_instFromJsonLogEntry_fromJson___closed__5_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__5);
v___x_843_ = lean_string_append(v___x_842_, v___x_841_);
return v___x_843_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__10(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_845_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__9));
v___x_846_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__8, &l_Lake_instFromJsonLogEntry_fromJson___closed__8_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__8);
v___x_847_ = lean_string_append(v___x_846_, v___x_845_);
return v___x_847_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__12(void){
_start:
{
uint8_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_850_ = 1;
v___x_851_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__11));
v___x_852_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_851_, v___x_850_);
return v___x_852_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__13(void){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_853_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__12, &l_Lake_instFromJsonLogEntry_fromJson___closed__12_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__12);
v___x_854_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__5, &l_Lake_instFromJsonLogEntry_fromJson___closed__5_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__5);
v___x_855_ = lean_string_append(v___x_854_, v___x_853_);
return v___x_855_;
}
}
static lean_object* _init_l_Lake_instFromJsonLogEntry_fromJson___closed__14(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_856_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__9));
v___x_857_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__13, &l_Lake_instFromJsonLogEntry_fromJson___closed__13_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__13);
v___x_858_ = lean_string_append(v___x_857_, v___x_856_);
return v___x_858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLogEntry_fromJson(lean_object* v_json_859_){
_start:
{
lean_object* v___x_860_; lean_object* v___y_861_; uint8_t v___y_862_; 
v___x_860_ = ((lean_object*)(l_Lake_instToJsonLogEntry_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__0(v_json_859_, v___x_860_);
v___y_861_ = _res.v0;
v___y_862_ = _res.v1;
}
if (v___y_862_ == 0)
{
lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v_tag_865_; 
v___x_863_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__10, &l_Lake_instFromJsonLogEntry_fromJson___closed__10_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__10);
v___x_864_ = lean_string_append(v___x_863_, v___y_861_);
lean_dec(v___y_861_);
v_tag_865_ = 0;
struct lean_results_1 _res = {v___x_864_, v_tag_865_};
return _res;
}
else
{
lean_object* v___x_866_; lean_object* v___y_867_; uint8_t v___y_868_; 
v___x_866_ = ((lean_object*)(l_Lake_instToJsonLogEntry_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lake_instFromJsonLogEntry_fromJson_spec__1(v_json_859_, v___x_866_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v_tag_871_; 
lean_dec(v___y_861_);
v___x_869_ = lean_obj_once(&l_Lake_instFromJsonLogEntry_fromJson___closed__14, &l_Lake_instFromJsonLogEntry_fromJson___closed__14_once, _init_l_Lake_instFromJsonLogEntry_fromJson___closed__14);
v___x_870_ = lean_string_append(v___x_869_, v___y_867_);
lean_dec(v___y_867_);
v_tag_871_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_871_};
return _res;
}
else
{
lean_object* v___x_872_; uint8_t v___x_873_; uint8_t v_tag_874_; 
v___x_872_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_872_, 0, v___y_867_);
v___x_873_ = lean_unbox(v___y_861_);
lean_dec(v___y_861_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*1, v___x_873_);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___x_872_, v_tag_874_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instFromJsonLogEntry_fromJson___boxed(lean_object* v_json_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_Lake_instFromJsonLogEntry_fromJson(v_json_875_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v_json_875_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_toString(lean_object* v_self_881_, uint8_t v_useAnsi_882_){
_start:
{
if (v_useAnsi_882_ == 0)
{
uint8_t v_level_883_; lean_object* v_message_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v_level_883_ = lean_ctor_get_uint8(v_self_881_, sizeof(void*)*1);
v_message_884_ = lean_ctor_get(v_self_881_, 0);
v___x_885_ = l_Lake_LogLevel_toString(v_level_883_);
v___x_886_ = ((lean_object*)(l_Lake_instFromJsonLogEntry_fromJson___closed__9));
v___x_887_ = lean_string_append(v___x_885_, v___x_886_);
v___x_888_ = lean_string_append(v___x_887_, v_message_884_);
return v___x_888_;
}
else
{
uint8_t v_level_889_; lean_object* v_message_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v_pre_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v_level_889_ = lean_ctor_get_uint8(v_self_881_, sizeof(void*)*1);
v_message_890_ = lean_ctor_get(v_self_881_, 0);
v___x_891_ = l_Lake_LogLevel_ansiColor(v_level_889_);
v___x_892_ = l_Lake_LogLevel_toString(v_level_889_);
v___x_893_ = ((lean_object*)(l_Lake_LogEntry_toString___closed__0));
v___x_894_ = lean_string_append(v___x_892_, v___x_893_);
v_pre_895_ = l_Lake_Ansi_chalk(v___x_891_, v___x_894_);
lean_dec_ref(v___x_894_);
lean_dec_ref(v___x_891_);
v___x_896_ = ((lean_object*)(l_Lake_LogEntry_toString___closed__1));
v___x_897_ = lean_string_append(v_pre_895_, v___x_896_);
v___x_898_ = lean_string_append(v___x_897_, v_message_890_);
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_toString___boxed(lean_object* v_self_899_, lean_object* v_useAnsi_900_){
_start:
{
uint8_t v_useAnsi_boxed_901_; lean_object* v_res_902_; 
v_useAnsi_boxed_901_ = lean_unbox(v_useAnsi_900_);
v_res_902_ = l_Lake_LogEntry_toString(v_self_899_, v_useAnsi_boxed_901_);
lean_dec_ref(v_self_899_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToStringLogEntry___lam__0(lean_object* v_self_903_){
_start:
{
uint8_t v___x_904_; lean_object* v___x_905_; 
v___x_904_ = 0;
v___x_905_ = l_Lake_LogEntry_toString(v_self_903_, v___x_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToStringLogEntry___lam__0___boxed(lean_object* v_self_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lake_instToStringLogEntry___lam__0(v_self_906_);
lean_dec_ref(v_self_906_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_trace(lean_object* v_message_910_){
_start:
{
uint8_t v___x_911_; lean_object* v___x_912_; 
v___x_911_ = 0;
v___x_912_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_912_, 0, v_message_910_);
lean_ctor_set_uint8(v___x_912_, sizeof(void*)*1, v___x_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_info(lean_object* v_message_913_){
_start:
{
uint8_t v___x_914_; lean_object* v___x_915_; 
v___x_914_ = 1;
v___x_915_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_915_, 0, v_message_913_);
lean_ctor_set_uint8(v___x_915_, sizeof(void*)*1, v___x_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_warning(lean_object* v_message_916_){
_start:
{
uint8_t v___x_917_; lean_object* v___x_918_; 
v___x_917_ = 2;
v___x_918_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_918_, 0, v_message_916_);
lean_ctor_set_uint8(v___x_918_, sizeof(void*)*1, v___x_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_error(lean_object* v_message_919_){
_start:
{
uint8_t v___x_920_; lean_object* v___x_921_; 
v___x_920_ = 3;
v___x_921_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_921_, 0, v_message_919_);
lean_ctor_set_uint8(v___x_921_, sizeof(void*)*1, v___x_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofSerialMessage(lean_object* v_msg_923_){
_start:
{
lean_object* v_toBaseMessage_924_; lean_object* v_fileName_925_; lean_object* v_pos_926_; uint8_t v_severity_927_; lean_object* v_caption_928_; lean_object* v_data_929_; lean_object* v___y_931_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v_startInclusive_940_; lean_object* v_endExclusive_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v_toBaseMessage_924_ = lean_ctor_get(v_msg_923_, 0);
lean_inc_ref(v_toBaseMessage_924_);
lean_dec_ref(v_msg_923_);
v_fileName_925_ = lean_ctor_get(v_toBaseMessage_924_, 0);
lean_inc_ref(v_fileName_925_);
v_pos_926_ = lean_ctor_get(v_toBaseMessage_924_, 1);
lean_inc_ref(v_pos_926_);
v_severity_927_ = lean_ctor_get_uint8(v_toBaseMessage_924_, sizeof(void*)*5 + 1);
v_caption_928_ = lean_ctor_get(v_toBaseMessage_924_, 3);
lean_inc_ref(v_caption_928_);
v_data_929_ = lean_ctor_get(v_toBaseMessage_924_, 4);
lean_inc(v_data_929_);
lean_dec_ref(v_toBaseMessage_924_);
v___x_936_ = lean_unsigned_to_nat(0u);
v___x_937_ = lean_string_utf8_byte_size(v_caption_928_);
v___x_938_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_938_, 0, v_caption_928_);
lean_ctor_set(v___x_938_, 1, v___x_936_);
lean_ctor_set(v___x_938_, 2, v___x_937_);
v___x_939_ = l_String_Slice_trimAscii(v___x_938_);
v_startInclusive_940_ = lean_ctor_get(v___x_939_, 1);
v_endExclusive_941_ = lean_ctor_get(v___x_939_, 2);
v___x_942_ = lean_nat_sub(v_endExclusive_941_, v_startInclusive_940_);
v___x_943_ = lean_nat_dec_eq(v___x_942_, v___x_936_);
lean_dec(v___x_942_);
if (v___x_943_ == 0)
{
lean_object* v___x_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_957_; 
v___x_944_ = l_String_Slice_toString(v___x_939_);
v_isSharedCheck_957_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_957_ == 0)
{
lean_object* v_unused_958_; lean_object* v_unused_959_; lean_object* v_unused_960_; 
v_unused_958_ = lean_ctor_get(v___x_939_, 2);
lean_dec(v_unused_958_);
v_unused_959_ = lean_ctor_get(v___x_939_, 1);
lean_dec(v_unused_959_);
v_unused_960_ = lean_ctor_get(v___x_939_, 0);
lean_dec(v_unused_960_);
v___x_946_ = v___x_939_;
v_isShared_947_ = v_isSharedCheck_957_;
goto v_resetjp_945_;
}
else
{
lean_dec(v___x_939_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_957_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
v___x_948_ = ((lean_object*)(l_Lake_LogEntry_ofSerialMessage___closed__0));
v___x_949_ = lean_string_append(v___x_944_, v___x_948_);
v___x_950_ = lean_string_utf8_byte_size(v_data_929_);
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 2, v___x_950_);
lean_ctor_set(v___x_946_, 1, v___x_936_);
lean_ctor_set(v___x_946_, 0, v_data_929_);
v___x_952_ = v___x_946_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v_data_929_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v___x_950_);
v___x_952_ = v_reuseFailAlloc_956_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_953_ = l_String_Slice_trimAscii(v___x_952_);
v___x_954_ = l_String_Slice_toString(v___x_953_);
lean_dec_ref(v___x_953_);
v___x_955_ = lean_string_append(v___x_949_, v___x_954_);
lean_dec_ref(v___x_954_);
v___y_931_ = v___x_955_;
goto v___jp_930_;
}
}
}
else
{
lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_973_; 
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_973_ == 0)
{
lean_object* v_unused_974_; lean_object* v_unused_975_; lean_object* v_unused_976_; 
v_unused_974_ = lean_ctor_get(v___x_939_, 2);
lean_dec(v_unused_974_);
v_unused_975_ = lean_ctor_get(v___x_939_, 1);
lean_dec(v_unused_975_);
v_unused_976_ = lean_ctor_get(v___x_939_, 0);
lean_dec(v_unused_976_);
v___x_962_ = v___x_939_;
v_isShared_963_ = v_isSharedCheck_973_;
goto v_resetjp_961_;
}
else
{
lean_dec(v___x_939_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_973_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_964_ = lean_string_utf8_byte_size(v_data_929_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 2, v___x_964_);
lean_ctor_set(v___x_962_, 1, v___x_936_);
lean_ctor_set(v___x_962_, 0, v_data_929_);
v___x_966_ = v___x_962_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_data_929_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_972_, 2, v___x_964_);
v___x_966_ = v_reuseFailAlloc_972_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; lean_object* v_str_968_; lean_object* v_startInclusive_969_; lean_object* v_endExclusive_970_; lean_object* v___x_971_; 
v___x_967_ = l_String_Slice_trimAscii(v___x_966_);
v_str_968_ = lean_ctor_get(v___x_967_, 0);
lean_inc_ref(v_str_968_);
v_startInclusive_969_ = lean_ctor_get(v___x_967_, 1);
lean_inc(v_startInclusive_969_);
v_endExclusive_970_ = lean_ctor_get(v___x_967_, 2);
lean_inc(v_endExclusive_970_);
lean_dec_ref(v___x_967_);
v___x_971_ = lean_string_utf8_extract_fast(v_str_968_, v_startInclusive_969_, v_endExclusive_970_);
lean_dec(v_endExclusive_970_);
lean_dec(v_startInclusive_969_);
lean_dec_ref(v_str_968_);
v___y_931_ = v___x_971_;
goto v___jp_930_;
}
}
}
v___jp_930_:
{
uint8_t v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_932_ = l_Lake_LogLevel_ofMessageSeverity(v_severity_927_);
v___x_933_ = lean_box(0);
v___x_934_ = l_Lean_mkErrorStringWithPos(v_fileName_925_, v_pos_926_, v___y_931_, v___x_933_, v___x_933_, v___x_933_);
lean_dec_ref(v___y_931_);
lean_dec_ref(v_pos_926_);
v___x_935_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_935_, 0, v___x_934_);
lean_ctor_set_uint8(v___x_935_, sizeof(void*)*1, v___x_932_);
return v___x_935_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofMessage(lean_object* v_msg_977_){
_start:
{
lean_object* v_fileName_979_; lean_object* v_pos_980_; uint8_t v_severity_981_; lean_object* v_caption_982_; lean_object* v_data_983_; lean_object* v___x_984_; lean_object* v___y_986_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v_startInclusive_995_; lean_object* v_endExclusive_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v_fileName_979_ = lean_ctor_get(v_msg_977_, 0);
lean_inc_ref(v_fileName_979_);
v_pos_980_ = lean_ctor_get(v_msg_977_, 1);
lean_inc_ref(v_pos_980_);
v_severity_981_ = lean_ctor_get_uint8(v_msg_977_, sizeof(void*)*5 + 1);
v_caption_982_ = lean_ctor_get(v_msg_977_, 3);
lean_inc_ref(v_caption_982_);
v_data_983_ = lean_ctor_get(v_msg_977_, 4);
lean_inc(v_data_983_);
lean_dec_ref(v_msg_977_);
v___x_984_ = l_Lean_MessageData_toString(v_data_983_);
v___x_991_ = lean_unsigned_to_nat(0u);
v___x_992_ = lean_string_utf8_byte_size(v_caption_982_);
v___x_993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_993_, 0, v_caption_982_);
lean_ctor_set(v___x_993_, 1, v___x_991_);
lean_ctor_set(v___x_993_, 2, v___x_992_);
v___x_994_ = l_String_Slice_trimAscii(v___x_993_);
v_startInclusive_995_ = lean_ctor_get(v___x_994_, 1);
v_endExclusive_996_ = lean_ctor_get(v___x_994_, 2);
v___x_997_ = lean_nat_sub(v_endExclusive_996_, v_startInclusive_995_);
v___x_998_ = lean_nat_dec_eq(v___x_997_, v___x_991_);
lean_dec(v___x_997_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1012_; 
v___x_999_ = l_String_Slice_toString(v___x_994_);
v_isSharedCheck_1012_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1012_ == 0)
{
lean_object* v_unused_1013_; lean_object* v_unused_1014_; lean_object* v_unused_1015_; 
v_unused_1013_ = lean_ctor_get(v___x_994_, 2);
lean_dec(v_unused_1013_);
v_unused_1014_ = lean_ctor_get(v___x_994_, 1);
lean_dec(v_unused_1014_);
v_unused_1015_ = lean_ctor_get(v___x_994_, 0);
lean_dec(v_unused_1015_);
v___x_1001_ = v___x_994_;
v_isShared_1002_ = v_isSharedCheck_1012_;
goto v_resetjp_1000_;
}
else
{
lean_dec(v___x_994_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1012_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1007_; 
v___x_1003_ = ((lean_object*)(l_Lake_LogEntry_ofSerialMessage___closed__0));
v___x_1004_ = lean_string_append(v___x_999_, v___x_1003_);
v___x_1005_ = lean_string_utf8_byte_size(v___x_984_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 2, v___x_1005_);
lean_ctor_set(v___x_1001_, 1, v___x_991_);
lean_ctor_set(v___x_1001_, 0, v___x_984_);
v___x_1007_ = v___x_1001_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = l_String_Slice_trimAscii(v___x_1007_);
v___x_1009_ = l_String_Slice_toString(v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = lean_string_append(v___x_1004_, v___x_1009_);
lean_dec_ref(v___x_1009_);
v___y_986_ = v___x_1010_;
goto v___jp_985_;
}
}
}
else
{
lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1028_; 
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1028_ == 0)
{
lean_object* v_unused_1029_; lean_object* v_unused_1030_; lean_object* v_unused_1031_; 
v_unused_1029_ = lean_ctor_get(v___x_994_, 2);
lean_dec(v_unused_1029_);
v_unused_1030_ = lean_ctor_get(v___x_994_, 1);
lean_dec(v_unused_1030_);
v_unused_1031_ = lean_ctor_get(v___x_994_, 0);
lean_dec(v_unused_1031_);
v___x_1017_ = v___x_994_;
v_isShared_1018_ = v_isSharedCheck_1028_;
goto v_resetjp_1016_;
}
else
{
lean_dec(v___x_994_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1028_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1019_ = lean_string_utf8_byte_size(v___x_984_);
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 2, v___x_1019_);
lean_ctor_set(v___x_1017_, 1, v___x_991_);
lean_ctor_set(v___x_1017_, 0, v___x_984_);
v___x_1021_ = v___x_1017_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_1027_, 2, v___x_1019_);
v___x_1021_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1022_; lean_object* v_str_1023_; lean_object* v_startInclusive_1024_; lean_object* v_endExclusive_1025_; lean_object* v___x_1026_; 
v___x_1022_ = l_String_Slice_trimAscii(v___x_1021_);
v_str_1023_ = lean_ctor_get(v___x_1022_, 0);
lean_inc_ref(v_str_1023_);
v_startInclusive_1024_ = lean_ctor_get(v___x_1022_, 1);
lean_inc(v_startInclusive_1024_);
v_endExclusive_1025_ = lean_ctor_get(v___x_1022_, 2);
lean_inc(v_endExclusive_1025_);
lean_dec_ref(v___x_1022_);
v___x_1026_ = lean_string_utf8_extract_fast(v_str_1023_, v_startInclusive_1024_, v_endExclusive_1025_);
lean_dec(v_endExclusive_1025_);
lean_dec(v_startInclusive_1024_);
lean_dec_ref(v_str_1023_);
v___y_986_ = v___x_1026_;
goto v___jp_985_;
}
}
}
v___jp_985_:
{
uint8_t v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_987_ = l_Lake_LogLevel_ofMessageSeverity(v_severity_981_);
v___x_988_ = lean_box(0);
v___x_989_ = l_Lean_mkErrorStringWithPos(v_fileName_979_, v_pos_980_, v___y_986_, v___x_988_, v___x_988_, v___x_988_);
lean_dec_ref(v___y_986_);
lean_dec_ref(v_pos_980_);
v___x_990_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_990_, 0, v___x_989_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*1, v___x_987_);
return v___x_990_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogEntry_ofMessage___boxed(lean_object* v_msg_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Lake_LogEntry_ofMessage(v_msg_1032_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Lake_logVerbose___redArg(lean_object* v_inst_1035_, lean_object* v_message_1036_){
_start:
{
uint8_t v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1037_ = 0;
v___x_1038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1038_, 0, v_message_1036_);
lean_ctor_set_uint8(v___x_1038_, sizeof(void*)*1, v___x_1037_);
v___x_1039_ = lean_apply_1(v_inst_1035_, v___x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lake_logVerbose(lean_object* v_m_1040_, lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_message_1043_){
_start:
{
uint8_t v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1044_ = 0;
v___x_1045_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1045_, 0, v_message_1043_);
lean_ctor_set_uint8(v___x_1045_, sizeof(void*)*1, v___x_1044_);
v___x_1046_ = lean_apply_1(v_inst_1042_, v___x_1045_);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l_Lake_logVerbose___boxed(lean_object* v_m_1047_, lean_object* v_inst_1048_, lean_object* v_inst_1049_, lean_object* v_message_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l_Lake_logVerbose(v_m_1047_, v_inst_1048_, v_inst_1049_, v_message_1050_);
lean_dec_ref(v_inst_1048_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l_Lake_logInfo___redArg(lean_object* v_inst_1052_, lean_object* v_message_1053_){
_start:
{
uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1054_ = 1;
v___x_1055_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1055_, 0, v_message_1053_);
lean_ctor_set_uint8(v___x_1055_, sizeof(void*)*1, v___x_1054_);
v___x_1056_ = lean_apply_1(v_inst_1052_, v___x_1055_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lake_logInfo(lean_object* v_m_1057_, lean_object* v_inst_1058_, lean_object* v_inst_1059_, lean_object* v_message_1060_){
_start:
{
uint8_t v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = 1;
v___x_1062_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1062_, 0, v_message_1060_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*1, v___x_1061_);
v___x_1063_ = lean_apply_1(v_inst_1059_, v___x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Lake_logInfo___boxed(lean_object* v_m_1064_, lean_object* v_inst_1065_, lean_object* v_inst_1066_, lean_object* v_message_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Lake_logInfo(v_m_1064_, v_inst_1065_, v_inst_1066_, v_message_1067_);
lean_dec_ref(v_inst_1065_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lake_logWarning___redArg(lean_object* v_inst_1069_, lean_object* v_message_1070_){
_start:
{
uint8_t v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1071_ = 2;
v___x_1072_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1072_, 0, v_message_1070_);
lean_ctor_set_uint8(v___x_1072_, sizeof(void*)*1, v___x_1071_);
v___x_1073_ = lean_apply_1(v_inst_1069_, v___x_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Lake_logWarning(lean_object* v_m_1074_, lean_object* v_inst_1075_, lean_object* v_message_1076_){
_start:
{
uint8_t v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1077_ = 2;
v___x_1078_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1078_, 0, v_message_1076_);
lean_ctor_set_uint8(v___x_1078_, sizeof(void*)*1, v___x_1077_);
v___x_1079_ = lean_apply_1(v_inst_1075_, v___x_1078_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Lake_logError___redArg(lean_object* v_inst_1080_, lean_object* v_message_1081_){
_start:
{
uint8_t v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = 3;
v___x_1083_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1083_, 0, v_message_1081_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*1, v___x_1082_);
v___x_1084_ = lean_apply_1(v_inst_1080_, v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Lake_logError(lean_object* v_m_1085_, lean_object* v_inst_1086_, lean_object* v_message_1087_){
_start:
{
uint8_t v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = 3;
v___x_1089_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1089_, 0, v_message_1087_);
lean_ctor_set_uint8(v___x_1089_, sizeof(void*)*1, v___x_1088_);
v___x_1090_ = lean_apply_1(v_inst_1086_, v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l_Lake_logSerialMessage___redArg(lean_object* v_msg_1091_, lean_object* v_inst_1092_, lean_object* v_inst_1093_){
_start:
{
lean_object* v_toBaseMessage_1094_; lean_object* v_toApplicative_1095_; uint8_t v_isSilent_1096_; 
v_toBaseMessage_1094_ = lean_ctor_get(v_msg_1091_, 0);
v_toApplicative_1095_ = lean_ctor_get(v_inst_1092_, 0);
lean_inc_ref(v_toApplicative_1095_);
lean_dec_ref(v_inst_1092_);
v_isSilent_1096_ = lean_ctor_get_uint8(v_toBaseMessage_1094_, sizeof(void*)*5 + 2);
if (v_isSilent_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec_ref(v_toApplicative_1095_);
v___x_1097_ = l_Lake_LogEntry_ofSerialMessage(v_msg_1091_);
v___x_1098_ = lean_apply_1(v_inst_1093_, v___x_1097_);
return v___x_1098_;
}
else
{
lean_object* v_toPure_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
lean_dec(v_inst_1093_);
lean_dec_ref(v_msg_1091_);
v_toPure_1099_ = lean_ctor_get(v_toApplicative_1095_, 1);
lean_inc(v_toPure_1099_);
lean_dec_ref(v_toApplicative_1095_);
v___x_1100_ = lean_box(0);
v___x_1101_ = lean_apply_2(v_toPure_1099_, lean_box(0), v___x_1100_);
return v___x_1101_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logSerialMessage(lean_object* v_m_1102_, lean_object* v_msg_1103_, lean_object* v_inst_1104_, lean_object* v_inst_1105_){
_start:
{
lean_object* v_toBaseMessage_1106_; lean_object* v_toApplicative_1107_; uint8_t v_isSilent_1108_; 
v_toBaseMessage_1106_ = lean_ctor_get(v_msg_1103_, 0);
v_toApplicative_1107_ = lean_ctor_get(v_inst_1104_, 0);
lean_inc_ref(v_toApplicative_1107_);
lean_dec_ref(v_inst_1104_);
v_isSilent_1108_ = lean_ctor_get_uint8(v_toBaseMessage_1106_, sizeof(void*)*5 + 2);
if (v_isSilent_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
lean_dec_ref(v_toApplicative_1107_);
v___x_1109_ = l_Lake_LogEntry_ofSerialMessage(v_msg_1103_);
v___x_1110_ = lean_apply_1(v_inst_1105_, v___x_1109_);
return v___x_1110_;
}
else
{
lean_object* v_toPure_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
lean_dec(v_inst_1105_);
lean_dec_ref(v_msg_1103_);
v_toPure_1111_ = lean_ctor_get(v_toApplicative_1107_, 1);
lean_inc(v_toPure_1111_);
lean_dec_ref(v_toApplicative_1107_);
v___x_1112_ = lean_box(0);
v___x_1113_ = lean_apply_2(v_toPure_1111_, lean_box(0), v___x_1112_);
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logMessage___redArg___lam__0(lean_object* v_inst_1114_, lean_object* v_____do__lift_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_apply_1(v_inst_1114_, v_____do__lift_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lake_logMessage___redArg(lean_object* v_msg_1117_, lean_object* v_inst_1118_, lean_object* v_inst_1119_, lean_object* v_inst_1120_){
_start:
{
uint8_t v_isSilent_1121_; 
v_isSilent_1121_ = lean_ctor_get_uint8(v_msg_1117_, sizeof(void*)*5 + 2);
if (v_isSilent_1121_ == 0)
{
lean_object* v_toBind_1122_; lean_object* v___f_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v_toBind_1122_ = lean_ctor_get(v_inst_1118_, 1);
lean_inc(v_toBind_1122_);
lean_dec_ref(v_inst_1118_);
v___f_1123_ = lean_alloc_closure((void*)(l_Lake_logMessage___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1123_, 0, v_inst_1119_);
v___x_1124_ = lean_alloc_closure((void*)(l_Lake_LogEntry_ofMessage___boxed), 2, 1);
lean_closure_set(v___x_1124_, 0, v_msg_1117_);
v___x_1125_ = lean_apply_2(v_inst_1120_, lean_box(0), v___x_1124_);
v___x_1126_ = lean_apply_4(v_toBind_1122_, lean_box(0), lean_box(0), v___x_1125_, v___f_1123_);
return v___x_1126_;
}
else
{
lean_object* v_toApplicative_1127_; lean_object* v_toPure_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v_toApplicative_1127_ = lean_ctor_get(v_inst_1118_, 0);
lean_inc_ref(v_toApplicative_1127_);
lean_dec(v_inst_1120_);
lean_dec(v_inst_1119_);
lean_dec_ref(v_inst_1118_);
lean_dec_ref(v_msg_1117_);
v_toPure_1128_ = lean_ctor_get(v_toApplicative_1127_, 1);
lean_inc(v_toPure_1128_);
lean_dec_ref(v_toApplicative_1127_);
v___x_1129_ = lean_box(0);
v___x_1130_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1129_);
return v___x_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logMessage(lean_object* v_m_1131_, lean_object* v_msg_1132_, lean_object* v_inst_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_){
_start:
{
uint8_t v_isSilent_1136_; 
v_isSilent_1136_ = lean_ctor_get_uint8(v_msg_1132_, sizeof(void*)*5 + 2);
if (v_isSilent_1136_ == 0)
{
lean_object* v_toBind_1137_; lean_object* v___f_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v_toBind_1137_ = lean_ctor_get(v_inst_1133_, 1);
lean_inc(v_toBind_1137_);
lean_dec_ref(v_inst_1133_);
v___f_1138_ = lean_alloc_closure((void*)(l_Lake_logMessage___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1138_, 0, v_inst_1134_);
v___x_1139_ = lean_alloc_closure((void*)(l_Lake_LogEntry_ofMessage___boxed), 2, 1);
lean_closure_set(v___x_1139_, 0, v_msg_1132_);
v___x_1140_ = lean_apply_2(v_inst_1135_, lean_box(0), v___x_1139_);
v___x_1141_ = lean_apply_4(v_toBind_1137_, lean_box(0), lean_box(0), v___x_1140_, v___f_1138_);
return v___x_1141_;
}
else
{
lean_object* v_toApplicative_1142_; lean_object* v_toPure_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v_toApplicative_1142_ = lean_ctor_get(v_inst_1133_, 0);
lean_inc_ref(v_toApplicative_1142_);
lean_dec(v_inst_1135_);
lean_dec(v_inst_1134_);
lean_dec_ref(v_inst_1133_);
lean_dec_ref(v_msg_1132_);
v_toPure_1143_ = lean_ctor_get(v_toApplicative_1142_, 1);
lean_inc(v_toPure_1143_);
lean_dec_ref(v_toApplicative_1142_);
v___x_1144_ = lean_box(0);
v___x_1145_ = lean_apply_2(v_toPure_1143_, lean_box(0), v___x_1144_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logToStream(lean_object* v_e_1146_, lean_object* v_out_1147_, uint8_t v_minLv_1148_, uint8_t v_useAnsi_1149_){
_start:
{
uint8_t v_level_1151_; uint8_t v___x_1152_; 
v_level_1151_ = lean_ctor_get_uint8(v_e_1146_, sizeof(void*)*1);
v___x_1152_ = l_Lake_instOrdLogLevel_ord(v_minLv_1148_, v_level_1151_);
if (v___x_1152_ == 2)
{
lean_object* v___x_1153_; 
lean_dec_ref(v_out_1147_);
v___x_1153_ = lean_box(0);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
v___x_1154_ = l_Lake_LogEntry_toString(v_e_1146_, v_useAnsi_1149_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_1147_, v___x_1154_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
return v___y_1155_;
}
else
{
lean_object* v___x_1157_; 
lean_dec(v___y_1155_);
v___x_1157_ = lean_box(0);
return v___x_1157_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_logToStream___boxed(lean_object* v_e_1158_, lean_object* v_out_1159_, lean_object* v_minLv_1160_, lean_object* v_useAnsi_1161_, lean_object* v_a_1162_){
_start:
{
uint8_t v_minLv_boxed_1163_; uint8_t v_useAnsi_boxed_1164_; lean_object* v_res_1165_; 
v_minLv_boxed_1163_ = lean_unbox(v_minLv_1160_);
v_useAnsi_boxed_1164_ = lean_unbox(v_useAnsi_1161_);
v_res_1165_ = l_Lake_logToStream(v_e_1158_, v_out_1159_, v_minLv_boxed_1163_, v_useAnsi_boxed_1164_);
lean_dec_ref(v_e_1158_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg___lam__0(lean_object* v_inst_1166_, lean_object* v_x_1167_){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1168_ = lean_box(0);
v___x_1169_ = lean_apply_2(v_inst_1166_, lean_box(0), v___x_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg___lam__0___boxed(lean_object* v_inst_1170_, lean_object* v_x_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Lake_MonadLog_nop___redArg___lam__0(v_inst_1170_, v_x_1171_);
lean_dec_ref(v_x_1171_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop___redArg(lean_object* v_inst_1173_){
_start:
{
lean_object* v___f_1174_; 
v___f_1174_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1174_, 0, v_inst_1173_);
return v___f_1174_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_nop(lean_object* v_m_1175_, lean_object* v_inst_1176_){
_start:
{
lean_object* v___f_1177_; 
v___f_1177_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1177_, 0, v_inst_1176_);
return v___f_1177_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_instInhabitedOfPure___redArg(lean_object* v_inst_1178_){
_start:
{
lean_object* v___f_1179_; 
v___f_1179_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1179_, 0, v_inst_1178_);
return v___f_1179_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_instInhabitedOfPure(lean_object* v_m_1180_, lean_object* v_inst_1181_){
_start:
{
lean_object* v___f_1182_; 
v___f_1182_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1182_, 0, v_inst_1181_);
return v___f_1182_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift___redArg___lam__0(lean_object* v_self_1183_, lean_object* v_inst_1184_, lean_object* v_e_1185_){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = lean_apply_1(v_self_1183_, v_e_1185_);
v___x_1187_ = lean_apply_2(v_inst_1184_, lean_box(0), v___x_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift___redArg(lean_object* v_inst_1188_, lean_object* v_self_1189_){
_start:
{
lean_object* v___f_1190_; 
v___f_1190_ = lean_alloc_closure((void*)(l_Lake_MonadLog_lift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1190_, 0, v_self_1189_);
lean_closure_set(v___f_1190_, 1, v_inst_1188_);
return v___f_1190_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_lift(lean_object* v_m_1191_, lean_object* v_n_1192_, lean_object* v_inst_1193_, lean_object* v_self_1194_){
_start:
{
lean_object* v___f_1195_; 
v___f_1195_ = lean_alloc_closure((void*)(l_Lake_MonadLog_lift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1195_, 0, v_self_1194_);
lean_closure_set(v___f_1195_, 1, v_inst_1193_);
return v___f_1195_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift___redArg___lam__0(lean_object* v_methods_1196_, lean_object* v_inst_1197_, lean_object* v_e_1198_){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1199_ = lean_apply_1(v_methods_1196_, v_e_1198_);
v___x_1200_ = lean_apply_2(v_inst_1197_, lean_box(0), v___x_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift___redArg(lean_object* v_inst_1201_, lean_object* v_methods_1202_){
_start:
{
lean_object* v___f_1203_; 
v___f_1203_ = lean_alloc_closure((void*)(l_Lake_MonadLog_instOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1203_, 0, v_methods_1202_);
lean_closure_set(v___f_1203_, 1, v_inst_1201_);
return v___f_1203_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_instOfMonadLift(lean_object* v_m_1204_, lean_object* v_n_1205_, lean_object* v_inst_1206_, lean_object* v_methods_1207_){
_start:
{
lean_object* v___f_1208_; 
v___f_1208_ = lean_alloc_closure((void*)(l_Lake_MonadLog_instOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1208_, 0, v_methods_1207_);
lean_closure_set(v___f_1208_, 1, v_inst_1206_);
return v___f_1208_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___lam__0(lean_object* v_out_1209_, uint8_t v_minLv_1210_, uint8_t v_useAnsi_1211_, lean_object* v_inst_1212_, lean_object* v_e_1213_){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1214_ = lean_box(v_minLv_1210_);
v___x_1215_ = lean_box(v_useAnsi_1211_);
v___x_1216_ = lean_alloc_closure((void*)(l_Lake_logToStream___boxed), 5, 4);
lean_closure_set(v___x_1216_, 0, v_e_1213_);
lean_closure_set(v___x_1216_, 1, v_out_1209_);
lean_closure_set(v___x_1216_, 2, v___x_1214_);
lean_closure_set(v___x_1216_, 3, v___x_1215_);
v___x_1217_ = lean_apply_2(v_inst_1212_, lean_box(0), v___x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___lam__0___boxed(lean_object* v_out_1218_, lean_object* v_minLv_1219_, lean_object* v_useAnsi_1220_, lean_object* v_inst_1221_, lean_object* v_e_1222_){
_start:
{
uint8_t v_minLv_boxed_1223_; uint8_t v_useAnsi_boxed_1224_; lean_object* v_res_1225_; 
v_minLv_boxed_1223_ = lean_unbox(v_minLv_1219_);
v_useAnsi_boxed_1224_ = lean_unbox(v_useAnsi_1220_);
v_res_1225_ = l_Lake_MonadLog_stream___redArg___lam__0(v_out_1218_, v_minLv_boxed_1223_, v_useAnsi_boxed_1224_, v_inst_1221_, v_e_1222_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg(lean_object* v_inst_1226_, lean_object* v_out_1227_, uint8_t v_minLv_1228_, uint8_t v_useAnsi_1229_){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___f_1232_; 
v___x_1230_ = lean_box(v_minLv_1228_);
v___x_1231_ = lean_box(v_useAnsi_1229_);
v___f_1232_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stream___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1232_, 0, v_out_1227_);
lean_closure_set(v___f_1232_, 1, v___x_1230_);
lean_closure_set(v___f_1232_, 2, v___x_1231_);
lean_closure_set(v___f_1232_, 3, v_inst_1226_);
return v___f_1232_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___redArg___boxed(lean_object* v_inst_1233_, lean_object* v_out_1234_, lean_object* v_minLv_1235_, lean_object* v_useAnsi_1236_){
_start:
{
uint8_t v_minLv_boxed_1237_; uint8_t v_useAnsi_boxed_1238_; lean_object* v_res_1239_; 
v_minLv_boxed_1237_ = lean_unbox(v_minLv_1235_);
v_useAnsi_boxed_1238_ = lean_unbox(v_useAnsi_1236_);
v_res_1239_ = l_Lake_MonadLog_stream___redArg(v_inst_1233_, v_out_1234_, v_minLv_boxed_1237_, v_useAnsi_boxed_1238_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream(lean_object* v_m_1240_, lean_object* v_inst_1241_, lean_object* v_out_1242_, uint8_t v_minLv_1243_, uint8_t v_useAnsi_1244_){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___f_1247_; 
v___x_1245_ = lean_box(v_minLv_1243_);
v___x_1246_ = lean_box(v_useAnsi_1244_);
v___f_1247_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stream___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1247_, 0, v_out_1242_);
lean_closure_set(v___f_1247_, 1, v___x_1245_);
lean_closure_set(v___f_1247_, 2, v___x_1246_);
lean_closure_set(v___f_1247_, 3, v_inst_1241_);
return v___f_1247_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stream___boxed(lean_object* v_m_1248_, lean_object* v_inst_1249_, lean_object* v_out_1250_, lean_object* v_minLv_1251_, lean_object* v_useAnsi_1252_){
_start:
{
uint8_t v_minLv_boxed_1253_; uint8_t v_useAnsi_boxed_1254_; lean_object* v_res_1255_; 
v_minLv_boxed_1253_ = lean_unbox(v_minLv_1251_);
v_useAnsi_boxed_1254_ = lean_unbox(v_useAnsi_1252_);
v_res_1255_ = l_Lake_MonadLog_stream(v_m_1248_, v_inst_1249_, v_out_1250_, v_minLv_boxed_1253_, v_useAnsi_boxed_1254_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_error___redArg___lam__0(lean_object* v_failure_1256_, lean_object* v_x_1257_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_apply_1(v_failure_1256_, lean_box(0));
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_error___redArg(lean_object* v_inst_1259_, lean_object* v_inst_1260_, lean_object* v_msg_1261_){
_start:
{
lean_object* v_toApplicative_1262_; lean_object* v_failure_1263_; lean_object* v_toSeqRight_1264_; lean_object* v___f_1265_; uint8_t v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v_toApplicative_1262_ = lean_ctor_get(v_inst_1259_, 0);
lean_inc_ref(v_toApplicative_1262_);
v_failure_1263_ = lean_ctor_get(v_inst_1259_, 1);
lean_inc(v_failure_1263_);
lean_dec_ref(v_inst_1259_);
v_toSeqRight_1264_ = lean_ctor_get(v_toApplicative_1262_, 4);
lean_inc(v_toSeqRight_1264_);
lean_dec_ref(v_toApplicative_1262_);
v___f_1265_ = lean_alloc_closure((void*)(l_Lake_MonadLog_error___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1265_, 0, v_failure_1263_);
v___x_1266_ = 3;
v___x_1267_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1267_, 0, v_msg_1261_);
lean_ctor_set_uint8(v___x_1267_, sizeof(void*)*1, v___x_1266_);
v___x_1268_ = lean_apply_1(v_inst_1260_, v___x_1267_);
v___x_1269_ = lean_apply_4(v_toSeqRight_1264_, lean_box(0), lean_box(0), v___x_1268_, v___f_1265_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_error(lean_object* v_m_1270_, lean_object* v_00_u03b1_1271_, lean_object* v_inst_1272_, lean_object* v_inst_1273_, lean_object* v_msg_1274_){
_start:
{
lean_object* v_toApplicative_1275_; lean_object* v_failure_1276_; lean_object* v_toSeqRight_1277_; lean_object* v___f_1278_; uint8_t v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v_toApplicative_1275_ = lean_ctor_get(v_inst_1272_, 0);
lean_inc_ref(v_toApplicative_1275_);
v_failure_1276_ = lean_ctor_get(v_inst_1272_, 1);
lean_inc(v_failure_1276_);
lean_dec_ref(v_inst_1272_);
v_toSeqRight_1277_ = lean_ctor_get(v_toApplicative_1275_, 4);
lean_inc(v_toSeqRight_1277_);
lean_dec_ref(v_toApplicative_1275_);
v___f_1278_ = lean_alloc_closure((void*)(l_Lake_MonadLog_error___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1278_, 0, v_failure_1276_);
v___x_1279_ = 3;
v___x_1280_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1280_, 0, v_msg_1274_);
lean_ctor_set_uint8(v___x_1280_, sizeof(void*)*1, v___x_1279_);
v___x_1281_ = lean_apply_1(v_inst_1273_, v___x_1280_);
v___x_1282_ = lean_apply_4(v_toSeqRight_1277_, lean_box(0), lean_box(0), v___x_1281_, v___f_1278_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logEntry(lean_object* v_self_1283_, lean_object* v_e_1284_, uint8_t v_minLv_1285_, uint8_t v_ansiMode_1286_){
_start:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; lean_object* v___x_1290_; 
v___x_1288_ = l_Lake_OutStream_get(v_self_1283_);
lean_inc_ref(v___x_1288_);
v___x_1289_ = l_Lake_AnsiMode_isEnabled(v___x_1288_, v_ansiMode_1286_);
v___x_1290_ = l_Lake_logToStream(v_e_1284_, v___x_1288_, v_minLv_1285_, v___x_1289_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logEntry___boxed(lean_object* v_self_1291_, lean_object* v_e_1292_, lean_object* v_minLv_1293_, lean_object* v_ansiMode_1294_, lean_object* v_a_1295_){
_start:
{
uint8_t v_minLv_boxed_1296_; uint8_t v_ansiMode_boxed_1297_; lean_object* v_res_1298_; 
v_minLv_boxed_1296_ = lean_unbox(v_minLv_1293_);
v_ansiMode_boxed_1297_ = lean_unbox(v_ansiMode_1294_);
v_res_1298_ = l_Lake_OutStream_logEntry(v_self_1291_, v_e_1292_, v_minLv_boxed_1296_, v_ansiMode_boxed_1297_);
lean_dec_ref(v_e_1292_);
lean_dec(v_self_1291_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___lam__0(lean_object* v_out_1299_, uint8_t v_minLv_1300_, uint8_t v_ansiMode_1301_, lean_object* v_inst_1302_, lean_object* v_e_1303_){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1304_ = lean_box(v_minLv_1300_);
v___x_1305_ = lean_box(v_ansiMode_1301_);
v___x_1306_ = lean_alloc_closure((void*)(l_Lake_OutStream_logEntry___boxed), 5, 4);
lean_closure_set(v___x_1306_, 0, v_out_1299_);
lean_closure_set(v___x_1306_, 1, v_e_1303_);
lean_closure_set(v___x_1306_, 2, v___x_1304_);
lean_closure_set(v___x_1306_, 3, v___x_1305_);
v___x_1307_ = lean_apply_2(v_inst_1302_, lean_box(0), v___x_1306_);
return v___x_1307_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___lam__0___boxed(lean_object* v_out_1308_, lean_object* v_minLv_1309_, lean_object* v_ansiMode_1310_, lean_object* v_inst_1311_, lean_object* v_e_1312_){
_start:
{
uint8_t v_minLv_boxed_1313_; uint8_t v_ansiMode_boxed_1314_; lean_object* v_res_1315_; 
v_minLv_boxed_1313_ = lean_unbox(v_minLv_1309_);
v_ansiMode_boxed_1314_ = lean_unbox(v_ansiMode_1310_);
v_res_1315_ = l_Lake_OutStream_logger___redArg___lam__0(v_out_1308_, v_minLv_boxed_1313_, v_ansiMode_boxed_1314_, v_inst_1311_, v_e_1312_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg(lean_object* v_inst_1316_, lean_object* v_out_1317_, uint8_t v_minLv_1318_, uint8_t v_ansiMode_1319_){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___f_1322_; 
v___x_1320_ = lean_box(v_minLv_1318_);
v___x_1321_ = lean_box(v_ansiMode_1319_);
v___f_1322_ = lean_alloc_closure((void*)(l_Lake_OutStream_logger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1322_, 0, v_out_1317_);
lean_closure_set(v___f_1322_, 1, v___x_1320_);
lean_closure_set(v___f_1322_, 2, v___x_1321_);
lean_closure_set(v___f_1322_, 3, v_inst_1316_);
return v___f_1322_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___redArg___boxed(lean_object* v_inst_1323_, lean_object* v_out_1324_, lean_object* v_minLv_1325_, lean_object* v_ansiMode_1326_){
_start:
{
uint8_t v_minLv_boxed_1327_; uint8_t v_ansiMode_boxed_1328_; lean_object* v_res_1329_; 
v_minLv_boxed_1327_ = lean_unbox(v_minLv_1325_);
v_ansiMode_boxed_1328_ = lean_unbox(v_ansiMode_1326_);
v_res_1329_ = l_Lake_OutStream_logger___redArg(v_inst_1323_, v_out_1324_, v_minLv_boxed_1327_, v_ansiMode_boxed_1328_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger(lean_object* v_m_1330_, lean_object* v_inst_1331_, lean_object* v_out_1332_, uint8_t v_minLv_1333_, uint8_t v_ansiMode_1334_){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___f_1337_; 
v___x_1335_ = lean_box(v_minLv_1333_);
v___x_1336_ = lean_box(v_ansiMode_1334_);
v___f_1337_ = lean_alloc_closure((void*)(l_Lake_OutStream_logger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1337_, 0, v_out_1332_);
lean_closure_set(v___f_1337_, 1, v___x_1335_);
lean_closure_set(v___f_1337_, 2, v___x_1336_);
lean_closure_set(v___f_1337_, 3, v_inst_1331_);
return v___f_1337_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_logger___boxed(lean_object* v_m_1338_, lean_object* v_inst_1339_, lean_object* v_out_1340_, lean_object* v_minLv_1341_, lean_object* v_ansiMode_1342_){
_start:
{
uint8_t v_minLv_boxed_1343_; uint8_t v_ansiMode_boxed_1344_; lean_object* v_res_1345_; 
v_minLv_boxed_1343_ = lean_unbox(v_minLv_1341_);
v_ansiMode_boxed_1344_ = lean_unbox(v_ansiMode_1342_);
v_res_1345_ = l_Lake_OutStream_logger(v_m_1338_, v_inst_1339_, v_out_1340_, v_minLv_boxed_1343_, v_ansiMode_boxed_1344_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___lam__0(lean_object* v___x_1346_, uint8_t v_minLv_1347_, uint8_t v_ansiMode_1348_, lean_object* v_inst_1349_, lean_object* v_e_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1351_ = lean_box(v_minLv_1347_);
v___x_1352_ = lean_box(v_ansiMode_1348_);
v___x_1353_ = lean_alloc_closure((void*)(l_Lake_OutStream_logEntry___boxed), 5, 4);
lean_closure_set(v___x_1353_, 0, v___x_1346_);
lean_closure_set(v___x_1353_, 1, v_e_1350_);
lean_closure_set(v___x_1353_, 2, v___x_1351_);
lean_closure_set(v___x_1353_, 3, v___x_1352_);
v___x_1354_ = lean_apply_2(v_inst_1349_, lean_box(0), v___x_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___lam__0___boxed(lean_object* v___x_1355_, lean_object* v_minLv_1356_, lean_object* v_ansiMode_1357_, lean_object* v_inst_1358_, lean_object* v_e_1359_){
_start:
{
uint8_t v_minLv_boxed_1360_; uint8_t v_ansiMode_boxed_1361_; lean_object* v_res_1362_; 
v_minLv_boxed_1360_ = lean_unbox(v_minLv_1356_);
v_ansiMode_boxed_1361_ = lean_unbox(v_ansiMode_1357_);
v_res_1362_ = l_Lake_MonadLog_stdout___redArg___lam__0(v___x_1355_, v_minLv_boxed_1360_, v_ansiMode_boxed_1361_, v_inst_1358_, v_e_1359_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg(lean_object* v_inst_1363_, uint8_t v_minLv_1364_, uint8_t v_ansiMode_1365_){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___f_1369_; 
v___x_1366_ = lean_box(0);
v___x_1367_ = lean_box(v_minLv_1364_);
v___x_1368_ = lean_box(v_ansiMode_1365_);
v___f_1369_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stdout___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1369_, 0, v___x_1366_);
lean_closure_set(v___f_1369_, 1, v___x_1367_);
lean_closure_set(v___f_1369_, 2, v___x_1368_);
lean_closure_set(v___f_1369_, 3, v_inst_1363_);
return v___f_1369_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___redArg___boxed(lean_object* v_inst_1370_, lean_object* v_minLv_1371_, lean_object* v_ansiMode_1372_){
_start:
{
uint8_t v_minLv_boxed_1373_; uint8_t v_ansiMode_boxed_1374_; lean_object* v_res_1375_; 
v_minLv_boxed_1373_ = lean_unbox(v_minLv_1371_);
v_ansiMode_boxed_1374_ = lean_unbox(v_ansiMode_1372_);
v_res_1375_ = l_Lake_MonadLog_stdout___redArg(v_inst_1370_, v_minLv_boxed_1373_, v_ansiMode_boxed_1374_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout(lean_object* v_m_1376_, lean_object* v_inst_1377_, uint8_t v_minLv_1378_, uint8_t v_ansiMode_1379_){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___f_1383_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = lean_box(v_minLv_1378_);
v___x_1382_ = lean_box(v_ansiMode_1379_);
v___f_1383_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stdout___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1383_, 0, v___x_1380_);
lean_closure_set(v___f_1383_, 1, v___x_1381_);
lean_closure_set(v___f_1383_, 2, v___x_1382_);
lean_closure_set(v___f_1383_, 3, v_inst_1377_);
return v___f_1383_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stdout___boxed(lean_object* v_m_1384_, lean_object* v_inst_1385_, lean_object* v_minLv_1386_, lean_object* v_ansiMode_1387_){
_start:
{
uint8_t v_minLv_boxed_1388_; uint8_t v_ansiMode_boxed_1389_; lean_object* v_res_1390_; 
v_minLv_boxed_1388_ = lean_unbox(v_minLv_1386_);
v_ansiMode_boxed_1389_ = lean_unbox(v_ansiMode_1387_);
v_res_1390_ = l_Lake_MonadLog_stdout(v_m_1384_, v_inst_1385_, v_minLv_boxed_1388_, v_ansiMode_boxed_1389_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___redArg(lean_object* v_inst_1391_, uint8_t v_minLv_1392_, uint8_t v_ansiMode_1393_){
_start:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___f_1397_; 
v___x_1394_ = lean_box(1);
v___x_1395_ = lean_box(v_minLv_1392_);
v___x_1396_ = lean_box(v_ansiMode_1393_);
v___f_1397_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stdout___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1397_, 0, v___x_1394_);
lean_closure_set(v___f_1397_, 1, v___x_1395_);
lean_closure_set(v___f_1397_, 2, v___x_1396_);
lean_closure_set(v___f_1397_, 3, v_inst_1391_);
return v___f_1397_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___redArg___boxed(lean_object* v_inst_1398_, lean_object* v_minLv_1399_, lean_object* v_ansiMode_1400_){
_start:
{
uint8_t v_minLv_boxed_1401_; uint8_t v_ansiMode_boxed_1402_; lean_object* v_res_1403_; 
v_minLv_boxed_1401_ = lean_unbox(v_minLv_1399_);
v_ansiMode_boxed_1402_ = lean_unbox(v_ansiMode_1400_);
v_res_1403_ = l_Lake_MonadLog_stderr___redArg(v_inst_1398_, v_minLv_boxed_1401_, v_ansiMode_boxed_1402_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr(lean_object* v_m_1404_, lean_object* v_inst_1405_, uint8_t v_minLv_1406_, uint8_t v_ansiMode_1407_){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___f_1411_; 
v___x_1408_ = lean_box(1);
v___x_1409_ = lean_box(v_minLv_1406_);
v___x_1410_ = lean_box(v_ansiMode_1407_);
v___f_1411_ = lean_alloc_closure((void*)(l_Lake_MonadLog_stdout___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1411_, 0, v___x_1408_);
lean_closure_set(v___f_1411_, 1, v___x_1409_);
lean_closure_set(v___f_1411_, 2, v___x_1410_);
lean_closure_set(v___f_1411_, 3, v_inst_1405_);
return v___f_1411_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_stderr___boxed(lean_object* v_m_1412_, lean_object* v_inst_1413_, lean_object* v_minLv_1414_, lean_object* v_ansiMode_1415_){
_start:
{
uint8_t v_minLv_boxed_1416_; uint8_t v_ansiMode_boxed_1417_; lean_object* v_res_1418_; 
v_minLv_boxed_1416_ = lean_unbox(v_minLv_1414_);
v_ansiMode_boxed_1417_ = lean_unbox(v_ansiMode_1415_);
v_res_1418_ = l_Lake_MonadLog_stderr(v_m_1412_, v_inst_1413_, v_minLv_boxed_1416_, v_ansiMode_boxed_1417_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___lam__0(lean_object* v_val_1419_, uint8_t v_minLv_1420_, uint8_t v_val_1421_, lean_object* v_inst_1422_, lean_object* v_e_1423_){
_start:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1424_ = lean_box(v_minLv_1420_);
v___x_1425_ = lean_box(v_val_1421_);
v___x_1426_ = lean_alloc_closure((void*)(l_Lake_logToStream___boxed), 5, 4);
lean_closure_set(v___x_1426_, 0, v_e_1423_);
lean_closure_set(v___x_1426_, 1, v_val_1419_);
lean_closure_set(v___x_1426_, 2, v___x_1424_);
lean_closure_set(v___x_1426_, 3, v___x_1425_);
v___x_1427_ = lean_apply_2(v_inst_1422_, lean_box(0), v___x_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___lam__0___boxed(lean_object* v_val_1428_, lean_object* v_minLv_1429_, lean_object* v_val_1430_, lean_object* v_inst_1431_, lean_object* v_e_1432_){
_start:
{
uint8_t v_minLv_boxed_1433_; uint8_t v_val_82__boxed_1434_; lean_object* v_res_1435_; 
v_minLv_boxed_1433_ = lean_unbox(v_minLv_1429_);
v_val_82__boxed_1434_ = lean_unbox(v_val_1430_);
v_res_1435_ = l_Lake_OutStream_getLogger___redArg___lam__0(v_val_1428_, v_minLv_boxed_1433_, v_val_82__boxed_1434_, v_inst_1431_, v_e_1432_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg(lean_object* v_inst_1436_, lean_object* v_out_1437_, uint8_t v_minLv_1438_, uint8_t v_ansiMode_1439_){
_start:
{
lean_object* v___x_1441_; uint8_t v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___f_1445_; 
v___x_1441_ = l_Lake_OutStream_get(v_out_1437_);
lean_inc_ref(v___x_1441_);
v___x_1442_ = l_Lake_AnsiMode_isEnabled(v___x_1441_, v_ansiMode_1439_);
v___x_1443_ = lean_box(v_minLv_1438_);
v___x_1444_ = lean_box(v___x_1442_);
v___f_1445_ = lean_alloc_closure((void*)(l_Lake_OutStream_getLogger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1445_, 0, v___x_1441_);
lean_closure_set(v___f_1445_, 1, v___x_1443_);
lean_closure_set(v___f_1445_, 2, v___x_1444_);
lean_closure_set(v___f_1445_, 3, v_inst_1436_);
return v___f_1445_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___redArg___boxed(lean_object* v_inst_1446_, lean_object* v_out_1447_, lean_object* v_minLv_1448_, lean_object* v_ansiMode_1449_, lean_object* v_a_1450_){
_start:
{
uint8_t v_minLv_boxed_1451_; uint8_t v_ansiMode_boxed_1452_; lean_object* v_res_1453_; 
v_minLv_boxed_1451_ = lean_unbox(v_minLv_1448_);
v_ansiMode_boxed_1452_ = lean_unbox(v_ansiMode_1449_);
v_res_1453_ = l_Lake_OutStream_getLogger___redArg(v_inst_1446_, v_out_1447_, v_minLv_boxed_1451_, v_ansiMode_boxed_1452_);
lean_dec(v_out_1447_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger(lean_object* v_m_1454_, lean_object* v_inst_1455_, lean_object* v_out_1456_, uint8_t v_minLv_1457_, uint8_t v_ansiMode_1458_){
_start:
{
lean_object* v___x_1460_; uint8_t v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___f_1464_; 
v___x_1460_ = l_Lake_OutStream_get(v_out_1456_);
lean_inc_ref(v___x_1460_);
v___x_1461_ = l_Lake_AnsiMode_isEnabled(v___x_1460_, v_ansiMode_1458_);
v___x_1462_ = lean_box(v_minLv_1457_);
v___x_1463_ = lean_box(v___x_1461_);
v___f_1464_ = lean_alloc_closure((void*)(l_Lake_OutStream_getLogger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1464_, 0, v___x_1460_);
lean_closure_set(v___f_1464_, 1, v___x_1462_);
lean_closure_set(v___f_1464_, 2, v___x_1463_);
lean_closure_set(v___f_1464_, 3, v_inst_1455_);
return v___f_1464_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutStream_getLogger___boxed(lean_object* v_m_1465_, lean_object* v_inst_1466_, lean_object* v_out_1467_, lean_object* v_minLv_1468_, lean_object* v_ansiMode_1469_, lean_object* v_a_1470_){
_start:
{
uint8_t v_minLv_boxed_1471_; uint8_t v_ansiMode_boxed_1472_; lean_object* v_res_1473_; 
v_minLv_boxed_1471_ = lean_unbox(v_minLv_1468_);
v_ansiMode_boxed_1472_ = lean_unbox(v_ansiMode_1469_);
v_res_1473_ = l_Lake_OutStream_getLogger(v_m_1465_, v_inst_1466_, v_out_1467_, v_minLv_boxed_1471_, v_ansiMode_boxed_1472_);
lean_dec(v_out_1467_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0(lean_object* v_inst_1474_, lean_object* v_inst_1475_, lean_object* v_x_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = lean_apply_2(v_inst_1474_, lean_box(0), v_inst_1475_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0___boxed(lean_object* v_inst_1478_, lean_object* v_inst_1479_, lean_object* v_x_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0(v_inst_1478_, v_inst_1479_, v_x_1480_);
lean_dec(v_x_1480_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure___redArg(lean_object* v_inst_1482_, lean_object* v_inst_1483_){
_start:
{
lean_object* v___f_1484_; 
v___f_1484_ = lean_alloc_closure((void*)(l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1484_, 0, v_inst_1482_);
lean_closure_set(v___f_1484_, 1, v_inst_1483_);
return v___f_1484_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instInhabitedOfPure(lean_object* v_n_1485_, lean_object* v_00_u03b1_1486_, lean_object* v_m_1487_, lean_object* v_inst_1488_, lean_object* v_inst_1489_){
_start:
{
lean_object* v___f_1490_; 
v___f_1490_ = lean_alloc_closure((void*)(l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1490_, 0, v_inst_1488_);
lean_closure_set(v___f_1490_, 1, v_inst_1489_);
return v___f_1490_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__0(lean_object* v_e_1491_, lean_object* v_inst_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = lean_apply_1(v_a_1493_, v_e_1491_);
v___x_1495_ = lean_apply_2(v_inst_1492_, lean_box(0), v___x_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1(lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_e_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_toApplicative_1500_; lean_object* v_toBind_1501_; lean_object* v_toPure_1502_; lean_object* v___f_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v_toApplicative_1500_ = lean_ctor_get(v_inst_1496_, 0);
lean_inc_ref(v_toApplicative_1500_);
v_toBind_1501_ = lean_ctor_get(v_inst_1496_, 1);
lean_inc(v_toBind_1501_);
lean_dec_ref(v_inst_1496_);
v_toPure_1502_ = lean_ctor_get(v_toApplicative_1500_, 1);
lean_inc(v_toPure_1502_);
lean_dec_ref(v_toApplicative_1500_);
v___f_1503_ = lean_alloc_closure((void*)(l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1503_, 0, v_e_1498_);
lean_closure_set(v___f_1503_, 1, v_inst_1497_);
lean_inc(v___y_1499_);
v___x_1504_ = lean_apply_2(v_toPure_1502_, lean_box(0), v___y_1499_);
v___x_1505_ = lean_apply_4(v_toBind_1501_, lean_box(0), lean_box(0), v___x_1504_, v___f_1503_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1___boxed(lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_e_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1(v_inst_1506_, v_inst_1507_, v_e_1508_, v___y_1509_);
lean_dec(v___y_1509_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg(lean_object* v_inst_1511_, lean_object* v_inst_1512_){
_start:
{
lean_object* v___f_1513_; 
v___f_1513_ = lean_alloc_closure((void*)(l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1513_, 0, v_inst_1511_);
lean_closure_set(v___f_1513_, 1, v_inst_1512_);
return v___f_1513_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT(lean_object* v_n_1514_, lean_object* v_m_1515_, lean_object* v_inst_1516_, lean_object* v_inst_1517_){
_start:
{
lean_object* v___f_1518_; 
v___f_1518_ = lean_alloc_closure((void*)(l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1518_, 0, v_inst_1516_);
lean_closure_set(v___f_1518_, 1, v_inst_1517_);
return v___f_1518_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___redArg(lean_object* v_f_1519_, lean_object* v_self_1520_, lean_object* v_a_1521_){
_start:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; 
lean_inc(v_a_1521_);
v___x_1522_ = lean_apply_1(v_f_1519_, v_a_1521_);
v___x_1523_ = lean_apply_1(v_self_1520_, v___x_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___redArg___boxed(lean_object* v_f_1524_, lean_object* v_self_1525_, lean_object* v_a_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Lake_MonadLogT_adaptMethods___redArg(v_f_1524_, v_self_1525_, v_a_1526_);
lean_dec(v_a_1526_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods(lean_object* v_n_1528_, lean_object* v_m_1529_, lean_object* v_m_x27_1530_, lean_object* v_00_u03b1_1531_, lean_object* v_inst_1532_, lean_object* v_f_1533_, lean_object* v_self_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_inc(v_a_1535_);
v___x_1536_ = lean_apply_1(v_f_1533_, v_a_1535_);
v___x_1537_ = lean_apply_1(v_self_1534_, v___x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_adaptMethods___boxed(lean_object* v_n_1538_, lean_object* v_m_1539_, lean_object* v_m_x27_1540_, lean_object* v_00_u03b1_1541_, lean_object* v_inst_1542_, lean_object* v_f_1543_, lean_object* v_self_1544_, lean_object* v_a_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Lake_MonadLogT_adaptMethods(v_n_1538_, v_m_1539_, v_m_x27_1540_, v_00_u03b1_1541_, v_inst_1542_, v_f_1543_, v_self_1544_, v_a_1545_);
lean_dec(v_a_1545_);
lean_dec_ref(v_inst_1542_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_ignoreLog___redArg(lean_object* v_inst_1547_, lean_object* v_self_1548_){
_start:
{
lean_object* v___f_1549_; lean_object* v___x_1550_; 
v___f_1549_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1549_, 0, v_inst_1547_);
v___x_1550_ = lean_apply_1(v_self_1548_, v___f_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLogT_ignoreLog(lean_object* v_m_1551_, lean_object* v_n_1552_, lean_object* v_00_u03b1_1553_, lean_object* v_inst_1554_, lean_object* v_self_1555_){
_start:
{
lean_object* v___f_1556_; lean_object* v___x_1557_; 
v___f_1556_ = lean_alloc_closure((void*)(l_Lake_MonadLog_nop___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1556_, 0, v_inst_1554_);
v___x_1557_ = lean_apply_1(v_self_1555_, v___f_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonLog___lam__0(lean_object* v___x_1562_, lean_object* v_x_1563_){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_Array_toJson___redArg(v___x_1562_, v_x_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instFromJsonLog___lam__0(lean_object* v___x_1568_, lean_object* v_x_1569_){
_start:
{
lean_object* v___y_1570_; uint8_t v___y_1571_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___x_1568_, v_x_1569_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
if (v___y_1571_ == 0)
{
uint8_t v_tag_1572_; 
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___y_1570_, v_tag_1572_};
return _res;
}
else
{
uint8_t v_tag_1573_; 
v_tag_1573_ = 1;
struct lean_results_1 _res = {v___y_1570_, v_tag_1573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instFromJsonLog___lam__0___boxed(lean_object* v___x_1574_, lean_object* v_x_1575_){
_start:
{
lean_object* v_res_1576_; 
{
struct lean_results_1 _res = l_Lake_instFromJsonLog___lam__0(v___x_1574_, v_x_1575_);
v_res_1576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1576_, 0, _res.v0);
}
return v_res_1576_;
}
}
static lean_object* _init_l_Lake_Log_instInhabitedPos_default(void){
_start:
{
lean_object* v___x_1580_; 
v___x_1580_ = lean_unsigned_to_nat(0u);
return v___x_1580_;
}
}
static lean_object* _init_l_Lake_Log_instInhabitedPos(void){
_start:
{
lean_object* v___x_1581_; 
v___x_1581_ = lean_unsigned_to_nat(0u);
return v___x_1581_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_instDecidableEqPos_decEq(lean_object* v_x_1582_, lean_object* v_x_1583_){
_start:
{
uint8_t v___x_1584_; 
v___x_1584_ = lean_nat_dec_eq(v_x_1582_, v_x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_instDecidableEqPos_decEq___boxed(lean_object* v_x_1585_, lean_object* v_x_1586_){
_start:
{
uint8_t v_res_1587_; lean_object* v_r_1588_; 
v_res_1587_ = l_Lake_Log_instDecidableEqPos_decEq(v_x_1585_, v_x_1586_);
lean_dec(v_x_1586_);
lean_dec(v_x_1585_);
v_r_1588_ = lean_box(v_res_1587_);
return v_r_1588_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_instDecidableEqPos(lean_object* v_x_1589_, lean_object* v_x_1590_){
_start:
{
uint8_t v___x_1591_; 
v___x_1591_ = lean_nat_dec_eq(v_x_1589_, v_x_1590_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_instDecidableEqPos___boxed(lean_object* v_x_1592_, lean_object* v_x_1593_){
_start:
{
uint8_t v_res_1594_; lean_object* v_r_1595_; 
v_res_1594_ = l_Lake_Log_instDecidableEqPos(v_x_1592_, v_x_1593_);
lean_dec(v_x_1593_);
lean_dec(v_x_1592_);
v_r_1595_ = lean_box(v_res_1594_);
return v_r_1595_;
}
}
static lean_object* _init_l_Lake_instOfNatPos(void){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = lean_unsigned_to_nat(0u);
return v___x_1596_;
}
}
LEAN_EXPORT uint8_t l_Lake_instOrdPos___lam__0(lean_object* v_x1_1597_, lean_object* v_x2_1598_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = lean_nat_dec_lt(v_x1_1597_, v_x2_1598_);
if (v___x_1599_ == 0)
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_eq(v_x1_1597_, v_x2_1598_);
if (v___x_1600_ == 0)
{
uint8_t v___x_1601_; 
v___x_1601_ = 2;
return v___x_1601_;
}
else
{
uint8_t v___x_1602_; 
v___x_1602_ = 1;
return v___x_1602_;
}
}
else
{
uint8_t v___x_1603_; 
v___x_1603_ = 0;
return v___x_1603_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instOrdPos___lam__0___boxed(lean_object* v_x1_1604_, lean_object* v_x2_1605_){
_start:
{
uint8_t v_res_1606_; lean_object* v_r_1607_; 
v_res_1606_ = l_Lake_instOrdPos___lam__0(v_x1_1604_, v_x2_1605_);
lean_dec(v_x2_1605_);
lean_dec(v_x1_1604_);
v_r_1607_ = lean_box(v_res_1606_);
return v_r_1607_;
}
}
static lean_object* _init_l_Lake_instLTPos(void){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = lean_box(0);
return v___x_1610_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableRelPosLt(lean_object* v_a_1611_, lean_object* v_b_1612_){
_start:
{
uint8_t v___x_1613_; 
v___x_1613_ = lean_nat_dec_lt(v_a_1611_, v_b_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableRelPosLt___boxed(lean_object* v_a_1614_, lean_object* v_b_1615_){
_start:
{
uint8_t v_res_1616_; lean_object* v_r_1617_; 
v_res_1616_ = l_Lake_instDecidableRelPosLt(v_a_1614_, v_b_1615_);
lean_dec(v_b_1615_);
lean_dec(v_a_1614_);
v_r_1617_ = lean_box(v_res_1616_);
return v_r_1617_;
}
}
static lean_object* _init_l_Lake_instLEPos(void){
_start:
{
lean_object* v___x_1618_; 
v___x_1618_ = lean_box(0);
return v___x_1618_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableRelPosLe(lean_object* v_a_1619_, lean_object* v_b_1620_){
_start:
{
uint8_t v___x_1621_; 
v___x_1621_ = lean_nat_dec_le(v_a_1619_, v_b_1620_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableRelPosLe___boxed(lean_object* v_a_1622_, lean_object* v_b_1623_){
_start:
{
uint8_t v_res_1624_; lean_object* v_r_1625_; 
v_res_1624_ = l_Lake_instDecidableRelPosLe(v_a_1622_, v_b_1623_);
lean_dec(v_b_1623_);
lean_dec(v_a_1622_);
v_r_1625_ = lean_box(v_res_1624_);
return v_r_1625_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMinPos___lam__0(lean_object* v_x_1626_, lean_object* v_y_1627_){
_start:
{
uint8_t v___x_1628_; 
v___x_1628_ = lean_nat_dec_le(v_x_1626_, v_y_1627_);
if (v___x_1628_ == 0)
{
lean_inc(v_y_1627_);
return v_y_1627_;
}
else
{
lean_inc(v_x_1626_);
return v_x_1626_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMinPos___lam__0___boxed(lean_object* v_x_1629_, lean_object* v_y_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Lake_instMinPos___lam__0(v_x_1629_, v_y_1630_);
lean_dec(v_y_1630_);
lean_dec(v_x_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMaxPos___lam__0(lean_object* v_x_1634_, lean_object* v_y_1635_){
_start:
{
uint8_t v___x_1636_; 
v___x_1636_ = lean_nat_dec_le(v_x_1634_, v_y_1635_);
if (v___x_1636_ == 0)
{
lean_inc(v_x_1634_);
return v_x_1634_;
}
else
{
lean_inc(v_y_1635_);
return v_y_1635_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMaxPos___lam__0___boxed(lean_object* v_x_1637_, lean_object* v_y_1638_){
_start:
{
lean_object* v_res_1639_; 
v_res_1639_ = l_Lake_instMaxPos___lam__0(v_x_1637_, v_y_1638_);
lean_dec(v_y_1638_);
lean_dec(v_x_1637_);
return v_res_1639_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_size(lean_object* v_log_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_array_get_size(v_log_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_size___boxed(lean_object* v_log_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_Lake_Log_size(v_log_1648_);
lean_dec_ref(v_log_1648_);
return v_res_1649_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_isEmpty(lean_object* v_log_1650_){
_start:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1651_ = lean_array_get_size(v_log_1650_);
v___x_1652_ = lean_unsigned_to_nat(0u);
v___x_1653_ = lean_nat_dec_eq(v___x_1651_, v___x_1652_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_isEmpty___boxed(lean_object* v_log_1654_){
_start:
{
uint8_t v_res_1655_; lean_object* v_r_1656_; 
v_res_1655_ = l_Lake_Log_isEmpty(v_log_1654_);
lean_dec_ref(v_log_1654_);
v_r_1656_ = lean_box(v_res_1655_);
return v_r_1656_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_hasEntries(lean_object* v_log_1657_){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; 
v___x_1658_ = lean_array_get_size(v_log_1657_);
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = lean_nat_dec_eq(v___x_1658_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
v___x_1661_ = 1;
return v___x_1661_;
}
else
{
uint8_t v___x_1662_; 
v___x_1662_ = 0;
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_hasEntries___boxed(lean_object* v_log_1663_){
_start:
{
uint8_t v_res_1664_; lean_object* v_r_1665_; 
v_res_1664_ = l_Lake_Log_hasEntries(v_log_1663_);
lean_dec_ref(v_log_1663_);
v_r_1665_ = lean_box(v_res_1664_);
return v_r_1665_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_endPos(lean_object* v_log_1666_){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_array_get_size(v_log_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_endPos___boxed(lean_object* v_log_1668_){
_start:
{
lean_object* v_res_1669_; 
v_res_1669_ = l_Lake_Log_endPos(v_log_1668_);
lean_dec_ref(v_log_1668_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_push(lean_object* v_log_1670_, lean_object* v_e_1671_){
_start:
{
lean_object* v___x_1672_; 
v___x_1672_ = lean_array_push(v_log_1670_, v_e_1671_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_append(lean_object* v_log_1673_, lean_object* v_o_1674_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l_Array_append___redArg(v_log_1673_, v_o_1674_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_append___boxed(lean_object* v_log_1676_, lean_object* v_o_1677_){
_start:
{
lean_object* v_res_1678_; 
v_res_1678_ = l_Lake_Log_append(v_log_1676_, v_o_1677_);
lean_dec_ref(v_o_1677_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_extract(lean_object* v_log_1681_, lean_object* v_start_1682_, lean_object* v_stop_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Array_extract___redArg(v_log_1681_, v_start_1682_, v_stop_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_extract___boxed(lean_object* v_log_1685_, lean_object* v_start_1686_, lean_object* v_stop_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_Lake_Log_extract(v_log_1685_, v_start_1686_, v_stop_1687_);
lean_dec_ref(v_log_1685_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_dropFrom(lean_object* v_log_1689_, lean_object* v_pos_1690_){
_start:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Array_shrink___redArg(v_log_1689_, v_pos_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_dropFrom___boxed(lean_object* v_log_1692_, lean_object* v_pos_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Lake_Log_dropFrom(v_log_1692_, v_pos_1693_);
lean_dec(v_pos_1693_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_takeFrom(lean_object* v_log_1695_, lean_object* v_pos_1696_){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = lean_array_get_size(v_log_1695_);
v___x_1698_ = l_Array_extract___redArg(v_log_1695_, v_pos_1696_, v___x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_takeFrom___boxed(lean_object* v_log_1699_, lean_object* v_pos_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = l_Lake_Log_takeFrom(v_log_1699_, v_pos_1700_);
lean_dec_ref(v_log_1699_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_split(lean_object* v_log_1702_, lean_object* v_pos_1703_){
_start:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
lean_inc_ref(v_log_1702_);
v___x_1704_ = l_Array_shrink___redArg(v_log_1702_, v_pos_1703_);
v___x_1705_ = lean_array_get_size(v_log_1702_);
v___x_1706_ = l_Array_extract___redArg(v_log_1702_, v_pos_1703_, v___x_1705_);
lean_dec_ref(v_log_1702_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1704_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0(lean_object* v_as_1709_, size_t v_i_1710_, size_t v_stop_1711_, lean_object* v_b_1712_){
_start:
{
uint8_t v___x_1713_; 
v___x_1713_ = lean_usize_dec_eq(v_i_1710_, v_stop_1711_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; size_t v___x_1719_; size_t v___x_1720_; 
v___x_1714_ = lean_array_uget_borrowed(v_as_1709_, v_i_1710_);
v___x_1715_ = l_Lake_LogEntry_toString(v___x_1714_, v___x_1713_);
v___x_1716_ = lean_string_append(v_b_1712_, v___x_1715_);
lean_dec_ref(v___x_1715_);
v___x_1717_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___closed__0));
v___x_1718_ = lean_string_append(v___x_1716_, v___x_1717_);
v___x_1719_ = ((size_t)1ULL);
v___x_1720_ = lean_usize_add(v_i_1710_, v___x_1719_);
v_i_1710_ = v___x_1720_;
v_b_1712_ = v___x_1718_;
goto _start;
}
else
{
return v_b_1712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0___boxed(lean_object* v_as_1722_, lean_object* v_i_1723_, lean_object* v_stop_1724_, lean_object* v_b_1725_){
_start:
{
size_t v_i_boxed_1726_; size_t v_stop_boxed_1727_; lean_object* v_res_1728_; 
v_i_boxed_1726_ = lean_unbox_usize(v_i_1723_);
lean_dec(v_i_1723_);
v_stop_boxed_1727_ = lean_unbox_usize(v_stop_1724_);
lean_dec(v_stop_1724_);
v_res_1728_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0(v_as_1722_, v_i_boxed_1726_, v_stop_boxed_1727_, v_b_1725_);
lean_dec_ref(v_as_1722_);
return v_res_1728_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_toString(lean_object* v_log_1729_){
_start:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1730_ = ((lean_object*)(l_Lake_instInhabitedLogEntry_default___closed__0));
v___x_1731_ = lean_unsigned_to_nat(0u);
v___x_1732_ = lean_array_get_size(v_log_1729_);
v___x_1733_ = lean_nat_dec_lt(v___x_1731_, v___x_1732_);
if (v___x_1733_ == 0)
{
return v___x_1730_;
}
else
{
size_t v___x_1734_; size_t v___x_1735_; lean_object* v___x_1736_; 
v___x_1734_ = ((size_t)0ULL);
v___x_1735_ = lean_usize_of_nat(v___x_1732_);
v___x_1736_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_toString_spec__0(v_log_1729_, v___x_1734_, v___x_1735_, v___x_1730_);
return v___x_1736_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_toString___boxed(lean_object* v_log_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l_Lake_Log_toString(v_log_1737_);
lean_dec_ref(v_log_1737_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_replay___redArg___lam__0(lean_object* v_logger_1741_, lean_object* v_x_1742_, lean_object* v___y_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = lean_apply_1(v_logger_1741_, v___y_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_replay___redArg(lean_object* v_inst_1745_, lean_object* v_logger_1746_, lean_object* v_log_1747_){
_start:
{
lean_object* v_toApplicative_1748_; lean_object* v_toPure_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; uint8_t v___x_1753_; 
v_toApplicative_1748_ = lean_ctor_get(v_inst_1745_, 0);
v_toPure_1749_ = lean_ctor_get(v_toApplicative_1748_, 1);
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = lean_array_get_size(v_log_1747_);
v___x_1752_ = lean_box(0);
v___x_1753_ = lean_nat_dec_lt(v___x_1750_, v___x_1751_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; 
lean_inc(v_toPure_1749_);
lean_dec_ref(v_log_1747_);
lean_dec(v_logger_1746_);
lean_dec_ref(v_inst_1745_);
v___x_1754_ = lean_apply_2(v_toPure_1749_, lean_box(0), v___x_1752_);
return v___x_1754_;
}
else
{
lean_object* v___f_1755_; size_t v___x_1756_; size_t v___x_1757_; lean_object* v___x_1758_; 
v___f_1755_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1755_, 0, v_logger_1746_);
v___x_1756_ = ((size_t)0ULL);
v___x_1757_ = lean_usize_of_nat(v___x_1751_);
v___x_1758_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1745_, v___f_1755_, v_log_1747_, v___x_1756_, v___x_1757_, v___x_1752_);
return v___x_1758_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_replay(lean_object* v_m_1759_, lean_object* v_inst_1760_, lean_object* v_logger_1761_, lean_object* v_log_1762_){
_start:
{
lean_object* v_toApplicative_1763_; lean_object* v_toPure_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; uint8_t v___x_1768_; 
v_toApplicative_1763_ = lean_ctor_get(v_inst_1760_, 0);
v_toPure_1764_ = lean_ctor_get(v_toApplicative_1763_, 1);
v___x_1765_ = lean_unsigned_to_nat(0u);
v___x_1766_ = lean_array_get_size(v_log_1762_);
v___x_1767_ = lean_box(0);
v___x_1768_ = lean_nat_dec_lt(v___x_1765_, v___x_1766_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1769_; 
lean_inc(v_toPure_1764_);
lean_dec_ref(v_log_1762_);
lean_dec(v_logger_1761_);
lean_dec_ref(v_inst_1760_);
v___x_1769_ = lean_apply_2(v_toPure_1764_, lean_box(0), v___x_1767_);
return v___x_1769_;
}
else
{
lean_object* v___f_1770_; size_t v___x_1771_; size_t v___x_1772_; lean_object* v___x_1773_; 
v___f_1770_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1770_, 0, v_logger_1761_);
v___x_1771_ = ((size_t)0ULL);
v___x_1772_ = lean_usize_of_nat(v___x_1766_);
v___x_1773_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1760_, v___f_1770_, v_log_1762_, v___x_1771_, v___x_1772_, v___x_1767_);
return v___x_1773_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_filter___lam__0(lean_object* v_f_1774_, lean_object* v_x1_1775_, lean_object* v_x2_1776_){
_start:
{
lean_object* v___x_1777_; uint8_t v___x_1778_; 
lean_inc_ref(v_x2_1776_);
v___x_1777_ = lean_apply_1(v_f_1774_, v_x2_1776_);
v___x_1778_ = lean_unbox(v___x_1777_);
if (v___x_1778_ == 0)
{
lean_dec_ref(v_x2_1776_);
return v_x1_1775_;
}
else
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_array_push(v_x1_1775_, v_x2_1776_);
return v___x_1779_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_filter(lean_object* v_f_1799_, lean_object* v_log_1800_){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; uint8_t v___x_1805_; 
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_array_get_size(v_log_1800_);
v___x_1803_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_1804_ = ((lean_object*)(l_Lake_Log_filter___closed__9));
v___x_1805_ = lean_nat_dec_lt(v___x_1801_, v___x_1802_);
if (v___x_1805_ == 0)
{
lean_dec_ref(v_log_1800_);
lean_dec_ref(v_f_1799_);
return v___x_1803_;
}
else
{
lean_object* v___f_1806_; size_t v___x_1807_; size_t v___x_1808_; lean_object* v___x_1809_; 
v___f_1806_ = lean_alloc_closure((void*)(l_Lake_Log_filter___lam__0), 3, 1);
lean_closure_set(v___f_1806_, 0, v_f_1799_);
v___x_1807_ = ((size_t)0ULL);
v___x_1808_ = lean_usize_of_nat(v___x_1802_);
v___x_1809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1804_, v___f_1806_, v_log_1800_, v___x_1807_, v___x_1808_, v___x_1803_);
return v___x_1809_;
}
}
}
LEAN_EXPORT uint8_t l_Lake_Log_any___lam__0(lean_object* v_f_1810_, lean_object* v_x_1811_){
_start:
{
lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1812_ = lean_apply_1(v_f_1810_, v_x_1811_);
v___x_1813_ = lean_unbox(v___x_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Lake_Log_any___lam__0___boxed(lean_object* v_f_1814_, lean_object* v_x_1815_){
_start:
{
uint8_t v_res_1816_; lean_object* v_r_1817_; 
v_res_1816_ = l_Lake_Log_any___lam__0(v_f_1814_, v_x_1815_);
v_r_1817_ = lean_box(v_res_1816_);
return v_r_1817_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_any(lean_object* v_f_1818_, lean_object* v_log_1819_){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1820_ = lean_unsigned_to_nat(0u);
v___x_1821_ = lean_array_get_size(v_log_1819_);
v___x_1822_ = ((lean_object*)(l_Lake_Log_filter___closed__9));
v___x_1823_ = lean_nat_dec_lt(v___x_1820_, v___x_1821_);
if (v___x_1823_ == 0)
{
lean_dec_ref(v_log_1819_);
lean_dec_ref(v_f_1818_);
return v___x_1823_;
}
else
{
if (v___x_1823_ == 0)
{
lean_dec_ref(v_log_1819_);
lean_dec_ref(v_f_1818_);
return v___x_1823_;
}
else
{
lean_object* v___f_1824_; size_t v___x_1825_; size_t v___x_1826_; lean_object* v___x_1827_; uint8_t v___x_1828_; 
v___f_1824_ = lean_alloc_closure((void*)(l_Lake_Log_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1824_, 0, v_f_1818_);
v___x_1825_ = ((size_t)0ULL);
v___x_1826_ = lean_usize_of_nat(v___x_1821_);
v___x_1827_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1822_, v___f_1824_, v_log_1819_, v___x_1825_, v___x_1826_);
v___x_1828_ = lean_unbox(v___x_1827_);
lean_dec(v___x_1827_);
return v___x_1828_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_any___boxed(lean_object* v_f_1829_, lean_object* v_log_1830_){
_start:
{
uint8_t v_res_1831_; lean_object* v_r_1832_; 
v_res_1831_ = l_Lake_Log_any(v_f_1829_, v_log_1830_);
v_r_1832_ = lean_box(v_res_1831_);
return v_r_1832_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0(lean_object* v_as_1833_, size_t v_i_1834_, size_t v_stop_1835_, uint8_t v_b_1836_){
_start:
{
uint8_t v___y_1838_; uint8_t v___x_1842_; 
v___x_1842_ = lean_usize_dec_eq(v_i_1834_, v_stop_1835_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; uint8_t v_level_1844_; uint8_t v___x_1845_; 
v___x_1843_ = lean_array_uget_borrowed(v_as_1833_, v_i_1834_);
v_level_1844_ = lean_ctor_get_uint8(v___x_1843_, sizeof(void*)*1);
v___x_1845_ = l_Lake_instOrdLogLevel_ord(v_b_1836_, v_level_1844_);
if (v___x_1845_ == 2)
{
v___y_1838_ = v_b_1836_;
goto v___jp_1837_;
}
else
{
v___y_1838_ = v_level_1844_;
goto v___jp_1837_;
}
}
else
{
return v_b_1836_;
}
v___jp_1837_:
{
size_t v___x_1839_; size_t v___x_1840_; 
v___x_1839_ = ((size_t)1ULL);
v___x_1840_ = lean_usize_add(v_i_1834_, v___x_1839_);
v_i_1834_ = v___x_1840_;
v_b_1836_ = v___y_1838_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0___boxed(lean_object* v_as_1846_, lean_object* v_i_1847_, lean_object* v_stop_1848_, lean_object* v_b_1849_){
_start:
{
size_t v_i_boxed_1850_; size_t v_stop_boxed_1851_; uint8_t v_b_boxed_1852_; uint8_t v_res_1853_; lean_object* v_r_1854_; 
v_i_boxed_1850_ = lean_unbox_usize(v_i_1847_);
lean_dec(v_i_1847_);
v_stop_boxed_1851_ = lean_unbox_usize(v_stop_1848_);
lean_dec(v_stop_1848_);
v_b_boxed_1852_ = lean_unbox(v_b_1849_);
v_res_1853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0(v_as_1846_, v_i_boxed_1850_, v_stop_boxed_1851_, v_b_boxed_1852_);
lean_dec_ref(v_as_1846_);
v_r_1854_ = lean_box(v_res_1853_);
return v_r_1854_;
}
}
LEAN_EXPORT uint8_t l_Lake_Log_maxLv(lean_object* v_log_1855_){
_start:
{
uint8_t v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v___x_1856_ = 0;
v___x_1857_ = lean_unsigned_to_nat(0u);
v___x_1858_ = lean_array_get_size(v_log_1855_);
v___x_1859_ = lean_nat_dec_lt(v___x_1857_, v___x_1858_);
if (v___x_1859_ == 0)
{
return v___x_1856_;
}
else
{
size_t v___x_1860_; size_t v___x_1861_; uint8_t v___x_1862_; 
v___x_1860_ = ((size_t)0ULL);
v___x_1861_ = lean_usize_of_nat(v___x_1858_);
v___x_1862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Log_maxLv_spec__0(v_log_1855_, v___x_1860_, v___x_1861_, v___x_1856_);
return v___x_1862_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Log_maxLv___boxed(lean_object* v_log_1863_){
_start:
{
uint8_t v_res_1864_; lean_object* v_r_1865_; 
v_res_1864_ = l_Lake_Log_maxLv(v_log_1863_);
lean_dec_ref(v_log_1863_);
v_r_1865_ = lean_box(v_res_1864_);
return v_r_1865_;
}
}
LEAN_EXPORT lean_object* l_Lake_pushLogEntry___redArg___lam__0(lean_object* v_e_1866_, lean_object* v_s_1867_){
_start:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1868_ = lean_box(0);
v___x_1869_ = lean_array_push(v_s_1867_, v_e_1866_);
v___x_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1868_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lake_pushLogEntry___redArg(lean_object* v_inst_1871_, lean_object* v_e_1872_){
_start:
{
lean_object* v_modifyGet_1873_; lean_object* v___f_1874_; lean_object* v___x_1875_; 
v_modifyGet_1873_ = lean_ctor_get(v_inst_1871_, 2);
lean_inc(v_modifyGet_1873_);
lean_dec_ref(v_inst_1871_);
v___f_1874_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1874_, 0, v_e_1872_);
v___x_1875_ = lean_apply_2(v_modifyGet_1873_, lean_box(0), v___f_1874_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l_Lake_pushLogEntry(lean_object* v_m_1876_, lean_object* v_inst_1877_, lean_object* v_e_1878_){
_start:
{
lean_object* v_modifyGet_1879_; lean_object* v___f_1880_; lean_object* v___x_1881_; 
v_modifyGet_1879_ = lean_ctor_get(v_inst_1877_, 2);
lean_inc(v_modifyGet_1879_);
lean_dec_ref(v_inst_1877_);
v___f_1880_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1880_, 0, v_e_1878_);
v___x_1881_ = lean_apply_2(v_modifyGet_1879_, lean_box(0), v___f_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_ofMonadState___redArg(lean_object* v_inst_1882_){
_start:
{
lean_object* v___x_1883_; 
v___x_1883_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry), 3, 2);
lean_closure_set(v___x_1883_, 0, lean_box(0));
lean_closure_set(v___x_1883_, 1, v_inst_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadLog_ofMonadState(lean_object* v_m_1884_, lean_object* v_inst_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry), 3, 2);
lean_closure_set(v___x_1886_, 0, lean_box(0));
lean_closure_set(v___x_1886_, 1, v_inst_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLog___redArg(lean_object* v_inst_1887_){
_start:
{
lean_object* v_get_1888_; 
v_get_1888_ = lean_ctor_get(v_inst_1887_, 0);
lean_inc(v_get_1888_);
return v_get_1888_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLog___redArg___boxed(lean_object* v_inst_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l_Lake_getLog___redArg(v_inst_1889_);
lean_dec_ref(v_inst_1889_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLog(lean_object* v_m_1891_, lean_object* v_inst_1892_){
_start:
{
lean_object* v_get_1893_; 
v_get_1893_ = lean_ctor_get(v_inst_1892_, 0);
lean_inc(v_get_1893_);
return v_get_1893_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLog___boxed(lean_object* v_m_1894_, lean_object* v_inst_1895_){
_start:
{
lean_object* v_res_1896_; 
v_res_1896_ = l_Lake_getLog(v_m_1894_, v_inst_1895_);
lean_dec_ref(v_inst_1895_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg___lam__0(lean_object* v_x_1897_){
_start:
{
lean_object* v___x_1898_; 
v___x_1898_ = lean_array_get_size(v_x_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg___lam__0___boxed(lean_object* v_x_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Lake_getLogPos___redArg___lam__0(v_x_1899_);
lean_dec_ref(v_x_1899_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLogPos___redArg(lean_object* v_inst_1902_, lean_object* v_inst_1903_){
_start:
{
lean_object* v_map_1904_; lean_object* v_get_1905_; lean_object* v___f_1906_; lean_object* v___x_1907_; 
v_map_1904_ = lean_ctor_get(v_inst_1902_, 0);
lean_inc(v_map_1904_);
lean_dec_ref(v_inst_1902_);
v_get_1905_ = lean_ctor_get(v_inst_1903_, 0);
lean_inc(v_get_1905_);
lean_dec_ref(v_inst_1903_);
v___f_1906_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_1907_ = lean_apply_4(v_map_1904_, lean_box(0), lean_box(0), v___f_1906_, v_get_1905_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lake_getLogPos(lean_object* v_m_1908_, lean_object* v_inst_1909_, lean_object* v_inst_1910_){
_start:
{
lean_object* v_map_1911_; lean_object* v_get_1912_; lean_object* v___f_1913_; lean_object* v___x_1914_; 
v_map_1911_ = lean_ctor_get(v_inst_1909_, 0);
lean_inc(v_map_1911_);
lean_dec_ref(v_inst_1909_);
v_get_1912_ = lean_ctor_get(v_inst_1910_, 0);
lean_inc(v_get_1912_);
lean_dec_ref(v_inst_1910_);
v___f_1913_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_1914_ = lean_apply_4(v_map_1911_, lean_box(0), lean_box(0), v___f_1913_, v_get_1912_);
return v___x_1914_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLog___redArg___lam__0(lean_object* v_log_1915_){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1916_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v_log_1915_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLog___redArg(lean_object* v_inst_1919_){
_start:
{
lean_object* v_modifyGet_1920_; lean_object* v___f_1921_; lean_object* v___x_1922_; 
v_modifyGet_1920_ = lean_ctor_get(v_inst_1919_, 2);
lean_inc(v_modifyGet_1920_);
lean_dec_ref(v_inst_1919_);
v___f_1921_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_1922_ = lean_apply_2(v_modifyGet_1920_, lean_box(0), v___f_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLog(lean_object* v_m_1923_, lean_object* v_inst_1924_){
_start:
{
lean_object* v_modifyGet_1925_; lean_object* v___f_1926_; lean_object* v___x_1927_; 
v_modifyGet_1925_ = lean_ctor_get(v_inst_1924_, 2);
lean_inc(v_modifyGet_1925_);
lean_dec_ref(v_inst_1924_);
v___f_1926_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_1927_ = lean_apply_2(v_modifyGet_1925_, lean_box(0), v___f_1926_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLogFrom___redArg___lam__0(lean_object* v_pos_1928_, lean_object* v_log_1929_){
_start:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1930_ = lean_array_get_size(v_log_1929_);
lean_inc(v_pos_1928_);
v___x_1931_ = l_Array_extract___redArg(v_log_1929_, v_pos_1928_, v___x_1930_);
v___x_1932_ = l_Array_shrink___redArg(v_log_1929_, v_pos_1928_);
lean_dec(v_pos_1928_);
v___x_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1931_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLogFrom___redArg(lean_object* v_inst_1934_, lean_object* v_pos_1935_){
_start:
{
lean_object* v_modifyGet_1936_; lean_object* v___f_1937_; lean_object* v___x_1938_; 
v_modifyGet_1936_ = lean_ctor_get(v_inst_1934_, 2);
lean_inc(v_modifyGet_1936_);
lean_dec_ref(v_inst_1934_);
v___f_1937_ = lean_alloc_closure((void*)(l_Lake_takeLogFrom___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1937_, 0, v_pos_1935_);
v___x_1938_ = lean_apply_2(v_modifyGet_1936_, lean_box(0), v___f_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT lean_object* l_Lake_takeLogFrom(lean_object* v_m_1939_, lean_object* v_inst_1940_, lean_object* v_pos_1941_){
_start:
{
lean_object* v_modifyGet_1942_; lean_object* v___f_1943_; lean_object* v___x_1944_; 
v_modifyGet_1942_ = lean_ctor_get(v_inst_1940_, 2);
lean_inc(v_modifyGet_1942_);
lean_dec_ref(v_inst_1940_);
v___f_1943_ = lean_alloc_closure((void*)(l_Lake_takeLogFrom___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1943_, 0, v_pos_1941_);
v___x_1944_ = lean_apply_2(v_modifyGet_1942_, lean_box(0), v___f_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg___lam__0(lean_object* v_pos_1945_, lean_object* v_s_1946_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1947_ = lean_box(0);
v___x_1948_ = l_Array_shrink___redArg(v_s_1946_, v_pos_1945_);
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1947_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg___lam__0___boxed(lean_object* v_pos_1950_, lean_object* v_s_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l_Lake_dropLogFrom___redArg___lam__0(v_pos_1950_, v_s_1951_);
lean_dec(v_pos_1950_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_Lake_dropLogFrom___redArg(lean_object* v_inst_1953_, lean_object* v_pos_1954_){
_start:
{
lean_object* v_modifyGet_1955_; lean_object* v___f_1956_; lean_object* v___x_1957_; 
v_modifyGet_1955_ = lean_ctor_get(v_inst_1953_, 2);
lean_inc(v_modifyGet_1955_);
lean_dec_ref(v_inst_1953_);
v___f_1956_ = lean_alloc_closure((void*)(l_Lake_dropLogFrom___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1956_, 0, v_pos_1954_);
v___x_1957_ = lean_apply_2(v_modifyGet_1955_, lean_box(0), v___f_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l_Lake_dropLogFrom(lean_object* v_m_1958_, lean_object* v_inst_1959_, lean_object* v_pos_1960_){
_start:
{
lean_object* v_modifyGet_1961_; lean_object* v___f_1962_; lean_object* v___x_1963_; 
v_modifyGet_1961_ = lean_ctor_get(v_inst_1959_, 2);
lean_inc(v_modifyGet_1961_);
lean_dec_ref(v_inst_1959_);
v___f_1962_ = lean_alloc_closure((void*)(l_Lake_dropLogFrom___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1962_, 0, v_pos_1960_);
v___x_1963_ = lean_apply_2(v_modifyGet_1961_, lean_box(0), v___f_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__1(lean_object* v_iniPos_1964_, lean_object* v_toPure_1965_, lean_object* v_log_1966_){
_start:
{
lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1967_ = lean_array_get_size(v_log_1966_);
v___x_1968_ = l_Array_extract___redArg(v_log_1966_, v_iniPos_1964_, v___x_1967_);
v___x_1969_ = lean_apply_2(v_toPure_1965_, lean_box(0), v___x_1968_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__1___boxed(lean_object* v_iniPos_1970_, lean_object* v_toPure_1971_, lean_object* v_log_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_Lake_extractLog___redArg___lam__1(v_iniPos_1970_, v_toPure_1971_, v_log_1972_);
lean_dec_ref(v_log_1972_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__0(lean_object* v_toBind_1974_, lean_object* v_get_1975_, lean_object* v___f_1976_, lean_object* v_____r_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_apply_4(v_toBind_1974_, lean_box(0), lean_box(0), v_get_1975_, v___f_1976_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg___lam__2(lean_object* v_toPure_1979_, lean_object* v_toBind_1980_, lean_object* v_get_1981_, lean_object* v_x_1982_, lean_object* v_iniPos_1983_){
_start:
{
lean_object* v___f_1984_; lean_object* v___f_1985_; lean_object* v___x_1986_; 
v___f_1984_ = lean_alloc_closure((void*)(l_Lake_extractLog___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1984_, 0, v_iniPos_1983_);
lean_closure_set(v___f_1984_, 1, v_toPure_1979_);
lean_inc(v_toBind_1980_);
v___f_1985_ = lean_alloc_closure((void*)(l_Lake_extractLog___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1985_, 0, v_toBind_1980_);
lean_closure_set(v___f_1985_, 1, v_get_1981_);
lean_closure_set(v___f_1985_, 2, v___f_1984_);
v___x_1986_ = lean_apply_4(v_toBind_1980_, lean_box(0), lean_box(0), v_x_1982_, v___f_1985_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog___redArg(lean_object* v_inst_1987_, lean_object* v_inst_1988_, lean_object* v_x_1989_){
_start:
{
lean_object* v_toApplicative_1990_; lean_object* v_toFunctor_1991_; lean_object* v_toBind_1992_; lean_object* v_toPure_1993_; lean_object* v_map_1994_; lean_object* v_get_1995_; lean_object* v___f_1996_; lean_object* v___f_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_toApplicative_1990_ = lean_ctor_get(v_inst_1987_, 0);
lean_inc_ref(v_toApplicative_1990_);
v_toFunctor_1991_ = lean_ctor_get(v_toApplicative_1990_, 0);
lean_inc_ref(v_toFunctor_1991_);
v_toBind_1992_ = lean_ctor_get(v_inst_1987_, 1);
lean_inc_n(v_toBind_1992_, 2);
lean_dec_ref(v_inst_1987_);
v_toPure_1993_ = lean_ctor_get(v_toApplicative_1990_, 1);
lean_inc(v_toPure_1993_);
lean_dec_ref(v_toApplicative_1990_);
v_map_1994_ = lean_ctor_get(v_toFunctor_1991_, 0);
lean_inc(v_map_1994_);
lean_dec_ref(v_toFunctor_1991_);
v_get_1995_ = lean_ctor_get(v_inst_1988_, 0);
lean_inc_n(v_get_1995_, 2);
lean_dec_ref(v_inst_1988_);
v___f_1996_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_1997_ = lean_alloc_closure((void*)(l_Lake_extractLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1997_, 0, v_toPure_1993_);
lean_closure_set(v___f_1997_, 1, v_toBind_1992_);
lean_closure_set(v___f_1997_, 2, v_get_1995_);
lean_closure_set(v___f_1997_, 3, v_x_1989_);
v___x_1998_ = lean_apply_4(v_map_1994_, lean_box(0), lean_box(0), v___f_1996_, v_get_1995_);
v___x_1999_ = lean_apply_4(v_toBind_1992_, lean_box(0), lean_box(0), v___x_1998_, v___f_1997_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_Lake_extractLog(lean_object* v_m_2000_, lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_x_2003_){
_start:
{
lean_object* v_toApplicative_2004_; lean_object* v_toFunctor_2005_; lean_object* v_toBind_2006_; lean_object* v_toPure_2007_; lean_object* v_map_2008_; lean_object* v_get_2009_; lean_object* v___f_2010_; lean_object* v___f_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v_toApplicative_2004_ = lean_ctor_get(v_inst_2001_, 0);
lean_inc_ref(v_toApplicative_2004_);
v_toFunctor_2005_ = lean_ctor_get(v_toApplicative_2004_, 0);
lean_inc_ref(v_toFunctor_2005_);
v_toBind_2006_ = lean_ctor_get(v_inst_2001_, 1);
lean_inc_n(v_toBind_2006_, 2);
lean_dec_ref(v_inst_2001_);
v_toPure_2007_ = lean_ctor_get(v_toApplicative_2004_, 1);
lean_inc(v_toPure_2007_);
lean_dec_ref(v_toApplicative_2004_);
v_map_2008_ = lean_ctor_get(v_toFunctor_2005_, 0);
lean_inc(v_map_2008_);
lean_dec_ref(v_toFunctor_2005_);
v_get_2009_ = lean_ctor_get(v_inst_2002_, 0);
lean_inc_n(v_get_2009_, 2);
lean_dec_ref(v_inst_2002_);
v___f_2010_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2011_ = lean_alloc_closure((void*)(l_Lake_extractLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2011_, 0, v_toPure_2007_);
lean_closure_set(v___f_2011_, 1, v_toBind_2006_);
lean_closure_set(v___f_2011_, 2, v_get_2009_);
lean_closure_set(v___f_2011_, 3, v_x_2003_);
v___x_2012_ = lean_apply_4(v_map_2008_, lean_box(0), lean_box(0), v___f_2010_, v_get_2009_);
v___x_2013_ = lean_apply_4(v_toBind_2006_, lean_box(0), lean_box(0), v___x_2012_, v___f_2011_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__1(lean_object* v_iniPos_2014_, lean_object* v_a_2015_, lean_object* v_toPure_2016_, lean_object* v_log_2017_){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2018_ = lean_array_get_size(v_log_2017_);
v___x_2019_ = l_Array_extract___redArg(v_log_2017_, v_iniPos_2014_, v___x_2018_);
v___x_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2020_, 0, v_a_2015_);
lean_ctor_set(v___x_2020_, 1, v___x_2019_);
v___x_2021_ = lean_apply_2(v_toPure_2016_, lean_box(0), v___x_2020_);
return v___x_2021_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__1___boxed(lean_object* v_iniPos_2022_, lean_object* v_a_2023_, lean_object* v_toPure_2024_, lean_object* v_log_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l_Lake_withExtractLog___redArg___lam__1(v_iniPos_2022_, v_a_2023_, v_toPure_2024_, v_log_2025_);
lean_dec_ref(v_log_2025_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__0(lean_object* v_iniPos_2027_, lean_object* v_toPure_2028_, lean_object* v_toBind_2029_, lean_object* v_get_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v___f_2032_; lean_object* v___x_2033_; 
v___f_2032_ = lean_alloc_closure((void*)(l_Lake_withExtractLog___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2032_, 0, v_iniPos_2027_);
lean_closure_set(v___f_2032_, 1, v_a_2031_);
lean_closure_set(v___f_2032_, 2, v_toPure_2028_);
v___x_2033_ = lean_apply_4(v_toBind_2029_, lean_box(0), lean_box(0), v_get_2030_, v___f_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg___lam__2(lean_object* v_toPure_2034_, lean_object* v_toBind_2035_, lean_object* v_get_2036_, lean_object* v_x_2037_, lean_object* v_iniPos_2038_){
_start:
{
lean_object* v___f_2039_; lean_object* v___x_2040_; 
lean_inc(v_toBind_2035_);
v___f_2039_ = lean_alloc_closure((void*)(l_Lake_withExtractLog___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2039_, 0, v_iniPos_2038_);
lean_closure_set(v___f_2039_, 1, v_toPure_2034_);
lean_closure_set(v___f_2039_, 2, v_toBind_2035_);
lean_closure_set(v___f_2039_, 3, v_get_2036_);
v___x_2040_ = lean_apply_4(v_toBind_2035_, lean_box(0), lean_box(0), v_x_2037_, v___f_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog___redArg(lean_object* v_inst_2041_, lean_object* v_inst_2042_, lean_object* v_x_2043_){
_start:
{
lean_object* v_toApplicative_2044_; lean_object* v_toFunctor_2045_; lean_object* v_toBind_2046_; lean_object* v_toPure_2047_; lean_object* v_map_2048_; lean_object* v_get_2049_; lean_object* v___f_2050_; lean_object* v___f_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v_toApplicative_2044_ = lean_ctor_get(v_inst_2041_, 0);
lean_inc_ref(v_toApplicative_2044_);
v_toFunctor_2045_ = lean_ctor_get(v_toApplicative_2044_, 0);
lean_inc_ref(v_toFunctor_2045_);
v_toBind_2046_ = lean_ctor_get(v_inst_2041_, 1);
lean_inc_n(v_toBind_2046_, 2);
lean_dec_ref(v_inst_2041_);
v_toPure_2047_ = lean_ctor_get(v_toApplicative_2044_, 1);
lean_inc(v_toPure_2047_);
lean_dec_ref(v_toApplicative_2044_);
v_map_2048_ = lean_ctor_get(v_toFunctor_2045_, 0);
lean_inc(v_map_2048_);
lean_dec_ref(v_toFunctor_2045_);
v_get_2049_ = lean_ctor_get(v_inst_2042_, 0);
lean_inc_n(v_get_2049_, 2);
lean_dec_ref(v_inst_2042_);
v___f_2050_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2051_ = lean_alloc_closure((void*)(l_Lake_withExtractLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2051_, 0, v_toPure_2047_);
lean_closure_set(v___f_2051_, 1, v_toBind_2046_);
lean_closure_set(v___f_2051_, 2, v_get_2049_);
lean_closure_set(v___f_2051_, 3, v_x_2043_);
v___x_2052_ = lean_apply_4(v_map_2048_, lean_box(0), lean_box(0), v___f_2050_, v_get_2049_);
v___x_2053_ = lean_apply_4(v_toBind_2046_, lean_box(0), lean_box(0), v___x_2052_, v___f_2051_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l_Lake_withExtractLog(lean_object* v_m_2054_, lean_object* v_00_u03b1_2055_, lean_object* v_inst_2056_, lean_object* v_inst_2057_, lean_object* v_x_2058_){
_start:
{
lean_object* v_toApplicative_2059_; lean_object* v_toFunctor_2060_; lean_object* v_toBind_2061_; lean_object* v_toPure_2062_; lean_object* v_map_2063_; lean_object* v_get_2064_; lean_object* v___f_2065_; lean_object* v___f_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v_toApplicative_2059_ = lean_ctor_get(v_inst_2056_, 0);
lean_inc_ref(v_toApplicative_2059_);
v_toFunctor_2060_ = lean_ctor_get(v_toApplicative_2059_, 0);
lean_inc_ref(v_toFunctor_2060_);
v_toBind_2061_ = lean_ctor_get(v_inst_2056_, 1);
lean_inc_n(v_toBind_2061_, 2);
lean_dec_ref(v_inst_2056_);
v_toPure_2062_ = lean_ctor_get(v_toApplicative_2059_, 1);
lean_inc(v_toPure_2062_);
lean_dec_ref(v_toApplicative_2059_);
v_map_2063_ = lean_ctor_get(v_toFunctor_2060_, 0);
lean_inc(v_map_2063_);
lean_dec_ref(v_toFunctor_2060_);
v_get_2064_ = lean_ctor_get(v_inst_2057_, 0);
lean_inc_n(v_get_2064_, 2);
lean_dec_ref(v_inst_2057_);
v___f_2065_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2066_ = lean_alloc_closure((void*)(l_Lake_withExtractLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2066_, 0, v_toPure_2062_);
lean_closure_set(v___f_2066_, 1, v_toBind_2061_);
lean_closure_set(v___f_2066_, 2, v_get_2064_);
lean_closure_set(v___f_2066_, 3, v_x_2058_);
v___x_2067_ = lean_apply_4(v_map_2063_, lean_box(0), lean_box(0), v___f_2065_, v_get_2064_);
v___x_2068_ = lean_apply_4(v_toBind_2061_, lean_box(0), lean_box(0), v___x_2067_, v___f_2066_);
return v___x_2068_;
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__1(lean_object* v_iniPos_2069_, lean_object* v_inst_2070_, lean_object* v_toPure_2071_, lean_object* v_a_2072_, lean_object* v_endPos_2073_){
_start:
{
uint8_t v___x_2074_; 
v___x_2074_ = lean_nat_dec_eq(v_iniPos_2069_, v_endPos_2073_);
if (v___x_2074_ == 0)
{
lean_object* v_throw_2075_; lean_object* v___x_2076_; 
lean_dec(v_a_2072_);
lean_dec(v_toPure_2071_);
v_throw_2075_ = lean_ctor_get(v_inst_2070_, 0);
lean_inc(v_throw_2075_);
lean_dec_ref(v_inst_2070_);
v___x_2076_ = lean_apply_2(v_throw_2075_, lean_box(0), v_iniPos_2069_);
return v___x_2076_;
}
else
{
lean_object* v___x_2077_; 
lean_dec_ref(v_inst_2070_);
lean_dec(v_iniPos_2069_);
v___x_2077_ = lean_apply_2(v_toPure_2071_, lean_box(0), v_a_2072_);
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__1___boxed(lean_object* v_iniPos_2078_, lean_object* v_inst_2079_, lean_object* v_toPure_2080_, lean_object* v_a_2081_, lean_object* v_endPos_2082_){
_start:
{
lean_object* v_res_2083_; 
v_res_2083_ = l_Lake_throwIfLogs___redArg___lam__1(v_iniPos_2078_, v_inst_2079_, v_toPure_2080_, v_a_2081_, v_endPos_2082_);
lean_dec(v_endPos_2082_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__0(lean_object* v_iniPos_2084_, lean_object* v_inst_2085_, lean_object* v_toPure_2086_, lean_object* v_toBind_2087_, lean_object* v___x_2088_, lean_object* v_a_2089_){
_start:
{
lean_object* v___f_2090_; lean_object* v___x_2091_; 
v___f_2090_ = lean_alloc_closure((void*)(l_Lake_throwIfLogs___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2090_, 0, v_iniPos_2084_);
lean_closure_set(v___f_2090_, 1, v_inst_2085_);
lean_closure_set(v___f_2090_, 2, v_toPure_2086_);
lean_closure_set(v___f_2090_, 3, v_a_2089_);
v___x_2091_ = lean_apply_4(v_toBind_2087_, lean_box(0), lean_box(0), v___x_2088_, v___f_2090_);
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg___lam__2(lean_object* v_inst_2092_, lean_object* v_toPure_2093_, lean_object* v_toBind_2094_, lean_object* v___x_2095_, lean_object* v_x_2096_, lean_object* v_iniPos_2097_){
_start:
{
lean_object* v___f_2098_; lean_object* v___x_2099_; 
lean_inc(v_toBind_2094_);
v___f_2098_ = lean_alloc_closure((void*)(l_Lake_throwIfLogs___redArg___lam__0), 6, 5);
lean_closure_set(v___f_2098_, 0, v_iniPos_2097_);
lean_closure_set(v___f_2098_, 1, v_inst_2092_);
lean_closure_set(v___f_2098_, 2, v_toPure_2093_);
lean_closure_set(v___f_2098_, 3, v_toBind_2094_);
lean_closure_set(v___f_2098_, 4, v___x_2095_);
v___x_2099_ = lean_apply_4(v_toBind_2094_, lean_box(0), lean_box(0), v_x_2096_, v___f_2098_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs___redArg(lean_object* v_inst_2100_, lean_object* v_inst_2101_, lean_object* v_inst_2102_, lean_object* v_x_2103_){
_start:
{
lean_object* v_toApplicative_2104_; lean_object* v_toFunctor_2105_; lean_object* v_toBind_2106_; lean_object* v_toPure_2107_; lean_object* v_map_2108_; lean_object* v_get_2109_; lean_object* v___f_2110_; lean_object* v___x_2111_; lean_object* v___f_2112_; lean_object* v___x_2113_; 
v_toApplicative_2104_ = lean_ctor_get(v_inst_2100_, 0);
lean_inc_ref(v_toApplicative_2104_);
v_toFunctor_2105_ = lean_ctor_get(v_toApplicative_2104_, 0);
lean_inc_ref(v_toFunctor_2105_);
v_toBind_2106_ = lean_ctor_get(v_inst_2100_, 1);
lean_inc_n(v_toBind_2106_, 2);
lean_dec_ref(v_inst_2100_);
v_toPure_2107_ = lean_ctor_get(v_toApplicative_2104_, 1);
lean_inc(v_toPure_2107_);
lean_dec_ref(v_toApplicative_2104_);
v_map_2108_ = lean_ctor_get(v_toFunctor_2105_, 0);
lean_inc(v_map_2108_);
lean_dec_ref(v_toFunctor_2105_);
v_get_2109_ = lean_ctor_get(v_inst_2101_, 0);
lean_inc(v_get_2109_);
lean_dec_ref(v_inst_2101_);
v___f_2110_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_2111_ = lean_apply_4(v_map_2108_, lean_box(0), lean_box(0), v___f_2110_, v_get_2109_);
lean_inc(v___x_2111_);
v___f_2112_ = lean_alloc_closure((void*)(l_Lake_throwIfLogs___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2112_, 0, v_inst_2102_);
lean_closure_set(v___f_2112_, 1, v_toPure_2107_);
lean_closure_set(v___f_2112_, 2, v_toBind_2106_);
lean_closure_set(v___f_2112_, 3, v___x_2111_);
lean_closure_set(v___f_2112_, 4, v_x_2103_);
v___x_2113_ = lean_apply_4(v_toBind_2106_, lean_box(0), lean_box(0), v___x_2111_, v___f_2112_);
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l_Lake_throwIfLogs(lean_object* v_m_2114_, lean_object* v_00_u03b1_2115_, lean_object* v_inst_2116_, lean_object* v_inst_2117_, lean_object* v_inst_2118_, lean_object* v_x_2119_){
_start:
{
lean_object* v_toApplicative_2120_; lean_object* v_toFunctor_2121_; lean_object* v_toBind_2122_; lean_object* v_toPure_2123_; lean_object* v_map_2124_; lean_object* v_get_2125_; lean_object* v___f_2126_; lean_object* v___x_2127_; lean_object* v___f_2128_; lean_object* v___x_2129_; 
v_toApplicative_2120_ = lean_ctor_get(v_inst_2116_, 0);
lean_inc_ref(v_toApplicative_2120_);
v_toFunctor_2121_ = lean_ctor_get(v_toApplicative_2120_, 0);
lean_inc_ref(v_toFunctor_2121_);
v_toBind_2122_ = lean_ctor_get(v_inst_2116_, 1);
lean_inc_n(v_toBind_2122_, 2);
lean_dec_ref(v_inst_2116_);
v_toPure_2123_ = lean_ctor_get(v_toApplicative_2120_, 1);
lean_inc(v_toPure_2123_);
lean_dec_ref(v_toApplicative_2120_);
v_map_2124_ = lean_ctor_get(v_toFunctor_2121_, 0);
lean_inc(v_map_2124_);
lean_dec_ref(v_toFunctor_2121_);
v_get_2125_ = lean_ctor_get(v_inst_2117_, 0);
lean_inc(v_get_2125_);
lean_dec_ref(v_inst_2117_);
v___f_2126_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_2127_ = lean_apply_4(v_map_2124_, lean_box(0), lean_box(0), v___f_2126_, v_get_2125_);
lean_inc(v___x_2127_);
v___f_2128_ = lean_alloc_closure((void*)(l_Lake_throwIfLogs___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2128_, 0, v_inst_2118_);
lean_closure_set(v___f_2128_, 1, v_toPure_2123_);
lean_closure_set(v___f_2128_, 2, v_toBind_2122_);
lean_closure_set(v___f_2128_, 3, v___x_2127_);
lean_closure_set(v___f_2128_, 4, v_x_2119_);
v___x_2129_ = lean_apply_4(v_toBind_2122_, lean_box(0), lean_box(0), v___x_2127_, v___f_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__1(lean_object* v_throw_2130_, lean_object* v_iniPos_2131_, lean_object* v_x_2132_){
_start:
{
lean_object* v___x_2133_; 
v___x_2133_ = lean_apply_2(v_throw_2130_, lean_box(0), v_iniPos_2131_);
return v___x_2133_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__1___boxed(lean_object* v_throw_2134_, lean_object* v_iniPos_2135_, lean_object* v_x_2136_){
_start:
{
lean_object* v_res_2137_; 
v_res_2137_ = l_Lake_withLogErrorPos___redArg___lam__1(v_throw_2134_, v_iniPos_2135_, v_x_2136_);
lean_dec(v_x_2136_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg___lam__0(lean_object* v_inst_2138_, lean_object* v_self_2139_, lean_object* v_iniPos_2140_){
_start:
{
lean_object* v_throw_2141_; lean_object* v_tryCatch_2142_; lean_object* v___f_2143_; lean_object* v___x_2144_; 
v_throw_2141_ = lean_ctor_get(v_inst_2138_, 0);
lean_inc(v_throw_2141_);
v_tryCatch_2142_ = lean_ctor_get(v_inst_2138_, 1);
lean_inc(v_tryCatch_2142_);
lean_dec_ref(v_inst_2138_);
v___f_2143_ = lean_alloc_closure((void*)(l_Lake_withLogErrorPos___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2143_, 0, v_throw_2141_);
lean_closure_set(v___f_2143_, 1, v_iniPos_2140_);
v___x_2144_ = lean_apply_3(v_tryCatch_2142_, lean_box(0), v_self_2139_, v___f_2143_);
return v___x_2144_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos___redArg(lean_object* v_inst_2145_, lean_object* v_inst_2146_, lean_object* v_inst_2147_, lean_object* v_self_2148_){
_start:
{
lean_object* v_toApplicative_2149_; lean_object* v_toFunctor_2150_; lean_object* v_toBind_2151_; lean_object* v_map_2152_; lean_object* v_get_2153_; lean_object* v___f_2154_; lean_object* v___f_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v_toApplicative_2149_ = lean_ctor_get(v_inst_2145_, 0);
v_toFunctor_2150_ = lean_ctor_get(v_toApplicative_2149_, 0);
lean_inc_ref(v_toFunctor_2150_);
v_toBind_2151_ = lean_ctor_get(v_inst_2145_, 1);
lean_inc(v_toBind_2151_);
lean_dec_ref(v_inst_2145_);
v_map_2152_ = lean_ctor_get(v_toFunctor_2150_, 0);
lean_inc(v_map_2152_);
lean_dec_ref(v_toFunctor_2150_);
v_get_2153_ = lean_ctor_get(v_inst_2146_, 0);
lean_inc(v_get_2153_);
lean_dec_ref(v_inst_2146_);
v___f_2154_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2155_ = lean_alloc_closure((void*)(l_Lake_withLogErrorPos___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2155_, 0, v_inst_2147_);
lean_closure_set(v___f_2155_, 1, v_self_2148_);
v___x_2156_ = lean_apply_4(v_map_2152_, lean_box(0), lean_box(0), v___f_2154_, v_get_2153_);
v___x_2157_ = lean_apply_4(v_toBind_2151_, lean_box(0), lean_box(0), v___x_2156_, v___f_2155_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLogErrorPos(lean_object* v_m_2158_, lean_object* v_00_u03b1_2159_, lean_object* v_inst_2160_, lean_object* v_inst_2161_, lean_object* v_inst_2162_, lean_object* v_self_2163_){
_start:
{
lean_object* v_toApplicative_2164_; lean_object* v_toFunctor_2165_; lean_object* v_toBind_2166_; lean_object* v_map_2167_; lean_object* v_get_2168_; lean_object* v___f_2169_; lean_object* v___f_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v_toApplicative_2164_ = lean_ctor_get(v_inst_2160_, 0);
v_toFunctor_2165_ = lean_ctor_get(v_toApplicative_2164_, 0);
lean_inc_ref(v_toFunctor_2165_);
v_toBind_2166_ = lean_ctor_get(v_inst_2160_, 1);
lean_inc(v_toBind_2166_);
lean_dec_ref(v_inst_2160_);
v_map_2167_ = lean_ctor_get(v_toFunctor_2165_, 0);
lean_inc(v_map_2167_);
lean_dec_ref(v_toFunctor_2165_);
v_get_2168_ = lean_ctor_get(v_inst_2161_, 0);
lean_inc(v_get_2168_);
lean_dec_ref(v_inst_2161_);
v___f_2169_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2170_ = lean_alloc_closure((void*)(l_Lake_withLogErrorPos___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2170_, 0, v_inst_2162_);
lean_closure_set(v___f_2170_, 1, v_self_2163_);
v___x_2171_ = lean_apply_4(v_map_2167_, lean_box(0), lean_box(0), v___f_2169_, v_get_2168_);
v___x_2172_ = lean_apply_4(v_toBind_2166_, lean_box(0), lean_box(0), v___x_2171_, v___f_2170_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__1(lean_object* v_toPure_2173_, lean_object* v_x_2174_){
_start:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2175_ = lean_box(0);
v___x_2176_ = lean_apply_2(v_toPure_2173_, lean_box(0), v___x_2175_);
return v___x_2176_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__1___boxed(lean_object* v_toPure_2177_, lean_object* v_x_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l_Lake_errorWithLog___redArg___lam__1(v_toPure_2177_, v_x_2178_);
lean_dec(v_x_2178_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__0(lean_object* v_throw_2180_, lean_object* v_iniPos_2181_, lean_object* v_____r_2182_){
_start:
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_apply_2(v_throw_2180_, lean_box(0), v_iniPos_2181_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg___lam__2(lean_object* v_inst_2184_, lean_object* v_self_2185_, lean_object* v___f_2186_, lean_object* v_toBind_2187_, lean_object* v_iniPos_2188_){
_start:
{
lean_object* v_throw_2189_; lean_object* v_tryCatch_2190_; lean_object* v___f_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v_throw_2189_ = lean_ctor_get(v_inst_2184_, 0);
lean_inc(v_throw_2189_);
v_tryCatch_2190_ = lean_ctor_get(v_inst_2184_, 1);
lean_inc(v_tryCatch_2190_);
lean_dec_ref(v_inst_2184_);
v___f_2191_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2191_, 0, v_throw_2189_);
lean_closure_set(v___f_2191_, 1, v_iniPos_2188_);
v___x_2192_ = lean_apply_3(v_tryCatch_2190_, lean_box(0), v_self_2185_, v___f_2186_);
v___x_2193_ = lean_apply_4(v_toBind_2187_, lean_box(0), lean_box(0), v___x_2192_, v___f_2191_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog___redArg(lean_object* v_inst_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_self_2197_){
_start:
{
lean_object* v_toApplicative_2198_; lean_object* v_toFunctor_2199_; lean_object* v_toBind_2200_; lean_object* v_toPure_2201_; lean_object* v_map_2202_; lean_object* v_get_2203_; lean_object* v___f_2204_; lean_object* v___f_2205_; lean_object* v___f_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v_toApplicative_2198_ = lean_ctor_get(v_inst_2194_, 0);
lean_inc_ref(v_toApplicative_2198_);
v_toFunctor_2199_ = lean_ctor_get(v_toApplicative_2198_, 0);
lean_inc_ref(v_toFunctor_2199_);
v_toBind_2200_ = lean_ctor_get(v_inst_2194_, 1);
lean_inc_n(v_toBind_2200_, 2);
lean_dec_ref(v_inst_2194_);
v_toPure_2201_ = lean_ctor_get(v_toApplicative_2198_, 1);
lean_inc(v_toPure_2201_);
lean_dec_ref(v_toApplicative_2198_);
v_map_2202_ = lean_ctor_get(v_toFunctor_2199_, 0);
lean_inc(v_map_2202_);
lean_dec_ref(v_toFunctor_2199_);
v_get_2203_ = lean_ctor_get(v_inst_2195_, 0);
lean_inc(v_get_2203_);
lean_dec_ref(v_inst_2195_);
v___f_2204_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2205_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2205_, 0, v_toPure_2201_);
v___f_2206_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2206_, 0, v_inst_2196_);
lean_closure_set(v___f_2206_, 1, v_self_2197_);
lean_closure_set(v___f_2206_, 2, v___f_2205_);
lean_closure_set(v___f_2206_, 3, v_toBind_2200_);
v___x_2207_ = lean_apply_4(v_map_2202_, lean_box(0), lean_box(0), v___f_2204_, v_get_2203_);
v___x_2208_ = lean_apply_4(v_toBind_2200_, lean_box(0), lean_box(0), v___x_2207_, v___f_2206_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Lake_errorWithLog(lean_object* v_m_2209_, lean_object* v_00_u03b2_2210_, lean_object* v_inst_2211_, lean_object* v_inst_2212_, lean_object* v_inst_2213_, lean_object* v_self_2214_){
_start:
{
lean_object* v_toApplicative_2215_; lean_object* v_toFunctor_2216_; lean_object* v_toBind_2217_; lean_object* v_toPure_2218_; lean_object* v_map_2219_; lean_object* v_get_2220_; lean_object* v___f_2221_; lean_object* v___f_2222_; lean_object* v___f_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; 
v_toApplicative_2215_ = lean_ctor_get(v_inst_2211_, 0);
lean_inc_ref(v_toApplicative_2215_);
v_toFunctor_2216_ = lean_ctor_get(v_toApplicative_2215_, 0);
lean_inc_ref(v_toFunctor_2216_);
v_toBind_2217_ = lean_ctor_get(v_inst_2211_, 1);
lean_inc_n(v_toBind_2217_, 2);
lean_dec_ref(v_inst_2211_);
v_toPure_2218_ = lean_ctor_get(v_toApplicative_2215_, 1);
lean_inc(v_toPure_2218_);
lean_dec_ref(v_toApplicative_2215_);
v_map_2219_ = lean_ctor_get(v_toFunctor_2216_, 0);
lean_inc(v_map_2219_);
lean_dec_ref(v_toFunctor_2216_);
v_get_2220_ = lean_ctor_get(v_inst_2212_, 0);
lean_inc(v_get_2220_);
lean_dec_ref(v_inst_2212_);
v___f_2221_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2222_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2222_, 0, v_toPure_2218_);
v___f_2223_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2223_, 0, v_inst_2213_);
lean_closure_set(v___f_2223_, 1, v_self_2214_);
lean_closure_set(v___f_2223_, 2, v___f_2222_);
lean_closure_set(v___f_2223_, 3, v_toBind_2217_);
v___x_2224_ = lean_apply_4(v_map_2219_, lean_box(0), lean_box(0), v___f_2221_, v_get_2220_);
v___x_2225_ = lean_apply_4(v_toBind_2217_, lean_box(0), lean_box(0), v___x_2224_, v___f_2223_);
return v___x_2225_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__0(lean_object* v_x_2226_){
_start:
{
lean_object* v_fst_2227_; 
v_fst_2227_ = lean_ctor_get(v_x_2226_, 0);
lean_inc(v_fst_2227_);
return v_fst_2227_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__0___boxed(lean_object* v_x_2228_){
_start:
{
lean_object* v_res_2229_; 
v_res_2229_ = l_Lake_withLoggedIO___redArg___lam__0(v_x_2228_);
lean_dec_ref(v_x_2228_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__1(lean_object* v_buf_2230_){
_start:
{
lean_object* v___x_2232_; 
v___x_2232_ = lean_st_ref_get(v_buf_2230_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__1___boxed(lean_object* v_buf_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v_res_2235_; 
v_res_2235_ = l_Lake_withLoggedIO___redArg___lam__1(v_buf_2233_);
lean_dec(v_buf_2233_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__2(lean_object* v_toPure_2236_, lean_object* v_a_2237_, lean_object* v_____r_2238_){
_start:
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_apply_2(v_toPure_2236_, lean_box(0), v_a_2237_);
return v___x_2239_;
}
}
static lean_object* _init_l_Lake_withLoggedIO___redArg___lam__3___closed__4(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2244_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___lam__3___closed__3));
v___x_2245_ = lean_unsigned_to_nat(46u);
v___x_2246_ = lean_unsigned_to_nat(193u);
v___x_2247_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___lam__3___closed__2));
v___x_2248_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___lam__3___closed__1));
v___x_2249_ = l_mkPanicMessageWithDecl(v___x_2248_, v___x_2247_, v___x_2246_, v___x_2245_, v___x_2244_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__3(lean_object* v___x_2250_, lean_object* v_inst_2251_, lean_object* v_toBind_2252_, lean_object* v___f_2253_, lean_object* v_toPure_2254_, lean_object* v_a_2255_, lean_object* v_buf_2256_){
_start:
{
lean_object* v___y_2258_; lean_object* v_data_2271_; uint8_t v___x_2272_; 
v_data_2271_ = lean_ctor_get(v_buf_2256_, 0);
lean_inc_ref(v_data_2271_);
lean_dec_ref(v_buf_2256_);
v___x_2272_ = lean_string_validate_utf8(v_data_2271_);
if (v___x_2272_ == 0)
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
lean_dec_ref(v_data_2271_);
v___x_2273_ = ((lean_object*)(l_Lake_instInhabitedLogEntry_default___closed__0));
v___x_2274_ = lean_obj_once(&l_Lake_withLoggedIO___redArg___lam__3___closed__4, &l_Lake_withLoggedIO___redArg___lam__3___closed__4_once, _init_l_Lake_withLoggedIO___redArg___lam__3___closed__4);
v___x_2275_ = l_panic___redArg(v___x_2273_, v___x_2274_);
v___y_2258_ = v___x_2275_;
goto v___jp_2257_;
}
else
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_string_from_utf8_unchecked(v_data_2271_);
v___y_2258_ = v___x_2276_;
goto v___jp_2257_;
}
v___jp_2257_:
{
lean_object* v___x_2259_; uint8_t v___x_2260_; 
v___x_2259_ = lean_string_utf8_byte_size(v___y_2258_);
v___x_2260_ = lean_nat_dec_eq(v___x_2259_, v___x_2250_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; uint8_t v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; 
lean_dec(v_a_2255_);
lean_dec(v_toPure_2254_);
v___x_2261_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___lam__3___closed__0));
v___x_2262_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2262_, 0, v___y_2258_);
lean_ctor_set(v___x_2262_, 1, v___x_2250_);
lean_ctor_set(v___x_2262_, 2, v___x_2259_);
v___x_2263_ = l_String_Slice_trimAscii(v___x_2262_);
v___x_2264_ = l_String_Slice_toString(v___x_2263_);
lean_dec_ref(v___x_2263_);
v___x_2265_ = lean_string_append(v___x_2261_, v___x_2264_);
lean_dec_ref(v___x_2264_);
v___x_2266_ = 1;
v___x_2267_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2267_, 0, v___x_2265_);
lean_ctor_set_uint8(v___x_2267_, sizeof(void*)*1, v___x_2266_);
v___x_2268_ = lean_apply_1(v_inst_2251_, v___x_2267_);
v___x_2269_ = lean_apply_4(v_toBind_2252_, lean_box(0), lean_box(0), v___x_2268_, v___f_2253_);
return v___x_2269_;
}
else
{
lean_object* v___x_2270_; 
lean_dec_ref(v___y_2258_);
lean_dec(v___f_2253_);
lean_dec(v_toBind_2252_);
lean_dec(v_inst_2251_);
lean_dec(v___x_2250_);
v___x_2270_ = lean_apply_2(v_toPure_2254_, lean_box(0), v_a_2255_);
return v___x_2270_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__4(lean_object* v_toPure_2277_, lean_object* v___x_2278_, lean_object* v_inst_2279_, lean_object* v_toBind_2280_, lean_object* v_inst_2281_, lean_object* v___f_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v___f_2284_; lean_object* v___f_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
lean_inc(v_a_2283_);
lean_inc(v_toPure_2277_);
v___f_2284_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2284_, 0, v_toPure_2277_);
lean_closure_set(v___f_2284_, 1, v_a_2283_);
lean_inc(v_toBind_2280_);
v___f_2285_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__3), 7, 6);
lean_closure_set(v___f_2285_, 0, v___x_2278_);
lean_closure_set(v___f_2285_, 1, v_inst_2279_);
lean_closure_set(v___f_2285_, 2, v_toBind_2280_);
lean_closure_set(v___f_2285_, 3, v___f_2284_);
lean_closure_set(v___f_2285_, 4, v_toPure_2277_);
lean_closure_set(v___f_2285_, 5, v_a_2283_);
v___x_2286_ = lean_apply_2(v_inst_2281_, lean_box(0), v___f_2282_);
v___x_2287_ = lean_apply_4(v_toBind_2280_, lean_box(0), lean_box(0), v___x_2286_, v___f_2285_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__5(lean_object* v_stderr_2288_, lean_object* v_inst_2289_, lean_object* v_mapConst_2290_, lean_object* v_____r_2291_){
_start:
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2292_ = lean_alloc_closure((void*)(l_IO_setStderr___boxed), 2, 1);
lean_closure_set(v___x_2292_, 0, v_stderr_2288_);
v___x_2293_ = lean_apply_2(v_inst_2289_, lean_box(0), v___x_2292_);
v___x_2294_ = lean_box(0);
v___x_2295_ = lean_apply_4(v_mapConst_2290_, lean_box(0), lean_box(0), v___x_2294_, v___x_2293_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__6(lean_object* v___x_2296_, lean_object* v_x_2297_){
_start:
{
lean_inc(v___x_2296_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__6___boxed(lean_object* v___x_2298_, lean_object* v_x_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Lake_withLoggedIO___redArg___lam__6(v___x_2298_, v_x_2299_);
lean_dec(v_x_2299_);
lean_dec(v___x_2298_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__7(lean_object* v_toFunctor_2301_, lean_object* v_inst_2302_, lean_object* v_stdout_2303_, lean_object* v_toBind_2304_, lean_object* v_inst_2305_, lean_object* v_x_2306_, lean_object* v___f_2307_, lean_object* v___f_2308_, lean_object* v_stderr_2309_){
_start:
{
lean_object* v_map_2310_; lean_object* v_mapConst_2311_; lean_object* v___f_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___f_2318_; lean_object* v_y_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v_map_2310_ = lean_ctor_get(v_toFunctor_2301_, 0);
lean_inc(v_map_2310_);
v_mapConst_2311_ = lean_ctor_get(v_toFunctor_2301_, 1);
lean_inc_n(v_mapConst_2311_, 2);
lean_dec_ref(v_toFunctor_2301_);
lean_inc(v_inst_2302_);
v___f_2312_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__5), 4, 3);
lean_closure_set(v___f_2312_, 0, v_stderr_2309_);
lean_closure_set(v___f_2312_, 1, v_inst_2302_);
lean_closure_set(v___f_2312_, 2, v_mapConst_2311_);
v___x_2313_ = lean_alloc_closure((void*)(l_IO_setStdout___boxed), 2, 1);
lean_closure_set(v___x_2313_, 0, v_stdout_2303_);
v___x_2314_ = lean_apply_2(v_inst_2302_, lean_box(0), v___x_2313_);
v___x_2315_ = lean_box(0);
v___x_2316_ = lean_apply_4(v_mapConst_2311_, lean_box(0), lean_box(0), v___x_2315_, v___x_2314_);
lean_inc(v_toBind_2304_);
v___x_2317_ = lean_apply_4(v_toBind_2304_, lean_box(0), lean_box(0), v___x_2316_, v___f_2312_);
v___f_2318_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2318_, 0, v___x_2317_);
v_y_2319_ = lean_apply_4(v_inst_2305_, lean_box(0), lean_box(0), v_x_2306_, v___f_2318_);
v___x_2320_ = lean_apply_4(v_map_2310_, lean_box(0), lean_box(0), v___f_2307_, v_y_2319_);
v___x_2321_ = lean_apply_4(v_toBind_2304_, lean_box(0), lean_box(0), v___x_2320_, v___f_2308_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__8(lean_object* v_toFunctor_2322_, lean_object* v_inst_2323_, lean_object* v_toBind_2324_, lean_object* v_inst_2325_, lean_object* v_x_2326_, lean_object* v___f_2327_, lean_object* v___f_2328_, lean_object* v___x_2329_, lean_object* v_stdout_2330_){
_start:
{
lean_object* v___f_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; 
lean_inc(v_toBind_2324_);
lean_inc(v_inst_2323_);
v___f_2331_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__7), 9, 8);
lean_closure_set(v___f_2331_, 0, v_toFunctor_2322_);
lean_closure_set(v___f_2331_, 1, v_inst_2323_);
lean_closure_set(v___f_2331_, 2, v_stdout_2330_);
lean_closure_set(v___f_2331_, 3, v_toBind_2324_);
lean_closure_set(v___f_2331_, 4, v_inst_2325_);
lean_closure_set(v___f_2331_, 5, v_x_2326_);
lean_closure_set(v___f_2331_, 6, v___f_2327_);
lean_closure_set(v___f_2331_, 7, v___f_2328_);
v___x_2332_ = lean_alloc_closure((void*)(l_IO_setStderr___boxed), 2, 1);
lean_closure_set(v___x_2332_, 0, v___x_2329_);
v___x_2333_ = lean_apply_2(v_inst_2323_, lean_box(0), v___x_2332_);
v___x_2334_ = lean_apply_4(v_toBind_2324_, lean_box(0), lean_box(0), v___x_2333_, v___f_2331_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg___lam__9(lean_object* v_toPure_2335_, lean_object* v___x_2336_, lean_object* v_inst_2337_, lean_object* v_toBind_2338_, lean_object* v_inst_2339_, lean_object* v_toFunctor_2340_, lean_object* v_inst_2341_, lean_object* v_x_2342_, lean_object* v___f_2343_, lean_object* v_buf_2344_){
_start:
{
lean_object* v___f_2345_; lean_object* v___f_2346_; lean_object* v___x_2347_; lean_object* v___f_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
lean_inc(v_buf_2344_);
v___f_2345_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2345_, 0, v_buf_2344_);
lean_inc_n(v_inst_2339_, 2);
lean_inc_n(v_toBind_2338_, 2);
v___f_2346_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__4), 7, 6);
lean_closure_set(v___f_2346_, 0, v_toPure_2335_);
lean_closure_set(v___f_2346_, 1, v___x_2336_);
lean_closure_set(v___f_2346_, 2, v_inst_2337_);
lean_closure_set(v___f_2346_, 3, v_toBind_2338_);
lean_closure_set(v___f_2346_, 4, v_inst_2339_);
lean_closure_set(v___f_2346_, 5, v___f_2345_);
v___x_2347_ = l_IO_FS_Stream_ofBuffer(v_buf_2344_);
lean_inc_ref(v___x_2347_);
v___f_2348_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__8), 9, 8);
lean_closure_set(v___f_2348_, 0, v_toFunctor_2340_);
lean_closure_set(v___f_2348_, 1, v_inst_2339_);
lean_closure_set(v___f_2348_, 2, v_toBind_2338_);
lean_closure_set(v___f_2348_, 3, v_inst_2341_);
lean_closure_set(v___f_2348_, 4, v_x_2342_);
lean_closure_set(v___f_2348_, 5, v___f_2343_);
lean_closure_set(v___f_2348_, 6, v___f_2346_);
lean_closure_set(v___f_2348_, 7, v___x_2347_);
v___x_2349_ = lean_alloc_closure((void*)(l_IO_setStdout___boxed), 2, 1);
lean_closure_set(v___x_2349_, 0, v___x_2347_);
v___x_2350_ = lean_apply_2(v_inst_2339_, lean_box(0), v___x_2349_);
v___x_2351_ = lean_apply_4(v_toBind_2338_, lean_box(0), lean_box(0), v___x_2350_, v___f_2348_);
return v___x_2351_;
}
}
static lean_object* _init_l_Lake_withLoggedIO___redArg___closed__1(void){
_start:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v___x_2353_ = lean_unsigned_to_nat(0u);
v___x_2354_ = l_ByteArray_empty;
v___x_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2354_);
lean_ctor_set(v___x_2355_, 1, v___x_2353_);
return v___x_2355_;
}
}
static lean_object* _init_l_Lake_withLoggedIO___redArg___closed__2(void){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; 
v___x_2356_ = lean_obj_once(&l_Lake_withLoggedIO___redArg___closed__1, &l_Lake_withLoggedIO___redArg___closed__1_once, _init_l_Lake_withLoggedIO___redArg___closed__1);
v___x_2357_ = lean_alloc_closure((void*)(l_IO_mkRef___boxed), 3, 2);
lean_closure_set(v___x_2357_, 0, lean_box(0));
lean_closure_set(v___x_2357_, 1, v___x_2356_);
return v___x_2357_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO___redArg(lean_object* v_inst_2358_, lean_object* v_inst_2359_, lean_object* v_inst_2360_, lean_object* v_inst_2361_, lean_object* v_x_2362_){
_start:
{
lean_object* v_toApplicative_2363_; lean_object* v_toBind_2364_; lean_object* v_toFunctor_2365_; lean_object* v_toPure_2366_; lean_object* v___f_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___f_2371_; lean_object* v___x_2372_; 
v_toApplicative_2363_ = lean_ctor_get(v_inst_2358_, 0);
lean_inc_ref(v_toApplicative_2363_);
v_toBind_2364_ = lean_ctor_get(v_inst_2358_, 1);
lean_inc_n(v_toBind_2364_, 2);
lean_dec_ref(v_inst_2358_);
v_toFunctor_2365_ = lean_ctor_get(v_toApplicative_2363_, 0);
lean_inc_ref(v_toFunctor_2365_);
v_toPure_2366_ = lean_ctor_get(v_toApplicative_2363_, 1);
lean_inc(v_toPure_2366_);
lean_dec_ref(v_toApplicative_2363_);
v___f_2367_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___closed__0));
v___x_2368_ = lean_unsigned_to_nat(0u);
v___x_2369_ = lean_obj_once(&l_Lake_withLoggedIO___redArg___closed__2, &l_Lake_withLoggedIO___redArg___closed__2_once, _init_l_Lake_withLoggedIO___redArg___closed__2);
lean_inc(v_inst_2359_);
v___x_2370_ = lean_apply_2(v_inst_2359_, lean_box(0), v___x_2369_);
v___f_2371_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__9), 10, 9);
lean_closure_set(v___f_2371_, 0, v_toPure_2366_);
lean_closure_set(v___f_2371_, 1, v___x_2368_);
lean_closure_set(v___f_2371_, 2, v_inst_2360_);
lean_closure_set(v___f_2371_, 3, v_toBind_2364_);
lean_closure_set(v___f_2371_, 4, v_inst_2359_);
lean_closure_set(v___f_2371_, 5, v_toFunctor_2365_);
lean_closure_set(v___f_2371_, 6, v_inst_2361_);
lean_closure_set(v___f_2371_, 7, v_x_2362_);
lean_closure_set(v___f_2371_, 8, v___f_2367_);
v___x_2372_ = lean_apply_4(v_toBind_2364_, lean_box(0), lean_box(0), v___x_2370_, v___f_2371_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLoggedIO(lean_object* v_m_2373_, lean_object* v_00_u03b1_2374_, lean_object* v_inst_2375_, lean_object* v_inst_2376_, lean_object* v_inst_2377_, lean_object* v_inst_2378_, lean_object* v_x_2379_){
_start:
{
lean_object* v_toApplicative_2380_; lean_object* v_toBind_2381_; lean_object* v_toFunctor_2382_; lean_object* v_toPure_2383_; lean_object* v___f_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___f_2388_; lean_object* v___x_2389_; 
v_toApplicative_2380_ = lean_ctor_get(v_inst_2375_, 0);
lean_inc_ref(v_toApplicative_2380_);
v_toBind_2381_ = lean_ctor_get(v_inst_2375_, 1);
lean_inc_n(v_toBind_2381_, 2);
lean_dec_ref(v_inst_2375_);
v_toFunctor_2382_ = lean_ctor_get(v_toApplicative_2380_, 0);
lean_inc_ref(v_toFunctor_2382_);
v_toPure_2383_ = lean_ctor_get(v_toApplicative_2380_, 1);
lean_inc(v_toPure_2383_);
lean_dec_ref(v_toApplicative_2380_);
v___f_2384_ = ((lean_object*)(l_Lake_withLoggedIO___redArg___closed__0));
v___x_2385_ = lean_unsigned_to_nat(0u);
v___x_2386_ = lean_obj_once(&l_Lake_withLoggedIO___redArg___closed__2, &l_Lake_withLoggedIO___redArg___closed__2_once, _init_l_Lake_withLoggedIO___redArg___closed__2);
lean_inc(v_inst_2376_);
v___x_2387_ = lean_apply_2(v_inst_2376_, lean_box(0), v___x_2386_);
v___f_2388_ = lean_alloc_closure((void*)(l_Lake_withLoggedIO___redArg___lam__9), 10, 9);
lean_closure_set(v___f_2388_, 0, v_toPure_2383_);
lean_closure_set(v___f_2388_, 1, v___x_2385_);
lean_closure_set(v___f_2388_, 2, v_inst_2377_);
lean_closure_set(v___f_2388_, 3, v_toBind_2381_);
lean_closure_set(v___f_2388_, 4, v_inst_2376_);
lean_closure_set(v___f_2388_, 5, v_toFunctor_2382_);
lean_closure_set(v___f_2388_, 6, v_inst_2378_);
lean_closure_set(v___f_2388_, 7, v_x_2379_);
lean_closure_set(v___f_2388_, 8, v___f_2384_);
v___x_2389_ = lean_apply_4(v_toBind_2381_, lean_box(0), lean_box(0), v___x_2387_, v___f_2388_);
return v___x_2389_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_error___redArg___lam__3(lean_object* v_inst_2390_, lean_object* v___x_2391_, lean_object* v___f_2392_, lean_object* v_toBind_2393_, lean_object* v_iniPos_2394_){
_start:
{
lean_object* v_throw_2395_; lean_object* v_tryCatch_2396_; lean_object* v___f_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v_throw_2395_ = lean_ctor_get(v_inst_2390_, 0);
lean_inc(v_throw_2395_);
v_tryCatch_2396_ = lean_ctor_get(v_inst_2390_, 1);
lean_inc(v_tryCatch_2396_);
lean_dec_ref(v_inst_2390_);
v___f_2397_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2397_, 0, v_throw_2395_);
lean_closure_set(v___f_2397_, 1, v_iniPos_2394_);
v___x_2398_ = lean_apply_3(v_tryCatch_2396_, lean_box(0), v___x_2391_, v___f_2392_);
v___x_2399_ = lean_apply_4(v_toBind_2393_, lean_box(0), lean_box(0), v___x_2398_, v___f_2397_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_error___redArg(lean_object* v_inst_2400_, lean_object* v_inst_2401_, lean_object* v_inst_2402_, lean_object* v_inst_2403_, lean_object* v_msg_2404_){
_start:
{
lean_object* v_toApplicative_2405_; lean_object* v_toFunctor_2406_; lean_object* v_toBind_2407_; lean_object* v_toPure_2408_; lean_object* v_map_2409_; lean_object* v_get_2410_; lean_object* v___f_2411_; uint8_t v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___f_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_toApplicative_2405_ = lean_ctor_get(v_inst_2400_, 0);
lean_inc_ref(v_toApplicative_2405_);
v_toFunctor_2406_ = lean_ctor_get(v_toApplicative_2405_, 0);
lean_inc_ref(v_toFunctor_2406_);
v_toBind_2407_ = lean_ctor_get(v_inst_2400_, 1);
lean_inc_n(v_toBind_2407_, 2);
lean_dec_ref(v_inst_2400_);
v_toPure_2408_ = lean_ctor_get(v_toApplicative_2405_, 1);
lean_inc(v_toPure_2408_);
lean_dec_ref(v_toApplicative_2405_);
v_map_2409_ = lean_ctor_get(v_toFunctor_2406_, 0);
lean_inc(v_map_2409_);
lean_dec_ref(v_toFunctor_2406_);
v_get_2410_ = lean_ctor_get(v_inst_2402_, 0);
lean_inc(v_get_2410_);
lean_dec_ref(v_inst_2402_);
v___f_2411_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_2412_ = 3;
v___x_2413_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2413_, 0, v_msg_2404_);
lean_ctor_set_uint8(v___x_2413_, sizeof(void*)*1, v___x_2412_);
v___x_2414_ = lean_apply_1(v_inst_2401_, v___x_2413_);
v___f_2415_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2415_, 0, v_toPure_2408_);
v___f_2416_ = lean_alloc_closure((void*)(l_Lake_ELog_error___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2416_, 0, v_inst_2403_);
lean_closure_set(v___f_2416_, 1, v___x_2414_);
lean_closure_set(v___f_2416_, 2, v___f_2415_);
lean_closure_set(v___f_2416_, 3, v_toBind_2407_);
v___x_2417_ = lean_apply_4(v_map_2409_, lean_box(0), lean_box(0), v___f_2411_, v_get_2410_);
v___x_2418_ = lean_apply_4(v_toBind_2407_, lean_box(0), lean_box(0), v___x_2417_, v___f_2416_);
return v___x_2418_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_error(lean_object* v_m_2419_, lean_object* v_00_u03b1_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_inst_2423_, lean_object* v_inst_2424_, lean_object* v_msg_2425_){
_start:
{
lean_object* v_toApplicative_2426_; lean_object* v_toFunctor_2427_; lean_object* v_toBind_2428_; lean_object* v_toPure_2429_; lean_object* v_map_2430_; lean_object* v_get_2431_; lean_object* v___f_2432_; uint8_t v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___f_2436_; lean_object* v___f_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v_toApplicative_2426_ = lean_ctor_get(v_inst_2421_, 0);
lean_inc_ref(v_toApplicative_2426_);
v_toFunctor_2427_ = lean_ctor_get(v_toApplicative_2426_, 0);
lean_inc_ref(v_toFunctor_2427_);
v_toBind_2428_ = lean_ctor_get(v_inst_2421_, 1);
lean_inc_n(v_toBind_2428_, 2);
lean_dec_ref(v_inst_2421_);
v_toPure_2429_ = lean_ctor_get(v_toApplicative_2426_, 1);
lean_inc(v_toPure_2429_);
lean_dec_ref(v_toApplicative_2426_);
v_map_2430_ = lean_ctor_get(v_toFunctor_2427_, 0);
lean_inc(v_map_2430_);
lean_dec_ref(v_toFunctor_2427_);
v_get_2431_ = lean_ctor_get(v_inst_2423_, 0);
lean_inc(v_get_2431_);
lean_dec_ref(v_inst_2423_);
v___f_2432_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___x_2433_ = 3;
v___x_2434_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2434_, 0, v_msg_2425_);
lean_ctor_set_uint8(v___x_2434_, sizeof(void*)*1, v___x_2433_);
v___x_2435_ = lean_apply_1(v_inst_2422_, v___x_2434_);
v___f_2436_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2436_, 0, v_toPure_2429_);
v___f_2437_ = lean_alloc_closure((void*)(l_Lake_ELog_error___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2437_, 0, v_inst_2424_);
lean_closure_set(v___f_2437_, 1, v___x_2435_);
lean_closure_set(v___f_2437_, 2, v___f_2436_);
lean_closure_set(v___f_2437_, 3, v_toBind_2428_);
v___x_2438_ = lean_apply_4(v_map_2430_, lean_box(0), lean_box(0), v___f_2432_, v_get_2431_);
v___x_2439_ = lean_apply_4(v_toBind_2428_, lean_box(0), lean_box(0), v___x_2438_, v___f_2437_);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_monadError___redArg___lam__4(lean_object* v_inst_2440_, lean_object* v_inst_2441_, lean_object* v_inst_2442_, lean_object* v_inst_2443_, lean_object* v___f_2444_, lean_object* v_00_u03b1_2445_, lean_object* v___y_2446_){
_start:
{
lean_object* v_toApplicative_2447_; lean_object* v_toFunctor_2448_; lean_object* v_toBind_2449_; lean_object* v_toPure_2450_; lean_object* v_map_2451_; lean_object* v_get_2452_; uint8_t v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___f_2456_; lean_object* v___f_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; 
v_toApplicative_2447_ = lean_ctor_get(v_inst_2440_, 0);
lean_inc_ref(v_toApplicative_2447_);
v_toFunctor_2448_ = lean_ctor_get(v_toApplicative_2447_, 0);
lean_inc_ref(v_toFunctor_2448_);
v_toBind_2449_ = lean_ctor_get(v_inst_2440_, 1);
lean_inc_n(v_toBind_2449_, 2);
lean_dec_ref(v_inst_2440_);
v_toPure_2450_ = lean_ctor_get(v_toApplicative_2447_, 1);
lean_inc(v_toPure_2450_);
lean_dec_ref(v_toApplicative_2447_);
v_map_2451_ = lean_ctor_get(v_toFunctor_2448_, 0);
lean_inc(v_map_2451_);
lean_dec_ref(v_toFunctor_2448_);
v_get_2452_ = lean_ctor_get(v_inst_2441_, 0);
lean_inc(v_get_2452_);
lean_dec_ref(v_inst_2441_);
v___x_2453_ = 3;
v___x_2454_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2454_, 0, v___y_2446_);
lean_ctor_set_uint8(v___x_2454_, sizeof(void*)*1, v___x_2453_);
v___x_2455_ = lean_apply_1(v_inst_2442_, v___x_2454_);
v___f_2456_ = lean_alloc_closure((void*)(l_Lake_errorWithLog___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2456_, 0, v_toPure_2450_);
v___f_2457_ = lean_alloc_closure((void*)(l_Lake_ELog_error___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2457_, 0, v_inst_2443_);
lean_closure_set(v___f_2457_, 1, v___x_2455_);
lean_closure_set(v___f_2457_, 2, v___f_2456_);
lean_closure_set(v___f_2457_, 3, v_toBind_2449_);
v___x_2458_ = lean_apply_4(v_map_2451_, lean_box(0), lean_box(0), v___f_2444_, v_get_2452_);
v___x_2459_ = lean_apply_4(v_toBind_2449_, lean_box(0), lean_box(0), v___x_2458_, v___f_2457_);
return v___x_2459_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_monadError___redArg(lean_object* v_inst_2460_, lean_object* v_inst_2461_, lean_object* v_inst_2462_, lean_object* v_inst_2463_){
_start:
{
lean_object* v___f_2464_; lean_object* v___f_2465_; 
v___f_2464_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2465_ = lean_alloc_closure((void*)(l_Lake_ELog_monadError___redArg___lam__4), 7, 5);
lean_closure_set(v___f_2465_, 0, v_inst_2460_);
lean_closure_set(v___f_2465_, 1, v_inst_2462_);
lean_closure_set(v___f_2465_, 2, v_inst_2461_);
lean_closure_set(v___f_2465_, 3, v_inst_2463_);
lean_closure_set(v___f_2465_, 4, v___f_2464_);
return v___f_2465_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_monadError(lean_object* v_m_2466_, lean_object* v_inst_2467_, lean_object* v_inst_2468_, lean_object* v_inst_2469_, lean_object* v_inst_2470_){
_start:
{
lean_object* v___f_2471_; lean_object* v___f_2472_; 
v___f_2471_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2472_ = lean_alloc_closure((void*)(l_Lake_ELog_monadError___redArg___lam__4), 7, 5);
lean_closure_set(v___f_2472_, 0, v_inst_2467_);
lean_closure_set(v___f_2472_, 1, v_inst_2469_);
lean_closure_set(v___f_2472_, 2, v_inst_2468_);
lean_closure_set(v___f_2472_, 3, v_inst_2470_);
lean_closure_set(v___f_2472_, 4, v___f_2471_);
return v___f_2472_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_failure___redArg___lam__1(lean_object* v_inst_2473_, lean_object* v_____do__lift_2474_){
_start:
{
lean_object* v_throw_2475_; lean_object* v___x_2476_; 
v_throw_2475_ = lean_ctor_get(v_inst_2473_, 0);
lean_inc(v_throw_2475_);
lean_dec_ref(v_inst_2473_);
v___x_2476_ = lean_apply_2(v_throw_2475_, lean_box(0), v_____do__lift_2474_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_failure___redArg(lean_object* v_inst_2477_, lean_object* v_inst_2478_, lean_object* v_inst_2479_){
_start:
{
lean_object* v_toApplicative_2480_; lean_object* v_toFunctor_2481_; lean_object* v_toBind_2482_; lean_object* v_map_2483_; lean_object* v_get_2484_; lean_object* v___f_2485_; lean_object* v___f_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v_toApplicative_2480_ = lean_ctor_get(v_inst_2477_, 0);
v_toFunctor_2481_ = lean_ctor_get(v_toApplicative_2480_, 0);
lean_inc_ref(v_toFunctor_2481_);
v_toBind_2482_ = lean_ctor_get(v_inst_2477_, 1);
lean_inc(v_toBind_2482_);
lean_dec_ref(v_inst_2477_);
v_map_2483_ = lean_ctor_get(v_toFunctor_2481_, 0);
lean_inc(v_map_2483_);
lean_dec_ref(v_toFunctor_2481_);
v_get_2484_ = lean_ctor_get(v_inst_2478_, 0);
lean_inc(v_get_2484_);
lean_dec_ref(v_inst_2478_);
v___f_2485_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2486_ = lean_alloc_closure((void*)(l_Lake_ELog_failure___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2486_, 0, v_inst_2479_);
v___x_2487_ = lean_apply_4(v_map_2483_, lean_box(0), lean_box(0), v___f_2485_, v_get_2484_);
v___x_2488_ = lean_apply_4(v_toBind_2482_, lean_box(0), lean_box(0), v___x_2487_, v___f_2486_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_failure(lean_object* v_m_2489_, lean_object* v_00_u03b1_2490_, lean_object* v_inst_2491_, lean_object* v_inst_2492_, lean_object* v_inst_2493_){
_start:
{
lean_object* v_toApplicative_2494_; lean_object* v_toFunctor_2495_; lean_object* v_toBind_2496_; lean_object* v_map_2497_; lean_object* v_get_2498_; lean_object* v___f_2499_; lean_object* v___f_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; 
v_toApplicative_2494_ = lean_ctor_get(v_inst_2491_, 0);
v_toFunctor_2495_ = lean_ctor_get(v_toApplicative_2494_, 0);
lean_inc_ref(v_toFunctor_2495_);
v_toBind_2496_ = lean_ctor_get(v_inst_2491_, 1);
lean_inc(v_toBind_2496_);
lean_dec_ref(v_inst_2491_);
v_map_2497_ = lean_ctor_get(v_toFunctor_2495_, 0);
lean_inc(v_map_2497_);
lean_dec_ref(v_toFunctor_2495_);
v_get_2498_ = lean_ctor_get(v_inst_2492_, 0);
lean_inc(v_get_2498_);
lean_dec_ref(v_inst_2492_);
v___f_2499_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
v___f_2500_ = lean_alloc_closure((void*)(l_Lake_ELog_failure___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2500_, 0, v_inst_2493_);
v___x_2501_ = lean_apply_4(v_map_2497_, lean_box(0), lean_box(0), v___f_2499_, v_get_2498_);
v___x_2502_ = lean_apply_4(v_toBind_2496_, lean_box(0), lean_box(0), v___x_2501_, v___f_2500_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__0(lean_object* v_y_2503_, lean_object* v_____r_2504_){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = lean_box(0);
v___x_2506_ = lean_apply_1(v_y_2503_, v___x_2505_);
return v___x_2506_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__1(lean_object* v_errPos_2507_, lean_object* v_s_2508_){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2509_ = lean_box(0);
v___x_2510_ = l_Array_shrink___redArg(v_s_2508_, v_errPos_2507_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2509_);
lean_ctor_set(v___x_2511_, 1, v___x_2510_);
return v___x_2511_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__1___boxed(lean_object* v_errPos_2512_, lean_object* v_s_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_Lake_ELog_orElse___redArg___lam__1(v_errPos_2512_, v_s_2513_);
lean_dec(v_errPos_2512_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg___lam__2(lean_object* v_inst_2515_, lean_object* v_toBind_2516_, lean_object* v___f_2517_, lean_object* v_errPos_2518_){
_start:
{
lean_object* v_modifyGet_2519_; lean_object* v___f_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v_modifyGet_2519_ = lean_ctor_get(v_inst_2515_, 2);
lean_inc(v_modifyGet_2519_);
lean_dec_ref(v_inst_2515_);
v___f_2520_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2520_, 0, v_errPos_2518_);
v___x_2521_ = lean_apply_2(v_modifyGet_2519_, lean_box(0), v___f_2520_);
v___x_2522_ = lean_apply_4(v_toBind_2516_, lean_box(0), lean_box(0), v___x_2521_, v___f_2517_);
return v___x_2522_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse___redArg(lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_inst_2525_, lean_object* v_x_2526_, lean_object* v_y_2527_){
_start:
{
lean_object* v_toBind_2528_; lean_object* v_tryCatch_2529_; lean_object* v___f_2530_; lean_object* v___f_2531_; lean_object* v___x_2532_; 
v_toBind_2528_ = lean_ctor_get(v_inst_2523_, 1);
lean_inc(v_toBind_2528_);
lean_dec_ref(v_inst_2523_);
v_tryCatch_2529_ = lean_ctor_get(v_inst_2525_, 1);
lean_inc(v_tryCatch_2529_);
lean_dec_ref(v_inst_2525_);
v___f_2530_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2530_, 0, v_y_2527_);
v___f_2531_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2531_, 0, v_inst_2524_);
lean_closure_set(v___f_2531_, 1, v_toBind_2528_);
lean_closure_set(v___f_2531_, 2, v___f_2530_);
v___x_2532_ = lean_apply_3(v_tryCatch_2529_, lean_box(0), v_x_2526_, v___f_2531_);
return v___x_2532_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_orElse(lean_object* v_m_2533_, lean_object* v_00_u03b1_2534_, lean_object* v_inst_2535_, lean_object* v_inst_2536_, lean_object* v_inst_2537_, lean_object* v_x_2538_, lean_object* v_y_2539_){
_start:
{
lean_object* v_toBind_2540_; lean_object* v_tryCatch_2541_; lean_object* v___f_2542_; lean_object* v___f_2543_; lean_object* v___x_2544_; 
v_toBind_2540_ = lean_ctor_get(v_inst_2535_, 1);
lean_inc(v_toBind_2540_);
lean_dec_ref(v_inst_2535_);
v_tryCatch_2541_ = lean_ctor_get(v_inst_2537_, 1);
lean_inc(v_tryCatch_2541_);
lean_dec_ref(v_inst_2537_);
v___f_2542_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2542_, 0, v_y_2539_);
v___f_2543_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2543_, 0, v_inst_2536_);
lean_closure_set(v___f_2543_, 1, v_toBind_2540_);
lean_closure_set(v___f_2543_, 2, v___f_2542_);
v___x_2544_ = lean_apply_3(v_tryCatch_2541_, lean_box(0), v_x_2538_, v___f_2543_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__2(lean_object* v_toApplicative_2545_, lean_object* v_inst_2546_, lean_object* v___f_2547_, lean_object* v_toBind_2548_, lean_object* v___f_2549_, lean_object* v_00_u03b1_2550_){
_start:
{
lean_object* v_toFunctor_2551_; lean_object* v_map_2552_; lean_object* v_get_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v_toFunctor_2551_ = lean_ctor_get(v_toApplicative_2545_, 0);
lean_inc_ref(v_toFunctor_2551_);
lean_dec_ref(v_toApplicative_2545_);
v_map_2552_ = lean_ctor_get(v_toFunctor_2551_, 0);
lean_inc(v_map_2552_);
lean_dec_ref(v_toFunctor_2551_);
v_get_2553_ = lean_ctor_get(v_inst_2546_, 0);
lean_inc(v_get_2553_);
lean_dec_ref(v_inst_2546_);
v___x_2554_ = lean_apply_4(v_map_2552_, lean_box(0), lean_box(0), v___f_2547_, v_get_2553_);
v___x_2555_ = lean_apply_4(v_toBind_2548_, lean_box(0), lean_box(0), v___x_2554_, v___f_2549_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__0(lean_object* v___y_2556_, lean_object* v_____r_2557_){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = lean_box(0);
v___x_2559_ = lean_apply_1(v___y_2556_, v___x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg___lam__4(lean_object* v_inst_2560_, lean_object* v_inst_2561_, lean_object* v_toBind_2562_, lean_object* v_00_u03b1_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v_tryCatch_2566_; lean_object* v___f_2567_; lean_object* v___f_2568_; lean_object* v___x_2569_; 
v_tryCatch_2566_ = lean_ctor_get(v_inst_2560_, 1);
lean_inc(v_tryCatch_2566_);
lean_dec_ref(v_inst_2560_);
v___f_2567_ = lean_alloc_closure((void*)(l_Lake_ELog_alternative___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2567_, 0, v___y_2565_);
v___f_2568_ = lean_alloc_closure((void*)(l_Lake_ELog_orElse___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2568_, 0, v_inst_2561_);
lean_closure_set(v___f_2568_, 1, v_toBind_2562_);
lean_closure_set(v___f_2568_, 2, v___f_2567_);
v___x_2569_ = lean_apply_3(v_tryCatch_2566_, lean_box(0), v___y_2564_, v___f_2568_);
return v___x_2569_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_alternative___redArg(lean_object* v_inst_2570_, lean_object* v_inst_2571_, lean_object* v_inst_2572_){
_start:
{
lean_object* v_toApplicative_2573_; lean_object* v_toBind_2574_; lean_object* v___f_2575_; lean_object* v___f_2576_; lean_object* v___f_2577_; lean_object* v___f_2578_; lean_object* v___x_2579_; 
v_toApplicative_2573_ = lean_ctor_get(v_inst_2570_, 0);
lean_inc_ref_n(v_toApplicative_2573_, 2);
v_toBind_2574_ = lean_ctor_get(v_inst_2570_, 1);
lean_inc_n(v_toBind_2574_, 2);
lean_dec_ref(v_inst_2570_);
v___f_2575_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
lean_inc_ref(v_inst_2572_);
v___f_2576_ = lean_alloc_closure((void*)(l_Lake_ELog_failure___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2576_, 0, v_inst_2572_);
lean_inc_ref(v_inst_2571_);
v___f_2577_ = lean_alloc_closure((void*)(l_Lake_ELog_alternative___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2577_, 0, v_toApplicative_2573_);
lean_closure_set(v___f_2577_, 1, v_inst_2571_);
lean_closure_set(v___f_2577_, 2, v___f_2575_);
lean_closure_set(v___f_2577_, 3, v_toBind_2574_);
lean_closure_set(v___f_2577_, 4, v___f_2576_);
v___f_2578_ = lean_alloc_closure((void*)(l_Lake_ELog_alternative___redArg___lam__4), 6, 3);
lean_closure_set(v___f_2578_, 0, v_inst_2572_);
lean_closure_set(v___f_2578_, 1, v_inst_2571_);
lean_closure_set(v___f_2578_, 2, v_toBind_2574_);
v___x_2579_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2579_, 0, v_toApplicative_2573_);
lean_ctor_set(v___x_2579_, 1, v___f_2577_);
lean_ctor_set(v___x_2579_, 2, v___f_2578_);
return v___x_2579_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELog_alternative(lean_object* v_m_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_inst_2583_){
_start:
{
lean_object* v_toApplicative_2584_; lean_object* v_toBind_2585_; lean_object* v___f_2586_; lean_object* v___f_2587_; lean_object* v___f_2588_; lean_object* v___f_2589_; lean_object* v___x_2590_; 
v_toApplicative_2584_ = lean_ctor_get(v_inst_2581_, 0);
lean_inc_ref_n(v_toApplicative_2584_, 2);
v_toBind_2585_ = lean_ctor_get(v_inst_2581_, 1);
lean_inc_n(v_toBind_2585_, 2);
lean_dec_ref(v_inst_2581_);
v___f_2586_ = ((lean_object*)(l_Lake_getLogPos___redArg___closed__0));
lean_inc_ref(v_inst_2583_);
v___f_2587_ = lean_alloc_closure((void*)(l_Lake_ELog_failure___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2587_, 0, v_inst_2583_);
lean_inc_ref(v_inst_2582_);
v___f_2588_ = lean_alloc_closure((void*)(l_Lake_ELog_alternative___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2588_, 0, v_toApplicative_2584_);
lean_closure_set(v___f_2588_, 1, v_inst_2582_);
lean_closure_set(v___f_2588_, 2, v___f_2586_);
lean_closure_set(v___f_2588_, 3, v_toBind_2585_);
lean_closure_set(v___f_2588_, 4, v___f_2587_);
v___f_2589_ = lean_alloc_closure((void*)(l_Lake_ELog_alternative___redArg___lam__4), 6, 3);
lean_closure_set(v___f_2589_, 0, v_inst_2583_);
lean_closure_set(v___f_2589_, 1, v_inst_2582_);
lean_closure_set(v___f_2589_, 2, v_toBind_2585_);
v___x_2590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2590_, 0, v_toApplicative_2584_);
lean_ctor_set(v___x_2590_, 1, v___f_2588_);
lean_ctor_set(v___x_2590_, 2, v___f_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLogLogTOfMonad___redArg(lean_object* v_inst_2591_){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2592_ = l_instMonadStateOfStateTOfMonad___redArg(v_inst_2591_);
v___x_2593_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry), 3, 2);
lean_closure_set(v___x_2593_, 0, lean_box(0));
lean_closure_set(v___x_2593_, 1, v___x_2592_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLogLogTOfMonad(lean_object* v_m_2594_, lean_object* v_inst_2595_){
_start:
{
lean_object* v___x_2596_; 
v___x_2596_ = l_Lake_instMonadLogLogTOfMonad___redArg(v_inst_2595_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run___redArg(lean_object* v_self_2597_, lean_object* v_log_2598_){
_start:
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_apply_1(v_self_2597_, v_log_2598_);
return v___x_2599_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run(lean_object* v_m_2600_, lean_object* v_00_u03b1_2601_, lean_object* v_self_2602_, lean_object* v_log_2603_){
_start:
{
lean_object* v___x_2604_; 
v___x_2604_ = lean_apply_1(v_self_2602_, v_log_2603_);
return v___x_2604_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg___lam__0(lean_object* v_x_2605_){
_start:
{
lean_object* v_fst_2606_; 
v_fst_2606_ = lean_ctor_get(v_x_2605_, 0);
lean_inc(v_fst_2606_);
return v_fst_2606_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg___lam__0___boxed(lean_object* v_x_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l_Lake_LogT_run_x27___redArg___lam__0(v_x_2607_);
lean_dec_ref(v_x_2607_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27___redArg(lean_object* v_inst_2610_, lean_object* v_self_2611_, lean_object* v_log_2612_){
_start:
{
lean_object* v_map_2613_; lean_object* v___f_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; 
v_map_2613_ = lean_ctor_get(v_inst_2610_, 0);
lean_inc(v_map_2613_);
lean_dec_ref(v_inst_2610_);
v___f_2614_ = ((lean_object*)(l_Lake_LogT_run_x27___redArg___closed__0));
v___x_2615_ = lean_apply_1(v_self_2611_, v_log_2612_);
v___x_2616_ = lean_apply_4(v_map_2613_, lean_box(0), lean_box(0), v___f_2614_, v___x_2615_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_run_x27(lean_object* v_m_2617_, lean_object* v_00_u03b1_2618_, lean_object* v_inst_2619_, lean_object* v_self_2620_, lean_object* v_log_2621_){
_start:
{
lean_object* v_map_2622_; lean_object* v___f_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v_map_2622_ = lean_ctor_get(v_inst_2619_, 0);
lean_inc(v_map_2622_);
lean_dec_ref(v_inst_2619_);
v___f_2623_ = ((lean_object*)(l_Lake_LogT_run_x27___redArg___closed__0));
v___x_2624_ = lean_apply_1(v_self_2620_, v_log_2621_);
v___x_2625_ = lean_apply_4(v_map_2622_, lean_box(0), lean_box(0), v___f_2623_, v___x_2624_);
return v___x_2625_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__1(lean_object* v_toPure_2626_, lean_object* v_fst_2627_, lean_object* v_____r_2628_){
_start:
{
lean_object* v___x_2629_; 
v___x_2629_ = lean_apply_2(v_toPure_2626_, lean_box(0), v_fst_2627_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__0(lean_object* v_toPure_2630_, lean_object* v_set_2631_, lean_object* v_toBind_2632_, lean_object* v_____x_2633_){
_start:
{
lean_object* v_fst_2634_; lean_object* v_snd_2635_; lean_object* v___f_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
v_fst_2634_ = lean_ctor_get(v_____x_2633_, 0);
lean_inc(v_fst_2634_);
v_snd_2635_ = lean_ctor_get(v_____x_2633_, 1);
lean_inc(v_snd_2635_);
lean_dec_ref(v_____x_2633_);
v___f_2636_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2636_, 0, v_toPure_2630_);
lean_closure_set(v___f_2636_, 1, v_fst_2634_);
v___x_2637_ = lean_apply_1(v_set_2631_, v_snd_2635_);
v___x_2638_ = lean_apply_4(v_toBind_2632_, lean_box(0), lean_box(0), v___x_2637_, v___f_2636_);
return v___x_2638_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg___lam__2(lean_object* v_self_2639_, lean_object* v_inst_2640_, lean_object* v_toBind_2641_, lean_object* v___f_2642_, lean_object* v_____do__lift_2643_){
_start:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
v___x_2644_ = lean_apply_1(v_self_2639_, v_____do__lift_2643_);
v___x_2645_ = lean_apply_2(v_inst_2640_, lean_box(0), v___x_2644_);
v___x_2646_ = lean_apply_4(v_toBind_2641_, lean_box(0), lean_box(0), v___x_2645_, v___f_2642_);
return v___x_2646_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___redArg(lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_self_2650_){
_start:
{
lean_object* v_toApplicative_2651_; lean_object* v_toBind_2652_; lean_object* v_set_2653_; lean_object* v_modifyGet_2654_; lean_object* v_toPure_2655_; lean_object* v___f_2656_; lean_object* v___x_2657_; lean_object* v___f_2658_; lean_object* v___f_2659_; lean_object* v___x_2660_; 
v_toApplicative_2651_ = lean_ctor_get(v_inst_2647_, 0);
lean_inc_ref(v_toApplicative_2651_);
v_toBind_2652_ = lean_ctor_get(v_inst_2647_, 1);
lean_inc_n(v_toBind_2652_, 3);
lean_dec_ref(v_inst_2647_);
v_set_2653_ = lean_ctor_get(v_inst_2648_, 1);
lean_inc(v_set_2653_);
v_modifyGet_2654_ = lean_ctor_get(v_inst_2648_, 2);
lean_inc(v_modifyGet_2654_);
lean_dec_ref(v_inst_2648_);
v_toPure_2655_ = lean_ctor_get(v_toApplicative_2651_, 1);
lean_inc(v_toPure_2655_);
lean_dec_ref(v_toApplicative_2651_);
v___f_2656_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_2657_ = lean_apply_2(v_modifyGet_2654_, lean_box(0), v___f_2656_);
v___f_2658_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2658_, 0, v_toPure_2655_);
lean_closure_set(v___f_2658_, 1, v_set_2653_);
lean_closure_set(v___f_2658_, 2, v_toBind_2652_);
v___f_2659_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2659_, 0, v_self_2650_);
lean_closure_set(v___f_2659_, 1, v_inst_2649_);
lean_closure_set(v___f_2659_, 2, v_toBind_2652_);
lean_closure_set(v___f_2659_, 3, v___f_2658_);
v___x_2660_ = lean_apply_4(v_toBind_2652_, lean_box(0), lean_box(0), v___x_2657_, v___f_2659_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun(lean_object* v_n_2661_, lean_object* v_m_2662_, lean_object* v_00_u03b1_2663_, lean_object* v_inst_2664_, lean_object* v_inst_2665_, lean_object* v_inst_2666_, lean_object* v_inst_2667_, lean_object* v_self_2668_){
_start:
{
lean_object* v_toApplicative_2669_; lean_object* v_toBind_2670_; lean_object* v_set_2671_; lean_object* v_modifyGet_2672_; lean_object* v_toPure_2673_; lean_object* v___f_2674_; lean_object* v___x_2675_; lean_object* v___f_2676_; lean_object* v___f_2677_; lean_object* v___x_2678_; 
v_toApplicative_2669_ = lean_ctor_get(v_inst_2664_, 0);
lean_inc_ref(v_toApplicative_2669_);
v_toBind_2670_ = lean_ctor_get(v_inst_2664_, 1);
lean_inc_n(v_toBind_2670_, 3);
lean_dec_ref(v_inst_2664_);
v_set_2671_ = lean_ctor_get(v_inst_2665_, 1);
lean_inc(v_set_2671_);
v_modifyGet_2672_ = lean_ctor_get(v_inst_2665_, 2);
lean_inc(v_modifyGet_2672_);
lean_dec_ref(v_inst_2665_);
v_toPure_2673_ = lean_ctor_get(v_toApplicative_2669_, 1);
lean_inc(v_toPure_2673_);
lean_dec_ref(v_toApplicative_2669_);
v___f_2674_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_2675_ = lean_apply_2(v_modifyGet_2672_, lean_box(0), v___f_2674_);
v___f_2676_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2676_, 0, v_toPure_2673_);
lean_closure_set(v___f_2676_, 1, v_set_2671_);
lean_closure_set(v___f_2676_, 2, v_toBind_2670_);
v___f_2677_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2677_, 0, v_self_2668_);
lean_closure_set(v___f_2677_, 1, v_inst_2666_);
lean_closure_set(v___f_2677_, 2, v_toBind_2670_);
lean_closure_set(v___f_2677_, 3, v___f_2676_);
v___x_2678_ = lean_apply_4(v_toBind_2670_, lean_box(0), lean_box(0), v___x_2675_, v___f_2677_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_takeAndRun___boxed(lean_object* v_n_2679_, lean_object* v_m_2680_, lean_object* v_00_u03b1_2681_, lean_object* v_inst_2682_, lean_object* v_inst_2683_, lean_object* v_inst_2684_, lean_object* v_inst_2685_, lean_object* v_self_2686_){
_start:
{
lean_object* v_res_2687_; 
v_res_2687_ = l_Lake_LogT_takeAndRun(v_n_2679_, v_m_2680_, v_00_u03b1_2681_, v_inst_2682_, v_inst_2683_, v_inst_2684_, v_inst_2685_, v_self_2686_);
lean_dec(v_inst_2685_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg___lam__2(lean_object* v_toPure_2688_, lean_object* v___x_2689_, lean_object* v_toBind_2690_, lean_object* v_inst_2691_, lean_object* v___f_2692_, lean_object* v_____x_2693_){
_start:
{
lean_object* v_fst_2694_; lean_object* v_snd_2695_; lean_object* v___f_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; uint8_t v___x_2699_; 
v_fst_2694_ = lean_ctor_get(v_____x_2693_, 0);
lean_inc(v_fst_2694_);
v_snd_2695_ = lean_ctor_get(v_____x_2693_, 1);
lean_inc(v_snd_2695_);
lean_dec_ref(v_____x_2693_);
lean_inc(v_toPure_2688_);
v___f_2696_ = lean_alloc_closure((void*)(l_Lake_LogT_takeAndRun___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2696_, 0, v_toPure_2688_);
lean_closure_set(v___f_2696_, 1, v_fst_2694_);
v___x_2697_ = lean_array_get_size(v_snd_2695_);
v___x_2698_ = lean_box(0);
v___x_2699_ = lean_nat_dec_lt(v___x_2689_, v___x_2697_);
if (v___x_2699_ == 0)
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
lean_dec(v_snd_2695_);
lean_dec(v___f_2692_);
lean_dec_ref(v_inst_2691_);
v___x_2700_ = lean_apply_2(v_toPure_2688_, lean_box(0), v___x_2698_);
v___x_2701_ = lean_apply_4(v_toBind_2690_, lean_box(0), lean_box(0), v___x_2700_, v___f_2696_);
return v___x_2701_;
}
else
{
size_t v___x_2702_; size_t v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; 
lean_dec(v_toPure_2688_);
v___x_2702_ = ((size_t)0ULL);
v___x_2703_ = lean_usize_of_nat(v___x_2697_);
v___x_2704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2691_, v___f_2692_, v_snd_2695_, v___x_2702_, v___x_2703_, v___x_2698_);
v___x_2705_ = lean_apply_4(v_toBind_2690_, lean_box(0), lean_box(0), v___x_2704_, v___f_2696_);
return v___x_2705_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg___lam__2___boxed(lean_object* v_toPure_2706_, lean_object* v___x_2707_, lean_object* v_toBind_2708_, lean_object* v_inst_2709_, lean_object* v___f_2710_, lean_object* v_____x_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l_Lake_LogT_replayLog___redArg___lam__2(v_toPure_2706_, v___x_2707_, v_toBind_2708_, v_inst_2709_, v___f_2710_, v_____x_2711_);
lean_dec(v___x_2707_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog___redArg(lean_object* v_inst_2713_, lean_object* v_logger_2714_, lean_object* v_inst_2715_, lean_object* v_self_2716_){
_start:
{
lean_object* v_toApplicative_2717_; lean_object* v_toBind_2718_; lean_object* v_toPure_2719_; lean_object* v___f_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___f_2725_; lean_object* v___x_2726_; 
v_toApplicative_2717_ = lean_ctor_get(v_inst_2713_, 0);
v_toBind_2718_ = lean_ctor_get(v_inst_2713_, 1);
lean_inc_n(v_toBind_2718_, 2);
v_toPure_2719_ = lean_ctor_get(v_toApplicative_2717_, 1);
lean_inc(v_toPure_2719_);
v___f_2720_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2720_, 0, v_logger_2714_);
v___x_2721_ = lean_unsigned_to_nat(0u);
v___x_2722_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_2723_ = lean_apply_1(v_self_2716_, v___x_2722_);
v___x_2724_ = lean_apply_2(v_inst_2715_, lean_box(0), v___x_2723_);
v___f_2725_ = lean_alloc_closure((void*)(l_Lake_LogT_replayLog___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_2725_, 0, v_toPure_2719_);
lean_closure_set(v___f_2725_, 1, v___x_2721_);
lean_closure_set(v___f_2725_, 2, v_toBind_2718_);
lean_closure_set(v___f_2725_, 3, v_inst_2713_);
lean_closure_set(v___f_2725_, 4, v___f_2720_);
v___x_2726_ = lean_apply_4(v_toBind_2718_, lean_box(0), lean_box(0), v___x_2724_, v___f_2725_);
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogT_replayLog(lean_object* v_n_2727_, lean_object* v_m_2728_, lean_object* v_00_u03b1_2729_, lean_object* v_inst_2730_, lean_object* v_logger_2731_, lean_object* v_inst_2732_, lean_object* v_self_2733_){
_start:
{
lean_object* v_toApplicative_2734_; lean_object* v_toBind_2735_; lean_object* v_toPure_2736_; lean_object* v___f_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___f_2742_; lean_object* v___x_2743_; 
v_toApplicative_2734_ = lean_ctor_get(v_inst_2730_, 0);
v_toBind_2735_ = lean_ctor_get(v_inst_2730_, 1);
lean_inc_n(v_toBind_2735_, 2);
v_toPure_2736_ = lean_ctor_get(v_toApplicative_2734_, 1);
lean_inc(v_toPure_2736_);
v___f_2737_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2737_, 0, v_logger_2731_);
v___x_2738_ = lean_unsigned_to_nat(0u);
v___x_2739_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_2740_ = lean_apply_1(v_self_2733_, v___x_2739_);
v___x_2741_ = lean_apply_2(v_inst_2732_, lean_box(0), v___x_2740_);
v___f_2742_ = lean_alloc_closure((void*)(l_Lake_LogT_replayLog___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_2742_, 0, v_toPure_2736_);
lean_closure_set(v___f_2742_, 1, v___x_2738_);
lean_closure_set(v___f_2742_, 2, v_toBind_2735_);
lean_closure_set(v___f_2742_, 3, v_inst_2730_);
lean_closure_set(v___f_2742_, 4, v___f_2737_);
v___x_2743_ = lean_apply_4(v_toBind_2735_, lean_box(0), lean_box(0), v___x_2741_, v___f_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLogELogTOfMonad___redArg(lean_object* v_inst_2744_){
_start:
{
lean_object* v_toApplicative_2745_; lean_object* v_toPure_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
v_toApplicative_2745_ = lean_ctor_get(v_inst_2744_, 0);
lean_inc_ref(v_toApplicative_2745_);
lean_dec_ref(v_inst_2744_);
v_toPure_2746_ = lean_ctor_get(v_toApplicative_2745_, 1);
lean_inc(v_toPure_2746_);
lean_dec_ref(v_toApplicative_2745_);
v___x_2747_ = l_Lake_EStateT_instMonadStateOfOfPure___redArg(v_toPure_2746_);
v___x_2748_ = lean_alloc_closure((void*)(l_Lake_pushLogEntry), 3, 2);
lean_closure_set(v___x_2748_, 0, lean_box(0));
lean_closure_set(v___x_2748_, 1, v___x_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLogELogTOfMonad(lean_object* v_m_2749_, lean_object* v_inst_2750_){
_start:
{
lean_object* v___x_2751_; 
v___x_2751_ = l_Lake_instMonadLogELogTOfMonad___redArg(v_inst_2750_);
return v___x_2751_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__0(lean_object* v_x_2752_){
_start:
{
if (lean_ptr_tag(v_x_2752_) == 0)
{
lean_object* v_a_2753_; lean_object* v_a_2754_; lean_object* v___x_2756_; uint8_t v_isShared_2757_; uint8_t v_isSharedCheck_2762_; 
v_a_2753_ = lean_ctor_get(v_x_2752_, 0);
v_a_2754_ = lean_ctor_get(v_x_2752_, 1);
v_isSharedCheck_2762_ = !lean_is_exclusive(v_x_2752_);
if (v_isSharedCheck_2762_ == 0)
{
v___x_2756_ = v_x_2752_;
v_isShared_2757_ = v_isSharedCheck_2762_;
goto v_resetjp_2755_;
}
else
{
lean_inc(v_a_2754_);
lean_inc(v_a_2753_);
lean_dec(v_x_2752_);
v___x_2756_ = lean_box(0);
v_isShared_2757_ = v_isSharedCheck_2762_;
goto v_resetjp_2755_;
}
v_resetjp_2755_:
{
lean_object* v___x_2758_; lean_object* v___x_2760_; 
v___x_2758_ = lean_array_get_size(v_a_2753_);
lean_dec(v_a_2753_);
if (v_isShared_2757_ == 0)
{
lean_ctor_set(v___x_2756_, 0, v___x_2758_);
v___x_2760_ = v___x_2756_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2758_);
lean_ctor_set(v_reuseFailAlloc_2761_, 1, v_a_2754_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
return v___x_2760_;
}
}
}
else
{
lean_object* v_a_2763_; lean_object* v_a_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2771_; 
v_a_2763_ = lean_ctor_get(v_x_2752_, 0);
v_a_2764_ = lean_ctor_get(v_x_2752_, 1);
v_isSharedCheck_2771_ = !lean_is_exclusive(v_x_2752_);
if (v_isSharedCheck_2771_ == 0)
{
v___x_2766_ = v_x_2752_;
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_a_2764_);
lean_inc(v_a_2763_);
lean_dec(v_x_2752_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2767_ == 0)
{
v___x_2769_ = v___x_2766_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v_a_2763_);
lean_ctor_set(v_reuseFailAlloc_2770_, 1, v_a_2764_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__1(lean_object* v_a_2772_, lean_object* v_toPure_2773_, lean_object* v_____do__lift_2774_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2774_) == 0)
{
lean_object* v_a_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2783_; 
v_a_2775_ = lean_ctor_get(v_____do__lift_2774_, 1);
v_isSharedCheck_2783_ = !lean_is_exclusive(v_____do__lift_2774_);
if (v_isSharedCheck_2783_ == 0)
{
lean_object* v_unused_2784_; 
v_unused_2784_ = lean_ctor_get(v_____do__lift_2774_, 0);
lean_dec(v_unused_2784_);
v___x_2777_ = v_____do__lift_2774_;
v_isShared_2778_ = v_isSharedCheck_2783_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_a_2775_);
lean_dec(v_____do__lift_2774_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2783_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
lean_object* v___x_2780_; 
if (v_isShared_2778_ == 0)
{
lean_ctor_set_tag(v___x_2777_, 1);
lean_ctor_set(v___x_2777_, 0, v_a_2772_);
v___x_2780_ = v___x_2777_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v_a_2772_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_a_2775_);
v___x_2780_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; 
v___x_2781_ = lean_apply_2(v_toPure_2773_, lean_box(0), v___x_2780_);
return v___x_2781_;
}
}
}
else
{
lean_object* v_a_2785_; lean_object* v_a_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2794_; 
lean_dec(v_a_2772_);
v_a_2785_ = lean_ctor_get(v_____do__lift_2774_, 0);
v_a_2786_ = lean_ctor_get(v_____do__lift_2774_, 1);
v_isSharedCheck_2794_ = !lean_is_exclusive(v_____do__lift_2774_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2788_ = v_____do__lift_2774_;
v_isShared_2789_ = v_isSharedCheck_2794_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_a_2786_);
lean_inc(v_a_2785_);
lean_dec(v_____do__lift_2774_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2794_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2791_; 
if (v_isShared_2789_ == 0)
{
v___x_2791_ = v___x_2788_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_a_2785_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_a_2786_);
v___x_2791_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_apply_2(v_toPure_2773_, lean_box(0), v___x_2791_);
return v___x_2792_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__2(lean_object* v_toPure_2795_, lean_object* v___x_2796_, lean_object* v_____do__lift_2797_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2797_) == 0)
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_apply_2(v_toPure_2795_, lean_box(0), v_____do__lift_2797_);
return v___x_2798_;
}
else
{
lean_object* v_a_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2807_; 
v_a_2799_ = lean_ctor_get(v_____do__lift_2797_, 1);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_____do__lift_2797_);
if (v_isSharedCheck_2807_ == 0)
{
lean_object* v_unused_2808_; 
v_unused_2808_ = lean_ctor_get(v_____do__lift_2797_, 0);
lean_dec(v_unused_2808_);
v___x_2801_ = v_____do__lift_2797_;
v_isShared_2802_ = v_isSharedCheck_2807_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_a_2799_);
lean_dec(v_____do__lift_2797_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2807_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
lean_object* v___x_2804_; 
if (v_isShared_2802_ == 0)
{
lean_ctor_set_tag(v___x_2801_, 0);
lean_ctor_set(v___x_2801_, 0, v___x_2796_);
v___x_2804_ = v___x_2801_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2796_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_a_2799_);
v___x_2804_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_apply_2(v_toPure_2795_, lean_box(0), v___x_2804_);
return v___x_2805_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__3(lean_object* v_toPure_2809_, lean_object* v___x_2810_, lean_object* v_toBind_2811_, lean_object* v_____do__lift_2812_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v_a_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2828_; 
v_a_2813_ = lean_ctor_get(v_____do__lift_2812_, 0);
v_a_2814_ = lean_ctor_get(v_____do__lift_2812_, 1);
v_isSharedCheck_2828_ = !lean_is_exclusive(v_____do__lift_2812_);
if (v_isSharedCheck_2828_ == 0)
{
v___x_2816_ = v_____do__lift_2812_;
v_isShared_2817_ = v_isSharedCheck_2828_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_a_2814_);
lean_inc(v_a_2813_);
lean_dec(v_____do__lift_2812_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2828_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___f_2818_; lean_object* v___x_2819_; lean_object* v___f_2820_; lean_object* v___x_2821_; lean_object* v___x_2823_; 
lean_inc_n(v_toPure_2809_, 2);
v___f_2818_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorELogTOfMonad___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2818_, 0, v_a_2813_);
lean_closure_set(v___f_2818_, 1, v_toPure_2809_);
v___x_2819_ = lean_box(0);
v___f_2820_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorELogTOfMonad___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2820_, 0, v_toPure_2809_);
lean_closure_set(v___f_2820_, 1, v___x_2819_);
v___x_2821_ = lean_array_push(v_a_2814_, v___x_2810_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 1, v___x_2821_);
lean_ctor_set(v___x_2816_, 0, v___x_2819_);
v___x_2823_ = v___x_2816_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2824_ = lean_apply_2(v_toPure_2809_, lean_box(0), v___x_2823_);
lean_inc(v_toBind_2811_);
v___x_2825_ = lean_apply_4(v_toBind_2811_, lean_box(0), lean_box(0), v___x_2824_, v___f_2820_);
v___x_2826_ = lean_apply_4(v_toBind_2811_, lean_box(0), lean_box(0), v___x_2825_, v___f_2818_);
return v___x_2826_;
}
}
}
else
{
lean_object* v_a_2829_; lean_object* v_a_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2838_; 
lean_dec(v_toBind_2811_);
lean_dec_ref(v___x_2810_);
v_a_2829_ = lean_ctor_get(v_____do__lift_2812_, 0);
v_a_2830_ = lean_ctor_get(v_____do__lift_2812_, 1);
v_isSharedCheck_2838_ = !lean_is_exclusive(v_____do__lift_2812_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2832_ = v_____do__lift_2812_;
v_isShared_2833_ = v_isSharedCheck_2838_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_a_2830_);
lean_inc(v_a_2829_);
lean_dec(v_____do__lift_2812_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2838_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2835_; 
if (v_isShared_2833_ == 0)
{
v___x_2835_ = v___x_2832_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_a_2829_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v_a_2830_);
v___x_2835_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
lean_object* v___x_2836_; 
v___x_2836_ = lean_apply_2(v_toPure_2809_, lean_box(0), v___x_2835_);
return v___x_2836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg___lam__4(lean_object* v_toFunctor_2839_, lean_object* v_toPure_2840_, lean_object* v_toBind_2841_, lean_object* v___f_2842_, lean_object* v_00_u03b1_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v_map_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2859_; 
v_map_2846_ = lean_ctor_get(v_toFunctor_2839_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v_toFunctor_2839_);
if (v_isSharedCheck_2859_ == 0)
{
lean_object* v_unused_2860_; 
v_unused_2860_ = lean_ctor_get(v_toFunctor_2839_, 1);
lean_dec(v_unused_2860_);
v___x_2848_ = v_toFunctor_2839_;
v_isShared_2849_ = v_isSharedCheck_2859_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_map_2846_);
lean_dec(v_toFunctor_2839_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2859_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
uint8_t v___x_2850_; lean_object* v___x_2851_; lean_object* v___f_2852_; lean_object* v___x_2854_; 
v___x_2850_ = 3;
v___x_2851_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2851_, 0, v___y_2844_);
lean_ctor_set_uint8(v___x_2851_, sizeof(void*)*1, v___x_2850_);
lean_inc(v_toBind_2841_);
lean_inc(v_toPure_2840_);
v___f_2852_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorELogTOfMonad___redArg___lam__3), 4, 3);
lean_closure_set(v___f_2852_, 0, v_toPure_2840_);
lean_closure_set(v___f_2852_, 1, v___x_2851_);
lean_closure_set(v___f_2852_, 2, v_toBind_2841_);
lean_inc_ref(v___y_2845_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v___y_2845_);
lean_ctor_set(v___x_2848_, 0, v___y_2845_);
v___x_2854_ = v___x_2848_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v___y_2845_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v___y_2845_);
v___x_2854_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2855_ = lean_apply_2(v_toPure_2840_, lean_box(0), v___x_2854_);
v___x_2856_ = lean_apply_4(v_map_2846_, lean_box(0), lean_box(0), v___f_2842_, v___x_2855_);
v___x_2857_ = lean_apply_4(v_toBind_2841_, lean_box(0), lean_box(0), v___x_2856_, v___f_2852_);
return v___x_2857_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad___redArg(lean_object* v_inst_2862_){
_start:
{
lean_object* v_toApplicative_2863_; lean_object* v_toBind_2864_; lean_object* v_toFunctor_2865_; lean_object* v_toPure_2866_; lean_object* v___f_2867_; lean_object* v___f_2868_; 
v_toApplicative_2863_ = lean_ctor_get(v_inst_2862_, 0);
lean_inc_ref(v_toApplicative_2863_);
v_toBind_2864_ = lean_ctor_get(v_inst_2862_, 1);
lean_inc(v_toBind_2864_);
lean_dec_ref(v_inst_2862_);
v_toFunctor_2865_ = lean_ctor_get(v_toApplicative_2863_, 0);
lean_inc_ref(v_toFunctor_2865_);
v_toPure_2866_ = lean_ctor_get(v_toApplicative_2863_, 1);
lean_inc(v_toPure_2866_);
lean_dec_ref(v_toApplicative_2863_);
v___f_2867_ = ((lean_object*)(l_Lake_instMonadErrorELogTOfMonad___redArg___closed__0));
v___f_2868_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorELogTOfMonad___redArg___lam__4), 7, 4);
lean_closure_set(v___f_2868_, 0, v_toFunctor_2865_);
lean_closure_set(v___f_2868_, 1, v_toPure_2866_);
lean_closure_set(v___f_2868_, 2, v_toBind_2864_);
lean_closure_set(v___f_2868_, 3, v___f_2867_);
return v___f_2868_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorELogTOfMonad(lean_object* v_m_2869_, lean_object* v_inst_2870_){
_start:
{
lean_object* v___x_2871_; 
v___x_2871_ = l_Lake_instMonadErrorELogTOfMonad___redArg(v_inst_2870_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__1(lean_object* v___y_2872_, lean_object* v___x_2873_, lean_object* v_toPure_2874_, lean_object* v_____do__lift_2875_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2875_) == 0)
{
lean_object* v_a_2876_; lean_object* v___x_2877_; 
lean_dec(v_toPure_2874_);
v_a_2876_ = lean_ctor_get(v_____do__lift_2875_, 1);
lean_inc(v_a_2876_);
lean_dec_ref_known(v_____do__lift_2875_, 2);
v___x_2877_ = lean_apply_2(v___y_2872_, v___x_2873_, v_a_2876_);
return v___x_2877_;
}
else
{
lean_object* v_a_2878_; lean_object* v_a_2879_; lean_object* v___x_2881_; uint8_t v_isShared_2882_; uint8_t v_isSharedCheck_2887_; 
lean_dec(v___y_2872_);
v_a_2878_ = lean_ctor_get(v_____do__lift_2875_, 0);
v_a_2879_ = lean_ctor_get(v_____do__lift_2875_, 1);
v_isSharedCheck_2887_ = !lean_is_exclusive(v_____do__lift_2875_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2881_ = v_____do__lift_2875_;
v_isShared_2882_ = v_isSharedCheck_2887_;
goto v_resetjp_2880_;
}
else
{
lean_inc(v_a_2879_);
lean_inc(v_a_2878_);
lean_dec(v_____do__lift_2875_);
v___x_2881_ = lean_box(0);
v_isShared_2882_ = v_isSharedCheck_2887_;
goto v_resetjp_2880_;
}
v_resetjp_2880_:
{
lean_object* v___x_2884_; 
if (v_isShared_2882_ == 0)
{
v___x_2884_ = v___x_2881_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_a_2878_);
lean_ctor_set(v_reuseFailAlloc_2886_, 1, v_a_2879_);
v___x_2884_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v___x_2885_; 
v___x_2885_ = lean_apply_2(v_toPure_2874_, lean_box(0), v___x_2884_);
return v___x_2885_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__0(lean_object* v_toPure_2888_, lean_object* v___y_2889_, lean_object* v_toBind_2890_, lean_object* v_____do__lift_2891_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2891_) == 0)
{
lean_object* v___x_2892_; 
lean_dec(v_toBind_2890_);
lean_dec(v___y_2889_);
v___x_2892_ = lean_apply_2(v_toPure_2888_, lean_box(0), v_____do__lift_2891_);
return v___x_2892_;
}
else
{
lean_object* v_a_2893_; lean_object* v_a_2894_; lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2906_; 
v_a_2893_ = lean_ctor_get(v_____do__lift_2891_, 0);
v_a_2894_ = lean_ctor_get(v_____do__lift_2891_, 1);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_____do__lift_2891_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2896_ = v_____do__lift_2891_;
v_isShared_2897_ = v_isSharedCheck_2906_;
goto v_resetjp_2895_;
}
else
{
lean_inc(v_a_2894_);
lean_inc(v_a_2893_);
lean_dec(v_____do__lift_2891_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2906_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v___x_2898_; lean_object* v___f_2899_; lean_object* v___x_2900_; lean_object* v___x_2902_; 
v___x_2898_ = lean_box(0);
lean_inc(v_toPure_2888_);
v___f_2899_ = lean_alloc_closure((void*)(l_Lake_instAlternativeELogTOfMonad___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2899_, 0, v___y_2889_);
lean_closure_set(v___f_2899_, 1, v___x_2898_);
lean_closure_set(v___f_2899_, 2, v_toPure_2888_);
v___x_2900_ = l_Array_shrink___redArg(v_a_2894_, v_a_2893_);
lean_dec(v_a_2893_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set_tag(v___x_2896_, 0);
lean_ctor_set(v___x_2896_, 1, v___x_2900_);
lean_ctor_set(v___x_2896_, 0, v___x_2898_);
v___x_2902_ = v___x_2896_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v___x_2898_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v___x_2900_);
v___x_2902_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2903_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_2902_);
v___x_2904_ = lean_apply_4(v_toBind_2890_, lean_box(0), lean_box(0), v___x_2903_, v___f_2899_);
return v___x_2904_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__2(lean_object* v_toPure_2907_, lean_object* v_toBind_2908_, lean_object* v_00_u03b1_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v___f_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
lean_inc(v_toBind_2908_);
v___f_2913_ = lean_alloc_closure((void*)(l_Lake_instAlternativeELogTOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2913_, 0, v_toPure_2907_);
lean_closure_set(v___f_2913_, 1, v___y_2911_);
lean_closure_set(v___f_2913_, 2, v_toBind_2908_);
v___x_2914_ = lean_apply_1(v___y_2910_, v___y_2912_);
v___x_2915_ = lean_apply_4(v_toBind_2908_, lean_box(0), lean_box(0), v___x_2914_, v___f_2913_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__3(lean_object* v_toPure_2916_, lean_object* v_____do__lift_2917_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2917_) == 0)
{
lean_object* v_a_2918_; lean_object* v_a_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2927_; 
v_a_2918_ = lean_ctor_get(v_____do__lift_2917_, 0);
v_a_2919_ = lean_ctor_get(v_____do__lift_2917_, 1);
v_isSharedCheck_2927_ = !lean_is_exclusive(v_____do__lift_2917_);
if (v_isSharedCheck_2927_ == 0)
{
v___x_2921_ = v_____do__lift_2917_;
v_isShared_2922_ = v_isSharedCheck_2927_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_a_2919_);
lean_inc(v_a_2918_);
lean_dec(v_____do__lift_2917_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2927_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v___x_2924_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 1);
v___x_2924_ = v___x_2921_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v_a_2918_);
lean_ctor_set(v_reuseFailAlloc_2926_, 1, v_a_2919_);
v___x_2924_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
lean_object* v___x_2925_; 
v___x_2925_ = lean_apply_2(v_toPure_2916_, lean_box(0), v___x_2924_);
return v___x_2925_;
}
}
}
else
{
lean_object* v_a_2928_; lean_object* v_a_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2937_; 
v_a_2928_ = lean_ctor_get(v_____do__lift_2917_, 0);
v_a_2929_ = lean_ctor_get(v_____do__lift_2917_, 1);
v_isSharedCheck_2937_ = !lean_is_exclusive(v_____do__lift_2917_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2931_ = v_____do__lift_2917_;
v_isShared_2932_ = v_isSharedCheck_2937_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_a_2929_);
lean_inc(v_a_2928_);
lean_dec(v_____do__lift_2917_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2937_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2934_; 
if (v_isShared_2932_ == 0)
{
v___x_2934_ = v___x_2931_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2928_);
lean_ctor_set(v_reuseFailAlloc_2936_, 1, v_a_2929_);
v___x_2934_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_apply_2(v_toPure_2916_, lean_box(0), v___x_2934_);
return v___x_2935_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg___lam__4(lean_object* v_toFunctor_2938_, lean_object* v_toPure_2939_, lean_object* v___f_2940_, lean_object* v_toBind_2941_, lean_object* v___f_2942_, lean_object* v_00_u03b1_2943_, lean_object* v___y_2944_){
_start:
{
lean_object* v_map_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2955_; 
v_map_2945_ = lean_ctor_get(v_toFunctor_2938_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v_toFunctor_2938_);
if (v_isSharedCheck_2955_ == 0)
{
lean_object* v_unused_2956_; 
v_unused_2956_ = lean_ctor_get(v_toFunctor_2938_, 1);
lean_dec(v_unused_2956_);
v___x_2947_ = v_toFunctor_2938_;
v_isShared_2948_ = v_isSharedCheck_2955_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_map_2945_);
lean_dec(v_toFunctor_2938_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2955_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v___x_2950_; 
lean_inc_ref(v___y_2944_);
if (v_isShared_2948_ == 0)
{
lean_ctor_set(v___x_2947_, 1, v___y_2944_);
lean_ctor_set(v___x_2947_, 0, v___y_2944_);
v___x_2950_ = v___x_2947_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v___y_2944_);
lean_ctor_set(v_reuseFailAlloc_2954_, 1, v___y_2944_);
v___x_2950_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2951_ = lean_apply_2(v_toPure_2939_, lean_box(0), v___x_2950_);
v___x_2952_ = lean_apply_4(v_map_2945_, lean_box(0), lean_box(0), v___f_2940_, v___x_2951_);
v___x_2953_ = lean_apply_4(v_toBind_2941_, lean_box(0), lean_box(0), v___x_2952_, v___f_2942_);
return v___x_2953_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad___redArg(lean_object* v_inst_2957_){
_start:
{
lean_object* v_toApplicative_2958_; lean_object* v_toBind_2959_; lean_object* v_toFunctor_2960_; lean_object* v_toPure_2961_; lean_object* v___x_2963_; uint8_t v_isShared_2964_; uint8_t v_isSharedCheck_2979_; 
v_toApplicative_2958_ = lean_ctor_get(v_inst_2957_, 0);
lean_inc_ref(v_toApplicative_2958_);
v_toBind_2959_ = lean_ctor_get(v_inst_2957_, 1);
lean_inc(v_toBind_2959_);
lean_dec_ref(v_inst_2957_);
v_toFunctor_2960_ = lean_ctor_get(v_toApplicative_2958_, 0);
v_toPure_2961_ = lean_ctor_get(v_toApplicative_2958_, 1);
v_isSharedCheck_2979_ = !lean_is_exclusive(v_toApplicative_2958_);
if (v_isSharedCheck_2979_ == 0)
{
lean_object* v_unused_2980_; lean_object* v_unused_2981_; lean_object* v_unused_2982_; 
v_unused_2980_ = lean_ctor_get(v_toApplicative_2958_, 4);
lean_dec(v_unused_2980_);
v_unused_2981_ = lean_ctor_get(v_toApplicative_2958_, 3);
lean_dec(v_unused_2981_);
v_unused_2982_ = lean_ctor_get(v_toApplicative_2958_, 2);
lean_dec(v_unused_2982_);
v___x_2963_ = v_toApplicative_2958_;
v_isShared_2964_ = v_isSharedCheck_2979_;
goto v_resetjp_2962_;
}
else
{
lean_inc(v_toPure_2961_);
lean_inc(v_toFunctor_2960_);
lean_dec(v_toApplicative_2958_);
v___x_2963_ = lean_box(0);
v_isShared_2964_ = v_isSharedCheck_2979_;
goto v_resetjp_2962_;
}
v_resetjp_2962_:
{
lean_object* v___f_2965_; lean_object* v___f_2966_; lean_object* v___f_2967_; lean_object* v___f_2968_; lean_object* v___f_2969_; lean_object* v___f_2970_; lean_object* v___f_2971_; lean_object* v___f_2972_; lean_object* v___x_2973_; lean_object* v___f_2974_; lean_object* v___x_2976_; 
v___f_2965_ = ((lean_object*)(l_Lake_instMonadErrorELogTOfMonad___redArg___closed__0));
lean_inc_n(v_toBind_2959_, 4);
lean_inc_n(v_toPure_2961_, 7);
v___f_2966_ = lean_alloc_closure((void*)(l_Lake_instAlternativeELogTOfMonad___redArg___lam__2), 6, 2);
lean_closure_set(v___f_2966_, 0, v_toPure_2961_);
lean_closure_set(v___f_2966_, 1, v_toBind_2959_);
v___f_2967_ = lean_alloc_closure((void*)(l_Lake_instAlternativeELogTOfMonad___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2967_, 0, v_toPure_2961_);
lean_inc_ref_n(v_toFunctor_2960_, 2);
v___f_2968_ = lean_alloc_closure((void*)(l_Lake_instAlternativeELogTOfMonad___redArg___lam__4), 7, 5);
lean_closure_set(v___f_2968_, 0, v_toFunctor_2960_);
lean_closure_set(v___f_2968_, 1, v_toPure_2961_);
lean_closure_set(v___f_2968_, 2, v___f_2965_);
lean_closure_set(v___f_2968_, 3, v_toBind_2959_);
lean_closure_set(v___f_2968_, 4, v___f_2967_);
v___f_2969_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__1), 7, 2);
lean_closure_set(v___f_2969_, 0, v_toPure_2961_);
lean_closure_set(v___f_2969_, 1, v_toBind_2959_);
v___f_2970_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__3), 7, 2);
lean_closure_set(v___f_2970_, 0, v_toPure_2961_);
lean_closure_set(v___f_2970_, 1, v_toBind_2959_);
v___f_2971_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__5), 7, 2);
lean_closure_set(v___f_2971_, 0, v_toPure_2961_);
lean_closure_set(v___f_2971_, 1, v___f_2969_);
v___f_2972_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__9), 8, 3);
lean_closure_set(v___f_2972_, 0, v_toFunctor_2960_);
lean_closure_set(v___f_2972_, 1, v_toPure_2961_);
lean_closure_set(v___f_2972_, 2, v_toBind_2959_);
v___x_2973_ = l_Lake_EStateT_instFunctor___redArg(v_toFunctor_2960_);
v___f_2974_ = lean_alloc_closure((void*)(l_Lake_EStateT_instPure___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2974_, 0, v_toPure_2961_);
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 4, v___f_2970_);
lean_ctor_set(v___x_2963_, 3, v___f_2971_);
lean_ctor_set(v___x_2963_, 2, v___f_2972_);
lean_ctor_set(v___x_2963_, 1, v___f_2974_);
lean_ctor_set(v___x_2963_, 0, v___x_2973_);
v___x_2976_ = v___x_2963_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2978_; 
v_reuseFailAlloc_2978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2978_, 0, v___x_2973_);
lean_ctor_set(v_reuseFailAlloc_2978_, 1, v___f_2974_);
lean_ctor_set(v_reuseFailAlloc_2978_, 2, v___f_2972_);
lean_ctor_set(v_reuseFailAlloc_2978_, 3, v___f_2971_);
lean_ctor_set(v_reuseFailAlloc_2978_, 4, v___f_2970_);
v___x_2976_ = v_reuseFailAlloc_2978_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2977_; 
v___x_2977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2976_);
lean_ctor_set(v___x_2977_, 1, v___f_2968_);
lean_ctor_set(v___x_2977_, 2, v___f_2966_);
return v___x_2977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instAlternativeELogTOfMonad(lean_object* v_m_2983_, lean_object* v_inst_2984_){
_start:
{
lean_object* v___x_2985_; 
v___x_2985_ = l_Lake_instAlternativeELogTOfMonad___redArg(v_inst_2984_);
return v___x_2985_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run___redArg(lean_object* v_self_2986_, lean_object* v_log_2987_){
_start:
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_apply_1(v_self_2986_, v_log_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run(lean_object* v_m_2989_, lean_object* v_00_u03b1_2990_, lean_object* v_self_2991_, lean_object* v_log_2992_){
_start:
{
lean_object* v___x_2993_; 
v___x_2993_ = lean_apply_1(v_self_2991_, v_log_2992_);
return v___x_2993_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x27___redArg(lean_object* v_inst_2995_, lean_object* v_self_2996_, lean_object* v_log_2997_){
_start:
{
lean_object* v_map_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
v_map_2998_ = lean_ctor_get(v_inst_2995_, 0);
lean_inc(v_map_2998_);
lean_dec_ref(v_inst_2995_);
v___x_2999_ = ((lean_object*)(l_Lake_ELogT_run_x27___redArg___closed__0));
v___x_3000_ = lean_apply_1(v_self_2996_, v_log_2997_);
v___x_3001_ = lean_apply_4(v_map_2998_, lean_box(0), lean_box(0), v___x_2999_, v___x_3000_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x27(lean_object* v_m_3002_, lean_object* v_00_u03b1_3003_, lean_object* v_inst_3004_, lean_object* v_self_3005_, lean_object* v_log_3006_){
_start:
{
lean_object* v_map_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v_map_3007_ = lean_ctor_get(v_inst_3004_, 0);
lean_inc(v_map_3007_);
lean_dec_ref(v_inst_3004_);
v___x_3008_ = ((lean_object*)(l_Lake_ELogT_run_x27___redArg___closed__0));
v___x_3009_ = lean_apply_1(v_self_3005_, v_log_3006_);
v___x_3010_ = lean_apply_4(v_map_3007_, lean_box(0), lean_box(0), v___x_3008_, v___x_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT___redArg(lean_object* v_inst_3012_, lean_object* v_self_3013_, lean_object* v_a_3014_){
_start:
{
lean_object* v_map_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; 
v_map_3015_ = lean_ctor_get(v_inst_3012_, 0);
lean_inc(v_map_3015_);
lean_dec_ref(v_inst_3012_);
v___x_3016_ = ((lean_object*)(l_Lake_ELogT_toLogT___redArg___closed__0));
v___x_3017_ = lean_apply_1(v_self_3013_, v_a_3014_);
v___x_3018_ = lean_apply_4(v_map_3015_, lean_box(0), lean_box(0), v___x_3016_, v___x_3017_);
return v___x_3018_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT(lean_object* v_m_3019_, lean_object* v_00_u03b1_3020_, lean_object* v_inst_3021_, lean_object* v_self_3022_, lean_object* v_a_3023_){
_start:
{
lean_object* v_map_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
v_map_3024_ = lean_ctor_get(v_inst_3021_, 0);
lean_inc(v_map_3024_);
lean_dec_ref(v_inst_3021_);
v___x_3025_ = ((lean_object*)(l_Lake_ELogT_toLogT___redArg___closed__0));
v___x_3026_ = lean_apply_1(v_self_3022_, v_a_3023_);
v___x_3027_ = lean_apply_4(v_map_3024_, lean_box(0), lean_box(0), v___x_3025_, v___x_3026_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT_x3f___redArg(lean_object* v_inst_3029_, lean_object* v_self_3030_, lean_object* v_a_3031_){
_start:
{
lean_object* v_map_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v_map_3032_ = lean_ctor_get(v_inst_3029_, 0);
lean_inc(v_map_3032_);
lean_dec_ref(v_inst_3029_);
v___x_3033_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3034_ = lean_apply_1(v_self_3030_, v_a_3031_);
v___x_3035_ = lean_apply_4(v_map_3032_, lean_box(0), lean_box(0), v___x_3033_, v___x_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_toLogT_x3f(lean_object* v_m_3036_, lean_object* v_00_u03b1_3037_, lean_object* v_inst_3038_, lean_object* v_self_3039_, lean_object* v_a_3040_){
_start:
{
lean_object* v_map_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v_map_3041_ = lean_ctor_get(v_inst_3038_, 0);
lean_inc(v_map_3041_);
lean_dec_ref(v_inst_3038_);
v___x_3042_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3043_ = lean_apply_1(v_self_3039_, v_a_3040_);
v___x_3044_ = lean_apply_4(v_map_3041_, lean_box(0), lean_box(0), v___x_3042_, v___x_3043_);
return v___x_3044_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f___redArg(lean_object* v_inst_3045_, lean_object* v_self_3046_, lean_object* v_log_3047_){
_start:
{
lean_object* v_map_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
v_map_3048_ = lean_ctor_get(v_inst_3045_, 0);
lean_inc(v_map_3048_);
lean_dec_ref(v_inst_3045_);
v___x_3049_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3050_ = lean_apply_1(v_self_3046_, v_log_3047_);
v___x_3051_ = lean_apply_4(v_map_3048_, lean_box(0), lean_box(0), v___x_3049_, v___x_3050_);
return v___x_3051_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f(lean_object* v_m_3052_, lean_object* v_00_u03b1_3053_, lean_object* v_inst_3054_, lean_object* v_self_3055_, lean_object* v_log_3056_){
_start:
{
lean_object* v_map_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v_map_3057_ = lean_ctor_get(v_inst_3054_, 0);
lean_inc(v_map_3057_);
lean_dec_ref(v_inst_3054_);
v___x_3058_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3059_ = lean_apply_1(v_self_3055_, v_log_3056_);
v___x_3060_ = lean_apply_4(v_map_3057_, lean_box(0), lean_box(0), v___x_3058_, v___x_3059_);
return v___x_3060_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f_x27___redArg(lean_object* v_inst_3062_, lean_object* v_self_3063_, lean_object* v_log_3064_){
_start:
{
lean_object* v_map_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v_map_3065_ = lean_ctor_get(v_inst_3062_, 0);
lean_inc(v_map_3065_);
lean_dec_ref(v_inst_3062_);
v___x_3066_ = ((lean_object*)(l_Lake_ELogT_run_x3f_x27___redArg___closed__0));
v___x_3067_ = lean_apply_1(v_self_3063_, v_log_3064_);
v___x_3068_ = lean_apply_4(v_map_3065_, lean_box(0), lean_box(0), v___x_3066_, v___x_3067_);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_run_x3f_x27(lean_object* v_m_3069_, lean_object* v_00_u03b1_3070_, lean_object* v_inst_3071_, lean_object* v_self_3072_, lean_object* v_log_3073_){
_start:
{
lean_object* v_map_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; 
v_map_3074_ = lean_ctor_get(v_inst_3071_, 0);
lean_inc(v_map_3074_);
lean_dec_ref(v_inst_3071_);
v___x_3075_ = ((lean_object*)(l_Lake_ELogT_run_x3f_x27___redArg___closed__0));
v___x_3076_ = lean_apply_1(v_self_3072_, v_log_3073_);
v___x_3077_ = lean_apply_4(v_map_3074_, lean_box(0), lean_box(0), v___x_3075_, v___x_3076_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg___lam__0(lean_object* v_f_3078_, lean_object* v_____x_3079_){
_start:
{
lean_object* v_fst_3080_; lean_object* v_snd_3081_; lean_object* v___x_3082_; 
v_fst_3080_ = lean_ctor_get(v_____x_3079_, 0);
lean_inc(v_fst_3080_);
v_snd_3081_ = lean_ctor_get(v_____x_3079_, 1);
lean_inc(v_snd_3081_);
lean_dec_ref(v_____x_3079_);
v___x_3082_ = lean_apply_2(v_f_3078_, v_fst_3080_, v_snd_3081_);
return v___x_3082_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg___lam__1(lean_object* v_toPure_3083_, lean_object* v_toBind_3084_, lean_object* v___f_3085_, lean_object* v_____do__lift_3086_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3086_) == 0)
{
lean_object* v_a_3087_; lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3096_; 
lean_dec(v___f_3085_);
lean_dec(v_toBind_3084_);
v_a_3087_ = lean_ctor_get(v_____do__lift_3086_, 0);
v_a_3088_ = lean_ctor_get(v_____do__lift_3086_, 1);
v_isSharedCheck_3096_ = !lean_is_exclusive(v_____do__lift_3086_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3090_ = v_____do__lift_3086_;
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_inc(v_a_3087_);
lean_dec(v_____do__lift_3086_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3093_; 
if (v_isShared_3091_ == 0)
{
v___x_3093_ = v___x_3090_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_a_3087_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_a_3088_);
v___x_3093_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
lean_object* v___x_3094_; 
v___x_3094_ = lean_apply_2(v_toPure_3083_, lean_box(0), v___x_3093_);
return v___x_3094_;
}
}
}
else
{
lean_object* v_a_3097_; lean_object* v_a_3098_; lean_object* v___x_3100_; uint8_t v_isShared_3101_; uint8_t v_isSharedCheck_3110_; 
v_a_3097_ = lean_ctor_get(v_____do__lift_3086_, 0);
v_a_3098_ = lean_ctor_get(v_____do__lift_3086_, 1);
v_isSharedCheck_3110_ = !lean_is_exclusive(v_____do__lift_3086_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3100_ = v_____do__lift_3086_;
v_isShared_3101_ = v_isSharedCheck_3110_;
goto v_resetjp_3099_;
}
else
{
lean_inc(v_a_3098_);
lean_inc(v_a_3097_);
lean_dec(v_____do__lift_3086_);
v___x_3100_ = lean_box(0);
v_isShared_3101_ = v_isSharedCheck_3110_;
goto v_resetjp_3099_;
}
v_resetjp_3099_:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3106_; 
v___x_3102_ = lean_array_get_size(v_a_3098_);
lean_inc(v_a_3097_);
v___x_3103_ = l_Array_extract___redArg(v_a_3098_, v_a_3097_, v___x_3102_);
v___x_3104_ = l_Array_shrink___redArg(v_a_3098_, v_a_3097_);
lean_dec(v_a_3097_);
if (v_isShared_3101_ == 0)
{
lean_ctor_set_tag(v___x_3100_, 0);
lean_ctor_set(v___x_3100_, 1, v___x_3104_);
lean_ctor_set(v___x_3100_, 0, v___x_3103_);
v___x_3106_ = v___x_3100_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v___x_3103_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v___x_3104_);
v___x_3106_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3107_ = lean_apply_2(v_toPure_3083_, lean_box(0), v___x_3106_);
v___x_3108_ = lean_apply_4(v_toBind_3084_, lean_box(0), lean_box(0), v___x_3107_, v___f_3085_);
return v___x_3108_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog___redArg(lean_object* v_inst_3111_, lean_object* v_f_3112_, lean_object* v_self_3113_, lean_object* v_a_3114_){
_start:
{
lean_object* v_toApplicative_3115_; lean_object* v_toBind_3116_; lean_object* v_toPure_3117_; lean_object* v___f_3118_; lean_object* v___x_3119_; lean_object* v___f_3120_; lean_object* v___x_3121_; 
v_toApplicative_3115_ = lean_ctor_get(v_inst_3111_, 0);
lean_inc_ref(v_toApplicative_3115_);
v_toBind_3116_ = lean_ctor_get(v_inst_3111_, 1);
lean_inc_n(v_toBind_3116_, 2);
lean_dec_ref(v_inst_3111_);
v_toPure_3117_ = lean_ctor_get(v_toApplicative_3115_, 1);
lean_inc(v_toPure_3117_);
lean_dec_ref(v_toApplicative_3115_);
v___f_3118_ = lean_alloc_closure((void*)(l_Lake_ELogT_catchLog___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3118_, 0, v_f_3112_);
v___x_3119_ = lean_apply_1(v_self_3113_, v_a_3114_);
v___f_3120_ = lean_alloc_closure((void*)(l_Lake_ELogT_catchLog___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3120_, 0, v_toPure_3117_);
lean_closure_set(v___f_3120_, 1, v_toBind_3116_);
lean_closure_set(v___f_3120_, 2, v___f_3118_);
v___x_3121_ = lean_apply_4(v_toBind_3116_, lean_box(0), lean_box(0), v___x_3119_, v___f_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_catchLog(lean_object* v_m_3122_, lean_object* v_00_u03b1_3123_, lean_object* v_inst_3124_, lean_object* v_f_3125_, lean_object* v_self_3126_, lean_object* v_a_3127_){
_start:
{
lean_object* v_toApplicative_3128_; lean_object* v_toBind_3129_; lean_object* v_toPure_3130_; lean_object* v___f_3131_; lean_object* v___x_3132_; lean_object* v___f_3133_; lean_object* v___x_3134_; 
v_toApplicative_3128_ = lean_ctor_get(v_inst_3124_, 0);
lean_inc_ref(v_toApplicative_3128_);
v_toBind_3129_ = lean_ctor_get(v_inst_3124_, 1);
lean_inc_n(v_toBind_3129_, 2);
lean_dec_ref(v_inst_3124_);
v_toPure_3130_ = lean_ctor_get(v_toApplicative_3128_, 1);
lean_inc(v_toPure_3130_);
lean_dec_ref(v_toApplicative_3128_);
v___f_3131_ = lean_alloc_closure((void*)(l_Lake_ELogT_catchLog___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3131_, 0, v_f_3125_);
v___x_3132_ = lean_apply_1(v_self_3126_, v_a_3127_);
v___f_3133_ = lean_alloc_closure((void*)(l_Lake_ELogT_catchLog___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3133_, 0, v_toPure_3130_);
lean_closure_set(v___f_3133_, 1, v_toBind_3129_);
lean_closure_set(v___f_3133_, 2, v___f_3131_);
v___x_3134_ = lean_apply_4(v_toBind_3129_, lean_box(0), lean_box(0), v___x_3132_, v___f_3133_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__1(lean_object* v_toPure_3135_, lean_object* v_a_3136_, lean_object* v_____r_3137_){
_start:
{
lean_object* v___x_3138_; 
v___x_3138_ = lean_apply_2(v_toPure_3135_, lean_box(0), v_a_3136_);
return v___x_3138_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__0(lean_object* v_inst_3139_, lean_object* v_a_3140_, lean_object* v_____r_3141_){
_start:
{
lean_object* v_throw_3142_; lean_object* v___x_3143_; 
v_throw_3142_ = lean_ctor_get(v_inst_3139_, 0);
lean_inc(v_throw_3142_);
lean_dec_ref(v_inst_3139_);
v___x_3143_ = lean_apply_2(v_throw_3142_, lean_box(0), v_a_3140_);
return v___x_3143_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__2(lean_object* v_toPure_3144_, lean_object* v_set_3145_, lean_object* v_toBind_3146_, lean_object* v_inst_3147_, lean_object* v_____do__lift_3148_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3148_) == 0)
{
lean_object* v_a_3149_; lean_object* v_a_3150_; lean_object* v___f_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
lean_dec_ref(v_inst_3147_);
v_a_3149_ = lean_ctor_get(v_____do__lift_3148_, 0);
lean_inc(v_a_3149_);
v_a_3150_ = lean_ctor_get(v_____do__lift_3148_, 1);
lean_inc(v_a_3150_);
lean_dec_ref_known(v_____do__lift_3148_, 2);
v___f_3151_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3151_, 0, v_toPure_3144_);
lean_closure_set(v___f_3151_, 1, v_a_3149_);
v___x_3152_ = lean_apply_1(v_set_3145_, v_a_3150_);
v___x_3153_ = lean_apply_4(v_toBind_3146_, lean_box(0), lean_box(0), v___x_3152_, v___f_3151_);
return v___x_3153_;
}
else
{
lean_object* v_a_3154_; lean_object* v_a_3155_; lean_object* v___f_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_dec(v_toPure_3144_);
v_a_3154_ = lean_ctor_get(v_____do__lift_3148_, 0);
lean_inc(v_a_3154_);
v_a_3155_ = lean_ctor_get(v_____do__lift_3148_, 1);
lean_inc(v_a_3155_);
lean_dec_ref_known(v_____do__lift_3148_, 2);
v___f_3156_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3156_, 0, v_inst_3147_);
lean_closure_set(v___f_3156_, 1, v_a_3154_);
v___x_3157_ = lean_apply_1(v_set_3145_, v_a_3155_);
v___x_3158_ = lean_apply_4(v_toBind_3146_, lean_box(0), lean_box(0), v___x_3157_, v___f_3156_);
return v___x_3158_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg___lam__3(lean_object* v_self_3159_, lean_object* v_inst_3160_, lean_object* v_toBind_3161_, lean_object* v___f_3162_, lean_object* v_____do__lift_3163_){
_start:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3164_ = lean_apply_1(v_self_3159_, v_____do__lift_3163_);
v___x_3165_ = lean_apply_2(v_inst_3160_, lean_box(0), v___x_3164_);
v___x_3166_ = lean_apply_4(v_toBind_3161_, lean_box(0), lean_box(0), v___x_3165_, v___f_3162_);
return v___x_3166_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun___redArg(lean_object* v_inst_3167_, lean_object* v_inst_3168_, lean_object* v_inst_3169_, lean_object* v_inst_3170_, lean_object* v_self_3171_){
_start:
{
lean_object* v_toApplicative_3172_; lean_object* v_toBind_3173_; lean_object* v_set_3174_; lean_object* v_modifyGet_3175_; lean_object* v_toPure_3176_; lean_object* v___f_3177_; lean_object* v___x_3178_; lean_object* v___f_3179_; lean_object* v___f_3180_; lean_object* v___x_3181_; 
v_toApplicative_3172_ = lean_ctor_get(v_inst_3167_, 0);
lean_inc_ref(v_toApplicative_3172_);
v_toBind_3173_ = lean_ctor_get(v_inst_3167_, 1);
lean_inc_n(v_toBind_3173_, 3);
lean_dec_ref(v_inst_3167_);
v_set_3174_ = lean_ctor_get(v_inst_3168_, 1);
lean_inc(v_set_3174_);
v_modifyGet_3175_ = lean_ctor_get(v_inst_3168_, 2);
lean_inc(v_modifyGet_3175_);
lean_dec_ref(v_inst_3168_);
v_toPure_3176_ = lean_ctor_get(v_toApplicative_3172_, 1);
lean_inc(v_toPure_3176_);
lean_dec_ref(v_toApplicative_3172_);
v___f_3177_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_3178_ = lean_apply_2(v_modifyGet_3175_, lean_box(0), v___f_3177_);
v___f_3179_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3179_, 0, v_toPure_3176_);
lean_closure_set(v___f_3179_, 1, v_set_3174_);
lean_closure_set(v___f_3179_, 2, v_toBind_3173_);
lean_closure_set(v___f_3179_, 3, v_inst_3169_);
v___f_3180_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3180_, 0, v_self_3171_);
lean_closure_set(v___f_3180_, 1, v_inst_3170_);
lean_closure_set(v___f_3180_, 2, v_toBind_3173_);
lean_closure_set(v___f_3180_, 3, v___f_3179_);
v___x_3181_ = lean_apply_4(v_toBind_3173_, lean_box(0), lean_box(0), v___x_3178_, v___f_3180_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_takeAndRun(lean_object* v_n_3182_, lean_object* v_m_3183_, lean_object* v_00_u03b1_3184_, lean_object* v_inst_3185_, lean_object* v_inst_3186_, lean_object* v_inst_3187_, lean_object* v_inst_3188_, lean_object* v_self_3189_){
_start:
{
lean_object* v_toApplicative_3190_; lean_object* v_toBind_3191_; lean_object* v_set_3192_; lean_object* v_modifyGet_3193_; lean_object* v_toPure_3194_; lean_object* v___f_3195_; lean_object* v___x_3196_; lean_object* v___f_3197_; lean_object* v___f_3198_; lean_object* v___x_3199_; 
v_toApplicative_3190_ = lean_ctor_get(v_inst_3185_, 0);
lean_inc_ref(v_toApplicative_3190_);
v_toBind_3191_ = lean_ctor_get(v_inst_3185_, 1);
lean_inc_n(v_toBind_3191_, 3);
lean_dec_ref(v_inst_3185_);
v_set_3192_ = lean_ctor_get(v_inst_3186_, 1);
lean_inc(v_set_3192_);
v_modifyGet_3193_ = lean_ctor_get(v_inst_3186_, 2);
lean_inc(v_modifyGet_3193_);
lean_dec_ref(v_inst_3186_);
v_toPure_3194_ = lean_ctor_get(v_toApplicative_3190_, 1);
lean_inc(v_toPure_3194_);
lean_dec_ref(v_toApplicative_3190_);
v___f_3195_ = ((lean_object*)(l_Lake_takeLog___redArg___closed__0));
v___x_3196_ = lean_apply_2(v_modifyGet_3193_, lean_box(0), v___f_3195_);
v___f_3197_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3197_, 0, v_toPure_3194_);
lean_closure_set(v___f_3197_, 1, v_set_3192_);
lean_closure_set(v___f_3197_, 2, v_toBind_3191_);
lean_closure_set(v___f_3197_, 3, v_inst_3187_);
v___f_3198_ = lean_alloc_closure((void*)(l_Lake_ELogT_takeAndRun___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3198_, 0, v_self_3189_);
lean_closure_set(v___f_3198_, 1, v_inst_3188_);
lean_closure_set(v___f_3198_, 2, v_toBind_3191_);
lean_closure_set(v___f_3198_, 3, v___f_3197_);
v___x_3199_ = lean_apply_4(v_toBind_3191_, lean_box(0), lean_box(0), v___x_3196_, v___f_3198_);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__2(lean_object* v_toPure_3200_, lean_object* v_x_3201_){
_start:
{
lean_object* v___x_3202_; lean_object* v___x_3203_; 
v___x_3202_ = lean_box(0);
v___x_3203_ = lean_apply_2(v_toPure_3200_, lean_box(0), v___x_3202_);
return v___x_3203_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__0(lean_object* v_a_3204_, lean_object* v_toPure_3205_, lean_object* v_x_3206_){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3207_, 0, v_a_3204_);
v___x_3208_ = lean_apply_2(v_toPure_3205_, lean_box(0), v___x_3207_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__1(lean_object* v_toPure_3209_, lean_object* v___x_3210_, lean_object* v_toSeqRight_3211_, lean_object* v_inst_3212_, lean_object* v___f_3213_, lean_object* v___f_3214_, lean_object* v___f_3215_, lean_object* v_____do__lift_3216_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v_a_3218_; lean_object* v___f_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; uint8_t v___x_3222_; 
lean_dec(v___f_3215_);
lean_dec(v___f_3214_);
v_a_3217_ = lean_ctor_get(v_____do__lift_3216_, 0);
lean_inc(v_a_3217_);
v_a_3218_ = lean_ctor_get(v_____do__lift_3216_, 1);
lean_inc(v_a_3218_);
lean_dec_ref_known(v_____do__lift_3216_, 2);
lean_inc(v_toPure_3209_);
v___f_3219_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3219_, 0, v_a_3217_);
lean_closure_set(v___f_3219_, 1, v_toPure_3209_);
v___x_3220_ = lean_array_get_size(v_a_3218_);
v___x_3221_ = lean_box(0);
v___x_3222_ = lean_nat_dec_lt(v___x_3210_, v___x_3220_);
if (v___x_3222_ == 0)
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
lean_dec(v_a_3218_);
lean_dec(v___f_3213_);
lean_dec_ref(v_inst_3212_);
v___x_3223_ = lean_apply_2(v_toPure_3209_, lean_box(0), v___x_3221_);
v___x_3224_ = lean_apply_4(v_toSeqRight_3211_, lean_box(0), lean_box(0), v___x_3223_, v___f_3219_);
return v___x_3224_;
}
else
{
size_t v___x_3225_; size_t v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
lean_dec(v_toPure_3209_);
v___x_3225_ = ((size_t)0ULL);
v___x_3226_ = lean_usize_of_nat(v___x_3220_);
v___x_3227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3212_, v___f_3213_, v_a_3218_, v___x_3225_, v___x_3226_, v___x_3221_);
v___x_3228_ = lean_apply_4(v_toSeqRight_3211_, lean_box(0), lean_box(0), v___x_3227_, v___f_3219_);
return v___x_3228_;
}
}
else
{
lean_object* v_a_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; uint8_t v___x_3232_; 
lean_dec(v___f_3213_);
v_a_3229_ = lean_ctor_get(v_____do__lift_3216_, 1);
lean_inc(v_a_3229_);
lean_dec_ref_known(v_____do__lift_3216_, 2);
v___x_3230_ = lean_array_get_size(v_a_3229_);
v___x_3231_ = lean_box(0);
v___x_3232_ = lean_nat_dec_lt(v___x_3210_, v___x_3230_);
if (v___x_3232_ == 0)
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
lean_dec(v_a_3229_);
lean_dec(v___f_3215_);
lean_dec_ref(v_inst_3212_);
v___x_3233_ = lean_apply_2(v_toPure_3209_, lean_box(0), v___x_3231_);
v___x_3234_ = lean_apply_4(v_toSeqRight_3211_, lean_box(0), lean_box(0), v___x_3233_, v___f_3214_);
return v___x_3234_;
}
else
{
size_t v___x_3235_; size_t v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; 
lean_dec(v_toPure_3209_);
v___x_3235_ = ((size_t)0ULL);
v___x_3236_ = lean_usize_of_nat(v___x_3230_);
v___x_3237_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3212_, v___f_3215_, v_a_3229_, v___x_3235_, v___x_3236_, v___x_3231_);
v___x_3238_ = lean_apply_4(v_toSeqRight_3211_, lean_box(0), lean_box(0), v___x_3237_, v___f_3214_);
return v___x_3238_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg___lam__1___boxed(lean_object* v_toPure_3239_, lean_object* v___x_3240_, lean_object* v_toSeqRight_3241_, lean_object* v_inst_3242_, lean_object* v___f_3243_, lean_object* v___f_3244_, lean_object* v___f_3245_, lean_object* v_____do__lift_3246_){
_start:
{
lean_object* v_res_3247_; 
v_res_3247_ = l_Lake_ELogT_replayLog_x3f___redArg___lam__1(v_toPure_3239_, v___x_3240_, v_toSeqRight_3241_, v_inst_3242_, v___f_3243_, v___f_3244_, v___f_3245_, v_____do__lift_3246_);
lean_dec(v___x_3240_);
return v_res_3247_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f___redArg(lean_object* v_inst_3248_, lean_object* v_logger_3249_, lean_object* v_inst_3250_, lean_object* v_self_3251_){
_start:
{
lean_object* v_toApplicative_3252_; lean_object* v_toBind_3253_; lean_object* v_toPure_3254_; lean_object* v_toSeqRight_3255_; lean_object* v___f_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___f_3261_; lean_object* v___f_3262_; lean_object* v___x_3263_; 
v_toApplicative_3252_ = lean_ctor_get(v_inst_3248_, 0);
v_toBind_3253_ = lean_ctor_get(v_inst_3248_, 1);
lean_inc(v_toBind_3253_);
v_toPure_3254_ = lean_ctor_get(v_toApplicative_3252_, 1);
lean_inc_n(v_toPure_3254_, 2);
v_toSeqRight_3255_ = lean_ctor_get(v_toApplicative_3252_, 4);
lean_inc(v_toSeqRight_3255_);
v___f_3256_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3256_, 0, v_logger_3249_);
v___x_3257_ = lean_unsigned_to_nat(0u);
v___x_3258_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3259_ = lean_apply_1(v_self_3251_, v___x_3258_);
v___x_3260_ = lean_apply_2(v_inst_3250_, lean_box(0), v___x_3259_);
v___f_3261_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3261_, 0, v_toPure_3254_);
lean_inc_ref(v___f_3256_);
v___f_3262_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog_x3f___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_3262_, 0, v_toPure_3254_);
lean_closure_set(v___f_3262_, 1, v___x_3257_);
lean_closure_set(v___f_3262_, 2, v_toSeqRight_3255_);
lean_closure_set(v___f_3262_, 3, v_inst_3248_);
lean_closure_set(v___f_3262_, 4, v___f_3256_);
lean_closure_set(v___f_3262_, 5, v___f_3261_);
lean_closure_set(v___f_3262_, 6, v___f_3256_);
v___x_3263_ = lean_apply_4(v_toBind_3253_, lean_box(0), lean_box(0), v___x_3260_, v___f_3262_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog_x3f(lean_object* v_n_3264_, lean_object* v_m_3265_, lean_object* v_00_u03b1_3266_, lean_object* v_inst_3267_, lean_object* v_logger_3268_, lean_object* v_inst_3269_, lean_object* v_self_3270_){
_start:
{
lean_object* v_toApplicative_3271_; lean_object* v_toBind_3272_; lean_object* v_toPure_3273_; lean_object* v_toSeqRight_3274_; lean_object* v___f_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___f_3280_; lean_object* v___f_3281_; lean_object* v___x_3282_; 
v_toApplicative_3271_ = lean_ctor_get(v_inst_3267_, 0);
v_toBind_3272_ = lean_ctor_get(v_inst_3267_, 1);
lean_inc(v_toBind_3272_);
v_toPure_3273_ = lean_ctor_get(v_toApplicative_3271_, 1);
lean_inc_n(v_toPure_3273_, 2);
v_toSeqRight_3274_ = lean_ctor_get(v_toApplicative_3271_, 4);
lean_inc(v_toSeqRight_3274_);
v___f_3275_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3275_, 0, v_logger_3268_);
v___x_3276_ = lean_unsigned_to_nat(0u);
v___x_3277_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3278_ = lean_apply_1(v_self_3270_, v___x_3277_);
v___x_3279_ = lean_apply_2(v_inst_3269_, lean_box(0), v___x_3278_);
v___f_3280_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3280_, 0, v_toPure_3273_);
lean_inc_ref(v___f_3275_);
v___f_3281_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog_x3f___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_3281_, 0, v_toPure_3273_);
lean_closure_set(v___f_3281_, 1, v___x_3276_);
lean_closure_set(v___f_3281_, 2, v_toSeqRight_3274_);
lean_closure_set(v___f_3281_, 3, v_inst_3267_);
lean_closure_set(v___f_3281_, 4, v___f_3275_);
lean_closure_set(v___f_3281_, 5, v___f_3280_);
lean_closure_set(v___f_3281_, 6, v___f_3275_);
v___x_3282_ = lean_apply_4(v_toBind_3272_, lean_box(0), lean_box(0), v___x_3279_, v___f_3281_);
return v___x_3282_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__3(lean_object* v_toPure_3283_, lean_object* v_a_3284_, lean_object* v_x_3285_){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = lean_apply_2(v_toPure_3283_, lean_box(0), v_a_3284_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__0(lean_object* v_toApplicative_3287_, lean_object* v_toPure_3288_, lean_object* v___x_3289_, lean_object* v_toSeqRight_3290_, lean_object* v_inst_3291_, lean_object* v___f_3292_, lean_object* v___f_3293_, lean_object* v___f_3294_, lean_object* v_____do__lift_3295_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3295_) == 0)
{
lean_object* v_a_3296_; lean_object* v_a_3297_; lean_object* v_toPure_3298_; lean_object* v___f_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
lean_dec(v___f_3294_);
lean_dec(v___f_3293_);
v_a_3296_ = lean_ctor_get(v_____do__lift_3295_, 0);
lean_inc(v_a_3296_);
v_a_3297_ = lean_ctor_get(v_____do__lift_3295_, 1);
lean_inc(v_a_3297_);
lean_dec_ref_known(v_____do__lift_3295_, 2);
v_toPure_3298_ = lean_ctor_get(v_toApplicative_3287_, 1);
lean_inc(v_toPure_3298_);
lean_dec_ref(v_toApplicative_3287_);
v___f_3299_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3299_, 0, v_toPure_3288_);
lean_closure_set(v___f_3299_, 1, v_a_3296_);
v___x_3300_ = lean_array_get_size(v_a_3297_);
v___x_3301_ = lean_box(0);
v___x_3302_ = lean_nat_dec_lt(v___x_3289_, v___x_3300_);
if (v___x_3302_ == 0)
{
lean_object* v___x_3303_; lean_object* v___x_3304_; 
lean_dec(v_a_3297_);
lean_dec(v___f_3292_);
lean_dec_ref(v_inst_3291_);
v___x_3303_ = lean_apply_2(v_toPure_3298_, lean_box(0), v___x_3301_);
v___x_3304_ = lean_apply_4(v_toSeqRight_3290_, lean_box(0), lean_box(0), v___x_3303_, v___f_3299_);
return v___x_3304_;
}
else
{
size_t v___x_3305_; size_t v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; 
lean_dec(v_toPure_3298_);
v___x_3305_ = ((size_t)0ULL);
v___x_3306_ = lean_usize_of_nat(v___x_3300_);
v___x_3307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3291_, v___f_3292_, v_a_3297_, v___x_3305_, v___x_3306_, v___x_3301_);
v___x_3308_ = lean_apply_4(v_toSeqRight_3290_, lean_box(0), lean_box(0), v___x_3307_, v___f_3299_);
return v___x_3308_;
}
}
else
{
lean_object* v_a_3309_; lean_object* v_toPure_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; uint8_t v___x_3313_; 
lean_dec(v___f_3292_);
lean_dec(v_toPure_3288_);
v_a_3309_ = lean_ctor_get(v_____do__lift_3295_, 1);
lean_inc(v_a_3309_);
lean_dec_ref_known(v_____do__lift_3295_, 2);
v_toPure_3310_ = lean_ctor_get(v_toApplicative_3287_, 1);
lean_inc(v_toPure_3310_);
lean_dec_ref(v_toApplicative_3287_);
v___x_3311_ = lean_array_get_size(v_a_3309_);
v___x_3312_ = lean_box(0);
v___x_3313_ = lean_nat_dec_lt(v___x_3289_, v___x_3311_);
if (v___x_3313_ == 0)
{
lean_object* v___x_3314_; lean_object* v___x_3315_; 
lean_dec(v_a_3309_);
lean_dec(v___f_3294_);
lean_dec_ref(v_inst_3291_);
v___x_3314_ = lean_apply_2(v_toPure_3310_, lean_box(0), v___x_3312_);
v___x_3315_ = lean_apply_4(v_toSeqRight_3290_, lean_box(0), lean_box(0), v___x_3314_, v___f_3293_);
return v___x_3315_;
}
else
{
size_t v___x_3316_; size_t v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec(v_toPure_3310_);
v___x_3316_ = ((size_t)0ULL);
v___x_3317_ = lean_usize_of_nat(v___x_3311_);
v___x_3318_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3291_, v___f_3294_, v_a_3309_, v___x_3316_, v___x_3317_, v___x_3312_);
v___x_3319_ = lean_apply_4(v_toSeqRight_3290_, lean_box(0), lean_box(0), v___x_3318_, v___f_3293_);
return v___x_3319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg___lam__0___boxed(lean_object* v_toApplicative_3320_, lean_object* v_toPure_3321_, lean_object* v___x_3322_, lean_object* v_toSeqRight_3323_, lean_object* v_inst_3324_, lean_object* v___f_3325_, lean_object* v___f_3326_, lean_object* v___f_3327_, lean_object* v_____do__lift_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l_Lake_ELogT_replayLog___redArg___lam__0(v_toApplicative_3320_, v_toPure_3321_, v___x_3322_, v_toSeqRight_3323_, v_inst_3324_, v___f_3325_, v___f_3326_, v___f_3327_, v_____do__lift_3328_);
lean_dec(v___x_3322_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog___redArg(lean_object* v_inst_3330_, lean_object* v_inst_3331_, lean_object* v_logger_3332_, lean_object* v_inst_3333_, lean_object* v_self_3334_){
_start:
{
lean_object* v_toApplicative_3335_; lean_object* v_toApplicative_3336_; lean_object* v_toBind_3337_; lean_object* v_failure_3338_; lean_object* v_toPure_3339_; lean_object* v_toSeqRight_3340_; lean_object* v___f_3341_; lean_object* v___f_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___f_3347_; lean_object* v___x_3348_; 
v_toApplicative_3335_ = lean_ctor_get(v_inst_3330_, 0);
lean_inc_ref(v_toApplicative_3335_);
v_toApplicative_3336_ = lean_ctor_get(v_inst_3331_, 0);
lean_inc_ref(v_toApplicative_3336_);
v_toBind_3337_ = lean_ctor_get(v_inst_3331_, 1);
lean_inc(v_toBind_3337_);
v_failure_3338_ = lean_ctor_get(v_inst_3330_, 1);
lean_inc(v_failure_3338_);
lean_dec_ref(v_inst_3330_);
v_toPure_3339_ = lean_ctor_get(v_toApplicative_3335_, 1);
lean_inc(v_toPure_3339_);
v_toSeqRight_3340_ = lean_ctor_get(v_toApplicative_3335_, 4);
lean_inc(v_toSeqRight_3340_);
lean_dec_ref(v_toApplicative_3335_);
v___f_3341_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3341_, 0, v_logger_3332_);
v___f_3342_ = lean_alloc_closure((void*)(l_Lake_MonadLog_error___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3342_, 0, v_failure_3338_);
v___x_3343_ = lean_unsigned_to_nat(0u);
v___x_3344_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3345_ = lean_apply_1(v_self_3334_, v___x_3344_);
v___x_3346_ = lean_apply_2(v_inst_3333_, lean_box(0), v___x_3345_);
lean_inc_ref(v___f_3341_);
v___f_3347_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_3347_, 0, v_toApplicative_3336_);
lean_closure_set(v___f_3347_, 1, v_toPure_3339_);
lean_closure_set(v___f_3347_, 2, v___x_3343_);
lean_closure_set(v___f_3347_, 3, v_toSeqRight_3340_);
lean_closure_set(v___f_3347_, 4, v_inst_3331_);
lean_closure_set(v___f_3347_, 5, v___f_3341_);
lean_closure_set(v___f_3347_, 6, v___f_3342_);
lean_closure_set(v___f_3347_, 7, v___f_3341_);
v___x_3348_ = lean_apply_4(v_toBind_3337_, lean_box(0), lean_box(0), v___x_3346_, v___f_3347_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Lake_ELogT_replayLog(lean_object* v_n_3349_, lean_object* v_m_3350_, lean_object* v_00_u03b1_3351_, lean_object* v_inst_3352_, lean_object* v_inst_3353_, lean_object* v_logger_3354_, lean_object* v_inst_3355_, lean_object* v_self_3356_){
_start:
{
lean_object* v_toApplicative_3357_; lean_object* v_toApplicative_3358_; lean_object* v_toBind_3359_; lean_object* v_failure_3360_; lean_object* v_toPure_3361_; lean_object* v_toSeqRight_3362_; lean_object* v___f_3363_; lean_object* v___f_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___f_3369_; lean_object* v___x_3370_; 
v_toApplicative_3357_ = lean_ctor_get(v_inst_3352_, 0);
lean_inc_ref(v_toApplicative_3357_);
v_toApplicative_3358_ = lean_ctor_get(v_inst_3353_, 0);
lean_inc_ref(v_toApplicative_3358_);
v_toBind_3359_ = lean_ctor_get(v_inst_3353_, 1);
lean_inc(v_toBind_3359_);
v_failure_3360_ = lean_ctor_get(v_inst_3352_, 1);
lean_inc(v_failure_3360_);
lean_dec_ref(v_inst_3352_);
v_toPure_3361_ = lean_ctor_get(v_toApplicative_3357_, 1);
lean_inc(v_toPure_3361_);
v_toSeqRight_3362_ = lean_ctor_get(v_toApplicative_3357_, 4);
lean_inc(v_toSeqRight_3362_);
lean_dec_ref(v_toApplicative_3357_);
v___f_3363_ = lean_alloc_closure((void*)(l_Lake_Log_replay___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3363_, 0, v_logger_3354_);
v___f_3364_ = lean_alloc_closure((void*)(l_Lake_MonadLog_error___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3364_, 0, v_failure_3360_);
v___x_3365_ = lean_unsigned_to_nat(0u);
v___x_3366_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3367_ = lean_apply_1(v_self_3356_, v___x_3366_);
v___x_3368_ = lean_apply_2(v_inst_3355_, lean_box(0), v___x_3367_);
lean_inc_ref(v___f_3363_);
v___f_3369_ = lean_alloc_closure((void*)(l_Lake_ELogT_replayLog___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_3369_, 0, v_toApplicative_3358_);
lean_closure_set(v___f_3369_, 1, v_toPure_3361_);
lean_closure_set(v___f_3369_, 2, v___x_3365_);
lean_closure_set(v___f_3369_, 3, v_toSeqRight_3362_);
lean_closure_set(v___f_3369_, 4, v_inst_3353_);
lean_closure_set(v___f_3369_, 5, v___f_3363_);
lean_closure_set(v___f_3369_, 6, v___f_3364_);
lean_closure_set(v___f_3369_, 7, v___f_3363_);
v___x_3370_ = lean_apply_4(v_toBind_3359_, lean_box(0), lean_box(0), v___x_3368_, v___f_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___lam__0(lean_object* v_val_3371_, uint8_t v_outLv_3372_, uint8_t v_val_3373_, lean_object* v_inst_3374_, lean_object* v_e_3375_){
_start:
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3376_ = lean_box(v_outLv_3372_);
v___x_3377_ = lean_box(v_val_3373_);
v___x_3378_ = lean_alloc_closure((void*)(l_Lake_logToStream___boxed), 5, 4);
lean_closure_set(v___x_3378_, 0, v_e_3375_);
lean_closure_set(v___x_3378_, 1, v_val_3371_);
lean_closure_set(v___x_3378_, 2, v___x_3376_);
lean_closure_set(v___x_3378_, 3, v___x_3377_);
v___x_3379_ = lean_apply_2(v_inst_3374_, lean_box(0), v___x_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___lam__0___boxed(lean_object* v_val_3380_, lean_object* v_outLv_3381_, lean_object* v_val_3382_, lean_object* v_inst_3383_, lean_object* v_e_3384_){
_start:
{
uint8_t v_outLv_boxed_3385_; uint8_t v_val_44__boxed_3386_; lean_object* v_res_3387_; 
v_outLv_boxed_3385_ = lean_unbox(v_outLv_3381_);
v_val_44__boxed_3386_ = lean_unbox(v_val_3382_);
v_res_3387_ = l_Lake_LogConfig_getLogger___redArg___lam__0(v_val_3380_, v_outLv_boxed_3385_, v_val_44__boxed_3386_, v_inst_3383_, v_e_3384_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg(lean_object* v_inst_3388_, lean_object* v_self_3389_){
_start:
{
uint8_t v_outLv_3391_; uint8_t v_ansiMode_3392_; lean_object* v_out_3393_; lean_object* v___x_3394_; uint8_t v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___f_3398_; 
v_outLv_3391_ = lean_ctor_get_uint8(v_self_3389_, sizeof(void*)*1 + 1);
v_ansiMode_3392_ = lean_ctor_get_uint8(v_self_3389_, sizeof(void*)*1 + 2);
v_out_3393_ = lean_ctor_get(v_self_3389_, 0);
v___x_3394_ = l_Lake_OutStream_get(v_out_3393_);
lean_inc_ref(v___x_3394_);
v___x_3395_ = l_Lake_AnsiMode_isEnabled(v___x_3394_, v_ansiMode_3392_);
v___x_3396_ = lean_box(v_outLv_3391_);
v___x_3397_ = lean_box(v___x_3395_);
v___f_3398_ = lean_alloc_closure((void*)(l_Lake_LogConfig_getLogger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3398_, 0, v___x_3394_);
lean_closure_set(v___f_3398_, 1, v___x_3396_);
lean_closure_set(v___f_3398_, 2, v___x_3397_);
lean_closure_set(v___f_3398_, 3, v_inst_3388_);
return v___f_3398_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___redArg___boxed(lean_object* v_inst_3399_, lean_object* v_self_3400_, lean_object* v_a_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l_Lake_LogConfig_getLogger___redArg(v_inst_3399_, v_self_3400_);
lean_dec_ref(v_self_3400_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger(lean_object* v_m_3403_, lean_object* v_inst_3404_, lean_object* v_self_3405_){
_start:
{
uint8_t v_outLv_3407_; uint8_t v_ansiMode_3408_; lean_object* v_out_3409_; lean_object* v___x_3410_; uint8_t v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___f_3414_; 
v_outLv_3407_ = lean_ctor_get_uint8(v_self_3405_, sizeof(void*)*1 + 1);
v_ansiMode_3408_ = lean_ctor_get_uint8(v_self_3405_, sizeof(void*)*1 + 2);
v_out_3409_ = lean_ctor_get(v_self_3405_, 0);
v___x_3410_ = l_Lake_OutStream_get(v_out_3409_);
lean_inc_ref(v___x_3410_);
v___x_3411_ = l_Lake_AnsiMode_isEnabled(v___x_3410_, v_ansiMode_3408_);
v___x_3412_ = lean_box(v_outLv_3407_);
v___x_3413_ = lean_box(v___x_3411_);
v___f_3414_ = lean_alloc_closure((void*)(l_Lake_LogConfig_getLogger___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3414_, 0, v___x_3410_);
lean_closure_set(v___f_3414_, 1, v___x_3412_);
lean_closure_set(v___f_3414_, 2, v___x_3413_);
lean_closure_set(v___f_3414_, 3, v_inst_3404_);
return v___f_3414_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogConfig_getLogger___boxed(lean_object* v_m_3415_, lean_object* v_inst_3416_, lean_object* v_self_3417_, lean_object* v_a_3418_){
_start:
{
lean_object* v_res_3419_; 
v_res_3419_ = l_Lake_LogConfig_getLogger(v_m_3415_, v_inst_3416_, v_self_3417_);
lean_dec_ref(v_self_3417_);
return v_res_3419_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_){
_start:
{
lean_object* v___x_3424_; 
v___x_3424_ = lean_apply_1(v___y_3421_, lean_box(0));
if (lean_ptr_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; lean_object* v___x_3426_; 
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3425_);
lean_dec_ref_known(v___x_3424_, 1);
v___x_3426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3426_, 0, v_a_3425_);
lean_ctor_set(v___x_3426_, 1, v___y_3422_);
return v___x_3426_;
}
else
{
lean_object* v_a_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v_a_3427_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3427_);
lean_dec_ref_known(v___x_3424_, 1);
v___x_3428_ = lean_io_error_to_string(v_a_3427_);
v___x_3429_ = 3;
v___x_3430_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3430_, 0, v___x_3428_);
lean_ctor_set_uint8(v___x_3430_, sizeof(void*)*1, v___x_3429_);
v___x_3431_ = lean_array_get_size(v___y_3422_);
v___x_3432_ = lean_array_push(v___y_3422_, v___x_3430_);
v___x_3433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3431_);
lean_ctor_set(v___x_3433_, 1, v___x_3432_);
return v___x_3433_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_){
_start:
{
lean_object* v_res_3438_; 
v_res_3438_ = l_Lake_LogIO_instMonadLiftIO___lam__0(v_00_u03b1_3434_, v___y_3435_, v___y_3436_);
return v_res_3438_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___lam__0(lean_object* v_val_3441_, uint8_t v___y_3442_, uint8_t v_val_3443_, lean_object* v_x_3444_, lean_object* v___y_3445_){
_start:
{
lean_object* v___x_3447_; 
v___x_3447_ = l_Lake_logToStream(v___y_3445_, v_val_3441_, v___y_3442_, v_val_3443_);
return v___x_3447_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___lam__0___boxed(lean_object* v_val_3448_, lean_object* v___y_3449_, lean_object* v_val_3450_, lean_object* v_x_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
uint8_t v___y_695__boxed_3454_; uint8_t v_val_696__boxed_3455_; lean_object* v_res_3456_; 
v___y_695__boxed_3454_ = lean_unbox(v___y_3449_);
v_val_696__boxed_3455_ = lean_unbox(v_val_3450_);
v_res_3456_ = l_Lake_LogIO_toBaseIO___redArg___lam__0(v_val_3448_, v___y_695__boxed_3454_, v_val_696__boxed_3455_, v_x_3451_, v___y_3452_);
lean_dec_ref(v___y_3452_);
return v_res_3456_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg(lean_object* v_self_3457_, lean_object* v_cfg_3458_){
_start:
{
lean_object* v___y_3461_; uint8_t v___y_3462_; lean_object* v___x_3464_; lean_object* v___y_3466_; uint8_t v___y_3467_; lean_object* v___y_3468_; uint8_t v___y_3469_; lean_object* v___y_3486_; lean_object* v___y_3487_; uint8_t v___y_3488_; lean_object* v___x_3490_; lean_object* v___x_3491_; 
v___x_3464_ = l_instMonadBaseIO;
v___x_3490_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3491_ = lean_apply_2(v_self_3457_, v___x_3490_, lean_box(0));
if (lean_ptr_tag(v___x_3491_) == 0)
{
lean_object* v_a_3492_; lean_object* v_a_3493_; uint8_t v_failLv_3494_; uint8_t v_outLv_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; uint8_t v___x_3498_; 
v_a_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_a_3492_);
v_a_3493_ = lean_ctor_get(v___x_3491_, 1);
lean_inc(v_a_3493_);
lean_dec_ref_known(v___x_3491_, 2);
v_failLv_3494_ = lean_ctor_get_uint8(v_cfg_3458_, sizeof(void*)*1);
v_outLv_3495_ = lean_ctor_get_uint8(v_cfg_3458_, sizeof(void*)*1 + 1);
v___x_3496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3496_, 0, v_a_3492_);
v___x_3497_ = l_Lake_Log_maxLv(v_a_3493_);
v___x_3498_ = l_Lake_instOrdLogLevel_ord(v_failLv_3494_, v___x_3497_);
if (v___x_3498_ == 2)
{
uint8_t v___x_3499_; 
v___x_3499_ = 0;
v___y_3466_ = v___x_3496_;
v___y_3467_ = v___x_3499_;
v___y_3468_ = v_a_3493_;
v___y_3469_ = v_outLv_3495_;
goto v___jp_3465_;
}
else
{
uint8_t v___x_3500_; 
v___x_3500_ = 1;
v___y_3486_ = v___x_3496_;
v___y_3487_ = v_a_3493_;
v___y_3488_ = v___x_3500_;
goto v___jp_3485_;
}
}
else
{
lean_object* v_a_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; 
v_a_3501_ = lean_ctor_get(v___x_3491_, 1);
lean_inc(v_a_3501_);
lean_dec_ref_known(v___x_3491_, 2);
v___x_3502_ = lean_box(0);
v___x_3503_ = 1;
v___y_3486_ = v___x_3502_;
v___y_3487_ = v_a_3501_;
v___y_3488_ = v___x_3503_;
goto v___jp_3485_;
}
v___jp_3460_:
{
if (v___y_3462_ == 0)
{
return v___y_3461_;
}
else
{
lean_object* v___x_3463_; 
lean_dec(v___y_3461_);
v___x_3463_ = lean_box(0);
return v___x_3463_;
}
}
v___jp_3465_:
{
uint8_t v_ansiMode_3470_; lean_object* v_out_3471_; lean_object* v___x_3472_; uint8_t v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; uint8_t v___x_3476_; 
v_ansiMode_3470_ = lean_ctor_get_uint8(v_cfg_3458_, sizeof(void*)*1 + 2);
v_out_3471_ = lean_ctor_get(v_cfg_3458_, 0);
v___x_3472_ = l_Lake_OutStream_get(v_out_3471_);
lean_inc_ref(v___x_3472_);
v___x_3473_ = l_Lake_AnsiMode_isEnabled(v___x_3472_, v_ansiMode_3470_);
v___x_3474_ = lean_unsigned_to_nat(0u);
v___x_3475_ = lean_array_get_size(v___y_3468_);
v___x_3476_ = lean_nat_dec_lt(v___x_3474_, v___x_3475_);
if (v___x_3476_ == 0)
{
lean_dec_ref(v___x_3472_);
lean_dec_ref(v___y_3468_);
v___y_3461_ = v___y_3466_;
v___y_3462_ = v___y_3467_;
goto v___jp_3460_;
}
else
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___f_3479_; lean_object* v___x_3480_; size_t v___x_3481_; size_t v___x_3482_; lean_object* v___x_476__overap_3483_; lean_object* v___x_3484_; 
v___x_3477_ = lean_box(v___y_3469_);
v___x_3478_ = lean_box(v___x_3473_);
v___f_3479_ = lean_alloc_closure((void*)(l_Lake_LogIO_toBaseIO___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_3479_, 0, v___x_3472_);
lean_closure_set(v___f_3479_, 1, v___x_3477_);
lean_closure_set(v___f_3479_, 2, v___x_3478_);
v___x_3480_ = lean_box(0);
v___x_3481_ = ((size_t)0ULL);
v___x_3482_ = lean_usize_of_nat(v___x_3475_);
v___x_476__overap_3483_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3464_, v___f_3479_, v___y_3468_, v___x_3481_, v___x_3482_, v___x_3480_);
v___x_3484_ = lean_apply_1(v___x_476__overap_3483_, lean_box(0));
v___y_3461_ = v___y_3466_;
v___y_3462_ = v___y_3467_;
goto v___jp_3460_;
}
}
v___jp_3485_:
{
uint8_t v___x_3489_; 
v___x_3489_ = 0;
v___y_3466_ = v___y_3486_;
v___y_3467_ = v___y_3488_;
v___y_3468_ = v___y_3487_;
v___y_3469_ = v___x_3489_;
goto v___jp_3465_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___redArg___boxed(lean_object* v_self_3504_, lean_object* v_cfg_3505_, lean_object* v_a_3506_){
_start:
{
lean_object* v_res_3507_; 
v_res_3507_ = l_Lake_LogIO_toBaseIO___redArg(v_self_3504_, v_cfg_3505_);
lean_dec_ref(v_cfg_3505_);
return v_res_3507_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO(lean_object* v_00_u03b1_3508_, lean_object* v_self_3509_, lean_object* v_cfg_3510_){
_start:
{
lean_object* v___y_3513_; uint8_t v___y_3514_; lean_object* v___x_3516_; lean_object* v___y_3518_; uint8_t v___y_3519_; lean_object* v___y_3520_; uint8_t v___y_3521_; lean_object* v___y_3538_; lean_object* v___y_3539_; uint8_t v___y_3540_; lean_object* v___x_3542_; lean_object* v___x_3543_; 
v___x_3516_ = l_instMonadBaseIO;
v___x_3542_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3543_ = lean_apply_2(v_self_3509_, v___x_3542_, lean_box(0));
if (lean_ptr_tag(v___x_3543_) == 0)
{
lean_object* v_a_3544_; lean_object* v_a_3545_; uint8_t v_failLv_3546_; uint8_t v_outLv_3547_; lean_object* v___x_3548_; uint8_t v___x_3549_; uint8_t v___x_3550_; 
v_a_3544_ = lean_ctor_get(v___x_3543_, 0);
lean_inc(v_a_3544_);
v_a_3545_ = lean_ctor_get(v___x_3543_, 1);
lean_inc(v_a_3545_);
lean_dec_ref_known(v___x_3543_, 2);
v_failLv_3546_ = lean_ctor_get_uint8(v_cfg_3510_, sizeof(void*)*1);
v_outLv_3547_ = lean_ctor_get_uint8(v_cfg_3510_, sizeof(void*)*1 + 1);
v___x_3548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3548_, 0, v_a_3544_);
v___x_3549_ = l_Lake_Log_maxLv(v_a_3545_);
v___x_3550_ = l_Lake_instOrdLogLevel_ord(v_failLv_3546_, v___x_3549_);
if (v___x_3550_ == 2)
{
uint8_t v___x_3551_; 
v___x_3551_ = 0;
v___y_3518_ = v___x_3548_;
v___y_3519_ = v___x_3551_;
v___y_3520_ = v_a_3545_;
v___y_3521_ = v_outLv_3547_;
goto v___jp_3517_;
}
else
{
uint8_t v___x_3552_; 
v___x_3552_ = 1;
v___y_3538_ = v___x_3548_;
v___y_3539_ = v_a_3545_;
v___y_3540_ = v___x_3552_;
goto v___jp_3537_;
}
}
else
{
lean_object* v_a_3553_; lean_object* v___x_3554_; uint8_t v___x_3555_; 
v_a_3553_ = lean_ctor_get(v___x_3543_, 1);
lean_inc(v_a_3553_);
lean_dec_ref_known(v___x_3543_, 2);
v___x_3554_ = lean_box(0);
v___x_3555_ = 1;
v___y_3538_ = v___x_3554_;
v___y_3539_ = v_a_3553_;
v___y_3540_ = v___x_3555_;
goto v___jp_3537_;
}
v___jp_3512_:
{
if (v___y_3514_ == 0)
{
return v___y_3513_;
}
else
{
lean_object* v___x_3515_; 
lean_dec(v___y_3513_);
v___x_3515_ = lean_box(0);
return v___x_3515_;
}
}
v___jp_3517_:
{
uint8_t v_ansiMode_3522_; lean_object* v_out_3523_; lean_object* v___x_3524_; uint8_t v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; uint8_t v___x_3528_; 
v_ansiMode_3522_ = lean_ctor_get_uint8(v_cfg_3510_, sizeof(void*)*1 + 2);
v_out_3523_ = lean_ctor_get(v_cfg_3510_, 0);
v___x_3524_ = l_Lake_OutStream_get(v_out_3523_);
lean_inc_ref(v___x_3524_);
v___x_3525_ = l_Lake_AnsiMode_isEnabled(v___x_3524_, v_ansiMode_3522_);
v___x_3526_ = lean_unsigned_to_nat(0u);
v___x_3527_ = lean_array_get_size(v___y_3520_);
v___x_3528_ = lean_nat_dec_lt(v___x_3526_, v___x_3527_);
if (v___x_3528_ == 0)
{
lean_dec_ref(v___x_3524_);
lean_dec_ref(v___y_3520_);
v___y_3513_ = v___y_3518_;
v___y_3514_ = v___y_3519_;
goto v___jp_3512_;
}
else
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___f_3531_; lean_object* v___x_3532_; size_t v___x_3533_; size_t v___x_3534_; lean_object* v___x_620__overap_3535_; lean_object* v___x_3536_; 
v___x_3529_ = lean_box(v___y_3521_);
v___x_3530_ = lean_box(v___x_3525_);
v___f_3531_ = lean_alloc_closure((void*)(l_Lake_LogIO_toBaseIO___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_3531_, 0, v___x_3524_);
lean_closure_set(v___f_3531_, 1, v___x_3529_);
lean_closure_set(v___f_3531_, 2, v___x_3530_);
v___x_3532_ = lean_box(0);
v___x_3533_ = ((size_t)0ULL);
v___x_3534_ = lean_usize_of_nat(v___x_3527_);
v___x_620__overap_3535_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3516_, v___f_3531_, v___y_3520_, v___x_3533_, v___x_3534_, v___x_3532_);
v___x_3536_ = lean_apply_1(v___x_620__overap_3535_, lean_box(0));
v___y_3513_ = v___y_3518_;
v___y_3514_ = v___y_3519_;
goto v___jp_3512_;
}
}
v___jp_3537_:
{
uint8_t v___x_3541_; 
v___x_3541_ = 0;
v___y_3518_ = v___y_3538_;
v___y_3519_ = v___y_3540_;
v___y_3520_ = v___y_3539_;
v___y_3521_ = v___x_3541_;
goto v___jp_3517_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_toBaseIO___boxed(lean_object* v_00_u03b1_3556_, lean_object* v_self_3557_, lean_object* v_cfg_3558_, lean_object* v_a_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l_Lake_LogIO_toBaseIO(v_00_u03b1_3556_, v_self_3557_, v_cfg_3558_);
lean_dec_ref(v_cfg_3558_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_captureLog___redArg(lean_object* v_inst_3561_, lean_object* v_self_3562_, lean_object* v_log_3563_){
_start:
{
lean_object* v_map_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; 
v_map_3564_ = lean_ctor_get(v_inst_3561_, 0);
lean_inc(v_map_3564_);
lean_dec_ref(v_inst_3561_);
v___x_3565_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3566_ = lean_apply_1(v_self_3562_, v_log_3563_);
v___x_3567_ = lean_apply_4(v_map_3564_, lean_box(0), lean_box(0), v___x_3565_, v___x_3566_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l_Lake_LogIO_captureLog(lean_object* v_m_3568_, lean_object* v_00_u03b1_3569_, lean_object* v_inst_3570_, lean_object* v_self_3571_, lean_object* v_log_3572_){
_start:
{
lean_object* v_map_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; 
v_map_3573_ = lean_ctor_get(v_inst_3570_, 0);
lean_inc(v_map_3573_);
lean_dec_ref(v_inst_3570_);
v___x_3574_ = ((lean_object*)(l_Lake_ELogT_toLogT_x3f___redArg___closed__0));
v___x_3575_ = lean_apply_1(v_self_3571_, v_log_3572_);
v___x_3576_ = lean_apply_4(v_map_3573_, lean_box(0), lean_box(0), v___x_3574_, v___x_3575_);
return v___x_3576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadError___lam__0(lean_object* v_00_u03b1_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
uint8_t v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; uint8_t v_tag_3585_; 
v___x_3581_ = 3;
v___x_3582_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3582_, 0, v___y_3578_);
lean_ctor_set_uint8(v___x_3582_, sizeof(void*)*1, v___x_3581_);
lean_inc_ref(v___y_3579_);
v___x_3583_ = lean_apply_2(v___y_3579_, v___x_3582_, lean_box(0));
v___x_3584_ = lean_box(0);
v_tag_3585_ = 1;
struct lean_results_1 _res = {v___x_3584_, v_tag_3585_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadError___lam__0___boxed(lean_object* v_00_u03b1_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v_res_3590_; 
{
struct lean_results_1 _res = l_Lake_LoggerIO_instMonadError___lam__0(v_00_u03b1_3586_, v___y_3587_, v___y_3588_);
v_res_3590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3590_, 0, _res.v0);
}
lean_dec_ref(v___y_3588_);
return v_res_3590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = lean_apply_1(v___y_3594_, lean_box(0));
if (lean_ptr_tag(v___x_3597_) == 0)
{
lean_object* v_a_3598_; uint8_t v_tag_3599_; 
v_a_3598_ = lean_ctor_get(v___x_3597_, 0);
lean_inc(v_a_3598_);
lean_dec_ref_known(v___x_3597_, 1);
v_tag_3599_ = 0;
struct lean_results_1 _res = {v_a_3598_, v_tag_3599_};
return _res;
}
else
{
lean_object* v_a_3600_; lean_object* v___x_3601_; uint8_t v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; uint8_t v_tag_3606_; 
v_a_3600_ = lean_ctor_get(v___x_3597_, 0);
lean_inc(v_a_3600_);
lean_dec_ref_known(v___x_3597_, 1);
v___x_3601_ = lean_io_error_to_string(v_a_3600_);
v___x_3602_ = 3;
v___x_3603_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3603_, 0, v___x_3601_);
lean_ctor_set_uint8(v___x_3603_, sizeof(void*)*1, v___x_3602_);
lean_inc_ref(v___y_3595_);
v___x_3604_ = lean_apply_2(v___y_3595_, v___x_3603_, lean_box(0));
v___x_3605_ = lean_box(0);
v_tag_3606_ = 1;
struct lean_results_1 _res = {v___x_3605_, v_tag_3606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_){
_start:
{
lean_object* v_res_3611_; 
{
struct lean_results_1 _res = l_Lake_LoggerIO_instMonadLiftIO___lam__0(v_00_u03b1_3607_, v___y_3608_, v___y_3609_);
v_res_3611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3611_, 0, _res.v0);
}
lean_dec_ref(v___y_3609_);
return v_res_3611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftLogIO___lam__0(lean_object* v_x_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_){
_start:
{
lean_object* v___x_3618_; uint8_t v_tag_3619_; 
lean_inc_ref(v___y_3616_);
v___x_3618_ = lean_apply_2(v___y_3616_, v___y_3615_, lean_box(0));
v_tag_3619_ = 0;
struct lean_results_1 _res = {v___x_3618_, v_tag_3619_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___lam__0___boxed(lean_object* v_x_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_res_3624_; 
{
struct lean_results_1 _res = l_Lake_LoggerIO_instMonadLiftLogIO___lam__0(v_x_3620_, v___y_3621_, v___y_3622_);
v_res_3624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3624_, 0, _res.v0);
}
lean_dec_ref(v___y_3622_);
return v_res_3624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LoggerIO_instMonadLiftLogIO___lam__2(lean_object* v___x_3625_, lean_object* v___f_3626_, lean_object* v___f_3627_, lean_object* v_00_u03b1_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_){
_start:
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; 
v___x_3632_ = lean_unsigned_to_nat(0u);
v___x_3633_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3634_ = lean_apply_2(v___y_3629_, v___x_3633_, lean_box(0));
if (lean_ptr_tag(v___x_3634_) == 0)
{
lean_object* v_a_3635_; lean_object* v_a_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
lean_dec_ref(v___f_3627_);
v_a_3635_ = lean_ctor_get(v___x_3634_, 0);
lean_inc(v_a_3635_);
v_a_3636_ = lean_ctor_get(v___x_3634_, 1);
lean_inc(v_a_3636_);
lean_dec_ref_known(v___x_3634_, 2);
v___x_3637_ = lean_array_get_size(v_a_3636_);
v___x_3638_ = lean_nat_dec_lt(v___x_3632_, v___x_3637_);
if (v___x_3638_ == 0)
{
uint8_t v_tag_3639_; 
lean_dec(v_a_3636_);
lean_dec_ref(v___f_3626_);
lean_dec_ref(v___x_3625_);
v_tag_3639_ = 0;
struct lean_results_1 _res = {v_a_3635_, v_tag_3639_};
return _res;
}
else
{
lean_object* v___x_3640_; size_t v___x_3641_; size_t v___x_3642_; lean_object* v___x_914__overap_3643_; lean_object* v___x_3644_; 
v___x_3640_ = lean_box(0);
v___x_3641_ = ((size_t)0ULL);
v___x_3642_ = lean_usize_of_nat(v___x_3637_);
v___x_914__overap_3643_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3625_, v___f_3626_, v_a_3636_, v___x_3641_, v___x_3642_, v___x_3640_);
lean_inc_ref(v___y_3630_);
v___x_3644_ = lean_apply_2(v___x_914__overap_3643_, v___y_3630_, lean_box(0));
if (lean_ptr_tag(v___x_3644_) == 0)
{
uint8_t v_tag_3645_; 
lean_dec_ref_known(v___x_3644_, 1);
v_tag_3645_ = 0;
struct lean_results_1 _res = {v_a_3635_, v_tag_3645_};
return _res;
}
else
{
lean_object* v_a_3646_; uint8_t v_tag_3647_; 
lean_dec(v_a_3635_);
v_a_3646_ = lean_ctor_get(v___x_3644_, 0);
lean_inc(v_a_3646_);
lean_dec_ref_known(v___x_3644_, 1);
v_tag_3647_ = 1;
struct lean_results_1 _res = {v_a_3646_, v_tag_3647_};
return _res;
}
}
}
else
{
lean_object* v_a_3648_; lean_object* v___x_3649_; uint8_t v___x_3650_; 
lean_dec_ref(v___f_3626_);
v_a_3648_ = lean_ctor_get(v___x_3634_, 1);
lean_inc(v_a_3648_);
lean_dec_ref_known(v___x_3634_, 2);
v___x_3649_ = lean_array_get_size(v_a_3648_);
v___x_3650_ = lean_nat_dec_lt(v___x_3632_, v___x_3649_);
if (v___x_3650_ == 0)
{
lean_object* v___x_3651_; uint8_t v_tag_3652_; 
lean_dec(v_a_3648_);
lean_dec_ref(v___f_3627_);
lean_dec_ref(v___x_3625_);
v___x_3651_ = lean_box(0);
v_tag_3652_ = 1;
struct lean_results_1 _res = {v___x_3651_, v_tag_3652_};
return _res;
}
else
{
lean_object* v___x_3653_; size_t v___x_3654_; size_t v___x_3655_; lean_object* v___x_930__overap_3656_; lean_object* v___x_3657_; 
v___x_3653_ = lean_box(0);
v___x_3654_ = ((size_t)0ULL);
v___x_3655_ = lean_usize_of_nat(v___x_3649_);
v___x_930__overap_3656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3625_, v___f_3627_, v_a_3648_, v___x_3654_, v___x_3655_, v___x_3653_);
lean_inc_ref(v___y_3630_);
v___x_3657_ = lean_apply_2(v___x_930__overap_3656_, v___y_3630_, lean_box(0));
if (lean_ptr_tag(v___x_3657_) == 0)
{
uint8_t v_tag_3658_; 
lean_dec_ref_known(v___x_3657_, 1);
v_tag_3658_ = 1;
struct lean_results_1 _res = {v___x_3653_, v_tag_3658_};
return _res;
}
else
{
lean_object* v_a_3659_; uint8_t v_tag_3660_; 
v_a_3659_ = lean_ctor_get(v___x_3657_, 0);
lean_inc(v_a_3659_);
lean_dec_ref_known(v___x_3657_, 1);
v_tag_3660_ = 1;
struct lean_results_1 _res = {v_a_3659_, v_tag_3660_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_instMonadLiftLogIO___lam__2___boxed(lean_object* v___x_3661_, lean_object* v___f_3662_, lean_object* v___f_3663_, lean_object* v_00_u03b1_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_){
_start:
{
lean_object* v_res_3668_; 
{
struct lean_results_1 _res = l_Lake_LoggerIO_instMonadLiftLogIO___lam__2(v___x_3661_, v___f_3662_, v___f_3663_, v_00_u03b1_3664_, v___y_3665_, v___y_3666_);
v_res_3668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3668_, 0, _res.v0);
}
lean_dec_ref(v___y_3666_);
return v_res_3668_;
}
}
static lean_object* _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__1(void){
_start:
{
lean_object* v___x_3670_; 
v___x_3670_ = l_instMonadEIO___redArg();
return v___x_3670_;
}
}
static lean_object* _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__2(void){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = lean_obj_once(&l_Lake_LoggerIO_instMonadLiftLogIO___closed__1, &l_Lake_LoggerIO_instMonadLiftLogIO___closed__1_once, _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__1);
v___x_3672_ = l_ReaderT_instMonad___redArg(v___x_3671_);
return v___x_3672_;
}
}
static lean_object* _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__3(void){
_start:
{
lean_object* v___f_3673_; lean_object* v___x_3674_; lean_object* v___f_3675_; 
v___f_3673_ = ((lean_object*)(l_Lake_LoggerIO_instMonadLiftLogIO___closed__0));
v___x_3674_ = lean_obj_once(&l_Lake_LoggerIO_instMonadLiftLogIO___closed__2, &l_Lake_LoggerIO_instMonadLiftLogIO___closed__2_once, _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__2);
v___f_3675_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_instMonadLiftLogIO___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3675_, 0, v___x_3674_);
lean_closure_set(v___f_3675_, 1, v___f_3673_);
lean_closure_set(v___f_3675_, 2, v___f_3673_);
return v___f_3675_;
}
}
static lean_object* _init_l_Lake_LoggerIO_instMonadLiftLogIO(void){
_start:
{
lean_object* v___f_3676_; 
v___f_3676_ = lean_obj_once(&l_Lake_LoggerIO_instMonadLiftLogIO___closed__3, &l_Lake_LoggerIO_instMonadLiftLogIO___closed__3_once, _init_l_Lake_LoggerIO_instMonadLiftLogIO___closed__3);
return v___f_3676_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___lam__0(lean_object* v_val_3677_, uint8_t v_outLv_3678_, uint8_t v_val_3679_, lean_object* v_e_3680_){
_start:
{
lean_object* v___x_3682_; 
v___x_3682_ = l_Lake_logToStream(v_e_3680_, v_val_3677_, v_outLv_3678_, v_val_3679_);
return v___x_3682_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___lam__0___boxed(lean_object* v_val_3683_, lean_object* v_outLv_3684_, lean_object* v_val_3685_, lean_object* v_e_3686_, lean_object* v___y_3687_){
_start:
{
uint8_t v_outLv_boxed_3688_; uint8_t v_val_155__boxed_3689_; lean_object* v_res_3690_; 
v_outLv_boxed_3688_ = lean_unbox(v_outLv_3684_);
v_val_155__boxed_3689_ = lean_unbox(v_val_3685_);
v_res_3690_ = l_Lake_LoggerIO_toBaseIO___redArg___lam__0(v_val_3683_, v_outLv_boxed_3688_, v_val_155__boxed_3689_, v_e_3686_);
lean_dec_ref(v_e_3686_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg(lean_object* v_self_3691_, lean_object* v_cfg_3692_){
_start:
{
uint8_t v_outLv_3694_; uint8_t v_ansiMode_3695_; lean_object* v_out_3696_; lean_object* v___x_3697_; uint8_t v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___f_3701_; lean_object* v___x_3702_; 
v_outLv_3694_ = lean_ctor_get_uint8(v_cfg_3692_, sizeof(void*)*1 + 1);
v_ansiMode_3695_ = lean_ctor_get_uint8(v_cfg_3692_, sizeof(void*)*1 + 2);
v_out_3696_ = lean_ctor_get(v_cfg_3692_, 0);
v___x_3697_ = l_Lake_OutStream_get(v_out_3696_);
lean_inc_ref(v___x_3697_);
v___x_3698_ = l_Lake_AnsiMode_isEnabled(v___x_3697_, v_ansiMode_3695_);
v___x_3699_ = lean_box(v_outLv_3694_);
v___x_3700_ = lean_box(v___x_3698_);
v___f_3701_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_toBaseIO___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3701_, 0, v___x_3697_);
lean_closure_set(v___f_3701_, 1, v___x_3699_);
lean_closure_set(v___f_3701_, 2, v___x_3700_);
v___x_3702_ = lean_apply_2(v_self_3691_, v___f_3701_, lean_box(0));
if (lean_ptr_tag(v___x_3702_) == 0)
{
lean_object* v_a_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3710_; 
v_a_3703_ = lean_ctor_get(v___x_3702_, 0);
v_isSharedCheck_3710_ = !lean_is_exclusive(v___x_3702_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3705_ = v___x_3702_;
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_a_3703_);
lean_dec(v___x_3702_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v___x_3708_; 
if (v_isShared_3706_ == 0)
{
lean_ctor_set_tag(v___x_3705_, 1);
v___x_3708_ = v___x_3705_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_a_3703_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
return v___x_3708_;
}
}
}
else
{
lean_object* v___x_3711_; 
lean_dec_ref_known(v___x_3702_, 1);
v___x_3711_ = lean_box(0);
return v___x_3711_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___redArg___boxed(lean_object* v_self_3712_, lean_object* v_cfg_3713_, lean_object* v_a_3714_){
_start:
{
lean_object* v_res_3715_; 
v_res_3715_ = l_Lake_LoggerIO_toBaseIO___redArg(v_self_3712_, v_cfg_3713_);
lean_dec_ref(v_cfg_3713_);
return v_res_3715_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO(lean_object* v_00_u03b1_3716_, lean_object* v_self_3717_, lean_object* v_cfg_3718_){
_start:
{
uint8_t v_outLv_3720_; uint8_t v_ansiMode_3721_; lean_object* v_out_3722_; lean_object* v___x_3723_; uint8_t v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___f_3727_; lean_object* v___x_3728_; 
v_outLv_3720_ = lean_ctor_get_uint8(v_cfg_3718_, sizeof(void*)*1 + 1);
v_ansiMode_3721_ = lean_ctor_get_uint8(v_cfg_3718_, sizeof(void*)*1 + 2);
v_out_3722_ = lean_ctor_get(v_cfg_3718_, 0);
v___x_3723_ = l_Lake_OutStream_get(v_out_3722_);
lean_inc_ref(v___x_3723_);
v___x_3724_ = l_Lake_AnsiMode_isEnabled(v___x_3723_, v_ansiMode_3721_);
v___x_3725_ = lean_box(v_outLv_3720_);
v___x_3726_ = lean_box(v___x_3724_);
v___f_3727_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_toBaseIO___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3727_, 0, v___x_3723_);
lean_closure_set(v___f_3727_, 1, v___x_3725_);
lean_closure_set(v___f_3727_, 2, v___x_3726_);
v___x_3728_ = lean_apply_2(v_self_3717_, v___f_3727_, lean_box(0));
if (lean_ptr_tag(v___x_3728_) == 0)
{
lean_object* v_a_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3736_; 
v_a_3729_ = lean_ctor_get(v___x_3728_, 0);
v_isSharedCheck_3736_ = !lean_is_exclusive(v___x_3728_);
if (v_isSharedCheck_3736_ == 0)
{
v___x_3731_ = v___x_3728_;
v_isShared_3732_ = v_isSharedCheck_3736_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_a_3729_);
lean_dec(v___x_3728_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3736_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
lean_object* v___x_3734_; 
if (v_isShared_3732_ == 0)
{
lean_ctor_set_tag(v___x_3731_, 1);
v___x_3734_ = v___x_3731_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3735_; 
v_reuseFailAlloc_3735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3735_, 0, v_a_3729_);
v___x_3734_ = v_reuseFailAlloc_3735_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
return v___x_3734_;
}
}
}
else
{
lean_object* v___x_3737_; 
lean_dec_ref_known(v___x_3728_, 1);
v___x_3737_ = lean_box(0);
return v___x_3737_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toBaseIO___boxed(lean_object* v_00_u03b1_3738_, lean_object* v_self_3739_, lean_object* v_cfg_3740_, lean_object* v_a_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_Lake_LoggerIO_toBaseIO(v_00_u03b1_3738_, v_self_3739_, v_cfg_3740_);
lean_dec_ref(v_cfg_3740_);
return v_res_3742_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___lam__0(lean_object* v_val_3743_, lean_object* v_e_3744_){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3746_ = lean_st_ref_take(v_val_3743_);
v___x_3747_ = lean_array_push(v___x_3746_, v_e_3744_);
v___x_3748_ = lean_st_ref_put(v_val_3743_, v___x_3747_);
return v___x_3748_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed(lean_object* v_val_3749_, lean_object* v_e_3750_, lean_object* v___y_3751_){
_start:
{
lean_object* v_res_3752_; 
v_res_3752_ = l_Lake_LoggerIO_captureLog___redArg___lam__0(v_val_3749_, v_e_3750_);
lean_dec(v_val_3749_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg(lean_object* v_self_3753_){
_start:
{
lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v_val_3762_; lean_object* v___f_3773_; lean_object* v___x_3774_; 
v___x_3759_ = ((lean_object*)(l_Lake_Log_empty___closed__0));
v___x_3760_ = lean_st_mk_ref(v___x_3759_);
lean_inc(v___x_3760_);
v___f_3773_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3773_, 0, v___x_3760_);
v___x_3774_ = lean_apply_2(v_self_3753_, v___f_3773_, lean_box(0));
if (lean_ptr_tag(v___x_3774_) == 0)
{
lean_object* v_a_3775_; lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3782_; 
v_a_3775_ = lean_ctor_get(v___x_3774_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v___x_3774_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3777_ = v___x_3774_;
v_isShared_3778_ = v_isSharedCheck_3782_;
goto v_resetjp_3776_;
}
else
{
lean_inc(v_a_3775_);
lean_dec(v___x_3774_);
v___x_3777_ = lean_box(0);
v_isShared_3778_ = v_isSharedCheck_3782_;
goto v_resetjp_3776_;
}
v_resetjp_3776_:
{
lean_object* v___x_3780_; 
if (v_isShared_3778_ == 0)
{
lean_ctor_set_tag(v___x_3777_, 1);
v___x_3780_ = v___x_3777_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v_a_3775_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
v_val_3762_ = v___x_3780_;
goto v___jp_3761_;
}
}
}
else
{
lean_object* v_a_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3790_; 
v_a_3783_ = lean_ctor_get(v___x_3774_, 0);
v_isSharedCheck_3790_ = !lean_is_exclusive(v___x_3774_);
if (v_isSharedCheck_3790_ == 0)
{
v___x_3785_ = v___x_3774_;
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_a_3783_);
lean_dec(v___x_3774_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
lean_object* v___x_3788_; 
if (v_isShared_3786_ == 0)
{
lean_ctor_set_tag(v___x_3785_, 0);
v___x_3788_ = v___x_3785_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v_a_3783_);
v___x_3788_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
v_val_3762_ = v___x_3788_;
goto v___jp_3761_;
}
}
}
v___jp_3755_:
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3758_, 0, v___y_3757_);
lean_ctor_set(v___x_3758_, 1, v___y_3756_);
return v___x_3758_;
}
v___jp_3761_:
{
lean_object* v___x_3763_; 
v___x_3763_ = lean_st_ref_get(v___x_3760_);
lean_dec(v___x_3760_);
if (lean_ptr_tag(v_val_3762_) == 0)
{
lean_object* v___x_3764_; 
lean_dec_ref_known(v_val_3762_, 1);
v___x_3764_ = lean_box(0);
v___y_3756_ = v___x_3763_;
v___y_3757_ = v___x_3764_;
goto v___jp_3755_;
}
else
{
lean_object* v_a_3765_; lean_object* v___x_3767_; uint8_t v_isShared_3768_; uint8_t v_isSharedCheck_3772_; 
v_a_3765_ = lean_ctor_get(v_val_3762_, 0);
v_isSharedCheck_3772_ = !lean_is_exclusive(v_val_3762_);
if (v_isSharedCheck_3772_ == 0)
{
v___x_3767_ = v_val_3762_;
v_isShared_3768_ = v_isSharedCheck_3772_;
goto v_resetjp_3766_;
}
else
{
lean_inc(v_a_3765_);
lean_dec(v_val_3762_);
v___x_3767_ = lean_box(0);
v_isShared_3768_ = v_isSharedCheck_3772_;
goto v_resetjp_3766_;
}
v_resetjp_3766_:
{
lean_object* v___x_3770_; 
if (v_isShared_3768_ == 0)
{
v___x_3770_ = v___x_3767_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v_a_3765_);
v___x_3770_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
v___y_3756_ = v___x_3763_;
v___y_3757_ = v___x_3770_;
goto v___jp_3755_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___redArg___boxed(lean_object* v_self_3791_, lean_object* v_a_3792_){
_start:
{
lean_object* v_res_3793_; 
v_res_3793_ = l_Lake_LoggerIO_captureLog___redArg(v_self_3791_);
return v_res_3793_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog(lean_object* v_00_u03b1_3794_, lean_object* v_self_3795_){
_start:
{
lean_object* v___x_3797_; 
v___x_3797_ = l_Lake_LoggerIO_captureLog___redArg(v_self_3795_);
return v___x_3797_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_captureLog___boxed(lean_object* v_00_u03b1_3798_, lean_object* v_self_3799_, lean_object* v_a_3800_){
_start:
{
lean_object* v_res_3801_; 
v_res_3801_ = l_Lake_LoggerIO_captureLog(v_00_u03b1_3798_, v_self_3799_);
return v_res_3801_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___redArg(lean_object* v_self_3802_){
_start:
{
lean_object* v___x_3804_; 
v___x_3804_ = l_Lake_LoggerIO_captureLog___redArg(v_self_3802_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___redArg___boxed(lean_object* v_self_3805_, lean_object* v_a_3806_){
_start:
{
lean_object* v_res_3807_; 
v_res_3807_ = l_Lake_LoggerIO_run_x3f___redArg(v_self_3805_);
return v_res_3807_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f(lean_object* v_00_u03b1_3808_, lean_object* v_self_3809_){
_start:
{
lean_object* v___x_3811_; 
v___x_3811_ = l_Lake_LoggerIO_captureLog___redArg(v_self_3809_);
return v___x_3811_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f___boxed(lean_object* v_00_u03b1_3812_, lean_object* v_self_3813_, lean_object* v_a_3814_){
_start:
{
lean_object* v_res_3815_; 
v_res_3815_ = l_Lake_LoggerIO_run_x3f(v_00_u03b1_3812_, v_self_3813_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___redArg(lean_object* v_self_3816_, lean_object* v_logger_3817_){
_start:
{
lean_object* v___x_3819_; 
v___x_3819_ = lean_apply_2(v_self_3816_, v_logger_3817_, lean_box(0));
if (lean_ptr_tag(v___x_3819_) == 0)
{
lean_object* v_a_3820_; lean_object* v___x_3822_; uint8_t v_isShared_3823_; uint8_t v_isSharedCheck_3827_; 
v_a_3820_ = lean_ctor_get(v___x_3819_, 0);
v_isSharedCheck_3827_ = !lean_is_exclusive(v___x_3819_);
if (v_isSharedCheck_3827_ == 0)
{
v___x_3822_ = v___x_3819_;
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
else
{
lean_inc(v_a_3820_);
lean_dec(v___x_3819_);
v___x_3822_ = lean_box(0);
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
v_resetjp_3821_:
{
lean_object* v___x_3825_; 
if (v_isShared_3823_ == 0)
{
lean_ctor_set_tag(v___x_3822_, 1);
v___x_3825_ = v___x_3822_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_a_3820_);
v___x_3825_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3824_;
}
v_reusejp_3824_:
{
return v___x_3825_;
}
}
}
else
{
lean_object* v___x_3828_; 
lean_dec_ref_known(v___x_3819_, 1);
v___x_3828_ = lean_box(0);
return v___x_3828_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___redArg___boxed(lean_object* v_self_3829_, lean_object* v_logger_3830_, lean_object* v_a_3831_){
_start:
{
lean_object* v_res_3832_; 
v_res_3832_ = l_Lake_LoggerIO_run_x3f_x27___redArg(v_self_3829_, v_logger_3830_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27(lean_object* v_00_u03b1_3833_, lean_object* v_self_3834_, lean_object* v_logger_3835_){
_start:
{
lean_object* v___x_3837_; 
v___x_3837_ = lean_apply_2(v_self_3834_, v_logger_3835_, lean_box(0));
if (lean_ptr_tag(v___x_3837_) == 0)
{
lean_object* v_a_3838_; lean_object* v___x_3840_; uint8_t v_isShared_3841_; uint8_t v_isSharedCheck_3845_; 
v_a_3838_ = lean_ctor_get(v___x_3837_, 0);
v_isSharedCheck_3845_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3845_ == 0)
{
v___x_3840_ = v___x_3837_;
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
else
{
lean_inc(v_a_3838_);
lean_dec(v___x_3837_);
v___x_3840_ = lean_box(0);
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
v_resetjp_3839_:
{
lean_object* v___x_3843_; 
if (v_isShared_3841_ == 0)
{
lean_ctor_set_tag(v___x_3840_, 1);
v___x_3843_ = v___x_3840_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v_a_3838_);
v___x_3843_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
return v___x_3843_;
}
}
}
else
{
lean_object* v___x_3846_; 
lean_dec_ref_known(v___x_3837_, 1);
v___x_3846_ = lean_box(0);
return v___x_3846_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_run_x3f_x27___boxed(lean_object* v_00_u03b1_3847_, lean_object* v_self_3848_, lean_object* v_logger_3849_, lean_object* v_a_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = l_Lake_LoggerIO_run_x3f_x27(v_00_u03b1_3847_, v_self_3848_, v_logger_3849_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___redArg(lean_object* v_self_3852_, lean_object* v_log_3853_){
_start:
{
lean_object* v_startPos_3855_; lean_object* v___x_3856_; lean_object* v_val_3858_; lean_object* v___f_3863_; lean_object* v___x_3864_; 
v_startPos_3855_ = lean_array_get_size(v_log_3853_);
v___x_3856_ = lean_st_mk_ref(v_log_3853_);
lean_inc(v___x_3856_);
v___f_3863_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3863_, 0, v___x_3856_);
v___x_3864_ = lean_apply_2(v_self_3852_, v___f_3863_, lean_box(0));
if (lean_ptr_tag(v___x_3864_) == 0)
{
lean_object* v_a_3865_; lean_object* v___x_3867_; uint8_t v_isShared_3868_; uint8_t v_isSharedCheck_3872_; 
v_a_3865_ = lean_ctor_get(v___x_3864_, 0);
v_isSharedCheck_3872_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3872_ == 0)
{
v___x_3867_ = v___x_3864_;
v_isShared_3868_ = v_isSharedCheck_3872_;
goto v_resetjp_3866_;
}
else
{
lean_inc(v_a_3865_);
lean_dec(v___x_3864_);
v___x_3867_ = lean_box(0);
v_isShared_3868_ = v_isSharedCheck_3872_;
goto v_resetjp_3866_;
}
v_resetjp_3866_:
{
lean_object* v___x_3870_; 
if (v_isShared_3868_ == 0)
{
lean_ctor_set_tag(v___x_3867_, 1);
v___x_3870_ = v___x_3867_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v_a_3865_);
v___x_3870_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
v_val_3858_ = v___x_3870_;
goto v___jp_3857_;
}
}
}
else
{
lean_object* v_a_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3880_; 
v_a_3873_ = lean_ctor_get(v___x_3864_, 0);
v_isSharedCheck_3880_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3880_ == 0)
{
v___x_3875_ = v___x_3864_;
v_isShared_3876_ = v_isSharedCheck_3880_;
goto v_resetjp_3874_;
}
else
{
lean_inc(v_a_3873_);
lean_dec(v___x_3864_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3880_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v___x_3878_; 
if (v_isShared_3876_ == 0)
{
lean_ctor_set_tag(v___x_3875_, 0);
v___x_3878_ = v___x_3875_;
goto v_reusejp_3877_;
}
else
{
lean_object* v_reuseFailAlloc_3879_; 
v_reuseFailAlloc_3879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3879_, 0, v_a_3873_);
v___x_3878_ = v_reuseFailAlloc_3879_;
goto v_reusejp_3877_;
}
v_reusejp_3877_:
{
v_val_3858_ = v___x_3878_;
goto v___jp_3857_;
}
}
}
v___jp_3857_:
{
lean_object* v___x_3859_; 
v___x_3859_ = lean_st_ref_get(v___x_3856_);
lean_dec(v___x_3856_);
if (lean_ptr_tag(v_val_3858_) == 0)
{
lean_object* v___x_3860_; 
lean_dec_ref_known(v_val_3858_, 1);
v___x_3860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3860_, 0, v_startPos_3855_);
lean_ctor_set(v___x_3860_, 1, v___x_3859_);
return v___x_3860_;
}
else
{
lean_object* v_a_3861_; lean_object* v___x_3862_; 
v_a_3861_ = lean_ctor_get(v_val_3858_, 0);
lean_inc(v_a_3861_);
lean_dec_ref_known(v_val_3858_, 1);
v___x_3862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3862_, 0, v_a_3861_);
lean_ctor_set(v___x_3862_, 1, v___x_3859_);
return v___x_3862_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___redArg___boxed(lean_object* v_self_3881_, lean_object* v_log_3882_, lean_object* v_a_3883_){
_start:
{
lean_object* v_res_3884_; 
v_res_3884_ = l_Lake_LoggerIO_toLogIO___redArg(v_self_3881_, v_log_3882_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO(lean_object* v_00_u03b1_3885_, lean_object* v_self_3886_, lean_object* v_log_3887_){
_start:
{
lean_object* v_startPos_3889_; lean_object* v___x_3890_; lean_object* v_val_3892_; lean_object* v___f_3897_; lean_object* v___x_3898_; 
v_startPos_3889_ = lean_array_get_size(v_log_3887_);
v___x_3890_ = lean_st_mk_ref(v_log_3887_);
lean_inc(v___x_3890_);
v___f_3897_ = lean_alloc_closure((void*)(l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3897_, 0, v___x_3890_);
v___x_3898_ = lean_apply_2(v_self_3886_, v___f_3897_, lean_box(0));
if (lean_ptr_tag(v___x_3898_) == 0)
{
lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
v_a_3899_ = lean_ctor_get(v___x_3898_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3898_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_dec(v___x_3898_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
lean_ctor_set_tag(v___x_3901_, 1);
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3899_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
v_val_3892_ = v___x_3904_;
goto v___jp_3891_;
}
}
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
v_a_3907_ = lean_ctor_get(v___x_3898_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v___x_3898_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3898_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
lean_ctor_set_tag(v___x_3909_, 0);
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_a_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
v_val_3892_ = v___x_3912_;
goto v___jp_3891_;
}
}
}
v___jp_3891_:
{
lean_object* v___x_3893_; 
v___x_3893_ = lean_st_ref_get(v___x_3890_);
lean_dec(v___x_3890_);
if (lean_ptr_tag(v_val_3892_) == 0)
{
lean_object* v___x_3894_; 
lean_dec_ref_known(v_val_3892_, 1);
v___x_3894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3894_, 0, v_startPos_3889_);
lean_ctor_set(v___x_3894_, 1, v___x_3893_);
return v___x_3894_;
}
else
{
lean_object* v_a_3895_; lean_object* v___x_3896_; 
v_a_3895_ = lean_ctor_get(v_val_3892_, 0);
lean_inc(v_a_3895_);
lean_dec_ref_known(v_val_3892_, 1);
v___x_3896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3896_, 0, v_a_3895_);
lean_ctor_set(v___x_3896_, 1, v___x_3893_);
return v___x_3896_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LoggerIO_toLogIO___boxed(lean_object* v_00_u03b1_3915_, lean_object* v_self_3916_, lean_object* v_log_3917_, lean_object* v_a_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Lake_LoggerIO_toLogIO(v_00_u03b1_3915_, v_self_3916_, v_log_3917_);
return v_res_3919_;
}
}
lean_object* runtime_initialize_Lean_Data_Json(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Error(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_EStateT(uint8_t builtin);
lean_object* runtime_initialize_Lean_Message(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Lift(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Modify(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Log(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_EStateT(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Lift(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instLTVerbosity = _init_l_Lake_instLTVerbosity();
lean_mark_persistent(l_Lake_instLTVerbosity);
l_Lake_instLEVerbosity = _init_l_Lake_instLEVerbosity();
lean_mark_persistent(l_Lake_instLEVerbosity);
l_Lake_instInhabitedVerbosity = _init_l_Lake_instInhabitedVerbosity();
l_Lake_instInhabitedLogLevel_default = _init_l_Lake_instInhabitedLogLevel_default();
l_Lake_instInhabitedLogLevel = _init_l_Lake_instInhabitedLogLevel();
l_Lake_instLTLogLevel = _init_l_Lake_instLTLogLevel();
lean_mark_persistent(l_Lake_instLTLogLevel);
l_Lake_instLELogLevel = _init_l_Lake_instLELogLevel();
lean_mark_persistent(l_Lake_instLELogLevel);
l_Lake_Log_instInhabitedPos_default = _init_l_Lake_Log_instInhabitedPos_default();
lean_mark_persistent(l_Lake_Log_instInhabitedPos_default);
l_Lake_Log_instInhabitedPos = _init_l_Lake_Log_instInhabitedPos();
lean_mark_persistent(l_Lake_Log_instInhabitedPos);
l_Lake_instOfNatPos = _init_l_Lake_instOfNatPos();
lean_mark_persistent(l_Lake_instOfNatPos);
l_Lake_instLTPos = _init_l_Lake_instLTPos();
lean_mark_persistent(l_Lake_instLTPos);
l_Lake_instLEPos = _init_l_Lake_instLEPos();
lean_mark_persistent(l_Lake_instLEPos);
l_Lake_LoggerIO_instMonadLiftLogIO = _init_l_Lake_LoggerIO_instMonadLiftLogIO();
lean_mark_persistent(l_Lake_LoggerIO_instMonadLiftLogIO);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Log(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json(uint8_t builtin);
lean_object* initialize_Lake_Util_Error(uint8_t builtin);
lean_object* initialize_Lake_Util_EStateT(uint8_t builtin);
lean_object* initialize_Lean_Message(uint8_t builtin);
lean_object* initialize_Lake_Util_Lift(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Modify(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Log(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_EStateT(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Lift(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Log(builtin);
}
#ifdef __cplusplus
}
#endif
