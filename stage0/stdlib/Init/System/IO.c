// Lean compiler output
// Module: Init.System.IO
// Imports: public import Init.Control.Do public import Init.System.IOError public import Init.System.FilePath import Init.Data.String.TakeDrop import Init.Data.String.Search public import Init.Data.Ord.Basic public import Init.Data.String.Basic import Init.Data.List.MapIdx import Init.Data.Ord.UInt import Init.Data.ToString.Macro import Init.Data.List.Impl import Init.Data.Int.Repr import Init.Data.String.Lossy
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
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_mk_empty_byte_array(lean_object*);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_get_own(lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* l_System_FilePath_parent(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_byte_array_get(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_dbg_sleep(uint32_t, lean_object*);
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_MonadExcept_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_RealWorld_nonemptyType;
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__0 = (const lean_object*)&l_instMonadBaseIO___closed__0_value;
static const lean_closure_object l_instMonadBaseIO___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__3___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__1 = (const lean_object*)&l_instMonadBaseIO___closed__1_value;
static const lean_ctor_object l_instMonadBaseIO___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadBaseIO___closed__0_value),((lean_object*)&l_instMonadBaseIO___closed__1_value)}};
static const lean_object* l_instMonadBaseIO___closed__2 = (const lean_object*)&l_instMonadBaseIO___closed__2_value;
static const lean_closure_object l_instMonadBaseIO___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__5___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__3 = (const lean_object*)&l_instMonadBaseIO___closed__3_value;
static const lean_closure_object l_instMonadBaseIO___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__7___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__4 = (const lean_object*)&l_instMonadBaseIO___closed__4_value;
static const lean_closure_object l_instMonadBaseIO___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__9___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__5 = (const lean_object*)&l_instMonadBaseIO___closed__5_value;
static const lean_closure_object l_instMonadBaseIO___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__11___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__6 = (const lean_object*)&l_instMonadBaseIO___closed__6_value;
static const lean_ctor_object l_instMonadBaseIO___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadBaseIO___closed__2_value),((lean_object*)&l_instMonadBaseIO___closed__3_value),((lean_object*)&l_instMonadBaseIO___closed__4_value),((lean_object*)&l_instMonadBaseIO___closed__5_value),((lean_object*)&l_instMonadBaseIO___closed__6_value)}};
static const lean_object* l_instMonadBaseIO___closed__7 = (const lean_object*)&l_instMonadBaseIO___closed__7_value;
static const lean_closure_object l_instMonadBaseIO___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__13___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadBaseIO___closed__8 = (const lean_object*)&l_instMonadBaseIO___closed__8_value;
static const lean_ctor_object l_instMonadBaseIO___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadBaseIO___closed__7_value),((lean_object*)&l_instMonadBaseIO___closed__8_value)}};
static const lean_object* l_instMonadBaseIO___closed__9 = (const lean_object*)&l_instMonadBaseIO___closed__9_value;
LEAN_EXPORT const lean_object* l_instMonadBaseIO = (const lean_object*)&l_instMonadBaseIO___closed__9_value;
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadFinallyBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadFinallyBaseIO___aux__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadFinallyBaseIO___closed__0 = (const lean_object*)&l_instMonadFinallyBaseIO___closed__0_value;
LEAN_EXPORT const lean_object* l_instMonadFinallyBaseIO = (const lean_object*)&l_instMonadFinallyBaseIO___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadAttachBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadAttachBaseIO___aux__3___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadAttachBaseIO___closed__0 = (const lean_object*)&l_instMonadAttachBaseIO___closed__0_value;
LEAN_EXPORT const lean_object* l_instMonadAttachBaseIO = (const lean_object*)&l_instMonadAttachBaseIO___closed__0_value;
LEAN_EXPORT lean_object* l_BaseIO_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_map___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_map(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_BaseIO_toEIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_toEIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_BaseIO_toEIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_toEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadLiftBaseIOEIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadLiftBaseIOEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadLiftBaseIOEIO___redArg___closed__0 = (const lean_object*)&l_instMonadLiftBaseIOEIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg();
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO(lean_object*);
LEAN_EXPORT lean_object* l_EIO_toBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_EIO_toBaseIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_toBaseIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_toBaseIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_catchExceptions___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_catchExceptions___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_catchExceptions(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_catchExceptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadEIO___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__0 = (const lean_object*)&l_instMonadEIO___redArg___closed__0_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__3___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__1 = (const lean_object*)&l_instMonadEIO___redArg___closed__1_value;
static const lean_ctor_object l_instMonadEIO___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadEIO___redArg___closed__0_value),((lean_object*)&l_instMonadEIO___redArg___closed__1_value)}};
static const lean_object* l_instMonadEIO___redArg___closed__2 = (const lean_object*)&l_instMonadEIO___redArg___closed__2_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__5___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__3 = (const lean_object*)&l_instMonadEIO___redArg___closed__3_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__7___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__4 = (const lean_object*)&l_instMonadEIO___redArg___closed__4_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__9___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__5 = (const lean_object*)&l_instMonadEIO___redArg___closed__5_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__11___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__6 = (const lean_object*)&l_instMonadEIO___redArg___closed__6_value;
static const lean_ctor_object l_instMonadEIO___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadEIO___redArg___closed__2_value),((lean_object*)&l_instMonadEIO___redArg___closed__3_value),((lean_object*)&l_instMonadEIO___redArg___closed__4_value),((lean_object*)&l_instMonadEIO___redArg___closed__5_value),((lean_object*)&l_instMonadEIO___redArg___closed__6_value)}};
static const lean_object* l_instMonadEIO___redArg___closed__7 = (const lean_object*)&l_instMonadEIO___redArg___closed__7_value;
static const lean_closure_object l_instMonadEIO___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadEIO___aux__13___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadEIO___redArg___closed__8 = (const lean_object*)&l_instMonadEIO___redArg___closed__8_value;
static const lean_ctor_object l_instMonadEIO___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadEIO___redArg___closed__7_value),((lean_object*)&l_instMonadEIO___redArg___closed__8_value)}};
static const lean_object* l_instMonadEIO___redArg___closed__9 = (const lean_object*)&l_instMonadEIO___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_instMonadEIO___redArg();
LEAN_EXPORT lean_object* l_instMonadEIO___redArg___boxed(lean_object*);
static lean_once_cell_t l_instMonadEIO___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instMonadEIO___closed__0;
LEAN_EXPORT lean_object* l_instMonadEIO(lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadFinallyEIO___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadFinallyEIO___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadFinallyEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadFinallyEIO___aux__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadFinallyEIO___redArg___closed__0 = (const lean_object*)&l_instMonadFinallyEIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___redArg();
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instMonadFinallyEIO(lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadAttachEIO___aux__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachEIO___aux__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadAttachEIO___aux__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadAttachEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadAttachEIO___aux__3___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadAttachEIO___redArg___closed__0 = (const lean_object*)&l_instMonadAttachEIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadAttachEIO___redArg();
LEAN_EXPORT lean_object* l_instMonadAttachEIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachEIO(lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadExceptOfEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadExceptOfEIO___aux__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadExceptOfEIO___redArg___closed__0 = (const lean_object*)&l_instMonadExceptOfEIO___redArg___closed__0_value;
static const lean_closure_object l_instMonadExceptOfEIO___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadExceptOfEIO___aux__3___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadExceptOfEIO___redArg___closed__1 = (const lean_object*)&l_instMonadExceptOfEIO___redArg___closed__1_value;
static const lean_ctor_object l_instMonadExceptOfEIO___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadExceptOfEIO___redArg___closed__0_value),((lean_object*)&l_instMonadExceptOfEIO___redArg___closed__1_value)}};
static const lean_object* l_instMonadExceptOfEIO___redArg___closed__2 = (const lean_object*)&l_instMonadExceptOfEIO___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___redArg();
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___redArg___boxed(lean_object*);
static lean_once_cell_t l_instMonadExceptOfEIO___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instMonadExceptOfEIO___closed__0;
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO(lean_object*);
static lean_once_cell_t l_instOrElseEIO___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instOrElseEIO___redArg___closed__0;
static lean_once_cell_t l_instOrElseEIO___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instOrElseEIO___redArg___closed__1;
LEAN_EXPORT lean_object* l_instOrElseEIO___redArg();
LEAN_EXPORT lean_object* l_instOrElseEIO___redArg___boxed(lean_object*);
static lean_once_cell_t l_instOrElseEIO___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instOrElseEIO___closed__0;
LEAN_EXPORT lean_object* l_instOrElseEIO(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instInhabitedEIO___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedEIO___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_instInhabitedEIO___aux__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedEIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedEIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_map___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_throw___redArg(lean_object*);
LEAN_EXPORT lean_object* l_EIO_throw___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_throw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_throw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_tryCatch___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_tryCatch___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_tryCatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_ofExcept___redArg(lean_object*);
LEAN_EXPORT lean_object* l_EIO_ofExcept___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_ofExcept(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_ofExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_adapt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_adapt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_adapt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_adapt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_adaptExcept___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_adaptExcept___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_adaptExcept(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_adaptExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_BaseIO_toIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_toIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_BaseIO_toIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_toIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_toIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_toIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_toIO(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_toIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_toIO_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_EIO_toIO_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_toIO_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_toIO_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_toEIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_toEIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_toEIO(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_toEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_unsafeBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_unsafeBaseIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_unsafeEIO___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_unsafeEIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_unsafeEIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_unsafeIO___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_unsafeIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_unsafeIO___boxed(lean_object*, lean_object*);
lean_object* lean_io_timeit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_timeit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_allocprof(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_allocprof___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_io_initializing();
LEAN_EXPORT lean_object* l_IO_initializing___boxed(lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_mapTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_bind_task(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_bindTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_chainTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_chainTask(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_chainTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BaseIO_mapTasks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_asTask(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_mapTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_bindTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_bindTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_EIO_chainTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_chainTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_EIO_mapTasks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_EIO_mapTasks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_lazyPure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_lazyPure___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_lazyPure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_lazyPure___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
LEAN_EXPORT lean_object* l_IO_monoMsNow___boxed(lean_object*);
lean_object* lean_io_mono_nanos_now();
LEAN_EXPORT lean_object* l_IO_monoNanosNow___boxed(lean_object*);
lean_object* lean_io_get_random_bytes(size_t);
LEAN_EXPORT lean_object* l_IO_getRandomBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_sleep___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_sleep___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_sleep(uint32_t);
LEAN_EXPORT lean_object* l_IO_sleep___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_asTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_mapTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_bindTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_bindTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_bindTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_chainTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_chainTask(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_chainTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mapTasks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_mapTasks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_io_check_canceled();
LEAN_EXPORT lean_object* l_IO_checkCanceled___boxed(lean_object*);
lean_object* lean_io_cancel(lean_object*);
LEAN_EXPORT lean_object* l_IO_cancel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_IO_instInhabitedTaskState_default;
LEAN_EXPORT uint8_t l_IO_instInhabitedTaskState;
static const lean_string_object l_IO_instReprTaskState_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "IO.TaskState.waiting"};
static const lean_object* l_IO_instReprTaskState_repr___closed__0 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__0_value;
static const lean_ctor_object l_IO_instReprTaskState_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_instReprTaskState_repr___closed__0_value)}};
static const lean_object* l_IO_instReprTaskState_repr___closed__1 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__1_value;
static const lean_string_object l_IO_instReprTaskState_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "IO.TaskState.running"};
static const lean_object* l_IO_instReprTaskState_repr___closed__2 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__2_value;
static const lean_ctor_object l_IO_instReprTaskState_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_instReprTaskState_repr___closed__2_value)}};
static const lean_object* l_IO_instReprTaskState_repr___closed__3 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__3_value;
static const lean_string_object l_IO_instReprTaskState_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "IO.TaskState.finished"};
static const lean_object* l_IO_instReprTaskState_repr___closed__4 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__4_value;
static const lean_ctor_object l_IO_instReprTaskState_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_instReprTaskState_repr___closed__4_value)}};
static const lean_object* l_IO_instReprTaskState_repr___closed__5 = (const lean_object*)&l_IO_instReprTaskState_repr___closed__5_value;
static lean_once_cell_t l_IO_instReprTaskState_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_instReprTaskState_repr___closed__6;
static lean_once_cell_t l_IO_instReprTaskState_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_instReprTaskState_repr___closed__7;
LEAN_EXPORT lean_object* l_IO_instReprTaskState_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_instReprTaskState_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_instReprTaskState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instReprTaskState_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instReprTaskState___closed__0 = (const lean_object*)&l_IO_instReprTaskState___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instReprTaskState = (const lean_object*)&l_IO_instReprTaskState___closed__0_value;
LEAN_EXPORT uint8_t l_IO_TaskState_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_IO_TaskState_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_IO_instDecidableEqTaskState(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_IO_instDecidableEqTaskState___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_IO_instOrdTaskState_ord(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_IO_instOrdTaskState_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_instOrdTaskState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instOrdTaskState_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instOrdTaskState___closed__0 = (const lean_object*)&l_IO_instOrdTaskState___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instOrdTaskState = (const lean_object*)&l_IO_instOrdTaskState___closed__0_value;
LEAN_EXPORT lean_object* l_IO_instLTTaskState;
LEAN_EXPORT lean_object* l_IO_instLETaskState;
LEAN_EXPORT uint8_t l_IO_instMinTaskState___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_IO_instMinTaskState___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_instMinTaskState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMinTaskState___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instMinTaskState___closed__0 = (const lean_object*)&l_IO_instMinTaskState___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instMinTaskState = (const lean_object*)&l_IO_instMinTaskState___closed__0_value;
LEAN_EXPORT uint8_t l_IO_instMaxTaskState___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_IO_instMaxTaskState___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_instMaxTaskState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMaxTaskState___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instMaxTaskState___closed__0 = (const lean_object*)&l_IO_instMaxTaskState___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instMaxTaskState = (const lean_object*)&l_IO_instMaxTaskState___closed__0_value;
static const lean_string_object l_IO_TaskState_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "waiting"};
static const lean_object* l_IO_TaskState_toString___closed__0 = (const lean_object*)&l_IO_TaskState_toString___closed__0_value;
static const lean_string_object l_IO_TaskState_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "running"};
static const lean_object* l_IO_TaskState_toString___closed__1 = (const lean_object*)&l_IO_TaskState_toString___closed__1_value;
static const lean_string_object l_IO_TaskState_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "finished"};
static const lean_object* l_IO_TaskState_toString___closed__2 = (const lean_object*)&l_IO_TaskState_toString___closed__2_value;
LEAN_EXPORT lean_object* l_IO_TaskState_toString(uint8_t);
LEAN_EXPORT lean_object* l_IO_TaskState_toString___boxed(lean_object*);
static const lean_closure_object l_IO_instToStringTaskState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_TaskState_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instToStringTaskState___closed__0 = (const lean_object*)&l_IO_instToStringTaskState___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instToStringTaskState = (const lean_object*)&l_IO_instToStringTaskState___closed__0_value;
uint8_t lean_io_get_task_state(lean_object*);
LEAN_EXPORT lean_object* l_IO_getTaskState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_IO_hasFinished___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_hasFinished___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_IO_hasFinished(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_hasFinished___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_wait(lean_object*);
LEAN_EXPORT lean_object* l_IO_wait___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_IO_waitAny___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_IO_waitAny___auto__1___closed__0 = (const lean_object*)&l_IO_waitAny___auto__1___closed__0_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_IO_waitAny___auto__1___closed__1 = (const lean_object*)&l_IO_waitAny___auto__1___closed__1_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_IO_waitAny___auto__1___closed__2 = (const lean_object*)&l_IO_waitAny___auto__1___closed__2_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_IO_waitAny___auto__1___closed__3 = (const lean_object*)&l_IO_waitAny___auto__1___closed__3_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__4_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__4_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__4_value_aux_2),((lean_object*)&l_IO_waitAny___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_IO_waitAny___auto__1___closed__4 = (const lean_object*)&l_IO_waitAny___auto__1___closed__4_value;
static const lean_array_object l_IO_waitAny___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_IO_waitAny___auto__1___closed__5 = (const lean_object*)&l_IO_waitAny___auto__1___closed__5_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_IO_waitAny___auto__1___closed__6 = (const lean_object*)&l_IO_waitAny___auto__1___closed__6_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__7_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__7_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__7_value_aux_2),((lean_object*)&l_IO_waitAny___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_IO_waitAny___auto__1___closed__7 = (const lean_object*)&l_IO_waitAny___auto__1___closed__7_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_IO_waitAny___auto__1___closed__8 = (const lean_object*)&l_IO_waitAny___auto__1___closed__8_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_IO_waitAny___auto__1___closed__9 = (const lean_object*)&l_IO_waitAny___auto__1___closed__9_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_IO_waitAny___auto__1___closed__10 = (const lean_object*)&l_IO_waitAny___auto__1___closed__10_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__11_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__11_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__11_value_aux_2),((lean_object*)&l_IO_waitAny___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_IO_waitAny___auto__1___closed__11 = (const lean_object*)&l_IO_waitAny___auto__1___closed__11_value;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__12;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__13;
static const lean_string_object l_IO_waitAny___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_IO_waitAny___auto__1___closed__14 = (const lean_object*)&l_IO_waitAny___auto__1___closed__14_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_IO_waitAny___auto__1___closed__15 = (const lean_object*)&l_IO_waitAny___auto__1___closed__15_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__16_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__16_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__16_value_aux_2),((lean_object*)&l_IO_waitAny___auto__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_IO_waitAny___auto__1___closed__16 = (const lean_object*)&l_IO_waitAny___auto__1___closed__16_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Nat.zero_lt_succ"};
static const lean_object* l_IO_waitAny___auto__1___closed__17 = (const lean_object*)&l_IO_waitAny___auto__1___closed__17_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__17_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1))}};
static const lean_object* l_IO_waitAny___auto__1___closed__18 = (const lean_object*)&l_IO_waitAny___auto__1___closed__18_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_IO_waitAny___auto__1___closed__19 = (const lean_object*)&l_IO_waitAny___auto__1___closed__19_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "zero_lt_succ"};
static const lean_object* l_IO_waitAny___auto__1___closed__20 = (const lean_object*)&l_IO_waitAny___auto__1___closed__20_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__21_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(139, 13, 209, 151, 253, 249, 15, 51)}};
static const lean_object* l_IO_waitAny___auto__1___closed__21 = (const lean_object*)&l_IO_waitAny___auto__1___closed__21_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__18_value),((lean_object*)&l_IO_waitAny___auto__1___closed__21_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_IO_waitAny___auto__1___closed__22 = (const lean_object*)&l_IO_waitAny___auto__1___closed__22_value;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__23;
static const lean_string_object l_IO_waitAny___auto__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_IO_waitAny___auto__1___closed__24 = (const lean_object*)&l_IO_waitAny___auto__1___closed__24_value;
static const lean_ctor_object l_IO_waitAny___auto__1___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__25_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__25_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_IO_waitAny___auto__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_IO_waitAny___auto__1___closed__25_value_aux_2),((lean_object*)&l_IO_waitAny___auto__1___closed__24_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_IO_waitAny___auto__1___closed__25 = (const lean_object*)&l_IO_waitAny___auto__1___closed__25_value;
static const lean_string_object l_IO_waitAny___auto__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_IO_waitAny___auto__1___closed__26 = (const lean_object*)&l_IO_waitAny___auto__1___closed__26_value;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__27;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__28;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__29;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__30;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__31;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__32;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__33;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__34;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__35;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__36;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__37;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__38;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__39;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__40;
static lean_once_cell_t l_IO_waitAny___auto__1___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_waitAny___auto__1___closed__41;
LEAN_EXPORT lean_object* l_IO_waitAny___auto__1;
lean_object* lean_io_wait_any(lean_object*);
LEAN_EXPORT lean_object* l_IO_waitAny___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_waitAny_x27___auto__1;
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l_IO_waitAny_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_IO_waitAny_x27___redArg___closed__0 = (const lean_object*)&l_IO_waitAny_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_IO_waitAny_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_waitAny_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_waitAny_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_waitAny_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
LEAN_EXPORT lean_object* l_IO_getNumHeartbeats___boxed(lean_object*);
lean_object* lean_io_set_heartbeats(lean_object*);
LEAN_EXPORT lean_object* l_IO_setNumHeartbeats___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_addHeartbeats(lean_object*);
LEAN_EXPORT lean_object* l_IO_addHeartbeats___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_IO_FS_instInhabitedStream_default___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_IO_FS_instInhabitedStream_default___lam__0___closed__0 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___lam__0___closed__0_value;
static const lean_ctor_object l_IO_FS_instInhabitedStream_default___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_IO_FS_instInhabitedStream_default___lam__0___closed__0_value)}};
static const lean_object* l_IO_FS_instInhabitedStream_default___lam__0___closed__1 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__0();
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__1();
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__4(size_t);
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_IO_FS_instInhabitedStream_default___lam__5(uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__5___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__0 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__0_value;
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__1 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__1_value;
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__2 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__2_value;
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__3 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__3_value;
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__4___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__4 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__4_value;
static const lean_closure_object l_IO_FS_instInhabitedStream_default___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instInhabitedStream_default___lam__5___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__5 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__5_value;
static const lean_ctor_object l_IO_FS_instInhabitedStream_default___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__1_value),((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__4_value),((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__3_value),((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__0_value),((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__2_value),((lean_object*)&l_IO_FS_instInhabitedStream_default___closed__5_value)}};
static const lean_object* l_IO_FS_instInhabitedStream_default___closed__6 = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__6_value;
LEAN_EXPORT const lean_object* l_IO_FS_instInhabitedStream_default = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__6_value;
LEAN_EXPORT const lean_object* l_IO_FS_instInhabitedStream = (const lean_object*)&l_IO_FS_instInhabitedStream_default___closed__6_value;
lean_object* lean_get_stdin();
LEAN_EXPORT lean_object* l_IO_getStdin___boxed(lean_object*);
lean_object* lean_get_stdout();
LEAN_EXPORT lean_object* l_IO_getStdout___boxed(lean_object*);
lean_object* lean_get_stderr();
LEAN_EXPORT lean_object* l_IO_getStderr___boxed(lean_object*);
lean_object* lean_get_set_stdin(lean_object*);
LEAN_EXPORT lean_object* l_IO_setStdin___boxed(lean_object*, lean_object*);
lean_object* lean_get_set_stdout(lean_object*);
LEAN_EXPORT lean_object* l_IO_setStdout___boxed(lean_object*, lean_object*);
lean_object* lean_get_set_stderr(lean_object*);
LEAN_EXPORT lean_object* l_IO_setStderr___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_iterate___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_iterate___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_iterate(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_iterate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_Handle_mk___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_lock(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_Handle_lock___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_try_lock(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_Handle_tryLock___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_unlock(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_unlock___boxed(lean_object*, lean_object*);
uint8_t lean_io_prim_handle_is_tty(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_isTty___boxed(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_flush(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_flush___boxed(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_rewind(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_rewind___boxed(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_truncate(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_truncate___boxed(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_read(lean_object*, size_t);
LEAN_EXPORT lean_object* l_IO_FS_Handle_read___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_write___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_get_line(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_getLine___boxed(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_putStr___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_realpath(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_realPath___boxed(lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_removeFile___boxed(lean_object*, lean_object*);
lean_object* lean_io_remove_dir(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_removeDir___boxed(lean_object*, lean_object*);
lean_object* lean_io_create_dir(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_createDir___boxed(lean_object*, lean_object*);
lean_object* lean_io_rename(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_rename___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_rename_if_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_renameIfNew___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_hard_link(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_hardLink___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_create_tempfile();
LEAN_EXPORT lean_object* l_IO_FS_createTempFile___boxed(lean_object*);
lean_object* lean_io_create_tempdir();
LEAN_EXPORT lean_object* l_IO_FS_createTempDir___boxed(lean_object*);
lean_object* lean_io_getenv(lean_object*);
LEAN_EXPORT lean_object* l_IO_getEnv___boxed(lean_object*, lean_object*);
lean_object* lean_io_app_path();
LEAN_EXPORT lean_object* l_IO_appPath___boxed(lean_object*);
lean_object* lean_io_current_dir();
LEAN_EXPORT lean_object* l_IO_currentDir___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withFile___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withFile___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withFile(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_putStrLn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_putStrLn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readBinToEndInto(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_readBinToEndInto___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readBinToEnd(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_readBinToEnd___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_FS_Handle_readToEnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Tried to read from handle containing non UTF-8 data."};
static const lean_object* l_IO_FS_Handle_readToEnd___closed__0 = (const lean_object*)&l_IO_FS_Handle_readToEnd___closed__0_value;
static const lean_ctor_object l_IO_FS_Handle_readToEnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_IO_FS_Handle_readToEnd___closed__0_value)}};
static const lean_object* l_IO_FS_Handle_readToEnd___closed__1 = (const lean_object*)&l_IO_FS_Handle_readToEnd___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readToEnd(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_readToEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Handle_lines_read(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Handle_lines_read___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_IO_FS_Handle_lines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_IO_FS_Handle_lines___closed__0 = (const lean_object*)&l_IO_FS_Handle_lines___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_lines(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Handle_lines___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_lines(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_lines___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_writeBinFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_writeBinFile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_writeFile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_putStrLn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_putStrLn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00IO_FS_instReprDirEntry_repr_spec__0(lean_object*);
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__0 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__0_value;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "root"};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__1 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__1_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__1_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__2 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__2_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__2_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__3 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__3_value;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__4 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__4_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__4_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__5 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__5_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__3_value),((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__5_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__6 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__6_value;
static lean_once_cell_t l_IO_FS_instReprDirEntry_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__7;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "FilePath.mk "};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__8 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__8_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__8_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__9 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__9_value;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__10 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__10_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__10_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__11 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__11_value;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fileName"};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__12 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__12_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__12_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__13 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__13_value;
static lean_once_cell_t l_IO_FS_instReprDirEntry_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__14;
static const lean_string_object l_IO_FS_instReprDirEntry_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__15 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__15_value;
static lean_once_cell_t l_IO_FS_instReprDirEntry_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__16;
static lean_once_cell_t l_IO_FS_instReprDirEntry_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__17;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__0_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__18 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__18_value;
static const lean_ctor_object l_IO_FS_instReprDirEntry_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__15_value)}};
static const lean_object* l_IO_FS_instReprDirEntry_repr___redArg___closed__19 = (const lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__19_value;
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instReprDirEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instReprDirEntry_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instReprDirEntry___closed__0 = (const lean_object*)&l_IO_FS_instReprDirEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instReprDirEntry = (const lean_object*)&l_IO_FS_instReprDirEntry___closed__0_value;
LEAN_EXPORT lean_object* l_IO_FS_DirEntry_path(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_IO_FS_instReprFileType_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "IO.FS.FileType.dir"};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__0 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__0_value;
static const lean_ctor_object l_IO_FS_instReprFileType_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprFileType_repr___closed__0_value)}};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__1 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__1_value;
static const lean_string_object l_IO_FS_instReprFileType_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "IO.FS.FileType.file"};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__2 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__2_value;
static const lean_ctor_object l_IO_FS_instReprFileType_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprFileType_repr___closed__2_value)}};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__3 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__3_value;
static const lean_string_object l_IO_FS_instReprFileType_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "IO.FS.FileType.symlink"};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__4 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__4_value;
static const lean_ctor_object l_IO_FS_instReprFileType_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprFileType_repr___closed__4_value)}};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__5 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__5_value;
static const lean_string_object l_IO_FS_instReprFileType_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "IO.FS.FileType.other"};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__6 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__6_value;
static const lean_ctor_object l_IO_FS_instReprFileType_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprFileType_repr___closed__6_value)}};
static const lean_object* l_IO_FS_instReprFileType_repr___closed__7 = (const lean_object*)&l_IO_FS_instReprFileType_repr___closed__7_value;
LEAN_EXPORT lean_object* l_IO_FS_instReprFileType_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprFileType_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instReprFileType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instReprFileType_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instReprFileType___closed__0 = (const lean_object*)&l_IO_FS_instReprFileType___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instReprFileType = (const lean_object*)&l_IO_FS_instReprFileType___closed__0_value;
LEAN_EXPORT uint8_t l_IO_FS_instBEqFileType_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_instBEqFileType_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instBEqFileType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instBEqFileType_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instBEqFileType___closed__0 = (const lean_object*)&l_IO_FS_instBEqFileType___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instBEqFileType = (const lean_object*)&l_IO_FS_instBEqFileType___closed__0_value;
static const lean_string_object l_IO_FS_instReprSystemTime_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sec"};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__0 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__0_value;
static const lean_ctor_object l_IO_FS_instReprSystemTime_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__0_value)}};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__1 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__1_value;
static const lean_ctor_object l_IO_FS_instReprSystemTime_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__1_value)}};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__2 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__2_value;
static const lean_ctor_object l_IO_FS_instReprSystemTime_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__2_value),((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__5_value)}};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__3 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__3_value;
static lean_once_cell_t l_IO_FS_instReprSystemTime_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__4;
static const lean_string_object l_IO_FS_instReprSystemTime_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "nsec"};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__5 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__5_value;
static const lean_ctor_object l_IO_FS_instReprSystemTime_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__5_value)}};
static const lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__6 = (const lean_object*)&l_IO_FS_instReprSystemTime_repr___redArg___closed__6_value;
static lean_once_cell_t l_IO_FS_instReprSystemTime_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instReprSystemTime_repr___redArg___closed__7;
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instReprSystemTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instReprSystemTime_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instReprSystemTime___closed__0 = (const lean_object*)&l_IO_FS_instReprSystemTime___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instReprSystemTime = (const lean_object*)&l_IO_FS_instReprSystemTime___closed__0_value;
LEAN_EXPORT uint8_t l_IO_FS_instBEqSystemTime_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instBEqSystemTime_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instBEqSystemTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instBEqSystemTime_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instBEqSystemTime___closed__0 = (const lean_object*)&l_IO_FS_instBEqSystemTime___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instBEqSystemTime = (const lean_object*)&l_IO_FS_instBEqSystemTime___closed__0_value;
LEAN_EXPORT uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instOrdSystemTime_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instOrdSystemTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instOrdSystemTime_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instOrdSystemTime___closed__0 = (const lean_object*)&l_IO_FS_instOrdSystemTime___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instOrdSystemTime = (const lean_object*)&l_IO_FS_instOrdSystemTime___closed__0_value;
static lean_once_cell_t l_IO_FS_instInhabitedSystemTime_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_instInhabitedSystemTime_default___closed__0;
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedSystemTime_default;
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedSystemTime;
LEAN_EXPORT lean_object* l_IO_FS_instLTSystemTime;
LEAN_EXPORT lean_object* l_IO_FS_instLESystemTime;
static const lean_string_object l_IO_FS_instReprMetadata_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "accessed"};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__0 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__0_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__0_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__1 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__1_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__1_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__2 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__2_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__2_value),((lean_object*)&l_IO_FS_instReprDirEntry_repr___redArg___closed__5_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__3 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__3_value;
static const lean_string_object l_IO_FS_instReprMetadata_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "modified"};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__4 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__4_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__4_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__5 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__5_value;
static const lean_string_object l_IO_FS_instReprMetadata_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byteSize"};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__6 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__6_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__6_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__7 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__7_value;
static const lean_string_object l_IO_FS_instReprMetadata_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__8 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__8_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__8_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__9 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__9_value;
static const lean_string_object l_IO_FS_instReprMetadata_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "numLinks"};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__10 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__10_value;
static const lean_ctor_object l_IO_FS_instReprMetadata_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__10_value)}};
static const lean_object* l_IO_FS_instReprMetadata_repr___redArg___closed__11 = (const lean_object*)&l_IO_FS_instReprMetadata_repr___redArg___closed__11_value;
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_instReprMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_instReprMetadata_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_instReprMetadata___closed__0 = (const lean_object*)&l_IO_FS_instReprMetadata___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_FS_instReprMetadata = (const lean_object*)&l_IO_FS_instReprMetadata___closed__0_value;
lean_object* lean_io_read_dir(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_readDir___boxed(lean_object*, lean_object*);
lean_object* lean_io_metadata(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_metadata___boxed(lean_object*, lean_object*);
lean_object* lean_io_symlink_metadata(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_symlinkMetadata___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_System_FilePath_isDir(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_isDir___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_System_FilePath_pathExists(lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_pathExists___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__System_FilePath_walkDir_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__System_FilePath_walkDir_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_System_FilePath_walkDir(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_System_FilePath_walkDir___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_IO_FS_readBinFile___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_readBinFile___closed__0;
LEAN_EXPORT struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_readBinFile___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_FS_readFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Tried to read file '"};
static const lean_object* l_IO_FS_readFile___closed__0 = (const lean_object*)&l_IO_FS_readFile___closed__0_value;
static const lean_string_object l_IO_FS_readFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' containing non UTF-8 data."};
static const lean_object* l_IO_FS_readFile___closed__1 = (const lean_object*)&l_IO_FS_readFile___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_readFile(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_readFile___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_IO_withStdin___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_withStdin___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_withStdin___redArg___closed__0 = (const lean_object*)&l_IO_withStdin___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_IO_withStdin___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_IO_println___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_println___redArg___closed__0 = (const lean_object*)&l_IO_println___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_IO_println___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_io_eprint(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_eprintAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_io_eprintln(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_eprintlnAux___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_appDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "IO.appDir: unexpected filename '"};
static const lean_object* l_IO_appDir___closed__0 = (const lean_object*)&l_IO_appDir___closed__0_value;
static const lean_string_object l_IO_appDir___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_IO_appDir___closed__1 = (const lean_object*)&l_IO_appDir___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_appDir();
LEAN_EXPORT lean_object* l_IO_appDir___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_createDirAll___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_removeDirAll(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_removeDirAll___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_withTempFile___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_createTempFile___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_withTempFile___redArg___closed__0 = (const lean_object*)&l_IO_FS_withTempFile___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_withTempDir___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_createTempDir___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_FS_withTempDir___redArg___closed__0 = (const lean_object*)&l_IO_FS_withTempDir___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempDir(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_get_current_dir();
LEAN_EXPORT lean_object* l_IO_Process_getCurrentDir___boxed(lean_object*);
lean_object* lean_io_process_set_current_dir(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_setCurrentDir___boxed(lean_object*, lean_object*);
uint32_t lean_io_process_get_pid();
LEAN_EXPORT lean_object* l_IO_Process_getPID___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_spawn___boxed(lean_object*, lean_object*);
lean_object* lean_io_process_child_exit_code(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_Process_Child_exitCode_x3f___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00IO_Process_Child_exitCode_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00IO_Process_Child_exitCode_spec__0___boxed(lean_object*);
static const lean_string_object l_IO_Process_Child_exitCode___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_IO_Process_Child_exitCode___lam__0___closed__0 = (const lean_object*)&l_IO_Process_Child_exitCode___lam__0___closed__0_value;
static const lean_string_object l_IO_Process_Child_exitCode___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_IO_Process_Child_exitCode___lam__0___closed__1 = (const lean_object*)&l_IO_Process_Child_exitCode___lam__0___closed__1_value;
static const lean_string_object l_IO_Process_Child_exitCode___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_IO_Process_Child_exitCode___lam__0___closed__2 = (const lean_object*)&l_IO_Process_Child_exitCode___lam__0___closed__2_value;
static lean_once_cell_t l_IO_Process_Child_exitCode___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_Process_Child_exitCode___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_IO_Process_Child_exitCode___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode___lam__0___boxed(lean_object*);
static const lean_closure_object l_IO_Process_Child_exitCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_Process_Child_exitCode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_Process_Child_exitCode___closed__0 = (const lean_object*)&l_IO_Process_Child_exitCode___closed__0_value;
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_wait___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_child_try_wait(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_tryWait___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_child_kill(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_Process_Child_kill___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_child_take_stdin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_takeStdin___boxed(lean_object*, lean_object*, lean_object*);
uint32_t lean_io_process_child_pid(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_Child_pid___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_IO_Process_binOutput___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_IO_Process_binOutput___closed__0 = (const lean_object*)&l_IO_Process_binOutput___closed__0_value;
static const lean_ctor_object l_IO_Process_binOutput___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_IO_Process_binOutput___closed__1 = (const lean_object*)&l_IO_Process_binOutput___closed__1_value;
static lean_once_cell_t l_IO_Process_binOutput___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_Process_binOutput___closed__2;
static const lean_ctor_object l_IO_Process_binOutput___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_IO_Process_binOutput___closed__3 = (const lean_object*)&l_IO_Process_binOutput___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_IO_Process_binOutput(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_binOutput___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "process '"};
static const lean_object* l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__0 = (const lean_object*)&l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__0_value;
static const lean_string_object l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "' wrote non-UTF-8 data to its "};
static const lean_object* l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__1 = (const lean_object*)&l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_Process_decodeOutput(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_Process_decodeOutput___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_IO_Process_output___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "standard output"};
static const lean_object* l_IO_Process_output___closed__0 = (const lean_object*)&l_IO_Process_output___closed__0_value;
static const lean_string_object l_IO_Process_output___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "standard error"};
static const lean_object* l_IO_Process_output___closed__1 = (const lean_object*)&l_IO_Process_output___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_output___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_IO_Process_run___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "' exited with code "};
static const lean_object* l_IO_Process_run___closed__0 = (const lean_object*)&l_IO_Process_run___closed__0_value;
static const lean_string_object l_IO_Process_run___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nstderr:\n"};
static const lean_object* l_IO_Process_run___closed__1 = (const lean_object*)&l_IO_Process_run___closed__1_value;
static const lean_string_object l_IO_Process_run___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_IO_Process_run___closed__2 = (const lean_object*)&l_IO_Process_run___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_IO_Process_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_Process_run___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_exit(uint8_t, uint32_t);
LEAN_EXPORT lean_object* l_IO_Process_exit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_force_exit(uint8_t);
LEAN_EXPORT lean_object* l_IO_Process_forceExit___boxed(lean_object*, lean_object*, lean_object*);
uint64_t lean_io_get_tid();
LEAN_EXPORT lean_object* l_IO_getTID___boxed(lean_object*);
LEAN_EXPORT uint32_t l_IO_AccessRight_flags(lean_object*);
LEAN_EXPORT lean_object* l_IO_AccessRight_flags___boxed(lean_object*);
LEAN_EXPORT uint32_t l_IO_FileRight_flags(lean_object*);
LEAN_EXPORT lean_object* l_IO_FileRight_flags___boxed(lean_object*);
lean_object* lean_chmod(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_IO_Prim_setAccessRights___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_setAccessRights(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_setAccessRights___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_IO_instMonadLiftSTRealWorldBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___closed__0 = (const lean_object*)&l_IO_instMonadLiftSTRealWorldBaseIO___closed__0_value;
LEAN_EXPORT const lean_object* l_IO_instMonadLiftSTRealWorldBaseIO = (const lean_object*)&l_IO_instMonadLiftSTRealWorldBaseIO___closed__0_value;
LEAN_EXPORT lean_object* l_IO_mkRef___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_mkRef___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mkRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_mkRef___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_stream_of_handle(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__0(lean_object*, size_t);
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_FS_Stream_ofBuffer___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid UTF-8"};
static const lean_object* l_IO_FS_Stream_ofBuffer___lam__3___closed__0 = (const lean_object*)&l_IO_FS_Stream_ofBuffer___lam__3___closed__0_value;
static const lean_ctor_object l_IO_FS_Stream_ofBuffer___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_IO_FS_Stream_ofBuffer___lam__3___closed__0_value)}};
static const lean_object* l_IO_FS_Stream_ofBuffer___lam__3___closed__1 = (const lean_object*)&l_IO_FS_Stream_ofBuffer___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__4___boxed(lean_object*, lean_object*);
static const lean_closure_object l_IO_FS_Stream_ofBuffer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_FS_Stream_ofBuffer___lam__4___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_IO_FS_Stream_ofBuffer___closed__0 = (const lean_object*)&l_IO_FS_Stream_ofBuffer___closed__0_value;
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer(lean_object*);
static const lean_ctor_object l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(1024ULL)}};
LEAN_EXPORT const lean_object* l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed__const__1 = (const lean_object*)&l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readBinToEndInto(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_readBinToEndInto___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readBinToEnd(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_readBinToEnd___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_FS_Stream_readToEnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Tried to read from stream containing non UTF-8 data."};
static const lean_object* l_IO_FS_Stream_readToEnd___closed__0 = (const lean_object*)&l_IO_FS_Stream_readToEnd___closed__0_value;
static const lean_ctor_object l_IO_FS_Stream_readToEnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_IO_FS_Stream_readToEnd___closed__0_value)}};
static const lean_object* l_IO_FS_Stream_readToEnd___closed__1 = (const lean_object*)&l_IO_FS_Stream_readToEnd___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readToEnd(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_readToEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Stream_lines_read(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Stream_lines_read___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_lines(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_Stream_lines___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__0 = (const lean_object*)&l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__0_value;
static const lean_string_object l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__1 = (const lean_object*)&l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__1_value;
static const lean_string_object l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__2 = (const lean_object*)&l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3;
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_IO_FS_withIsolatedStreams___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_withIsolatedStreams___redArg___closed__0;
static lean_once_cell_t l_IO_FS_withIsolatedStreams___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_withIsolatedStreams___redArg___closed__1;
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_termPrintln_x21_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termPrintln!__"};
static const lean_object* l_termPrintln_x21_____00__closed__0 = (const lean_object*)&l_termPrintln_x21_____00__closed__0_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 121, 220, 17, 1, 74, 122, 9)}};
static const lean_object* l_termPrintln_x21_____00__closed__1 = (const lean_object*)&l_termPrintln_x21_____00__closed__1_value;
static const lean_string_object l_termPrintln_x21_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_termPrintln_x21_____00__closed__2 = (const lean_object*)&l_termPrintln_x21_____00__closed__2_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_termPrintln_x21_____00__closed__3 = (const lean_object*)&l_termPrintln_x21_____00__closed__3_value;
static const lean_string_object l_termPrintln_x21_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "println! "};
static const lean_object* l_termPrintln_x21_____00__closed__4 = (const lean_object*)&l_termPrintln_x21_____00__closed__4_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__4_value)}};
static const lean_object* l_termPrintln_x21_____00__closed__5 = (const lean_object*)&l_termPrintln_x21_____00__closed__5_value;
static const lean_string_object l_termPrintln_x21_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l_termPrintln_x21_____00__closed__6 = (const lean_object*)&l_termPrintln_x21_____00__closed__6_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(78, 76, 4, 51, 251, 212, 116, 5)}};
static const lean_object* l_termPrintln_x21_____00__closed__7 = (const lean_object*)&l_termPrintln_x21_____00__closed__7_value;
static const lean_string_object l_termPrintln_x21_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "interpolatedStr"};
static const lean_object* l_termPrintln_x21_____00__closed__8 = (const lean_object*)&l_termPrintln_x21_____00__closed__8_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__8_value),LEAN_SCALAR_PTR_LITERAL(156, 58, 177, 246, 99, 11, 16, 252)}};
static const lean_object* l_termPrintln_x21_____00__closed__9 = (const lean_object*)&l_termPrintln_x21_____00__closed__9_value;
static const lean_string_object l_termPrintln_x21_____00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_termPrintln_x21_____00__closed__10 = (const lean_object*)&l_termPrintln_x21_____00__closed__10_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__10_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_termPrintln_x21_____00__closed__11 = (const lean_object*)&l_termPrintln_x21_____00__closed__11_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_termPrintln_x21_____00__closed__12 = (const lean_object*)&l_termPrintln_x21_____00__closed__12_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__9_value),((lean_object*)&l_termPrintln_x21_____00__closed__12_value)}};
static const lean_object* l_termPrintln_x21_____00__closed__13 = (const lean_object*)&l_termPrintln_x21_____00__closed__13_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__7_value),((lean_object*)&l_termPrintln_x21_____00__closed__13_value),((lean_object*)&l_termPrintln_x21_____00__closed__12_value)}};
static const lean_object* l_termPrintln_x21_____00__closed__14 = (const lean_object*)&l_termPrintln_x21_____00__closed__14_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__3_value),((lean_object*)&l_termPrintln_x21_____00__closed__5_value),((lean_object*)&l_termPrintln_x21_____00__closed__14_value)}};
static const lean_object* l_termPrintln_x21_____00__closed__15 = (const lean_object*)&l_termPrintln_x21_____00__closed__15_value;
static const lean_ctor_object l_termPrintln_x21_____00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_termPrintln_x21_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_termPrintln_x21_____00__closed__15_value)}};
static const lean_object* l_termPrintln_x21_____00__closed__16 = (const lean_object*)&l_termPrintln_x21_____00__closed__16_value;
LEAN_EXPORT const lean_object* l_termPrintln_x21____ = (const lean_object*)&l_termPrintln_x21_____00__closed__16_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__0 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__0_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__1 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__1_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__2 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__2_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value_aux_2),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__4 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__4_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value_aux_2),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__6 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__6_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__7 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__7_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__8 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__8_value;
static lean_once_cell_t l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__10 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__10_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "System"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__11 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__11_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(244, 7, 92, 194, 164, 177, 167, 52)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__12 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__12_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__12_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__13 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__13_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__13_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__14 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__14_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__10_value),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__14_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__15 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__15_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "IO.println"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__16 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__16_value;
static lean_once_cell_t l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "IO"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "println"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__19 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__19_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(2, 76, 19, 202, 4, 69, 238, 60)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20_value_aux_0),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(113, 81, 230, 194, 109, 88, 193, 19)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__21 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__21_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__21_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__22 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__22_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__23 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__23_value;
static lean_once_cell_t l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(2, 76, 19, 202, 4, 69, 238, 60)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__26 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__26_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__27 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__27_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__27_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__28 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__28_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__26_value),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__28_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__29 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__29_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__30 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__30_value;
static lean_once_cell_t l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__30_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__33 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__33_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__34 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__34_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__34_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__35 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__35_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__33_value),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__35_value)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__36 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__36_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__37 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__37_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__38 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__38_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_IO_waitAny___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_0),((lean_object*)&l_IO_waitAny___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_1),((lean_object*)&l_IO_waitAny___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value_aux_2),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__38_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termS!_"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__40 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__40_value;
static const lean_ctor_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__40_value),LEAN_SCALAR_PTR_LITERAL(30, 130, 93, 49, 63, 146, 201, 153)}};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__41 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__41_value;
static const lean_string_object l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "s!"};
static const lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__42 = (const lean_object*)&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__42_value;
LEAN_EXPORT lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_mark_multi_threaded(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_markMultiThreaded___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_mark_persistent(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_markPersistent___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_mark_persistent_unshared(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_markPersistentUnshared___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_forget(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_forget___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_release_free_memory();
LEAN_EXPORT lean_object* l_Runtime_releaseFreeMemory___boxed(lean_object*);
lean_object* lean_runtime_hold(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_hold___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_runtime_deep_copy(lean_object*);
LEAN_EXPORT lean_object* l_Runtime_deepCopy___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_IO_RealWorld_nonemptyType(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_box(0);
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___redArg(lean_object* v_f_2_, lean_object* v_x_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_apply_1(v_x_3_, lean_box(0));
v___x_6_ = lean_apply_1(v_f_2_, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___redArg___boxed(lean_object* v_f_7_, lean_object* v_x_8_, lean_object* v_a_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_instMonadBaseIO___aux__1___redArg(v_f_7_, v_x_8_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_f_13_, lean_object* v_x_14_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_apply_1(v_x_14_, lean_box(0));
v___x_17_ = lean_apply_1(v_f_13_, v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__1___boxed(lean_object* v_00_u03b1_18_, lean_object* v_00_u03b2_19_, lean_object* v_f_20_, lean_object* v_x_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_instMonadBaseIO___aux__1(v_00_u03b1_18_, v_00_u03b2_19_, v_f_20_, v_x_21_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___redArg(lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lean_apply_1(v_a_25_, lean_box(0));
lean_dec(v___x_27_);
lean_inc(v_a_24_);
return v_a_24_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___redArg___boxed(lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_instMonadBaseIO___aux__3___redArg(v_a_28_, v_a_29_);
lean_dec(v_a_28_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3(lean_object* v_00_u03b1_32_, lean_object* v_00_u03b2_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_apply_1(v_a_35_, lean_box(0));
lean_dec(v___x_37_);
lean_inc(v_a_34_);
return v_a_34_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__3___boxed(lean_object* v_00_u03b1_38_, lean_object* v_00_u03b2_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_instMonadBaseIO___aux__3(v_00_u03b1_38_, v_00_u03b2_39_, v_a_40_, v_a_41_);
lean_dec(v_a_40_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___redArg(lean_object* v_x_44_){
_start:
{
lean_inc(v_x_44_);
return v_x_44_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___redArg___boxed(lean_object* v_x_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_instMonadBaseIO___aux__5___redArg(v_x_46_);
lean_dec(v_x_46_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5(lean_object* v_00_u03b1_49_, lean_object* v_x_50_){
_start:
{
lean_inc(v_x_50_);
return v_x_50_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__5___boxed(lean_object* v_00_u03b1_52_, lean_object* v_x_53_, lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_instMonadBaseIO___aux__5(v_00_u03b1_52_, v_x_53_);
lean_dec(v_x_53_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___redArg(lean_object* v_f_56_, lean_object* v_x_57_){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_59_ = lean_apply_1(v_f_56_, lean_box(0));
v___x_60_ = lean_box(0);
v___x_61_ = lean_apply_2(v_x_57_, v___x_60_, lean_box(0));
v___x_62_ = lean_apply_1(v___x_59_, v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___redArg___boxed(lean_object* v_f_63_, lean_object* v_x_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_instMonadBaseIO___aux__7___redArg(v_f_63_, v_x_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7(lean_object* v_00_u03b1_67_, lean_object* v_00_u03b2_68_, lean_object* v_f_69_, lean_object* v_x_70_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_72_ = lean_apply_1(v_f_69_, lean_box(0));
v___x_73_ = lean_box(0);
v___x_74_ = lean_apply_2(v_x_70_, v___x_73_, lean_box(0));
v___x_75_ = lean_apply_1(v___x_72_, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__7___boxed(lean_object* v_00_u03b1_76_, lean_object* v_00_u03b2_77_, lean_object* v_f_78_, lean_object* v_x_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_instMonadBaseIO___aux__7(v_00_u03b1_76_, v_00_u03b2_77_, v_f_78_, v_x_79_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___redArg(lean_object* v_x_82_, lean_object* v_y_83_){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = lean_apply_1(v_x_82_, lean_box(0));
v___x_86_ = lean_box(0);
v___x_87_ = lean_apply_2(v_y_83_, v___x_86_, lean_box(0));
lean_dec(v___x_87_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___redArg___boxed(lean_object* v_x_88_, lean_object* v_y_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_instMonadBaseIO___aux__9___redArg(v_x_88_, v_y_89_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9(lean_object* v_00_u03b1_92_, lean_object* v_00_u03b2_93_, lean_object* v_x_94_, lean_object* v_y_95_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_apply_1(v_x_94_, lean_box(0));
v___x_98_ = lean_box(0);
v___x_99_ = lean_apply_2(v_y_95_, v___x_98_, lean_box(0));
lean_dec(v___x_99_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__9___boxed(lean_object* v_00_u03b1_100_, lean_object* v_00_u03b2_101_, lean_object* v_x_102_, lean_object* v_y_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_instMonadBaseIO___aux__9(v_00_u03b1_100_, v_00_u03b2_101_, v_x_102_, v_y_103_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___redArg(lean_object* v_x_106_, lean_object* v_y_107_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_apply_1(v_x_106_, lean_box(0));
lean_dec(v___x_109_);
v___x_110_ = lean_box(0);
v___x_111_ = lean_apply_2(v_y_107_, v___x_110_, lean_box(0));
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___redArg___boxed(lean_object* v_x_112_, lean_object* v_y_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_instMonadBaseIO___aux__11___redArg(v_x_112_, v_y_113_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11(lean_object* v_00_u03b1_116_, lean_object* v_00_u03b2_117_, lean_object* v_x_118_, lean_object* v_y_119_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_apply_1(v_x_118_, lean_box(0));
lean_dec(v___x_121_);
v___x_122_ = lean_box(0);
v___x_123_ = lean_apply_2(v_y_119_, v___x_122_, lean_box(0));
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__11___boxed(lean_object* v_00_u03b1_124_, lean_object* v_00_u03b2_125_, lean_object* v_x_126_, lean_object* v_y_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_instMonadBaseIO___aux__11(v_00_u03b1_124_, v_00_u03b2_125_, v_x_126_, v_y_127_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___redArg(lean_object* v_x_130_, lean_object* v_f_131_){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = lean_apply_1(v_x_130_, lean_box(0));
v___x_134_ = lean_apply_2(v_f_131_, v___x_133_, lean_box(0));
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___redArg___boxed(lean_object* v_x_135_, lean_object* v_f_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_instMonadBaseIO___aux__13___redArg(v_x_135_, v_f_136_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13(lean_object* v_00_u03b1_139_, lean_object* v_00_u03b2_140_, lean_object* v_x_141_, lean_object* v_f_142_){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_144_ = lean_apply_1(v_x_141_, lean_box(0));
v___x_145_ = lean_apply_2(v_f_142_, v___x_144_, lean_box(0));
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_instMonadBaseIO___aux__13___boxed(lean_object* v_00_u03b1_146_, lean_object* v_00_u03b2_147_, lean_object* v_x_148_, lean_object* v_f_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l_instMonadBaseIO___aux__13(v_00_u03b1_146_, v_00_u03b2_147_, v_x_148_, v_f_149_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___redArg(lean_object* v_x_172_, lean_object* v_f_173_){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_175_ = lean_apply_1(v_x_172_, lean_box(0));
lean_inc(v___x_175_);
v___x_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
v___x_177_ = lean_apply_2(v_f_173_, v___x_176_, lean_box(0));
v___x_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_175_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___redArg___boxed(lean_object* v_x_179_, lean_object* v_f_180_, lean_object* v_s_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_instMonadFinallyBaseIO___aux__1___redArg(v_x_179_, v_f_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1(lean_object* v_00_u03b1_183_, lean_object* v_00_u03b2_184_, lean_object* v_x_185_, lean_object* v_f_186_){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_188_ = lean_apply_1(v_x_185_, lean_box(0));
lean_inc(v___x_188_);
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
v___x_190_ = lean_apply_2(v_f_186_, v___x_189_, lean_box(0));
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_188_);
lean_ctor_set(v___x_191_, 1, v___x_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyBaseIO___aux__1___boxed(lean_object* v_00_u03b1_192_, lean_object* v_00_u03b2_193_, lean_object* v_x_194_, lean_object* v_f_195_, lean_object* v_s_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_instMonadFinallyBaseIO___aux__1(v_00_u03b1_192_, v_00_u03b2_193_, v_x_194_, v_f_195_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___redArg(lean_object* v_x_200_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = lean_apply_1(v_x_200_, lean_box(0));
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___redArg___boxed(lean_object* v_x_203_, lean_object* v_s_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_instMonadAttachBaseIO___aux__3___redArg(v_x_203_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3(lean_object* v_00_u03b1_206_, lean_object* v_x_207_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = lean_apply_1(v_x_207_, lean_box(0));
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachBaseIO___aux__3___boxed(lean_object* v_00_u03b1_210_, lean_object* v_x_211_, lean_object* v_s_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_instMonadAttachBaseIO___aux__3(v_00_u03b1_210_, v_x_211_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_map___redArg(lean_object* v_f_216_, lean_object* v_x_217_){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = lean_apply_1(v_x_217_, lean_box(0));
v___x_220_ = lean_apply_1(v_f_216_, v___x_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_map___redArg___boxed(lean_object* v_f_221_, lean_object* v_x_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_BaseIO_map___redArg(v_f_221_, v_x_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_map(lean_object* v_00_u03b1_225_, lean_object* v_00_u03b2_226_, lean_object* v_f_227_, lean_object* v_x_228_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_apply_1(v_x_228_, lean_box(0));
v___x_231_ = lean_apply_1(v_f_227_, v___x_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_map___boxed(lean_object* v_00_u03b1_232_, lean_object* v_00_u03b2_233_, lean_object* v_f_234_, lean_object* v_x_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_BaseIO_map(v_00_u03b1_232_, v_00_u03b2_233_, v_f_234_, v_x_235_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l_BaseIO_toEIO___redArg(lean_object* v_act_238_){
_start:
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
v___x_240_ = lean_apply_1(v_act_238_, lean_box(0));
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
}
LEAN_EXPORT lean_object* l_BaseIO_toEIO___redArg___boxed(lean_object* v_act_242_, lean_object* v_s_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l_BaseIO_toEIO___redArg(v_act_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_BaseIO_toEIO(lean_object* v_00_u03b1_245_, lean_object* v_00_u03b5_246_, lean_object* v_act_247_){
_start:
{
lean_object* v___x_249_; uint8_t v_tag_250_; 
v___x_249_ = lean_apply_1(v_act_247_, lean_box(0));
v_tag_250_ = 0;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
}
LEAN_EXPORT lean_object* l_BaseIO_toEIO___boxed(lean_object* v_00_u03b1_251_, lean_object* v_00_u03b5_252_, lean_object* v_act_253_, lean_object* v_s_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l_BaseIO_toEIO(v_00_u03b1_251_, v_00_u03b5_252_, v_act_253_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
return v_res_255_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadLiftBaseIOEIO___redArg___lam__0(lean_object* v_00_u03b1_256_, lean_object* v___y_257_){
_start:
{
lean_object* v___x_259_; uint8_t v_tag_260_; 
v___x_259_ = lean_apply_1(v___y_257_, lean_box(0));
v_tag_260_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_260_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object* v_00_u03b1_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_instMonadLiftBaseIOEIO___redArg___lam__0(v_00_u03b1_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg(){
_start:
{
lean_object* v___f_267_; 
v___f_267_ = ((lean_object*)(l_instMonadLiftBaseIOEIO___redArg___closed__0));
return v___f_267_;
}
}
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO___redArg___boxed(lean_object* v___dummy_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_instMonadLiftBaseIOEIO___redArg();
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_instMonadLiftBaseIOEIO(lean_object* v_00_u03b5_270_){
_start:
{
lean_object* v___f_271_; 
v___f_271_ = ((lean_object*)(l_instMonadLiftBaseIOEIO___redArg___closed__0));
return v___f_271_;
}
}
LEAN_EXPORT lean_object* l_EIO_toBaseIO___redArg(lean_object* v_act_272_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = lean_apply_1(v_act_272_, lean_box(0));
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_282_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_282_ == 0)
{
v___x_277_ = v___x_274_;
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_a_275_);
lean_dec(v___x_274_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
if (v_isShared_278_ == 0)
{
lean_ctor_set_tag(v___x_277_, 1);
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_a_275_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
}
else
{
lean_object* v_a_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_290_; 
v_a_283_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_290_ == 0)
{
v___x_285_ = v___x_274_;
v_isShared_286_ = v_isSharedCheck_290_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_a_283_);
lean_dec(v___x_274_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_290_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_288_; 
if (v_isShared_286_ == 0)
{
lean_ctor_set_tag(v___x_285_, 0);
v___x_288_ = v___x_285_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_a_283_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_toBaseIO___redArg___boxed(lean_object* v_act_291_, lean_object* v_s_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_EIO_toBaseIO___redArg(v_act_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_EIO_toBaseIO(lean_object* v_00_u03b5_294_, lean_object* v_00_u03b1_295_, lean_object* v_act_296_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = lean_apply_1(v_act_296_, lean_box(0));
if (lean_ptr_tag(v___x_298_) == 0)
{
lean_object* v_a_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_306_; 
v_a_299_ = lean_ctor_get(v___x_298_, 0);
v_isSharedCheck_306_ = !lean_is_exclusive(v___x_298_);
if (v_isSharedCheck_306_ == 0)
{
v___x_301_ = v___x_298_;
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_a_299_);
lean_dec(v___x_298_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_304_; 
if (v_isShared_302_ == 0)
{
lean_ctor_set_tag(v___x_301_, 1);
v___x_304_ = v___x_301_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_a_299_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
else
{
lean_object* v_a_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_314_; 
v_a_307_ = lean_ctor_get(v___x_298_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_298_);
if (v_isSharedCheck_314_ == 0)
{
v___x_309_ = v___x_298_;
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_a_307_);
lean_dec(v___x_298_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
if (v_isShared_310_ == 0)
{
lean_ctor_set_tag(v___x_309_, 0);
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_a_307_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_toBaseIO___boxed(lean_object* v_00_u03b5_315_, lean_object* v_00_u03b1_316_, lean_object* v_act_317_, lean_object* v_s_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_EIO_toBaseIO(v_00_u03b5_315_, v_00_u03b1_316_, v_act_317_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_EIO_catchExceptions___redArg(lean_object* v_act_320_, lean_object* v_h_321_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = lean_apply_1(v_act_320_, lean_box(0));
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; 
lean_dec_ref(v_h_321_);
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
lean_dec_ref_known(v___x_323_, 1);
return v_a_324_;
}
else
{
lean_object* v_a_325_; lean_object* v___x_326_; 
v_a_325_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_325_);
lean_dec_ref_known(v___x_323_, 1);
v___x_326_ = lean_apply_2(v_h_321_, v_a_325_, lean_box(0));
return v___x_326_;
}
}
}
LEAN_EXPORT lean_object* l_EIO_catchExceptions___redArg___boxed(lean_object* v_act_327_, lean_object* v_h_328_, lean_object* v_s_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_EIO_catchExceptions___redArg(v_act_327_, v_h_328_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_EIO_catchExceptions(lean_object* v_00_u03b5_331_, lean_object* v_00_u03b1_332_, lean_object* v_act_333_, lean_object* v_h_334_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = lean_apply_1(v_act_333_, lean_box(0));
if (lean_ptr_tag(v___x_336_) == 0)
{
lean_object* v_a_337_; 
lean_dec_ref(v_h_334_);
v_a_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_a_337_);
lean_dec_ref_known(v___x_336_, 1);
return v_a_337_;
}
else
{
lean_object* v_a_338_; lean_object* v___x_339_; 
v_a_338_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_a_338_);
lean_dec_ref_known(v___x_336_, 1);
v___x_339_ = lean_apply_2(v_h_334_, v_a_338_, lean_box(0));
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l_EIO_catchExceptions___boxed(lean_object* v_00_u03b5_340_, lean_object* v_00_u03b1_341_, lean_object* v_act_342_, lean_object* v_h_343_, lean_object* v_s_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_EIO_catchExceptions(v_00_u03b5_340_, v_00_u03b1_341_, v_act_342_, v_h_343_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__1___redArg(lean_object* v_f_346_, lean_object* v_x_347_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = lean_apply_1(v_x_347_, lean_box(0));
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v___x_351_; uint8_t v_tag_352_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_349_, 1);
v___x_351_ = lean_apply_1(v_f_346_, v_a_350_);
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
else
{
lean_object* v_a_353_; uint8_t v_tag_354_; 
lean_dec(v_f_346_);
v_a_353_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_353_);
lean_dec_ref_known(v___x_349_, 1);
v_tag_354_ = 1;
struct lean_results_1 _res = {v_a_353_, v_tag_354_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__1___redArg___boxed(lean_object* v_f_355_, lean_object* v_x_356_, lean_object* v_a_357_){
_start:
{
lean_object* v_res_358_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__1___redArg(v_f_355_, v_x_356_);
v_res_358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_358_, 0, _res.v0);
}
return v_res_358_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__1(lean_object* v_00_u03b5_359_, lean_object* v_00_u03b1_360_, lean_object* v_00_u03b2_361_, lean_object* v_f_362_, lean_object* v_x_363_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_apply_1(v_x_363_, lean_box(0));
if (lean_ptr_tag(v___x_365_) == 0)
{
lean_object* v_a_366_; lean_object* v___x_367_; uint8_t v_tag_368_; 
v_a_366_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_a_366_);
lean_dec_ref_known(v___x_365_, 1);
v___x_367_ = lean_apply_1(v_f_362_, v_a_366_);
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
else
{
lean_object* v_a_369_; uint8_t v_tag_370_; 
lean_dec(v_f_362_);
v_a_369_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_a_369_);
lean_dec_ref_known(v___x_365_, 1);
v_tag_370_ = 1;
struct lean_results_1 _res = {v_a_369_, v_tag_370_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__1___boxed(lean_object* v_00_u03b5_371_, lean_object* v_00_u03b1_372_, lean_object* v_00_u03b2_373_, lean_object* v_f_374_, lean_object* v_x_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__1(v_00_u03b5_371_, v_00_u03b1_372_, v_00_u03b2_373_, v_f_374_, v_x_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
return v_res_377_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__3___redArg(lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = lean_apply_1(v_a_379_, lean_box(0));
if (lean_ptr_tag(v___x_381_) == 0)
{
uint8_t v_tag_382_; 
lean_dec_ref_known(v___x_381_, 1);
v_tag_382_ = 0;
struct lean_results_1 _res = {v_a_378_, v_tag_382_};
return _res;
}
else
{
lean_object* v_a_383_; uint8_t v_tag_384_; 
lean_dec(v_a_378_);
v_a_383_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_a_383_);
lean_dec_ref_known(v___x_381_, 1);
v_tag_384_ = 1;
struct lean_results_1 _res = {v_a_383_, v_tag_384_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__3___redArg___boxed(lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__3___redArg(v_a_385_, v_a_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__3(lean_object* v_00_u03b5_389_, lean_object* v_00_u03b1_390_, lean_object* v_00_u03b2_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = lean_apply_1(v_a_393_, lean_box(0));
if (lean_ptr_tag(v___x_395_) == 0)
{
uint8_t v_tag_396_; 
lean_dec_ref_known(v___x_395_, 1);
v_tag_396_ = 0;
struct lean_results_1 _res = {v_a_392_, v_tag_396_};
return _res;
}
else
{
lean_object* v_a_397_; uint8_t v_tag_398_; 
lean_dec(v_a_392_);
v_a_397_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_395_, 1);
v_tag_398_ = 1;
struct lean_results_1 _res = {v_a_397_, v_tag_398_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__3___boxed(lean_object* v_00_u03b5_399_, lean_object* v_00_u03b1_400_, lean_object* v_00_u03b2_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__3(v_00_u03b5_399_, v_00_u03b1_400_, v_00_u03b2_401_, v_a_402_, v_a_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__5___redArg(lean_object* v_a_406_){
_start:
{
uint8_t v_tag_408_; 
v_tag_408_ = 0;
struct lean_results_1 _res = {v_a_406_, v_tag_408_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__5___redArg___boxed(lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__5___redArg(v_a_409_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
return v_res_411_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__5(lean_object* v_00_u03b5_412_, lean_object* v_00_u03b1_413_, lean_object* v_a_414_){
_start:
{
uint8_t v_tag_416_; 
v_tag_416_ = 0;
struct lean_results_1 _res = {v_a_414_, v_tag_416_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__5___boxed(lean_object* v_00_u03b5_417_, lean_object* v_00_u03b1_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__5(v_00_u03b5_417_, v_00_u03b1_418_, v_a_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__7___redArg(lean_object* v_f_422_, lean_object* v_x_423_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = lean_apply_1(v_f_422_, lean_box(0));
if (lean_ptr_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_425_, 1);
v___x_427_ = lean_box(0);
v___x_428_ = lean_apply_2(v_x_423_, v___x_427_, lean_box(0));
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v___x_430_; uint8_t v_tag_431_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_429_);
lean_dec_ref_known(v___x_428_, 1);
v___x_430_ = lean_apply_1(v_a_426_, v_a_429_);
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
else
{
lean_object* v_a_432_; uint8_t v_tag_433_; 
lean_dec(v_a_426_);
v_a_432_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_428_, 1);
v_tag_433_ = 1;
struct lean_results_1 _res = {v_a_432_, v_tag_433_};
return _res;
}
}
else
{
lean_object* v_a_434_; uint8_t v_tag_435_; 
lean_dec_ref(v_x_423_);
v_a_434_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_425_, 1);
v_tag_435_ = 1;
struct lean_results_1 _res = {v_a_434_, v_tag_435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__7___redArg___boxed(lean_object* v_f_436_, lean_object* v_x_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__7___redArg(v_f_436_, v_x_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__7(lean_object* v_00_u03b5_440_, lean_object* v_00_u03b1_441_, lean_object* v_00_u03b2_442_, lean_object* v_f_443_, lean_object* v_x_444_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = lean_apply_1(v_f_443_, lean_box(0));
if (lean_ptr_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v_a_447_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_446_, 1);
v___x_448_ = lean_box(0);
v___x_449_ = lean_apply_2(v_x_444_, v___x_448_, lean_box(0));
if (lean_ptr_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v___x_451_; uint8_t v_tag_452_; 
v_a_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_449_, 1);
v___x_451_ = lean_apply_1(v_a_447_, v_a_450_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
else
{
lean_object* v_a_453_; uint8_t v_tag_454_; 
lean_dec(v_a_447_);
v_a_453_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_449_, 1);
v_tag_454_ = 1;
struct lean_results_1 _res = {v_a_453_, v_tag_454_};
return _res;
}
}
else
{
lean_object* v_a_455_; uint8_t v_tag_456_; 
lean_dec_ref(v_x_444_);
v_a_455_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_a_455_);
lean_dec_ref_known(v___x_446_, 1);
v_tag_456_ = 1;
struct lean_results_1 _res = {v_a_455_, v_tag_456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__7___boxed(lean_object* v_00_u03b5_457_, lean_object* v_00_u03b1_458_, lean_object* v_00_u03b2_459_, lean_object* v_f_460_, lean_object* v_x_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__7(v_00_u03b5_457_, v_00_u03b1_458_, v_00_u03b2_459_, v_f_460_, v_x_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
return v_res_463_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__9___redArg(lean_object* v_x_464_, lean_object* v_y_465_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_apply_1(v_x_464_, lean_box(0));
if (lean_ptr_tag(v___x_467_) == 0)
{
lean_object* v_a_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v_a_468_ = lean_ctor_get(v___x_467_, 0);
lean_inc(v_a_468_);
lean_dec_ref_known(v___x_467_, 1);
v___x_469_ = lean_box(0);
v___x_470_ = lean_apply_2(v_y_465_, v___x_469_, lean_box(0));
if (lean_ptr_tag(v___x_470_) == 0)
{
uint8_t v_tag_471_; 
lean_dec_ref_known(v___x_470_, 1);
v_tag_471_ = 0;
struct lean_results_1 _res = {v_a_468_, v_tag_471_};
return _res;
}
else
{
lean_object* v_a_472_; uint8_t v_tag_473_; 
lean_dec(v_a_468_);
v_a_472_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_a_472_);
lean_dec_ref_known(v___x_470_, 1);
v_tag_473_ = 1;
struct lean_results_1 _res = {v_a_472_, v_tag_473_};
return _res;
}
}
else
{
lean_dec_ref(v_y_465_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_467_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_467_);
lean_dec_ref(v___x_467_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__9___redArg___boxed(lean_object* v_x_474_, lean_object* v_y_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__9___redArg(v_x_474_, v_y_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__9(lean_object* v_00_u03b5_478_, lean_object* v_00_u03b1_479_, lean_object* v_00_u03b2_480_, lean_object* v_x_481_, lean_object* v_y_482_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = lean_apply_1(v_x_481_, lean_box(0));
if (lean_ptr_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_a_485_);
lean_dec_ref_known(v___x_484_, 1);
v___x_486_ = lean_box(0);
v___x_487_ = lean_apply_2(v_y_482_, v___x_486_, lean_box(0));
if (lean_ptr_tag(v___x_487_) == 0)
{
uint8_t v_tag_488_; 
lean_dec_ref_known(v___x_487_, 1);
v_tag_488_ = 0;
struct lean_results_1 _res = {v_a_485_, v_tag_488_};
return _res;
}
else
{
lean_object* v_a_489_; uint8_t v_tag_490_; 
lean_dec(v_a_485_);
v_a_489_ = lean_ctor_get(v___x_487_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_487_, 1);
v_tag_490_ = 1;
struct lean_results_1 _res = {v_a_489_, v_tag_490_};
return _res;
}
}
else
{
lean_dec_ref(v_y_482_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_484_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_484_);
lean_dec_ref(v___x_484_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__9___boxed(lean_object* v_00_u03b5_491_, lean_object* v_00_u03b1_492_, lean_object* v_00_u03b2_493_, lean_object* v_x_494_, lean_object* v_y_495_, lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__9(v_00_u03b5_491_, v_00_u03b1_492_, v_00_u03b2_493_, v_x_494_, v_y_495_);
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
return v_res_497_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__11___redArg(lean_object* v_x_498_, lean_object* v_y_499_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = lean_apply_1(v_x_498_, lean_box(0));
if (lean_ptr_tag(v___x_501_) == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; 
lean_dec_ref_known(v___x_501_, 1);
v___x_502_ = lean_box(0);
v___x_503_ = lean_apply_2(v_y_499_, v___x_502_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_503_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_503_);
lean_dec_ref(v___x_503_);
return _res;
}
else
{
lean_object* v_a_504_; uint8_t v_tag_505_; 
lean_dec_ref(v_y_499_);
v_a_504_ = lean_ctor_get(v___x_501_, 0);
lean_inc(v_a_504_);
lean_dec_ref_known(v___x_501_, 1);
v_tag_505_ = 1;
struct lean_results_1 _res = {v_a_504_, v_tag_505_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__11___redArg___boxed(lean_object* v_x_506_, lean_object* v_y_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__11___redArg(v_x_506_, v_y_507_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__11(lean_object* v_00_u03b5_510_, lean_object* v_00_u03b1_511_, lean_object* v_00_u03b2_512_, lean_object* v_x_513_, lean_object* v_y_514_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = lean_apply_1(v_x_513_, lean_box(0));
if (lean_ptr_tag(v___x_516_) == 0)
{
lean_object* v___x_517_; lean_object* v___x_518_; 
lean_dec_ref_known(v___x_516_, 1);
v___x_517_ = lean_box(0);
v___x_518_ = lean_apply_2(v_y_514_, v___x_517_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_518_);
lean_dec_ref(v___x_518_);
return _res;
}
else
{
lean_object* v_a_519_; uint8_t v_tag_520_; 
lean_dec_ref(v_y_514_);
v_a_519_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_a_519_);
lean_dec_ref_known(v___x_516_, 1);
v_tag_520_ = 1;
struct lean_results_1 _res = {v_a_519_, v_tag_520_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__11___boxed(lean_object* v_00_u03b5_521_, lean_object* v_00_u03b1_522_, lean_object* v_00_u03b2_523_, lean_object* v_x_524_, lean_object* v_y_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__11(v_00_u03b5_521_, v_00_u03b1_522_, v_00_u03b2_523_, v_x_524_, v_y_525_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
return v_res_527_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__13___redArg(lean_object* v_x_528_, lean_object* v_f_529_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = lean_apply_1(v_x_528_, lean_box(0));
if (lean_ptr_tag(v___x_531_) == 0)
{
lean_object* v_a_532_; lean_object* v___x_533_; 
v_a_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_531_, 1);
v___x_533_ = lean_apply_2(v_f_529_, v_a_532_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_533_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_533_);
lean_dec_ref(v___x_533_);
return _res;
}
else
{
lean_object* v_a_534_; uint8_t v_tag_535_; 
lean_dec_ref(v_f_529_);
v_a_534_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v___x_531_, 1);
v_tag_535_ = 1;
struct lean_results_1 _res = {v_a_534_, v_tag_535_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__13___redArg___boxed(lean_object* v_x_536_, lean_object* v_f_537_, lean_object* v_a_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__13___redArg(v_x_536_, v_f_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadEIO___aux__13(lean_object* v_00_u03b5_540_, lean_object* v_00_u03b1_541_, lean_object* v_00_u03b2_542_, lean_object* v_x_543_, lean_object* v_f_544_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = lean_apply_1(v_x_543_, lean_box(0));
if (lean_ptr_tag(v___x_546_) == 0)
{
lean_object* v_a_547_; lean_object* v___x_548_; 
v_a_547_ = lean_ctor_get(v___x_546_, 0);
lean_inc(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
v___x_548_ = lean_apply_2(v_f_544_, v_a_547_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_548_);
lean_dec_ref(v___x_548_);
return _res;
}
else
{
lean_object* v_a_549_; uint8_t v_tag_550_; 
lean_dec_ref(v_f_544_);
v_a_549_ = lean_ctor_get(v___x_546_, 0);
lean_inc(v_a_549_);
lean_dec_ref_known(v___x_546_, 1);
v_tag_550_ = 1;
struct lean_results_1 _res = {v_a_549_, v_tag_550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___aux__13___boxed(lean_object* v_00_u03b5_551_, lean_object* v_00_u03b1_552_, lean_object* v_00_u03b2_553_, lean_object* v_x_554_, lean_object* v_f_555_, lean_object* v_a_556_){
_start:
{
lean_object* v_res_557_; 
{
struct lean_results_1 _res = l_instMonadEIO___aux__13(v_00_u03b5_551_, v_00_u03b1_552_, v_00_u03b2_553_, v_x_554_, v_f_555_);
v_res_557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_557_, 0, _res.v0);
}
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___redArg(){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = ((lean_object*)(l_instMonadEIO___redArg___closed__9));
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_instMonadEIO___redArg___boxed(lean_object* v___dummy_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_instMonadEIO___redArg();
return v_res_580_;
}
}
static lean_object* _init_l_instMonadEIO___closed__0(void){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_instMonadEIO___redArg();
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_instMonadEIO(lean_object* v_00_u03b5_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = lean_obj_once(&l_instMonadEIO___closed__0, &l_instMonadEIO___closed__0_once, _init_l_instMonadEIO___closed__0);
return v___x_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadFinallyEIO___aux__1___redArg(lean_object* v_x_584_, lean_object* v_f_585_){
_start:
{
lean_object* v_r_587_; 
v_r_587_ = lean_apply_1(v_x_584_, lean_box(0));
if (lean_ptr_tag(v_r_587_) == 0)
{
lean_object* v_a_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_601_; 
v_a_588_ = lean_ctor_get(v_r_587_, 0);
v_isSharedCheck_601_ = !lean_is_exclusive(v_r_587_);
if (v_isSharedCheck_601_ == 0)
{
v___x_590_ = v_r_587_;
v_isShared_591_ = v_isSharedCheck_601_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_a_588_);
lean_dec(v_r_587_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_601_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
lean_inc(v_a_588_);
if (v_isShared_591_ == 0)
{
lean_ctor_set_tag(v___x_590_, 1);
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_a_588_);
v___x_593_ = v_reuseFailAlloc_600_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_594_; 
v___x_594_ = lean_apply_2(v_f_585_, v___x_593_, lean_box(0));
if (lean_ptr_tag(v___x_594_) == 0)
{
lean_object* v_a_595_; lean_object* v___x_596_; uint8_t v_tag_597_; 
v_a_595_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_a_595_);
lean_dec_ref_known(v___x_594_, 1);
v___x_596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_596_, 0, v_a_588_);
lean_ctor_set(v___x_596_, 1, v_a_595_);
v_tag_597_ = 0;
struct lean_results_1 _res = {v___x_596_, v_tag_597_};
return _res;
}
else
{
lean_object* v_a_598_; uint8_t v_tag_599_; 
lean_dec(v_a_588_);
v_a_598_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_a_598_);
lean_dec_ref_known(v___x_594_, 1);
v_tag_599_ = 1;
struct lean_results_1 _res = {v_a_598_, v_tag_599_};
return _res;
}
}
}
}
else
{
lean_object* v_a_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v_a_602_ = lean_ctor_get(v_r_587_, 0);
lean_inc(v_a_602_);
lean_dec_ref_known(v_r_587_, 1);
v___x_603_ = lean_box(0);
v___x_604_ = lean_apply_2(v_f_585_, v___x_603_, lean_box(0));
if (lean_ptr_tag(v___x_604_) == 0)
{
uint8_t v_tag_605_; 
lean_dec_ref_known(v___x_604_, 1);
v_tag_605_ = 1;
struct lean_results_1 _res = {v_a_602_, v_tag_605_};
return _res;
}
else
{
lean_object* v_a_606_; uint8_t v_tag_607_; 
lean_dec(v_a_602_);
v_a_606_ = lean_ctor_get(v___x_604_, 0);
lean_inc(v_a_606_);
lean_dec_ref_known(v___x_604_, 1);
v_tag_607_ = 1;
struct lean_results_1 _res = {v_a_606_, v_tag_607_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___aux__1___redArg___boxed(lean_object* v_x_608_, lean_object* v_f_609_, lean_object* v_s_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l_instMonadFinallyEIO___aux__1___redArg(v_x_608_, v_f_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadFinallyEIO___aux__1(lean_object* v_00_u03b5_612_, lean_object* v_00_u03b1_613_, lean_object* v_00_u03b2_614_, lean_object* v_x_615_, lean_object* v_f_616_){
_start:
{
lean_object* v_r_618_; 
v_r_618_ = lean_apply_1(v_x_615_, lean_box(0));
if (lean_ptr_tag(v_r_618_) == 0)
{
lean_object* v_a_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_632_; 
v_a_619_ = lean_ctor_get(v_r_618_, 0);
v_isSharedCheck_632_ = !lean_is_exclusive(v_r_618_);
if (v_isSharedCheck_632_ == 0)
{
v___x_621_ = v_r_618_;
v_isShared_622_ = v_isSharedCheck_632_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_a_619_);
lean_dec(v_r_618_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_632_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v___x_624_; 
lean_inc(v_a_619_);
if (v_isShared_622_ == 0)
{
lean_ctor_set_tag(v___x_621_, 1);
v___x_624_ = v___x_621_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_a_619_);
v___x_624_ = v_reuseFailAlloc_631_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_625_; 
v___x_625_ = lean_apply_2(v_f_616_, v___x_624_, lean_box(0));
if (lean_ptr_tag(v___x_625_) == 0)
{
lean_object* v_a_626_; lean_object* v___x_627_; uint8_t v_tag_628_; 
v_a_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_a_626_);
lean_dec_ref_known(v___x_625_, 1);
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v_a_619_);
lean_ctor_set(v___x_627_, 1, v_a_626_);
v_tag_628_ = 0;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
else
{
lean_object* v_a_629_; uint8_t v_tag_630_; 
lean_dec(v_a_619_);
v_a_629_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_625_, 1);
v_tag_630_ = 1;
struct lean_results_1 _res = {v_a_629_, v_tag_630_};
return _res;
}
}
}
}
else
{
lean_object* v_a_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_a_633_ = lean_ctor_get(v_r_618_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v_r_618_, 1);
v___x_634_ = lean_box(0);
v___x_635_ = lean_apply_2(v_f_616_, v___x_634_, lean_box(0));
if (lean_ptr_tag(v___x_635_) == 0)
{
uint8_t v_tag_636_; 
lean_dec_ref_known(v___x_635_, 1);
v_tag_636_ = 1;
struct lean_results_1 _res = {v_a_633_, v_tag_636_};
return _res;
}
else
{
lean_object* v_a_637_; uint8_t v_tag_638_; 
lean_dec(v_a_633_);
v_a_637_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_637_);
lean_dec_ref_known(v___x_635_, 1);
v_tag_638_ = 1;
struct lean_results_1 _res = {v_a_637_, v_tag_638_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___aux__1___boxed(lean_object* v_00_u03b5_639_, lean_object* v_00_u03b1_640_, lean_object* v_00_u03b2_641_, lean_object* v_x_642_, lean_object* v_f_643_, lean_object* v_s_644_){
_start:
{
lean_object* v_res_645_; 
{
struct lean_results_1 _res = l_instMonadFinallyEIO___aux__1(v_00_u03b5_639_, v_00_u03b1_640_, v_00_u03b2_641_, v_x_642_, v_f_643_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___redArg(){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = ((lean_object*)(l_instMonadFinallyEIO___redArg___closed__0));
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyEIO___redArg___boxed(lean_object* v___dummy_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_instMonadFinallyEIO___redArg();
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_instMonadFinallyEIO(lean_object* v_00_u03b5_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = ((lean_object*)(l_instMonadFinallyEIO___redArg___closed__0));
return v___x_652_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadAttachEIO___aux__3___redArg(lean_object* v_x_653_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_apply_1(v_x_653_, lean_box(0));
if (lean_ptr_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; uint8_t v_tag_657_; 
v_a_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_655_, 1);
v_tag_657_ = 0;
struct lean_results_1 _res = {v_a_656_, v_tag_657_};
return _res;
}
else
{
lean_object* v_a_658_; uint8_t v_tag_659_; 
v_a_658_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_658_);
lean_dec_ref_known(v___x_655_, 1);
v_tag_659_ = 1;
struct lean_results_1 _res = {v_a_658_, v_tag_659_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadAttachEIO___aux__3___redArg___boxed(lean_object* v_x_660_, lean_object* v_s_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l_instMonadAttachEIO___aux__3___redArg(v_x_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadAttachEIO___aux__3(lean_object* v_00_u03b5_663_, lean_object* v_00_u03b1_664_, lean_object* v_x_665_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = lean_apply_1(v_x_665_, lean_box(0));
if (lean_ptr_tag(v___x_667_) == 0)
{
lean_object* v_a_668_; uint8_t v_tag_669_; 
v_a_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_668_);
lean_dec_ref_known(v___x_667_, 1);
v_tag_669_ = 0;
struct lean_results_1 _res = {v_a_668_, v_tag_669_};
return _res;
}
else
{
lean_object* v_a_670_; uint8_t v_tag_671_; 
v_a_670_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_670_);
lean_dec_ref_known(v___x_667_, 1);
v_tag_671_ = 1;
struct lean_results_1 _res = {v_a_670_, v_tag_671_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadAttachEIO___aux__3___boxed(lean_object* v_00_u03b5_672_, lean_object* v_00_u03b1_673_, lean_object* v_x_674_, lean_object* v_s_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_instMonadAttachEIO___aux__3(v_00_u03b5_672_, v_00_u03b1_673_, v_x_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachEIO___redArg(){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = ((lean_object*)(l_instMonadAttachEIO___redArg___closed__0));
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachEIO___redArg___boxed(lean_object* v___dummy_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_instMonadAttachEIO___redArg();
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachEIO(lean_object* v_00_u03b5_682_){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = ((lean_object*)(l_instMonadAttachEIO___redArg___closed__0));
return v___x_683_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__1___redArg(lean_object* v_e_684_){
_start:
{
uint8_t v_tag_686_; 
v_tag_686_ = 1;
struct lean_results_1 _res = {v_e_684_, v_tag_686_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__1___redArg___boxed(lean_object* v_e_687_, lean_object* v_a_688_){
_start:
{
lean_object* v_res_689_; 
{
struct lean_results_1 _res = l_instMonadExceptOfEIO___aux__1___redArg(v_e_687_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__1(lean_object* v_00_u03b5_690_, lean_object* v_00_u03b1_691_, lean_object* v_e_692_){
_start:
{
uint8_t v_tag_694_; 
v_tag_694_ = 1;
struct lean_results_1 _res = {v_e_692_, v_tag_694_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__1___boxed(lean_object* v_00_u03b5_695_, lean_object* v_00_u03b1_696_, lean_object* v_e_697_, lean_object* v_a_698_){
_start:
{
lean_object* v_res_699_; 
{
struct lean_results_1 _res = l_instMonadExceptOfEIO___aux__1(v_00_u03b5_695_, v_00_u03b1_696_, v_e_697_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__3___redArg(lean_object* v_x_700_, lean_object* v_handle_701_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = lean_apply_1(v_x_700_, lean_box(0));
if (lean_ptr_tag(v___x_703_) == 0)
{
lean_dec_ref(v_handle_701_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_703_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_703_);
lean_dec_ref(v___x_703_);
return _res;
}
else
{
lean_object* v_a_704_; lean_object* v___x_705_; 
v_a_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc(v_a_704_);
lean_dec_ref_known(v___x_703_, 1);
v___x_705_ = lean_apply_2(v_handle_701_, v_a_704_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_705_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_705_);
lean_dec_ref(v___x_705_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__3___redArg___boxed(lean_object* v_x_706_, lean_object* v_handle_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_instMonadExceptOfEIO___aux__3___redArg(v_x_706_, v_handle_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_instMonadExceptOfEIO___aux__3(lean_object* v_00_u03b5_710_, lean_object* v_00_u03b1_711_, lean_object* v_x_712_, lean_object* v_handle_713_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = lean_apply_1(v_x_712_, lean_box(0));
if (lean_ptr_tag(v___x_715_) == 0)
{
lean_dec_ref(v_handle_713_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_715_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_715_);
lean_dec_ref(v___x_715_);
return _res;
}
else
{
lean_object* v_a_716_; lean_object* v___x_717_; 
v_a_716_ = lean_ctor_get(v___x_715_, 0);
lean_inc(v_a_716_);
lean_dec_ref_known(v___x_715_, 1);
v___x_717_ = lean_apply_2(v_handle_713_, v_a_716_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_717_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_717_);
lean_dec_ref(v___x_717_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___aux__3___boxed(lean_object* v_00_u03b5_718_, lean_object* v_00_u03b1_719_, lean_object* v_x_720_, lean_object* v_handle_721_, lean_object* v_a_722_){
_start:
{
lean_object* v_res_723_; 
{
struct lean_results_1 _res = l_instMonadExceptOfEIO___aux__3(v_00_u03b5_718_, v_00_u03b1_719_, v_x_720_, v_handle_721_);
v_res_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_723_, 0, _res.v0);
}
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___redArg(){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = ((lean_object*)(l_instMonadExceptOfEIO___redArg___closed__2));
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO___redArg___boxed(lean_object* v___dummy_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_instMonadExceptOfEIO___redArg();
return v_res_732_;
}
}
static lean_object* _init_l_instMonadExceptOfEIO___closed__0(void){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_instMonadExceptOfEIO___redArg();
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfEIO(lean_object* v_00_u03b5_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = lean_obj_once(&l_instMonadExceptOfEIO___closed__0, &l_instMonadExceptOfEIO___closed__0_once, _init_l_instMonadExceptOfEIO___closed__0);
return v___x_735_;
}
}
static lean_object* _init_l_instOrElseEIO___redArg___closed__0(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = lean_obj_once(&l_instMonadExceptOfEIO___closed__0, &l_instMonadExceptOfEIO___closed__0_once, _init_l_instMonadExceptOfEIO___closed__0);
v___x_737_ = l_instMonadExceptOfMonadExceptOf___redArg(v___x_736_);
return v___x_737_;
}
}
static lean_object* _init_l_instOrElseEIO___redArg___closed__1(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = lean_obj_once(&l_instOrElseEIO___redArg___closed__0, &l_instOrElseEIO___redArg___closed__0_once, _init_l_instOrElseEIO___redArg___closed__0);
v___x_739_ = lean_alloc_closure((void*)(l_MonadExcept_orElse), 6, 4);
lean_closure_set(v___x_739_, 0, lean_box(0));
lean_closure_set(v___x_739_, 1, lean_box(0));
lean_closure_set(v___x_739_, 2, v___x_738_);
lean_closure_set(v___x_739_, 3, lean_box(0));
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_instOrElseEIO___redArg(){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = lean_obj_once(&l_instOrElseEIO___redArg___closed__1, &l_instOrElseEIO___redArg___closed__1_once, _init_l_instOrElseEIO___redArg___closed__1);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_instOrElseEIO___redArg___boxed(lean_object* v___dummy_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_instOrElseEIO___redArg();
return v_res_743_;
}
}
static lean_object* _init_l_instOrElseEIO___closed__0(void){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = l_instOrElseEIO___redArg();
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_instOrElseEIO(lean_object* v_00_u03b5_745_, lean_object* v_00_u03b1_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = lean_obj_once(&l_instOrElseEIO___closed__0, &l_instOrElseEIO___closed__0_once, _init_l_instOrElseEIO___closed__0);
return v___x_747_;
}
}
LEAN_EXPORT struct lean_results_1 l_instInhabitedEIO___aux__1___redArg(lean_object* v_inst_748_){
_start:
{
uint8_t v_tag_750_; 
v_tag_750_ = 1;
struct lean_results_1 _res = {v_inst_748_, v_tag_750_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instInhabitedEIO___aux__1___redArg___boxed(lean_object* v_inst_751_, lean_object* v_s_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l_instInhabitedEIO___aux__1___redArg(v_inst_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l_instInhabitedEIO___aux__1(lean_object* v_00_u03b5_754_, lean_object* v_00_u03b1_755_, lean_object* v_inst_756_){
_start:
{
uint8_t v_tag_758_; 
v_tag_758_ = 1;
struct lean_results_1 _res = {v_inst_756_, v_tag_758_};
return _res;
}
}
LEAN_EXPORT lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object* v_00_u03b5_759_, lean_object* v_00_u03b1_760_, lean_object* v_inst_761_, lean_object* v_s_762_){
_start:
{
lean_object* v_res_763_; 
{
struct lean_results_1 _res = l_instInhabitedEIO___aux__1(v_00_u03b5_759_, v_00_u03b1_760_, v_inst_761_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_instInhabitedEIO___redArg(lean_object* v_inst_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_765_, 0, lean_box(0));
lean_closure_set(v___x_765_, 1, lean_box(0));
lean_closure_set(v___x_765_, 2, v_inst_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_instInhabitedEIO(lean_object* v_00_u03b5_766_, lean_object* v_00_u03b1_767_, lean_object* v_inst_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_769_, 0, lean_box(0));
lean_closure_set(v___x_769_, 1, lean_box(0));
lean_closure_set(v___x_769_, 2, v_inst_768_);
return v___x_769_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_map___redArg(lean_object* v_f_770_, lean_object* v_x_771_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = lean_apply_1(v_x_771_, lean_box(0));
if (lean_ptr_tag(v___x_773_) == 0)
{
lean_object* v_a_774_; lean_object* v___x_775_; uint8_t v_tag_776_; 
v_a_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_a_774_);
lean_dec_ref_known(v___x_773_, 1);
v___x_775_ = lean_apply_1(v_f_770_, v_a_774_);
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_775_, v_tag_776_};
return _res;
}
else
{
lean_object* v_a_777_; uint8_t v_tag_778_; 
lean_dec(v_f_770_);
v_a_777_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_a_777_);
lean_dec_ref_known(v___x_773_, 1);
v_tag_778_ = 1;
struct lean_results_1 _res = {v_a_777_, v_tag_778_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_map___redArg___boxed(lean_object* v_f_779_, lean_object* v_x_780_, lean_object* v_a_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_EIO_map___redArg(v_f_779_, v_x_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
return v_res_782_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_map(lean_object* v_00_u03b1_783_, lean_object* v_00_u03b2_784_, lean_object* v_00_u03b5_785_, lean_object* v_f_786_, lean_object* v_x_787_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = lean_apply_1(v_x_787_, lean_box(0));
if (lean_ptr_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v___x_791_; uint8_t v_tag_792_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_790_);
lean_dec_ref_known(v___x_789_, 1);
v___x_791_ = lean_apply_1(v_f_786_, v_a_790_);
v_tag_792_ = 0;
struct lean_results_1 _res = {v___x_791_, v_tag_792_};
return _res;
}
else
{
lean_object* v_a_793_; uint8_t v_tag_794_; 
lean_dec(v_f_786_);
v_a_793_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_793_);
lean_dec_ref_known(v___x_789_, 1);
v_tag_794_ = 1;
struct lean_results_1 _res = {v_a_793_, v_tag_794_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_map___boxed(lean_object* v_00_u03b1_795_, lean_object* v_00_u03b2_796_, lean_object* v_00_u03b5_797_, lean_object* v_f_798_, lean_object* v_x_799_, lean_object* v_a_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_EIO_map(v_00_u03b1_795_, v_00_u03b2_796_, v_00_u03b5_797_, v_f_798_, v_x_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_throw___redArg(lean_object* v_e_802_){
_start:
{
uint8_t v_tag_804_; 
v_tag_804_ = 1;
struct lean_results_1 _res = {v_e_802_, v_tag_804_};
return _res;
}
}
LEAN_EXPORT lean_object* l_EIO_throw___redArg___boxed(lean_object* v_e_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_EIO_throw___redArg(v_e_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_throw(lean_object* v_00_u03b5_808_, lean_object* v_00_u03b1_809_, lean_object* v_e_810_){
_start:
{
uint8_t v_tag_812_; 
v_tag_812_ = 1;
struct lean_results_1 _res = {v_e_810_, v_tag_812_};
return _res;
}
}
LEAN_EXPORT lean_object* l_EIO_throw___boxed(lean_object* v_00_u03b5_813_, lean_object* v_00_u03b1_814_, lean_object* v_e_815_, lean_object* v_a_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l_EIO_throw(v_00_u03b5_813_, v_00_u03b1_814_, v_e_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_tryCatch___redArg(lean_object* v_x_818_, lean_object* v_handle_819_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = lean_apply_1(v_x_818_, lean_box(0));
if (lean_ptr_tag(v___x_821_) == 0)
{
lean_dec_ref(v_handle_819_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_821_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_821_);
lean_dec_ref(v___x_821_);
return _res;
}
else
{
lean_object* v_a_822_; lean_object* v___x_823_; 
v_a_822_ = lean_ctor_get(v___x_821_, 0);
lean_inc(v_a_822_);
lean_dec_ref_known(v___x_821_, 1);
v___x_823_ = lean_apply_2(v_handle_819_, v_a_822_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_823_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_823_);
lean_dec_ref(v___x_823_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_tryCatch___redArg___boxed(lean_object* v_x_824_, lean_object* v_handle_825_, lean_object* v_a_826_){
_start:
{
lean_object* v_res_827_; 
{
struct lean_results_1 _res = l_EIO_tryCatch___redArg(v_x_824_, v_handle_825_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_tryCatch(lean_object* v_00_u03b5_828_, lean_object* v_00_u03b1_829_, lean_object* v_x_830_, lean_object* v_handle_831_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = lean_apply_1(v_x_830_, lean_box(0));
if (lean_ptr_tag(v___x_833_) == 0)
{
lean_dec_ref(v_handle_831_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_833_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_833_);
lean_dec_ref(v___x_833_);
return _res;
}
else
{
lean_object* v_a_834_; lean_object* v___x_835_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_833_, 1);
v___x_835_ = lean_apply_2(v_handle_831_, v_a_834_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_835_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_835_);
lean_dec_ref(v___x_835_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_tryCatch___boxed(lean_object* v_00_u03b5_836_, lean_object* v_00_u03b1_837_, lean_object* v_x_838_, lean_object* v_handle_839_, lean_object* v_a_840_){
_start:
{
lean_object* v_res_841_; 
{
struct lean_results_1 _res = l_EIO_tryCatch(v_00_u03b5_836_, v_00_u03b1_837_, v_x_838_, v_handle_839_);
v_res_841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_841_, 0, _res.v0);
}
return v_res_841_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_ofExcept___redArg(lean_object* v_e_842_){
_start:
{
if (lean_ptr_tag(v_e_842_) == 0)
{
lean_object* v_a_844_; uint8_t v_tag_845_; 
v_a_844_ = lean_ctor_get(v_e_842_, 0);
v_tag_845_ = 1;
lean_inc(v_a_844_);
struct lean_results_1 _res = {v_a_844_, v_tag_845_};
return _res;
}
else
{
lean_object* v_a_846_; uint8_t v_tag_847_; 
v_a_846_ = lean_ctor_get(v_e_842_, 0);
v_tag_847_ = 0;
lean_inc(v_a_846_);
struct lean_results_1 _res = {v_a_846_, v_tag_847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_ofExcept___redArg___boxed(lean_object* v_e_848_, lean_object* v_a_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_EIO_ofExcept___redArg(v_e_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec_ref(v_e_848_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_ofExcept(lean_object* v_00_u03b5_851_, lean_object* v_00_u03b1_852_, lean_object* v_e_853_){
_start:
{
if (lean_ptr_tag(v_e_853_) == 0)
{
lean_object* v_a_855_; uint8_t v_tag_856_; 
v_a_855_ = lean_ctor_get(v_e_853_, 0);
v_tag_856_ = 1;
lean_inc(v_a_855_);
struct lean_results_1 _res = {v_a_855_, v_tag_856_};
return _res;
}
else
{
lean_object* v_a_857_; uint8_t v_tag_858_; 
v_a_857_ = lean_ctor_get(v_e_853_, 0);
v_tag_858_ = 0;
lean_inc(v_a_857_);
struct lean_results_1 _res = {v_a_857_, v_tag_858_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_ofExcept___boxed(lean_object* v_00_u03b5_859_, lean_object* v_00_u03b1_860_, lean_object* v_e_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l_EIO_ofExcept(v_00_u03b5_859_, v_00_u03b1_860_, v_e_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec_ref(v_e_861_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_adapt___redArg(lean_object* v_f_864_, lean_object* v_m_865_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = lean_apply_1(v_m_865_, lean_box(0));
if (lean_ptr_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; uint8_t v_tag_869_; 
lean_dec(v_f_864_);
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v_tag_869_ = 0;
struct lean_results_1 _res = {v_a_868_, v_tag_869_};
return _res;
}
else
{
lean_object* v_a_870_; lean_object* v___x_871_; uint8_t v_tag_872_; 
v_a_870_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_870_);
lean_dec_ref_known(v___x_867_, 1);
v___x_871_ = lean_apply_1(v_f_864_, v_a_870_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___x_871_, v_tag_872_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_adapt___redArg___boxed(lean_object* v_f_873_, lean_object* v_m_874_, lean_object* v_s_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_EIO_adapt___redArg(v_f_873_, v_m_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
return v_res_876_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_adapt(lean_object* v_00_u03b5_877_, lean_object* v_00_u03b5_x27_878_, lean_object* v_00_u03b1_879_, lean_object* v_f_880_, lean_object* v_m_881_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = lean_apply_1(v_m_881_, lean_box(0));
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; uint8_t v_tag_885_; 
lean_dec(v_f_880_);
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v_tag_885_ = 0;
struct lean_results_1 _res = {v_a_884_, v_tag_885_};
return _res;
}
else
{
lean_object* v_a_886_; lean_object* v___x_887_; uint8_t v_tag_888_; 
v_a_886_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_886_);
lean_dec_ref_known(v___x_883_, 1);
v___x_887_ = lean_apply_1(v_f_880_, v_a_886_);
v_tag_888_ = 1;
struct lean_results_1 _res = {v___x_887_, v_tag_888_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_adapt___boxed(lean_object* v_00_u03b5_889_, lean_object* v_00_u03b5_x27_890_, lean_object* v_00_u03b1_891_, lean_object* v_f_892_, lean_object* v_m_893_, lean_object* v_s_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l_EIO_adapt(v_00_u03b5_889_, v_00_u03b5_x27_890_, v_00_u03b1_891_, v_f_892_, v_m_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
return v_res_895_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_adaptExcept___redArg(lean_object* v_f_896_, lean_object* v_m_897_){
_start:
{
lean_object* v___x_899_; 
v___x_899_ = lean_apply_1(v_m_897_, lean_box(0));
if (lean_ptr_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; uint8_t v_tag_901_; 
lean_dec(v_f_896_);
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v_tag_901_ = 0;
struct lean_results_1 _res = {v_a_900_, v_tag_901_};
return _res;
}
else
{
lean_object* v_a_902_; lean_object* v___x_903_; uint8_t v_tag_904_; 
v_a_902_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_902_);
lean_dec_ref_known(v___x_899_, 1);
v___x_903_ = lean_apply_1(v_f_896_, v_a_902_);
v_tag_904_ = 1;
struct lean_results_1 _res = {v___x_903_, v_tag_904_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_adaptExcept___redArg___boxed(lean_object* v_f_905_, lean_object* v_m_906_, lean_object* v_a_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_EIO_adaptExcept___redArg(v_f_905_, v_m_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_adaptExcept(lean_object* v_00_u03b5_909_, lean_object* v_00_u03b5_x27_910_, lean_object* v_00_u03b1_911_, lean_object* v_f_912_, lean_object* v_m_913_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = lean_apply_1(v_m_913_, lean_box(0));
if (lean_ptr_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; uint8_t v_tag_917_; 
lean_dec(v_f_912_);
v_a_916_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_a_916_);
lean_dec_ref_known(v___x_915_, 1);
v_tag_917_ = 0;
struct lean_results_1 _res = {v_a_916_, v_tag_917_};
return _res;
}
else
{
lean_object* v_a_918_; lean_object* v___x_919_; uint8_t v_tag_920_; 
v_a_918_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v___x_915_, 1);
v___x_919_ = lean_apply_1(v_f_912_, v_a_918_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v___x_919_, v_tag_920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_adaptExcept___boxed(lean_object* v_00_u03b5_921_, lean_object* v_00_u03b5_x27_922_, lean_object* v_00_u03b1_923_, lean_object* v_f_924_, lean_object* v_m_925_, lean_object* v_a_926_){
_start:
{
lean_object* v_res_927_; 
{
struct lean_results_1 _res = l_EIO_adaptExcept(v_00_u03b5_921_, v_00_u03b5_x27_922_, v_00_u03b1_923_, v_f_924_, v_m_925_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
return v_res_927_;
}
}
LEAN_EXPORT struct lean_results_1 l_BaseIO_toIO___redArg(lean_object* v_act_928_){
_start:
{
lean_object* v___x_930_; uint8_t v_tag_931_; 
v___x_930_ = lean_apply_1(v_act_928_, lean_box(0));
v_tag_931_ = 0;
struct lean_results_1 _res = {v___x_930_, v_tag_931_};
return _res;
}
}
LEAN_EXPORT lean_object* l_BaseIO_toIO___redArg___boxed(lean_object* v_act_932_, lean_object* v_a_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l_BaseIO_toIO___redArg(v_act_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
return v_res_934_;
}
}
LEAN_EXPORT struct lean_results_1 l_BaseIO_toIO(lean_object* v_00_u03b1_935_, lean_object* v_act_936_){
_start:
{
lean_object* v___x_938_; uint8_t v_tag_939_; 
v___x_938_ = lean_apply_1(v_act_936_, lean_box(0));
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
}
LEAN_EXPORT lean_object* l_BaseIO_toIO___boxed(lean_object* v_00_u03b1_940_, lean_object* v_act_941_, lean_object* v_a_942_){
_start:
{
lean_object* v_res_943_; 
{
struct lean_results_1 _res = l_BaseIO_toIO(v_00_u03b1_940_, v_act_941_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_toIO___redArg(lean_object* v_f_944_, lean_object* v_act_945_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = lean_apply_1(v_act_945_, lean_box(0));
if (lean_ptr_tag(v___x_947_) == 0)
{
lean_object* v_a_948_; uint8_t v_tag_949_; 
lean_dec_ref(v_f_944_);
v_a_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_948_);
lean_dec_ref_known(v___x_947_, 1);
v_tag_949_ = 0;
struct lean_results_1 _res = {v_a_948_, v_tag_949_};
return _res;
}
else
{
lean_object* v_a_950_; lean_object* v___x_951_; uint8_t v_tag_952_; 
v_a_950_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_950_);
lean_dec_ref_known(v___x_947_, 1);
v___x_951_ = lean_apply_1(v_f_944_, v_a_950_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___x_951_, v_tag_952_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_toIO___redArg___boxed(lean_object* v_f_953_, lean_object* v_act_954_, lean_object* v_a_955_){
_start:
{
lean_object* v_res_956_; 
{
struct lean_results_1 _res = l_EIO_toIO___redArg(v_f_953_, v_act_954_);
v_res_956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_956_, 0, _res.v0);
}
return v_res_956_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_toIO(lean_object* v_00_u03b5_957_, lean_object* v_00_u03b1_958_, lean_object* v_f_959_, lean_object* v_act_960_){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = lean_apply_1(v_act_960_, lean_box(0));
if (lean_ptr_tag(v___x_962_) == 0)
{
lean_object* v_a_963_; uint8_t v_tag_964_; 
lean_dec_ref(v_f_959_);
v_a_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_a_963_);
lean_dec_ref_known(v___x_962_, 1);
v_tag_964_ = 0;
struct lean_results_1 _res = {v_a_963_, v_tag_964_};
return _res;
}
else
{
lean_object* v_a_965_; lean_object* v___x_966_; uint8_t v_tag_967_; 
v_a_965_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_a_965_);
lean_dec_ref_known(v___x_962_, 1);
v___x_966_ = lean_apply_1(v_f_959_, v_a_965_);
v_tag_967_ = 1;
struct lean_results_1 _res = {v___x_966_, v_tag_967_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_EIO_toIO___boxed(lean_object* v_00_u03b5_968_, lean_object* v_00_u03b1_969_, lean_object* v_f_970_, lean_object* v_act_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
{
struct lean_results_1 _res = l_EIO_toIO(v_00_u03b5_968_, v_00_u03b1_969_, v_f_970_, v_act_971_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
return v_res_973_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_toIO_x27___redArg(lean_object* v_act_974_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = lean_apply_1(v_act_974_, lean_box(0));
if (lean_ptr_tag(v___x_976_) == 0)
{
lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_985_; 
v_a_977_ = lean_ctor_get(v___x_976_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_976_);
if (v_isSharedCheck_985_ == 0)
{
v___x_979_ = v___x_976_;
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_dec(v___x_976_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
if (v_isShared_980_ == 0)
{
lean_ctor_set_tag(v___x_979_, 1);
v___x_982_ = v___x_979_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_977_);
v___x_982_ = v_reuseFailAlloc_984_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
uint8_t v_tag_983_; 
v_tag_983_ = 0;
struct lean_results_1 _res = {v___x_982_, v_tag_983_};
return _res;
}
}
}
else
{
lean_object* v_a_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_994_; 
v_a_986_ = lean_ctor_get(v___x_976_, 0);
v_isSharedCheck_994_ = !lean_is_exclusive(v___x_976_);
if (v_isSharedCheck_994_ == 0)
{
v___x_988_ = v___x_976_;
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_a_986_);
lean_dec(v___x_976_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_991_; 
if (v_isShared_989_ == 0)
{
lean_ctor_set_tag(v___x_988_, 0);
v___x_991_ = v___x_988_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_a_986_);
v___x_991_ = v_reuseFailAlloc_993_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
uint8_t v_tag_992_; 
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_toIO_x27___redArg___boxed(lean_object* v_act_995_, lean_object* v_a_996_){
_start:
{
lean_object* v_res_997_; 
{
struct lean_results_1 _res = l_EIO_toIO_x27___redArg(v_act_995_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_toIO_x27(lean_object* v_00_u03b5_998_, lean_object* v_00_u03b1_999_, lean_object* v_act_1000_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = lean_apply_1(v_act_1000_, lean_box(0));
if (lean_ptr_tag(v___x_1002_) == 0)
{
lean_object* v_a_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1011_; 
v_a_1003_ = lean_ctor_get(v___x_1002_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1005_ = v___x_1002_;
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_a_1003_);
lean_dec(v___x_1002_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1008_; 
if (v_isShared_1006_ == 0)
{
lean_ctor_set_tag(v___x_1005_, 1);
v___x_1008_ = v___x_1005_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_1003_);
v___x_1008_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 0;
struct lean_results_1 _res = {v___x_1008_, v_tag_1009_};
return _res;
}
}
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1020_; 
v_a_1012_ = lean_ctor_get(v___x_1002_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1014_ = v___x_1002_;
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1002_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
lean_ctor_set_tag(v___x_1014_, 0);
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_a_1012_);
v___x_1017_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
uint8_t v_tag_1018_; 
v_tag_1018_ = 0;
struct lean_results_1 _res = {v___x_1017_, v_tag_1018_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_toIO_x27___boxed(lean_object* v_00_u03b5_1021_, lean_object* v_00_u03b1_1022_, lean_object* v_act_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l_EIO_toIO_x27(v_00_u03b5_1021_, v_00_u03b1_1022_, v_act_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
return v_res_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_toEIO___redArg(lean_object* v_f_1026_, lean_object* v_act_1027_){
_start:
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_apply_1(v_act_1027_, lean_box(0));
if (lean_ptr_tag(v___x_1029_) == 0)
{
lean_object* v_a_1030_; uint8_t v_tag_1031_; 
lean_dec(v_f_1026_);
v_a_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v___x_1029_, 1);
v_tag_1031_ = 0;
struct lean_results_1 _res = {v_a_1030_, v_tag_1031_};
return _res;
}
else
{
lean_object* v_a_1032_; lean_object* v___x_1033_; uint8_t v_tag_1034_; 
v_a_1032_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_a_1032_);
lean_dec_ref_known(v___x_1029_, 1);
v___x_1033_ = lean_apply_1(v_f_1026_, v_a_1032_);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_toEIO___redArg___boxed(lean_object* v_f_1035_, lean_object* v_act_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_IO_toEIO___redArg(v_f_1035_, v_act_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_toEIO(lean_object* v_00_u03b5_1039_, lean_object* v_00_u03b1_1040_, lean_object* v_f_1041_, lean_object* v_act_1042_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_apply_1(v_act_1042_, lean_box(0));
if (lean_ptr_tag(v___x_1044_) == 0)
{
lean_object* v_a_1045_; uint8_t v_tag_1046_; 
lean_dec(v_f_1041_);
v_a_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_a_1045_);
lean_dec_ref_known(v___x_1044_, 1);
v_tag_1046_ = 0;
struct lean_results_1 _res = {v_a_1045_, v_tag_1046_};
return _res;
}
else
{
lean_object* v_a_1047_; lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v_a_1047_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1044_, 1);
v___x_1048_ = lean_apply_1(v_f_1041_, v_a_1047_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_toEIO___boxed(lean_object* v_00_u03b5_1050_, lean_object* v_00_u03b1_1051_, lean_object* v_f_1052_, lean_object* v_act_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v_res_1055_; 
{
struct lean_results_1 _res = l_IO_toEIO(v_00_u03b5_1050_, v_00_u03b1_1051_, v_f_1052_, v_act_1053_);
v_res_1055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1055_, 0, _res.v0);
}
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_unsafeBaseIO___redArg(lean_object* v_fn_1056_){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_box(0);
v___x_1058_ = lean_apply_1(v_fn_1056_, v___x_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_unsafeBaseIO(lean_object* v_00_u03b1_1059_, lean_object* v_fn_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_unsafeBaseIO___redArg(v_fn_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_unsafeEIO___redArg(lean_object* v_fn_1062_){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1063_, 0, lean_box(0));
lean_closure_set(v___x_1063_, 1, lean_box(0));
lean_closure_set(v___x_1063_, 2, v_fn_1062_);
v___x_1064_ = l_unsafeBaseIO___redArg(v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_unsafeEIO(lean_object* v_00_u03b5_1065_, lean_object* v_00_u03b1_1066_, lean_object* v_fn_1067_){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1068_, 0, lean_box(0));
lean_closure_set(v___x_1068_, 1, lean_box(0));
lean_closure_set(v___x_1068_, 2, v_fn_1067_);
v___x_1069_ = l_unsafeBaseIO___redArg(v___x_1068_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1069_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1069_);
lean_dec_ref(v___x_1069_);
return _res;
}
}
LEAN_EXPORT lean_object* l_unsafeEIO___boxed(lean_object* v_00_u03b5_1070_, lean_object* v_00_u03b1_1071_, lean_object* v_fn_1072_){
_start:
{
lean_object* v_res_1073_; 
{
struct lean_results_1 _res = l_unsafeEIO(v_00_u03b5_1070_, v_00_u03b1_1071_, v_fn_1072_);
v_res_1073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1073_, 0, _res.v0);
}
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l_unsafeIO___redArg(lean_object* v_fn_1074_){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1075_, 0, lean_box(0));
lean_closure_set(v___x_1075_, 1, lean_box(0));
lean_closure_set(v___x_1075_, 2, v_fn_1074_);
v___x_1076_ = l_unsafeBaseIO___redArg(v___x_1075_);
return v___x_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_unsafeIO(lean_object* v_00_u03b1_1077_, lean_object* v_fn_1078_){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1079_, 0, lean_box(0));
lean_closure_set(v___x_1079_, 1, lean_box(0));
lean_closure_set(v___x_1079_, 2, v_fn_1078_);
v___x_1080_ = l_unsafeBaseIO___redArg(v___x_1079_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1080_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1080_);
lean_dec_ref(v___x_1080_);
return _res;
}
}
LEAN_EXPORT lean_object* l_unsafeIO___boxed(lean_object* v_00_u03b1_1081_, lean_object* v_fn_1082_){
_start:
{
lean_object* v_res_1083_; 
{
struct lean_results_1 _res = l_unsafeIO(v_00_u03b1_1081_, v_fn_1082_);
v_res_1083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1083_, 0, _res.v0);
}
return v_res_1083_;
}
}
LEAN_EXPORT lean_object* l_timeit___boxed(lean_object* v_00_u03b1_1088_, lean_object* v_msg_1089_, lean_object* v_fn_1090_, lean_object* v_a_00___x40___internal___hyg_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = lean_io_timeit(v_msg_1089_, v_fn_1090_);
lean_dec_ref(v_msg_1089_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l_allocprof___boxed(lean_object* v_00_u03b1_1097_, lean_object* v_msg_1098_, lean_object* v_fn_1099_, lean_object* v_a_00___x40___internal___hyg_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = lean_io_allocprof(v_msg_1098_, v_fn_1099_);
lean_dec_ref(v_msg_1098_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_IO_initializing___boxed(lean_object* v_a_00___x40___internal___hyg_1103_){
_start:
{
uint8_t v_res_1104_; lean_object* v_r_1105_; 
v_res_1104_ = lean_io_initializing();
v_r_1105_ = lean_box(v_res_1104_);
return v_r_1105_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_asTask___boxed(lean_object* v_00_u03b1_1110_, lean_object* v_act_1111_, lean_object* v_prio_1112_, lean_object* v_a_00___x40___internal___hyg_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = lean_io_as_task(v_act_1111_, v_prio_1112_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_mapTask___boxed(lean_object* v_00_u03b1_1122_, lean_object* v_00_u03b2_1123_, lean_object* v_f_1124_, lean_object* v_t_1125_, lean_object* v_prio_1126_, lean_object* v_sync_1127_, lean_object* v_a_00___x40___internal___hyg_1128_){
_start:
{
uint8_t v_sync_boxed_1129_; lean_object* v_res_1130_; 
v_sync_boxed_1129_ = lean_unbox(v_sync_1127_);
v_res_1130_ = lean_io_map_task(v_f_1124_, v_t_1125_, v_prio_1126_, v_sync_boxed_1129_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_bindTask___boxed(lean_object* v_00_u03b1_1138_, lean_object* v_00_u03b2_1139_, lean_object* v_t_1140_, lean_object* v_f_1141_, lean_object* v_prio_1142_, lean_object* v_sync_1143_, lean_object* v_a_00___x40___internal___hyg_1144_){
_start:
{
uint8_t v_sync_boxed_1145_; lean_object* v_res_1146_; 
v_sync_boxed_1145_ = lean_unbox(v_sync_1143_);
v_res_1146_ = lean_io_bind_task(v_t_1140_, v_f_1141_, v_prio_1142_, v_sync_boxed_1145_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_chainTask___redArg(lean_object* v_t_1147_, lean_object* v_f_1148_, lean_object* v_prio_1149_, uint8_t v_sync_1150_){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = lean_box(0);
v___x_1153_ = lean_io_map_task(v_f_1148_, v_t_1147_, v_prio_1149_, v_sync_1150_);
lean_dec_ref(v___x_1153_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_chainTask___redArg___boxed(lean_object* v_t_1154_, lean_object* v_f_1155_, lean_object* v_prio_1156_, lean_object* v_sync_1157_, lean_object* v_a_1158_){
_start:
{
uint8_t v_sync_boxed_1159_; lean_object* v_res_1160_; 
v_sync_boxed_1159_ = lean_unbox(v_sync_1157_);
v_res_1160_ = l_BaseIO_chainTask___redArg(v_t_1154_, v_f_1155_, v_prio_1156_, v_sync_boxed_1159_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_chainTask(lean_object* v_00_u03b1_1161_, lean_object* v_t_1162_, lean_object* v_f_1163_, lean_object* v_prio_1164_, uint8_t v_sync_1165_){
_start:
{
lean_object* v___x_1167_; 
v___x_1167_ = l_BaseIO_chainTask___redArg(v_t_1162_, v_f_1163_, v_prio_1164_, v_sync_1165_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_chainTask___boxed(lean_object* v_00_u03b1_1168_, lean_object* v_t_1169_, lean_object* v_f_1170_, lean_object* v_prio_1171_, lean_object* v_sync_1172_, lean_object* v_a_1173_){
_start:
{
uint8_t v_sync_boxed_1174_; lean_object* v_res_1175_; 
v_sync_boxed_1174_ = lean_unbox(v_sync_1172_);
v_res_1175_ = l_BaseIO_chainTask(v_00_u03b1_1168_, v_t_1169_, v_f_1170_, v_prio_1171_, v_sync_boxed_1174_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0(lean_object* v_x_1176_, lean_object* v_f_1177_, lean_object* v_a_1178_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1180_, 0, v_a_1178_);
lean_ctor_set(v___x_1180_, 1, v_x_1176_);
v___x_1181_ = l_List_reverse___redArg(v___x_1180_);
v___x_1182_ = lean_apply_2(v_f_1177_, v___x_1181_, lean_box(0));
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0___boxed(lean_object* v_x_1183_, lean_object* v_f_1184_, lean_object* v_a_1185_, lean_object* v___y_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0(v_x_1183_, v_f_1184_, v_a_1185_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1___boxed(lean_object* v_x_1188_, lean_object* v_f_1189_, lean_object* v_prio_1190_, lean_object* v_sync_1191_, lean_object* v_tail_1192_, lean_object* v_a_1193_, lean_object* v___y_1194_){
_start:
{
uint8_t v_sync_boxed_1195_; lean_object* v_res_1196_; 
v_sync_boxed_1195_ = lean_unbox(v_sync_1191_);
v_res_1196_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1(v_x_1188_, v_f_1189_, v_prio_1190_, v_sync_boxed_1195_, v_tail_1192_, v_a_1193_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(lean_object* v_f_1197_, lean_object* v_prio_1198_, uint8_t v_sync_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_){
_start:
{
if (!lean_is_scalar(v_x_1200_))
{
lean_object* v_tail_1209_; 
v_tail_1209_ = lean_ctor_get(v_x_1200_, 1);
if (!lean_is_scalar(v_tail_1209_))
{
lean_object* v_head_1213_; lean_object* v___x_1214_; lean_object* v___f_1215_; lean_object* v___x_1216_; 
lean_inc_ref(v_tail_1209_);
v_head_1213_ = lean_ctor_get(v_x_1200_, 0);
lean_inc(v_head_1213_);
lean_dec_ref_known(v_x_1200_, 2);
v___x_1214_ = lean_box(v_sync_1199_);
lean_inc(v_prio_1198_);
v___f_1215_ = lean_alloc_closure((void*)(l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1___boxed), 7, 5);
lean_closure_set(v___f_1215_, 0, v_x_1201_);
lean_closure_set(v___f_1215_, 1, v_f_1197_);
lean_closure_set(v___f_1215_, 2, v_prio_1198_);
lean_closure_set(v___f_1215_, 3, v___x_1214_);
lean_closure_set(v___f_1215_, 4, v_tail_1209_);
v___x_1216_ = lean_io_bind_task(v_head_1213_, v___f_1215_, v_prio_1198_, v_sync_1199_);
return v___x_1216_;
}
else
{
lean_object* v_head_1210_; lean_object* v___f_1211_; lean_object* v___x_1212_; 
v_head_1210_ = lean_ctor_get(v_x_1200_, 0);
lean_inc(v_head_1210_);
lean_dec_ref_known(v_x_1200_, 2);
v___f_1211_ = lean_alloc_closure((void*)(l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1211_, 0, v_x_1201_);
lean_closure_set(v___f_1211_, 1, v_f_1197_);
v___x_1212_ = lean_io_map_task(v___f_1211_, v_head_1210_, v_prio_1198_, v_sync_1199_);
return v___x_1212_;
}
}
else
{
if (v_sync_1199_ == 0)
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1203_ = l_List_reverse___redArg(v_x_1201_);
v___x_1204_ = lean_apply_1(v_f_1197_, v___x_1203_);
v___x_1205_ = lean_io_as_task(v___x_1204_, v_prio_1198_);
return v___x_1205_;
}
else
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
lean_dec(v_prio_1198_);
v___x_1206_ = l_List_reverse___redArg(v_x_1201_);
v___x_1207_ = lean_apply_2(v_f_1197_, v___x_1206_, lean_box(0));
v___x_1208_ = lean_task_pure(v___x_1207_);
return v___x_1208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___lam__1(lean_object* v_x_1217_, lean_object* v_f_1218_, lean_object* v_prio_1219_, uint8_t v_sync_1220_, lean_object* v_tail_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1224_, 0, v_a_1222_);
lean_ctor_set(v___x_1224_, 1, v_x_1217_);
v___x_1225_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(v_f_1218_, v_prio_1219_, v_sync_1220_, v_tail_1221_, v___x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg___boxed(lean_object* v_f_1226_, lean_object* v_prio_1227_, lean_object* v_sync_1228_, lean_object* v_x_1229_, lean_object* v_x_1230_, lean_object* v_a_1231_){
_start:
{
uint8_t v_sync_boxed_1232_; lean_object* v_res_1233_; 
v_sync_boxed_1232_ = lean_unbox(v_sync_1228_);
v_res_1233_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(v_f_1226_, v_prio_1227_, v_sync_boxed_1232_, v_x_1229_, v_x_1230_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go(lean_object* v_00_u03b1_1234_, lean_object* v_00_u03b2_1235_, lean_object* v_f_1236_, lean_object* v_prio_1237_, uint8_t v_sync_1238_, lean_object* v_x_1239_, lean_object* v_x_1240_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(v_f_1236_, v_prio_1237_, v_sync_1238_, v_x_1239_, v_x_1240_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__BaseIO_mapTasks_go___boxed(lean_object* v_00_u03b1_1243_, lean_object* v_00_u03b2_1244_, lean_object* v_f_1245_, lean_object* v_prio_1246_, lean_object* v_sync_1247_, lean_object* v_x_1248_, lean_object* v_x_1249_, lean_object* v_a_1250_){
_start:
{
uint8_t v_sync_boxed_1251_; lean_object* v_res_1252_; 
v_sync_boxed_1251_ = lean_unbox(v_sync_1247_);
v_res_1252_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go(v_00_u03b1_1243_, v_00_u03b2_1244_, v_f_1245_, v_prio_1246_, v_sync_boxed_1251_, v_x_1248_, v_x_1249_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___redArg(lean_object* v_f_1253_, lean_object* v_tasks_1254_, lean_object* v_prio_1255_, uint8_t v_sync_1256_){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_box(0);
v___x_1259_ = l___private_Init_System_IO_0__BaseIO_mapTasks_go___redArg(v_f_1253_, v_prio_1255_, v_sync_1256_, v_tasks_1254_, v___x_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___redArg___boxed(lean_object* v_f_1260_, lean_object* v_tasks_1261_, lean_object* v_prio_1262_, lean_object* v_sync_1263_, lean_object* v_a_1264_){
_start:
{
uint8_t v_sync_boxed_1265_; lean_object* v_res_1266_; 
v_sync_boxed_1265_ = lean_unbox(v_sync_1263_);
v_res_1266_ = l_BaseIO_mapTasks___redArg(v_f_1260_, v_tasks_1261_, v_prio_1262_, v_sync_boxed_1265_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_mapTasks(lean_object* v_00_u03b1_1267_, lean_object* v_00_u03b2_1268_, lean_object* v_f_1269_, lean_object* v_tasks_1270_, lean_object* v_prio_1271_, uint8_t v_sync_1272_){
_start:
{
lean_object* v___x_1274_; 
v___x_1274_ = l_BaseIO_mapTasks___redArg(v_f_1269_, v_tasks_1270_, v_prio_1271_, v_sync_1272_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l_BaseIO_mapTasks___boxed(lean_object* v_00_u03b1_1275_, lean_object* v_00_u03b2_1276_, lean_object* v_f_1277_, lean_object* v_tasks_1278_, lean_object* v_prio_1279_, lean_object* v_sync_1280_, lean_object* v_a_1281_){
_start:
{
uint8_t v_sync_boxed_1282_; lean_object* v_res_1283_; 
v_sync_boxed_1282_ = lean_unbox(v_sync_1280_);
v_res_1283_ = l_BaseIO_mapTasks(v_00_u03b1_1275_, v_00_u03b2_1276_, v_f_1277_, v_tasks_1278_, v_prio_1279_, v_sync_boxed_1282_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_EIO_asTask___redArg(lean_object* v_act_1284_, lean_object* v_prio_1285_){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1287_, 0, lean_box(0));
lean_closure_set(v___x_1287_, 1, lean_box(0));
lean_closure_set(v___x_1287_, 2, v_act_1284_);
v___x_1288_ = lean_io_as_task(v___x_1287_, v_prio_1285_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_EIO_asTask___redArg___boxed(lean_object* v_act_1289_, lean_object* v_prio_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l_EIO_asTask___redArg(v_act_1289_, v_prio_1290_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_EIO_asTask(lean_object* v_00_u03b5_1293_, lean_object* v_00_u03b1_1294_, lean_object* v_act_1295_, lean_object* v_prio_1296_){
_start:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1298_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1298_, 0, lean_box(0));
lean_closure_set(v___x_1298_, 1, lean_box(0));
lean_closure_set(v___x_1298_, 2, v_act_1295_);
v___x_1299_ = lean_io_as_task(v___x_1298_, v_prio_1296_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_EIO_asTask___boxed(lean_object* v_00_u03b5_1300_, lean_object* v_00_u03b1_1301_, lean_object* v_act_1302_, lean_object* v_prio_1303_, lean_object* v_a_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l_EIO_asTask(v_00_u03b5_1300_, v_00_u03b1_1301_, v_act_1302_, v_prio_1303_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___lam__0(lean_object* v_f_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v___x_1309_; 
v___x_1309_ = lean_apply_2(v_f_1306_, v_a_1307_, lean_box(0));
if (lean_ptr_tag(v___x_1309_) == 0)
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1317_; 
v_a_1310_ = lean_ctor_get(v___x_1309_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1309_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1312_ = v___x_1309_;
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v___x_1309_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1315_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set_tag(v___x_1312_, 1);
v___x_1315_ = v___x_1312_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_a_1310_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
else
{
lean_object* v_a_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1325_; 
v_a_1318_ = lean_ctor_get(v___x_1309_, 0);
v_isSharedCheck_1325_ = !lean_is_exclusive(v___x_1309_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1320_ = v___x_1309_;
v_isShared_1321_ = v_isSharedCheck_1325_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_a_1318_);
lean_dec(v___x_1309_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1325_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1323_; 
if (v_isShared_1321_ == 0)
{
lean_ctor_set_tag(v___x_1320_, 0);
v___x_1323_ = v___x_1320_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_a_1318_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___lam__0___boxed(lean_object* v_f_1326_, lean_object* v_a_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l_EIO_mapTask___redArg___lam__0(v_f_1326_, v_a_1327_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg(lean_object* v_f_1330_, lean_object* v_t_1331_, lean_object* v_prio_1332_, uint8_t v_sync_1333_){
_start:
{
lean_object* v___f_1335_; lean_object* v___x_1336_; 
v___f_1335_ = lean_alloc_closure((void*)(l_EIO_mapTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1335_, 0, v_f_1330_);
v___x_1336_ = lean_io_map_task(v___f_1335_, v_t_1331_, v_prio_1332_, v_sync_1333_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask___redArg___boxed(lean_object* v_f_1337_, lean_object* v_t_1338_, lean_object* v_prio_1339_, lean_object* v_sync_1340_, lean_object* v_a_1341_){
_start:
{
uint8_t v_sync_boxed_1342_; lean_object* v_res_1343_; 
v_sync_boxed_1342_ = lean_unbox(v_sync_1340_);
v_res_1343_ = l_EIO_mapTask___redArg(v_f_1337_, v_t_1338_, v_prio_1339_, v_sync_boxed_1342_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask(lean_object* v_00_u03b1_1344_, lean_object* v_00_u03b5_1345_, lean_object* v_00_u03b2_1346_, lean_object* v_f_1347_, lean_object* v_t_1348_, lean_object* v_prio_1349_, uint8_t v_sync_1350_){
_start:
{
lean_object* v___f_1352_; lean_object* v___x_1353_; 
v___f_1352_ = lean_alloc_closure((void*)(l_EIO_mapTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1352_, 0, v_f_1347_);
v___x_1353_ = lean_io_map_task(v___f_1352_, v_t_1348_, v_prio_1349_, v_sync_1350_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTask___boxed(lean_object* v_00_u03b1_1354_, lean_object* v_00_u03b5_1355_, lean_object* v_00_u03b2_1356_, lean_object* v_f_1357_, lean_object* v_t_1358_, lean_object* v_prio_1359_, lean_object* v_sync_1360_, lean_object* v_a_1361_){
_start:
{
uint8_t v_sync_boxed_1362_; lean_object* v_res_1363_; 
v_sync_boxed_1362_ = lean_unbox(v_sync_1360_);
v_res_1363_ = l_EIO_mapTask(v_00_u03b1_1354_, v_00_u03b5_1355_, v_00_u03b2_1356_, v_f_1357_, v_t_1358_, v_prio_1359_, v_sync_boxed_1362_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___lam__0(lean_object* v_f_1364_, lean_object* v_a_1365_){
_start:
{
lean_object* v___x_1367_; 
v___x_1367_ = lean_apply_2(v_f_1364_, v_a_1365_, lean_box(0));
if (lean_ptr_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
lean_inc(v_a_1368_);
lean_dec_ref_known(v___x_1367_, 1);
return v_a_1368_;
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1377_; 
v_a_1369_ = lean_ctor_get(v___x_1367_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1367_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1371_ = v___x_1367_;
v_isShared_1372_ = v_isSharedCheck_1377_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v___x_1367_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1377_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1374_; 
if (v_isShared_1372_ == 0)
{
lean_ctor_set_tag(v___x_1371_, 0);
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_a_1369_);
v___x_1374_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_task_pure(v___x_1374_);
return v___x_1375_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___lam__0___boxed(lean_object* v_f_1378_, lean_object* v_a_1379_, lean_object* v___y_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l_EIO_bindTask___redArg___lam__0(v_f_1378_, v_a_1379_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg(lean_object* v_t_1382_, lean_object* v_f_1383_, lean_object* v_prio_1384_, uint8_t v_sync_1385_){
_start:
{
lean_object* v___f_1387_; lean_object* v___x_1388_; 
v___f_1387_ = lean_alloc_closure((void*)(l_EIO_bindTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1387_, 0, v_f_1383_);
v___x_1388_ = lean_io_bind_task(v_t_1382_, v___f_1387_, v_prio_1384_, v_sync_1385_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask___redArg___boxed(lean_object* v_t_1389_, lean_object* v_f_1390_, lean_object* v_prio_1391_, lean_object* v_sync_1392_, lean_object* v_a_1393_){
_start:
{
uint8_t v_sync_boxed_1394_; lean_object* v_res_1395_; 
v_sync_boxed_1394_ = lean_unbox(v_sync_1392_);
v_res_1395_ = l_EIO_bindTask___redArg(v_t_1389_, v_f_1390_, v_prio_1391_, v_sync_boxed_1394_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask(lean_object* v_00_u03b1_1396_, lean_object* v_00_u03b5_1397_, lean_object* v_00_u03b2_1398_, lean_object* v_t_1399_, lean_object* v_f_1400_, lean_object* v_prio_1401_, uint8_t v_sync_1402_){
_start:
{
lean_object* v___f_1404_; lean_object* v___x_1405_; 
v___f_1404_ = lean_alloc_closure((void*)(l_EIO_bindTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1404_, 0, v_f_1400_);
v___x_1405_ = lean_io_bind_task(v_t_1399_, v___f_1404_, v_prio_1401_, v_sync_1402_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_EIO_bindTask___boxed(lean_object* v_00_u03b1_1406_, lean_object* v_00_u03b5_1407_, lean_object* v_00_u03b2_1408_, lean_object* v_t_1409_, lean_object* v_f_1410_, lean_object* v_prio_1411_, lean_object* v_sync_1412_, lean_object* v_a_1413_){
_start:
{
uint8_t v_sync_boxed_1414_; lean_object* v_res_1415_; 
v_sync_boxed_1414_ = lean_unbox(v_sync_1412_);
v_res_1415_ = l_EIO_bindTask(v_00_u03b1_1406_, v_00_u03b5_1407_, v_00_u03b2_1408_, v_t_1409_, v_f_1410_, v_prio_1411_, v_sync_boxed_1414_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___lam__0(lean_object* v_f_1416_, lean_object* v_a_1417_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_apply_2(v_f_1416_, v_a_1417_, lean_box(0));
if (lean_ptr_tag(v___x_1419_) == 0)
{
lean_object* v_a_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1427_; 
v_a_1420_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1427_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1427_ == 0)
{
v___x_1422_ = v___x_1419_;
v_isShared_1423_ = v_isSharedCheck_1427_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_a_1420_);
lean_dec(v___x_1419_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1427_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1425_; 
if (v_isShared_1423_ == 0)
{
lean_ctor_set_tag(v___x_1422_, 1);
v___x_1425_ = v___x_1422_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v_a_1420_);
v___x_1425_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
return v___x_1425_;
}
}
}
else
{
lean_object* v_a_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1435_; 
v_a_1428_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1430_ = v___x_1419_;
v_isShared_1431_ = v_isSharedCheck_1435_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_a_1428_);
lean_dec(v___x_1419_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1435_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v___x_1433_; 
if (v_isShared_1431_ == 0)
{
lean_ctor_set_tag(v___x_1430_, 0);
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
}
}
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___lam__0___boxed(lean_object* v_f_1436_, lean_object* v_a_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_EIO_chainTask___redArg___lam__0(v_f_1436_, v_a_1437_);
return v_res_1439_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_chainTask___redArg(lean_object* v_t_1440_, lean_object* v_f_1441_, lean_object* v_prio_1442_, uint8_t v_sync_1443_){
_start:
{
lean_object* v___f_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v_tag_1448_; 
v___f_1445_ = lean_alloc_closure((void*)(l_EIO_chainTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1445_, 0, v_f_1441_);
v___x_1446_ = lean_box(0);
v___x_1447_ = lean_io_map_task(v___f_1445_, v_t_1440_, v_prio_1442_, v_sync_1443_);
lean_dec_ref(v___x_1447_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1446_, v_tag_1448_};
return _res;
}
}
LEAN_EXPORT lean_object* l_EIO_chainTask___redArg___boxed(lean_object* v_t_1449_, lean_object* v_f_1450_, lean_object* v_prio_1451_, lean_object* v_sync_1452_, lean_object* v_a_1453_){
_start:
{
uint8_t v_sync_boxed_1454_; lean_object* v_res_1455_; 
v_sync_boxed_1454_ = lean_unbox(v_sync_1452_);
{
struct lean_results_1 _res = l_EIO_chainTask___redArg(v_t_1449_, v_f_1450_, v_prio_1451_, v_sync_boxed_1454_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
return v_res_1455_;
}
}
LEAN_EXPORT struct lean_results_1 l_EIO_chainTask(lean_object* v_00_u03b1_1456_, lean_object* v_00_u03b5_1457_, lean_object* v_t_1458_, lean_object* v_f_1459_, lean_object* v_prio_1460_, uint8_t v_sync_1461_){
_start:
{
return l_EIO_chainTask___redArg(v_t_1458_, v_f_1459_, v_prio_1460_, v_sync_1461_);
}
}
LEAN_EXPORT lean_object* l_EIO_chainTask___boxed(lean_object* v_00_u03b1_1465_, lean_object* v_00_u03b5_1466_, lean_object* v_t_1467_, lean_object* v_f_1468_, lean_object* v_prio_1469_, lean_object* v_sync_1470_, lean_object* v_a_1471_){
_start:
{
uint8_t v_sync_boxed_1472_; lean_object* v_res_1473_; 
v_sync_boxed_1472_ = lean_unbox(v_sync_1470_);
{
struct lean_results_1 _res = l_EIO_chainTask(v_00_u03b1_1465_, v_00_u03b5_1466_, v_t_1467_, v_f_1468_, v_prio_1469_, v_sync_boxed_1472_);
v_res_1473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1473_, 0, _res.v0);
}
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___lam__0(lean_object* v_f_1474_, lean_object* v_as_1475_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = lean_apply_2(v_f_1474_, v_as_1475_, lean_box(0));
if (lean_ptr_tag(v___x_1477_) == 0)
{
lean_object* v_a_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1485_; 
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1480_ = v___x_1477_;
v_isShared_1481_ = v_isSharedCheck_1485_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_a_1478_);
lean_dec(v___x_1477_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1485_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1483_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set_tag(v___x_1480_, 1);
v___x_1483_ = v___x_1480_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_a_1478_);
v___x_1483_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
return v___x_1483_;
}
}
}
else
{
lean_object* v_a_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1493_; 
v_a_1486_ = lean_ctor_get(v___x_1477_, 0);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1488_ = v___x_1477_;
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_a_1486_);
lean_dec(v___x_1477_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1491_; 
if (v_isShared_1489_ == 0)
{
lean_ctor_set_tag(v___x_1488_, 0);
v___x_1491_ = v___x_1488_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_a_1486_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___lam__0___boxed(lean_object* v_f_1494_, lean_object* v_as_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_EIO_mapTasks___redArg___lam__0(v_f_1494_, v_as_1495_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg(lean_object* v_f_1498_, lean_object* v_tasks_1499_, lean_object* v_prio_1500_, uint8_t v_sync_1501_){
_start:
{
lean_object* v___f_1503_; lean_object* v___x_1504_; 
v___f_1503_ = lean_alloc_closure((void*)(l_EIO_mapTasks___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1503_, 0, v_f_1498_);
v___x_1504_ = l_BaseIO_mapTasks___redArg(v___f_1503_, v_tasks_1499_, v_prio_1500_, v_sync_1501_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks___redArg___boxed(lean_object* v_f_1505_, lean_object* v_tasks_1506_, lean_object* v_prio_1507_, lean_object* v_sync_1508_, lean_object* v_a_1509_){
_start:
{
uint8_t v_sync_boxed_1510_; lean_object* v_res_1511_; 
v_sync_boxed_1510_ = lean_unbox(v_sync_1508_);
v_res_1511_ = l_EIO_mapTasks___redArg(v_f_1505_, v_tasks_1506_, v_prio_1507_, v_sync_boxed_1510_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks(lean_object* v_00_u03b1_1512_, lean_object* v_00_u03b5_1513_, lean_object* v_00_u03b2_1514_, lean_object* v_f_1515_, lean_object* v_tasks_1516_, lean_object* v_prio_1517_, uint8_t v_sync_1518_){
_start:
{
lean_object* v___f_1520_; lean_object* v___x_1521_; 
v___f_1520_ = lean_alloc_closure((void*)(l_EIO_mapTasks___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1520_, 0, v_f_1515_);
v___x_1521_ = l_BaseIO_mapTasks___redArg(v___f_1520_, v_tasks_1516_, v_prio_1517_, v_sync_1518_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_EIO_mapTasks___boxed(lean_object* v_00_u03b1_1522_, lean_object* v_00_u03b5_1523_, lean_object* v_00_u03b2_1524_, lean_object* v_f_1525_, lean_object* v_tasks_1526_, lean_object* v_prio_1527_, lean_object* v_sync_1528_, lean_object* v_a_1529_){
_start:
{
uint8_t v_sync_boxed_1530_; lean_object* v_res_1531_; 
v_sync_boxed_1530_ = lean_unbox(v_sync_1528_);
v_res_1531_ = l_EIO_mapTasks(v_00_u03b1_1522_, v_00_u03b5_1523_, v_00_u03b2_1524_, v_f_1525_, v_tasks_1526_, v_prio_1527_, v_sync_boxed_1530_);
return v_res_1531_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___redArg(lean_object* v_inst_1532_, lean_object* v_e_1533_){
_start:
{
if (lean_ptr_tag(v_e_1533_) == 0)
{
lean_object* v_a_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v_tag_1538_; 
v_a_1535_ = lean_ctor_get(v_e_1533_, 0);
lean_inc(v_a_1535_);
lean_dec_ref_known(v_e_1533_, 1);
v___x_1536_ = lean_apply_1(v_inst_1532_, v_a_1535_);
v___x_1537_ = lean_mk_io_user_error(v___x_1536_);
v_tag_1538_ = 1;
struct lean_results_1 _res = {v___x_1537_, v_tag_1538_};
return _res;
}
else
{
lean_object* v_a_1539_; uint8_t v_tag_1540_; 
lean_dec_ref(v_inst_1532_);
v_a_1539_ = lean_ctor_get(v_e_1533_, 0);
lean_inc(v_a_1539_);
lean_dec_ref_known(v_e_1533_, 1);
v_tag_1540_ = 0;
struct lean_results_1 _res = {v_a_1539_, v_tag_1540_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___redArg___boxed(lean_object* v_inst_1541_, lean_object* v_e_1542_, lean_object* v_a_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_IO_ofExcept___redArg(v_inst_1541_, v_e_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept(lean_object* v_00_u03b5_1545_, lean_object* v_00_u03b1_1546_, lean_object* v_inst_1547_, lean_object* v_e_1548_){
_start:
{
return l_IO_ofExcept___redArg(v_inst_1547_, v_e_1548_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___boxed(lean_object* v_00_u03b5_1552_, lean_object* v_00_u03b1_1553_, lean_object* v_inst_1554_, lean_object* v_e_1555_, lean_object* v_a_1556_){
_start:
{
lean_object* v_res_1557_; 
{
struct lean_results_1 _res = l_IO_ofExcept(v_00_u03b5_1552_, v_00_u03b1_1553_, v_inst_1554_, v_e_1555_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_lazyPure___redArg(lean_object* v_fn_1558_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v_tag_1562_; 
v___x_1560_ = lean_box(0);
v___x_1561_ = lean_apply_1(v_fn_1558_, v___x_1560_);
v_tag_1562_ = 0;
struct lean_results_1 _res = {v___x_1561_, v_tag_1562_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_lazyPure___redArg___boxed(lean_object* v_fn_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v_res_1565_; 
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v_fn_1563_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
return v_res_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_lazyPure(lean_object* v_00_u03b1_1566_, lean_object* v_fn_1567_){
_start:
{
return l_IO_lazyPure___redArg(v_fn_1567_);
}
}
LEAN_EXPORT lean_object* l_IO_lazyPure___boxed(lean_object* v_00_u03b1_1571_, lean_object* v_fn_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l_IO_lazyPure(v_00_u03b1_1571_, v_fn_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_IO_monoMsNow___boxed(lean_object* v_a_00___x40___internal___hyg_1576_){
_start:
{
lean_object* v_res_1577_; 
v_res_1577_ = lean_io_mono_ms_now();
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_IO_monoNanosNow___boxed(lean_object* v_a_00___x40___internal___hyg_1579_){
_start:
{
lean_object* v_res_1580_; 
v_res_1580_ = lean_io_mono_nanos_now();
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_IO_getRandomBytes___boxed(lean_object* v_nBytes_1583_, lean_object* v_a_00___x40___internal___hyg_1584_){
_start:
{
size_t v_nBytes_boxed_1585_; lean_object* v_res_1586_; 
v_nBytes_boxed_1585_ = lean_unbox_usize(v_nBytes_1583_);
lean_dec(v_nBytes_1583_);
v_res_1586_ = lean_io_get_random_bytes(v_nBytes_boxed_1585_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l_IO_sleep___lam__0(lean_object* v_x_1588_){
_start:
{
lean_object* v___x_1589_; 
v___x_1589_ = lean_box(0);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l_IO_sleep___lam__0___boxed(lean_object* v_s_1590_, lean_object* v_x_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l_IO_sleep___lam__0(v_x_1591_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_IO_sleep(uint32_t v_ms_1593_){
_start:
{
lean_object* v___f_1595_; lean_object* v___x_1596_; 
v___f_1595_ = lean_alloc_closure((void*)(l_IO_sleep___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1595_, 0, lean_box(0));
v___x_1596_ = lean_dbg_sleep(v_ms_1593_, v___f_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_IO_sleep___boxed(lean_object* v_ms_1597_, lean_object* v_s_1598_){
_start:
{
uint32_t v_ms_boxed_1599_; lean_object* v_res_1600_; 
v_ms_boxed_1599_ = lean_unbox_uint32(v_ms_1597_);
lean_dec(v_ms_1597_);
v_res_1600_ = l_IO_sleep(v_ms_boxed_1599_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_IO_asTask___redArg(lean_object* v_act_1601_, lean_object* v_prio_1602_){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1604_, 0, lean_box(0));
lean_closure_set(v___x_1604_, 1, lean_box(0));
lean_closure_set(v___x_1604_, 2, v_act_1601_);
v___x_1605_ = lean_io_as_task(v___x_1604_, v_prio_1602_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_IO_asTask___redArg___boxed(lean_object* v_act_1606_, lean_object* v_prio_1607_, lean_object* v_a_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l_IO_asTask___redArg(v_act_1606_, v_prio_1607_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_IO_asTask(lean_object* v_00_u03b1_1610_, lean_object* v_act_1611_, lean_object* v_prio_1612_){
_start:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1614_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_1614_, 0, lean_box(0));
lean_closure_set(v___x_1614_, 1, lean_box(0));
lean_closure_set(v___x_1614_, 2, v_act_1611_);
v___x_1615_ = lean_io_as_task(v___x_1614_, v_prio_1612_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_IO_asTask___boxed(lean_object* v_00_u03b1_1616_, lean_object* v_act_1617_, lean_object* v_prio_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l_IO_asTask(v_00_u03b1_1616_, v_act_1617_, v_prio_1618_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___lam__0(lean_object* v_f_1621_, lean_object* v_a_1622_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = lean_apply_2(v_f_1621_, v_a_1622_, lean_box(0));
if (lean_ptr_tag(v___x_1624_) == 0)
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1632_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1627_ = v___x_1624_;
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v___x_1624_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1630_; 
if (v_isShared_1628_ == 0)
{
lean_ctor_set_tag(v___x_1627_, 1);
v___x_1630_ = v___x_1627_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1625_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
else
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1640_; 
v_a_1633_ = lean_ctor_get(v___x_1624_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1635_ = v___x_1624_;
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v___x_1624_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set_tag(v___x_1635_, 0);
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_a_1633_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
return v___x_1638_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___lam__0___boxed(lean_object* v_f_1641_, lean_object* v_a_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l_IO_mapTask___redArg___lam__0(v_f_1641_, v_a_1642_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTask___redArg(lean_object* v_f_1645_, lean_object* v_t_1646_, lean_object* v_prio_1647_, uint8_t v_sync_1648_){
_start:
{
lean_object* v___f_1650_; lean_object* v___x_1651_; 
v___f_1650_ = lean_alloc_closure((void*)(l_IO_mapTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1650_, 0, v_f_1645_);
v___x_1651_ = lean_io_map_task(v___f_1650_, v_t_1646_, v_prio_1647_, v_sync_1648_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTask___redArg___boxed(lean_object* v_f_1652_, lean_object* v_t_1653_, lean_object* v_prio_1654_, lean_object* v_sync_1655_, lean_object* v_a_1656_){
_start:
{
uint8_t v_sync_boxed_1657_; lean_object* v_res_1658_; 
v_sync_boxed_1657_ = lean_unbox(v_sync_1655_);
v_res_1658_ = l_IO_mapTask___redArg(v_f_1652_, v_t_1653_, v_prio_1654_, v_sync_boxed_1657_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTask(lean_object* v_00_u03b1_1659_, lean_object* v_00_u03b2_1660_, lean_object* v_f_1661_, lean_object* v_t_1662_, lean_object* v_prio_1663_, uint8_t v_sync_1664_){
_start:
{
lean_object* v___f_1666_; lean_object* v___x_1667_; 
v___f_1666_ = lean_alloc_closure((void*)(l_IO_mapTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1666_, 0, v_f_1661_);
v___x_1667_ = lean_io_map_task(v___f_1666_, v_t_1662_, v_prio_1663_, v_sync_1664_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTask___boxed(lean_object* v_00_u03b1_1668_, lean_object* v_00_u03b2_1669_, lean_object* v_f_1670_, lean_object* v_t_1671_, lean_object* v_prio_1672_, lean_object* v_sync_1673_, lean_object* v_a_1674_){
_start:
{
uint8_t v_sync_boxed_1675_; lean_object* v_res_1676_; 
v_sync_boxed_1675_ = lean_unbox(v_sync_1673_);
v_res_1676_ = l_IO_mapTask(v_00_u03b1_1668_, v_00_u03b2_1669_, v_f_1670_, v_t_1671_, v_prio_1672_, v_sync_boxed_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___lam__0(lean_object* v_f_1677_, lean_object* v_a_1678_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = lean_apply_2(v_f_1677_, v_a_1678_, lean_box(0));
if (lean_ptr_tag(v___x_1680_) == 0)
{
lean_object* v_a_1681_; 
v_a_1681_ = lean_ctor_get(v___x_1680_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v___x_1680_, 1);
return v_a_1681_;
}
else
{
lean_object* v_a_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1690_; 
v_a_1682_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1684_ = v___x_1680_;
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_a_1682_);
lean_dec(v___x_1680_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1687_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set_tag(v___x_1684_, 0);
v___x_1687_ = v___x_1684_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_a_1682_);
v___x_1687_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1688_; 
v___x_1688_ = lean_task_pure(v___x_1687_);
return v___x_1688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___lam__0___boxed(lean_object* v_f_1691_, lean_object* v_a_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_IO_bindTask___redArg___lam__0(v_f_1691_, v_a_1692_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_IO_bindTask___redArg(lean_object* v_t_1695_, lean_object* v_f_1696_, lean_object* v_prio_1697_, uint8_t v_sync_1698_){
_start:
{
lean_object* v___f_1700_; lean_object* v___x_1701_; 
v___f_1700_ = lean_alloc_closure((void*)(l_IO_bindTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1700_, 0, v_f_1696_);
v___x_1701_ = lean_io_bind_task(v_t_1695_, v___f_1700_, v_prio_1697_, v_sync_1698_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_IO_bindTask___redArg___boxed(lean_object* v_t_1702_, lean_object* v_f_1703_, lean_object* v_prio_1704_, lean_object* v_sync_1705_, lean_object* v_a_1706_){
_start:
{
uint8_t v_sync_boxed_1707_; lean_object* v_res_1708_; 
v_sync_boxed_1707_ = lean_unbox(v_sync_1705_);
v_res_1708_ = l_IO_bindTask___redArg(v_t_1702_, v_f_1703_, v_prio_1704_, v_sync_boxed_1707_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l_IO_bindTask(lean_object* v_00_u03b1_1709_, lean_object* v_00_u03b2_1710_, lean_object* v_t_1711_, lean_object* v_f_1712_, lean_object* v_prio_1713_, uint8_t v_sync_1714_){
_start:
{
lean_object* v___f_1716_; lean_object* v___x_1717_; 
v___f_1716_ = lean_alloc_closure((void*)(l_IO_bindTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1716_, 0, v_f_1712_);
v___x_1717_ = lean_io_bind_task(v_t_1711_, v___f_1716_, v_prio_1713_, v_sync_1714_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_IO_bindTask___boxed(lean_object* v_00_u03b1_1718_, lean_object* v_00_u03b2_1719_, lean_object* v_t_1720_, lean_object* v_f_1721_, lean_object* v_prio_1722_, lean_object* v_sync_1723_, lean_object* v_a_1724_){
_start:
{
uint8_t v_sync_boxed_1725_; lean_object* v_res_1726_; 
v_sync_boxed_1725_ = lean_unbox(v_sync_1723_);
v_res_1726_ = l_IO_bindTask(v_00_u03b1_1718_, v_00_u03b2_1719_, v_t_1720_, v_f_1721_, v_prio_1722_, v_sync_boxed_1725_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_chainTask___redArg(lean_object* v_t_1727_, lean_object* v_f_1728_, lean_object* v_prio_1729_, uint8_t v_sync_1730_){
_start:
{
return l_EIO_chainTask___redArg(v_t_1727_, v_f_1728_, v_prio_1729_, v_sync_1730_);
}
}
LEAN_EXPORT lean_object* l_IO_chainTask___redArg___boxed(lean_object* v_t_1734_, lean_object* v_f_1735_, lean_object* v_prio_1736_, lean_object* v_sync_1737_, lean_object* v_a_1738_){
_start:
{
uint8_t v_sync_boxed_1739_; lean_object* v_res_1740_; 
v_sync_boxed_1739_ = lean_unbox(v_sync_1737_);
{
struct lean_results_1 _res = l_IO_chainTask___redArg(v_t_1734_, v_f_1735_, v_prio_1736_, v_sync_boxed_1739_);
v_res_1740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1740_, 0, _res.v0);
}
return v_res_1740_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_chainTask(lean_object* v_00_u03b1_1741_, lean_object* v_t_1742_, lean_object* v_f_1743_, lean_object* v_prio_1744_, uint8_t v_sync_1745_){
_start:
{
return l_EIO_chainTask___redArg(v_t_1742_, v_f_1743_, v_prio_1744_, v_sync_1745_);
}
}
LEAN_EXPORT lean_object* l_IO_chainTask___boxed(lean_object* v_00_u03b1_1749_, lean_object* v_t_1750_, lean_object* v_f_1751_, lean_object* v_prio_1752_, lean_object* v_sync_1753_, lean_object* v_a_1754_){
_start:
{
uint8_t v_sync_boxed_1755_; lean_object* v_res_1756_; 
v_sync_boxed_1755_ = lean_unbox(v_sync_1753_);
{
struct lean_results_1 _res = l_IO_chainTask(v_00_u03b1_1749_, v_t_1750_, v_f_1751_, v_prio_1752_, v_sync_boxed_1755_);
v_res_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1756_, 0, _res.v0);
}
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___lam__0(lean_object* v_f_1757_, lean_object* v_as_1758_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_apply_2(v_f_1757_, v_as_1758_, lean_box(0));
if (lean_ptr_tag(v___x_1760_) == 0)
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___x_1760_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
lean_ctor_set_tag(v___x_1763_, 1);
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
else
{
lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1776_; 
v_a_1769_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1771_ = v___x_1760_;
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_dec(v___x_1760_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
lean_ctor_set_tag(v___x_1771_, 0);
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_a_1769_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___lam__0___boxed(lean_object* v_f_1777_, lean_object* v_as_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_IO_mapTasks___redArg___lam__0(v_f_1777_, v_as_1778_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg(lean_object* v_f_1781_, lean_object* v_tasks_1782_, lean_object* v_prio_1783_, uint8_t v_sync_1784_){
_start:
{
lean_object* v___f_1786_; lean_object* v___x_1787_; 
v___f_1786_ = lean_alloc_closure((void*)(l_IO_mapTasks___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1786_, 0, v_f_1781_);
v___x_1787_ = l_BaseIO_mapTasks___redArg(v___f_1786_, v_tasks_1782_, v_prio_1783_, v_sync_1784_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks___redArg___boxed(lean_object* v_f_1788_, lean_object* v_tasks_1789_, lean_object* v_prio_1790_, lean_object* v_sync_1791_, lean_object* v_a_1792_){
_start:
{
uint8_t v_sync_boxed_1793_; lean_object* v_res_1794_; 
v_sync_boxed_1793_ = lean_unbox(v_sync_1791_);
v_res_1794_ = l_IO_mapTasks___redArg(v_f_1788_, v_tasks_1789_, v_prio_1790_, v_sync_boxed_1793_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks(lean_object* v_00_u03b1_1795_, lean_object* v_00_u03b2_1796_, lean_object* v_f_1797_, lean_object* v_tasks_1798_, lean_object* v_prio_1799_, uint8_t v_sync_1800_){
_start:
{
lean_object* v___f_1802_; lean_object* v___x_1803_; 
v___f_1802_ = lean_alloc_closure((void*)(l_IO_mapTasks___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1802_, 0, v_f_1797_);
v___x_1803_ = l_BaseIO_mapTasks___redArg(v___f_1802_, v_tasks_1798_, v_prio_1799_, v_sync_1800_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_IO_mapTasks___boxed(lean_object* v_00_u03b1_1804_, lean_object* v_00_u03b2_1805_, lean_object* v_f_1806_, lean_object* v_tasks_1807_, lean_object* v_prio_1808_, lean_object* v_sync_1809_, lean_object* v_a_1810_){
_start:
{
uint8_t v_sync_boxed_1811_; lean_object* v_res_1812_; 
v_sync_boxed_1811_ = lean_unbox(v_sync_1809_);
v_res_1812_ = l_IO_mapTasks(v_00_u03b1_1804_, v_00_u03b2_1805_, v_f_1806_, v_tasks_1807_, v_prio_1808_, v_sync_boxed_1811_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l_IO_checkCanceled___boxed(lean_object* v_a_00___x40___internal___hyg_1814_){
_start:
{
uint8_t v_res_1815_; lean_object* v_r_1816_; 
v_res_1815_ = lean_io_check_canceled();
v_r_1816_ = lean_box(v_res_1815_);
return v_r_1816_;
}
}
LEAN_EXPORT lean_object* l_IO_cancel___boxed(lean_object* v_00_u03b1_1820_, lean_object* v_a_00___x40___internal___hyg_1821_, lean_object* v_a_00___x40___internal___hyg_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = lean_io_cancel(v_a_00___x40___internal___hyg_1821_);
lean_dec_ref(v_a_00___x40___internal___hyg_1821_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorIdx___impl(uint8_t v_x_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1825_ = lean_box(v_x_1824_);
v___x_1826_ = lean_obj_tag_nat(v___x_1825_);
lean_dec(v___x_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorIdx___impl___boxed(lean_object* v_x_1827_){
_start:
{
uint8_t v_x_4__boxed_1828_; lean_object* v_res_1829_; 
v_x_4__boxed_1828_ = lean_unbox(v_x_1827_);
v_res_1829_ = l_IO_TaskState_ctorIdx___impl(v_x_4__boxed_1828_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___redArg(lean_object* v_k_1830_){
_start:
{
lean_inc(v_k_1830_);
return v_k_1830_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___redArg___boxed(lean_object* v_k_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_IO_TaskState_ctorElim___redArg(v_k_1831_);
lean_dec(v_k_1831_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim(lean_object* v_motive_1833_, lean_object* v_ctorIdx_1834_, uint8_t v_t_1835_, lean_object* v_h_1836_, lean_object* v_k_1837_){
_start:
{
lean_inc(v_k_1837_);
return v_k_1837_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ctorElim___boxed(lean_object* v_motive_1838_, lean_object* v_ctorIdx_1839_, lean_object* v_t_1840_, lean_object* v_h_1841_, lean_object* v_k_1842_){
_start:
{
uint8_t v_t_boxed_1843_; lean_object* v_res_1844_; 
v_t_boxed_1843_ = lean_unbox(v_t_1840_);
v_res_1844_ = l_IO_TaskState_ctorElim(v_motive_1838_, v_ctorIdx_1839_, v_t_boxed_1843_, v_h_1841_, v_k_1842_);
lean_dec(v_k_1842_);
lean_dec(v_ctorIdx_1839_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___redArg(lean_object* v_waiting_1845_){
_start:
{
lean_inc(v_waiting_1845_);
return v_waiting_1845_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___redArg___boxed(lean_object* v_waiting_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_IO_TaskState_waiting_elim___redArg(v_waiting_1846_);
lean_dec(v_waiting_1846_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim(lean_object* v_motive_1848_, uint8_t v_t_1849_, lean_object* v_h_1850_, lean_object* v_waiting_1851_){
_start:
{
lean_inc(v_waiting_1851_);
return v_waiting_1851_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_waiting_elim___boxed(lean_object* v_motive_1852_, lean_object* v_t_1853_, lean_object* v_h_1854_, lean_object* v_waiting_1855_){
_start:
{
uint8_t v_t_boxed_1856_; lean_object* v_res_1857_; 
v_t_boxed_1856_ = lean_unbox(v_t_1853_);
v_res_1857_ = l_IO_TaskState_waiting_elim(v_motive_1852_, v_t_boxed_1856_, v_h_1854_, v_waiting_1855_);
lean_dec(v_waiting_1855_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___redArg(lean_object* v_running_1858_){
_start:
{
lean_inc(v_running_1858_);
return v_running_1858_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___redArg___boxed(lean_object* v_running_1859_){
_start:
{
lean_object* v_res_1860_; 
v_res_1860_ = l_IO_TaskState_running_elim___redArg(v_running_1859_);
lean_dec(v_running_1859_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim(lean_object* v_motive_1861_, uint8_t v_t_1862_, lean_object* v_h_1863_, lean_object* v_running_1864_){
_start:
{
lean_inc(v_running_1864_);
return v_running_1864_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_running_elim___boxed(lean_object* v_motive_1865_, lean_object* v_t_1866_, lean_object* v_h_1867_, lean_object* v_running_1868_){
_start:
{
uint8_t v_t_boxed_1869_; lean_object* v_res_1870_; 
v_t_boxed_1869_ = lean_unbox(v_t_1866_);
v_res_1870_ = l_IO_TaskState_running_elim(v_motive_1865_, v_t_boxed_1869_, v_h_1867_, v_running_1868_);
lean_dec(v_running_1868_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___redArg(lean_object* v_finished_1871_){
_start:
{
lean_inc(v_finished_1871_);
return v_finished_1871_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___redArg___boxed(lean_object* v_finished_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_IO_TaskState_finished_elim___redArg(v_finished_1872_);
lean_dec(v_finished_1872_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim(lean_object* v_motive_1874_, uint8_t v_t_1875_, lean_object* v_h_1876_, lean_object* v_finished_1877_){
_start:
{
lean_inc(v_finished_1877_);
return v_finished_1877_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_finished_elim___boxed(lean_object* v_motive_1878_, lean_object* v_t_1879_, lean_object* v_h_1880_, lean_object* v_finished_1881_){
_start:
{
uint8_t v_t_boxed_1882_; lean_object* v_res_1883_; 
v_t_boxed_1882_ = lean_unbox(v_t_1879_);
v_res_1883_ = l_IO_TaskState_finished_elim(v_motive_1878_, v_t_boxed_1882_, v_h_1880_, v_finished_1881_);
lean_dec(v_finished_1881_);
return v_res_1883_;
}
}
static uint8_t _init_l_IO_instInhabitedTaskState_default(void){
_start:
{
uint8_t v___x_1884_; 
v___x_1884_ = 0;
return v___x_1884_;
}
}
static uint8_t _init_l_IO_instInhabitedTaskState(void){
_start:
{
uint8_t v___x_1885_; 
v___x_1885_ = 0;
return v___x_1885_;
}
}
static lean_object* _init_l_IO_instReprTaskState_repr___closed__6(void){
_start:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1895_ = lean_unsigned_to_nat(2u);
v___x_1896_ = lean_nat_to_int(v___x_1895_);
return v___x_1896_;
}
}
static lean_object* _init_l_IO_instReprTaskState_repr___closed__7(void){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; 
v___x_1897_ = lean_unsigned_to_nat(1u);
v___x_1898_ = lean_nat_to_int(v___x_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_IO_instReprTaskState_repr(uint8_t v_x_1899_, lean_object* v_prec_1900_){
_start:
{
lean_object* v___y_1902_; lean_object* v___y_1909_; lean_object* v___y_1916_; 
switch(v_x_1899_)
{
case 0:
{
lean_object* v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = lean_unsigned_to_nat(1024u);
v___x_1923_ = lean_nat_dec_le(v___x_1922_, v_prec_1900_);
if (v___x_1923_ == 0)
{
lean_object* v___x_1924_; 
v___x_1924_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_1902_ = v___x_1924_;
goto v___jp_1901_;
}
else
{
lean_object* v___x_1925_; 
v___x_1925_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_1902_ = v___x_1925_;
goto v___jp_1901_;
}
}
case 1:
{
lean_object* v___x_1926_; uint8_t v___x_1927_; 
v___x_1926_ = lean_unsigned_to_nat(1024u);
v___x_1927_ = lean_nat_dec_le(v___x_1926_, v_prec_1900_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; 
v___x_1928_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_1909_ = v___x_1928_;
goto v___jp_1908_;
}
else
{
lean_object* v___x_1929_; 
v___x_1929_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_1909_ = v___x_1929_;
goto v___jp_1908_;
}
}
case 2:
{
lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1930_ = lean_unsigned_to_nat(1024u);
v___x_1931_ = lean_nat_dec_le(v___x_1930_, v_prec_1900_);
if (v___x_1931_ == 0)
{
lean_object* v___x_1932_; 
v___x_1932_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_1916_ = v___x_1932_;
goto v___jp_1915_;
}
else
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_1916_ = v___x_1933_;
goto v___jp_1915_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1901_:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1903_ = ((lean_object*)(l_IO_instReprTaskState_repr___closed__1));
lean_inc(v___y_1902_);
v___x_1904_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___y_1902_);
lean_ctor_set(v___x_1904_, 1, v___x_1903_);
v___x_1905_ = 0;
v___x_1906_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1906_, 0, v___x_1904_);
lean_ctor_set_uint8(v___x_1906_, sizeof(void*)*1, v___x_1905_);
v___x_1907_ = l_Repr_addAppParen(v___x_1906_, v_prec_1900_);
return v___x_1907_;
}
v___jp_1908_:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; uint8_t v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; 
v___x_1910_ = ((lean_object*)(l_IO_instReprTaskState_repr___closed__3));
lean_inc(v___y_1909_);
v___x_1911_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1911_, 0, v___y_1909_);
lean_ctor_set(v___x_1911_, 1, v___x_1910_);
v___x_1912_ = 0;
v___x_1913_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1913_, 0, v___x_1911_);
lean_ctor_set_uint8(v___x_1913_, sizeof(void*)*1, v___x_1912_);
v___x_1914_ = l_Repr_addAppParen(v___x_1913_, v_prec_1900_);
return v___x_1914_;
}
v___jp_1915_:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; uint8_t v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1917_ = ((lean_object*)(l_IO_instReprTaskState_repr___closed__5));
lean_inc(v___y_1916_);
v___x_1918_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___y_1916_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = 0;
v___x_1920_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1920_, 0, v___x_1918_);
lean_ctor_set_uint8(v___x_1920_, sizeof(void*)*1, v___x_1919_);
v___x_1921_ = l_Repr_addAppParen(v___x_1920_, v_prec_1900_);
return v___x_1921_;
}
}
}
LEAN_EXPORT lean_object* l_IO_instReprTaskState_repr___boxed(lean_object* v_x_1934_, lean_object* v_prec_1935_){
_start:
{
uint8_t v_x_171__boxed_1936_; lean_object* v_res_1937_; 
v_x_171__boxed_1936_ = lean_unbox(v_x_1934_);
v_res_1937_ = l_IO_instReprTaskState_repr(v_x_171__boxed_1936_, v_prec_1935_);
lean_dec(v_prec_1935_);
return v_res_1937_;
}
}
LEAN_EXPORT uint8_t l_IO_TaskState_ofNat(lean_object* v_n_1940_){
_start:
{
lean_object* v___x_1941_; uint8_t v___x_1942_; 
v___x_1941_ = lean_unsigned_to_nat(0u);
v___x_1942_ = lean_nat_dec_le(v_n_1940_, v___x_1941_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; uint8_t v___x_1944_; 
v___x_1943_ = lean_unsigned_to_nat(1u);
v___x_1944_ = lean_nat_dec_le(v_n_1940_, v___x_1943_);
if (v___x_1944_ == 0)
{
uint8_t v___x_1945_; 
v___x_1945_ = 2;
return v___x_1945_;
}
else
{
uint8_t v___x_1946_; 
v___x_1946_ = 1;
return v___x_1946_;
}
}
else
{
uint8_t v___x_1947_; 
v___x_1947_ = 0;
return v___x_1947_;
}
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_ofNat___boxed(lean_object* v_n_1948_){
_start:
{
uint8_t v_res_1949_; lean_object* v_r_1950_; 
v_res_1949_ = l_IO_TaskState_ofNat(v_n_1948_);
lean_dec(v_n_1948_);
v_r_1950_ = lean_box(v_res_1949_);
return v_r_1950_;
}
}
LEAN_EXPORT uint8_t l_IO_instDecidableEqTaskState(uint8_t v_x_1951_, uint8_t v_y_1952_){
_start:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; 
v___x_1953_ = lean_box(v_x_1951_);
v___x_1954_ = lean_obj_tag_nat(v___x_1953_);
lean_dec(v___x_1953_);
v___x_1955_ = lean_box(v_y_1952_);
v___x_1956_ = lean_obj_tag_nat(v___x_1955_);
lean_dec(v___x_1955_);
v___x_1957_ = lean_nat_dec_eq(v___x_1954_, v___x_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l_IO_instDecidableEqTaskState___boxed(lean_object* v_x_1958_, lean_object* v_y_1959_){
_start:
{
uint8_t v_x_23__boxed_1960_; uint8_t v_y_24__boxed_1961_; uint8_t v_res_1962_; lean_object* v_r_1963_; 
v_x_23__boxed_1960_ = lean_unbox(v_x_1958_);
v_y_24__boxed_1961_ = lean_unbox(v_y_1959_);
v_res_1962_ = l_IO_instDecidableEqTaskState(v_x_23__boxed_1960_, v_y_24__boxed_1961_);
v_r_1963_ = lean_box(v_res_1962_);
return v_r_1963_;
}
}
LEAN_EXPORT uint8_t l_IO_instOrdTaskState_ord(uint8_t v_x_1964_, uint8_t v_y_1965_){
_start:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1966_ = lean_box(v_x_1964_);
v___x_1967_ = lean_obj_tag_nat(v___x_1966_);
lean_dec(v___x_1966_);
v___x_1968_ = lean_box(v_y_1965_);
v___x_1969_ = lean_obj_tag_nat(v___x_1968_);
lean_dec(v___x_1968_);
v___x_1970_ = lean_nat_dec_lt(v___x_1967_, v___x_1969_);
if (v___x_1970_ == 0)
{
uint8_t v___x_1971_; 
v___x_1971_ = lean_nat_dec_eq(v___x_1967_, v___x_1969_);
if (v___x_1971_ == 0)
{
uint8_t v___x_1972_; 
v___x_1972_ = 2;
return v___x_1972_;
}
else
{
uint8_t v___x_1973_; 
v___x_1973_ = 1;
return v___x_1973_;
}
}
else
{
uint8_t v___x_1974_; 
v___x_1974_ = 0;
return v___x_1974_;
}
}
}
LEAN_EXPORT lean_object* l_IO_instOrdTaskState_ord___boxed(lean_object* v_x_1975_, lean_object* v_y_1976_){
_start:
{
uint8_t v_x_33__boxed_1977_; uint8_t v_y_34__boxed_1978_; uint8_t v_res_1979_; lean_object* v_r_1980_; 
v_x_33__boxed_1977_ = lean_unbox(v_x_1975_);
v_y_34__boxed_1978_ = lean_unbox(v_y_1976_);
v_res_1979_ = l_IO_instOrdTaskState_ord(v_x_33__boxed_1977_, v_y_34__boxed_1978_);
v_r_1980_ = lean_box(v_res_1979_);
return v_r_1980_;
}
}
static lean_object* _init_l_IO_instLTTaskState(void){
_start:
{
lean_object* v___x_1983_; 
v___x_1983_ = lean_box(0);
return v___x_1983_;
}
}
static lean_object* _init_l_IO_instLETaskState(void){
_start:
{
lean_object* v___x_1984_; 
v___x_1984_ = lean_box(0);
return v___x_1984_;
}
}
LEAN_EXPORT uint8_t l_IO_instMinTaskState___lam__0(uint8_t v_x_1985_, uint8_t v_y_1986_){
_start:
{
uint8_t v___x_1987_; 
v___x_1987_ = l_IO_instOrdTaskState_ord(v_x_1985_, v_y_1986_);
if (v___x_1987_ == 2)
{
return v_y_1986_;
}
else
{
return v_x_1985_;
}
}
}
LEAN_EXPORT lean_object* l_IO_instMinTaskState___lam__0___boxed(lean_object* v_x_1988_, lean_object* v_y_1989_){
_start:
{
uint8_t v_x_boxed_1990_; uint8_t v_y_boxed_1991_; uint8_t v_res_1992_; lean_object* v_r_1993_; 
v_x_boxed_1990_ = lean_unbox(v_x_1988_);
v_y_boxed_1991_ = lean_unbox(v_y_1989_);
v_res_1992_ = l_IO_instMinTaskState___lam__0(v_x_boxed_1990_, v_y_boxed_1991_);
v_r_1993_ = lean_box(v_res_1992_);
return v_r_1993_;
}
}
LEAN_EXPORT uint8_t l_IO_instMaxTaskState___lam__0(uint8_t v_x_1996_, uint8_t v_y_1997_){
_start:
{
uint8_t v___x_1998_; 
v___x_1998_ = l_IO_instOrdTaskState_ord(v_x_1996_, v_y_1997_);
if (v___x_1998_ == 2)
{
return v_x_1996_;
}
else
{
return v_y_1997_;
}
}
}
LEAN_EXPORT lean_object* l_IO_instMaxTaskState___lam__0___boxed(lean_object* v_x_1999_, lean_object* v_y_2000_){
_start:
{
uint8_t v_x_boxed_2001_; uint8_t v_y_boxed_2002_; uint8_t v_res_2003_; lean_object* v_r_2004_; 
v_x_boxed_2001_ = lean_unbox(v_x_1999_);
v_y_boxed_2002_ = lean_unbox(v_y_2000_);
v_res_2003_ = l_IO_instMaxTaskState___lam__0(v_x_boxed_2001_, v_y_boxed_2002_);
v_r_2004_ = lean_box(v_res_2003_);
return v_r_2004_;
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_toString(uint8_t v_x_2010_){
_start:
{
switch(v_x_2010_)
{
case 0:
{
lean_object* v___x_2011_; 
v___x_2011_ = ((lean_object*)(l_IO_TaskState_toString___closed__0));
return v___x_2011_;
}
case 1:
{
lean_object* v___x_2012_; 
v___x_2012_ = ((lean_object*)(l_IO_TaskState_toString___closed__1));
return v___x_2012_;
}
case 2:
{
lean_object* v___x_2013_; 
v___x_2013_ = ((lean_object*)(l_IO_TaskState_toString___closed__2));
return v___x_2013_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_IO_TaskState_toString___boxed(lean_object* v_x_2014_){
_start:
{
uint8_t v_x_31__boxed_2015_; lean_object* v_res_2016_; 
v_x_31__boxed_2015_ = lean_unbox(v_x_2014_);
v_res_2016_ = l_IO_TaskState_toString(v_x_31__boxed_2015_);
return v_res_2016_;
}
}
LEAN_EXPORT lean_object* l_IO_getTaskState___boxed(lean_object* v_00_u03b1_2022_, lean_object* v_a_00___x40___internal___hyg_2023_, lean_object* v_a_00___x40___internal___hyg_2024_){
_start:
{
uint8_t v_res_2025_; lean_object* v_r_2026_; 
v_res_2025_ = lean_io_get_task_state(v_a_00___x40___internal___hyg_2023_);
lean_dec_ref(v_a_00___x40___internal___hyg_2023_);
v_r_2026_ = lean_box(v_res_2025_);
return v_r_2026_;
}
}
LEAN_EXPORT uint8_t l_IO_hasFinished___redArg(lean_object* v_task_2027_){
_start:
{
uint8_t v___x_2029_; 
v___x_2029_ = lean_io_get_task_state(v_task_2027_);
if (v___x_2029_ == 2)
{
uint8_t v___x_2030_; 
v___x_2030_ = 1;
return v___x_2030_;
}
else
{
uint8_t v___x_2031_; 
v___x_2031_ = 0;
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_IO_hasFinished___redArg___boxed(lean_object* v_task_2032_, lean_object* v_a_2033_){
_start:
{
uint8_t v_res_2034_; lean_object* v_r_2035_; 
v_res_2034_ = l_IO_hasFinished___redArg(v_task_2032_);
lean_dec_ref(v_task_2032_);
v_r_2035_ = lean_box(v_res_2034_);
return v_r_2035_;
}
}
LEAN_EXPORT uint8_t l_IO_hasFinished(lean_object* v_00_u03b1_2036_, lean_object* v_task_2037_){
_start:
{
uint8_t v___x_2039_; 
v___x_2039_ = lean_io_get_task_state(v_task_2037_);
if (v___x_2039_ == 2)
{
uint8_t v___x_2040_; 
v___x_2040_ = 1;
return v___x_2040_;
}
else
{
uint8_t v___x_2041_; 
v___x_2041_ = 0;
return v___x_2041_;
}
}
}
LEAN_EXPORT lean_object* l_IO_hasFinished___boxed(lean_object* v_00_u03b1_2042_, lean_object* v_task_2043_, lean_object* v_a_2044_){
_start:
{
uint8_t v_res_2045_; lean_object* v_r_2046_; 
v_res_2045_ = l_IO_hasFinished(v_00_u03b1_2042_, v_task_2043_);
lean_dec_ref(v_task_2043_);
v_r_2046_ = lean_box(v_res_2045_);
return v_r_2046_;
}
}
LEAN_EXPORT lean_object* l_IO_wait___boxed(lean_object* v_00_u03b1_2050_, lean_object* v_t_2051_, lean_object* v_a_00___x40___internal___hyg_2052_){
_start:
{
lean_object* v_res_2053_; 
v_res_2053_ = lean_io_wait(v_t_2051_);
return v_res_2053_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__12(void){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2080_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__10));
v___x_2081_ = l_Lean_mkAtom(v___x_2080_);
return v___x_2081_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__13(void){
_start:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2082_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__12, &l_IO_waitAny___auto__1___closed__12_once, _init_l_IO_waitAny___auto__1___closed__12);
v___x_2083_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2084_ = lean_array_push(v___x_2083_, v___x_2082_);
return v___x_2084_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__23(void){
_start:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2107_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__22));
v___x_2108_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2109_ = lean_array_push(v___x_2108_, v___x_2107_);
return v___x_2109_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__27(void){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2117_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__26));
v___x_2118_ = l_Lean_mkAtom(v___x_2117_);
return v___x_2118_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__28(void){
_start:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2119_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__27, &l_IO_waitAny___auto__1___closed__27_once, _init_l_IO_waitAny___auto__1___closed__27);
v___x_2120_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2121_ = lean_array_push(v___x_2120_, v___x_2119_);
return v___x_2121_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__29(void){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2122_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__28, &l_IO_waitAny___auto__1___closed__28_once, _init_l_IO_waitAny___auto__1___closed__28);
v___x_2123_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__25));
v___x_2124_ = lean_box(2);
v___x_2125_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2124_);
lean_ctor_set(v___x_2125_, 1, v___x_2123_);
lean_ctor_set(v___x_2125_, 2, v___x_2122_);
return v___x_2125_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__30(void){
_start:
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; 
v___x_2126_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__29, &l_IO_waitAny___auto__1___closed__29_once, _init_l_IO_waitAny___auto__1___closed__29);
v___x_2127_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2128_ = lean_array_push(v___x_2127_, v___x_2126_);
return v___x_2128_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__31(void){
_start:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v___x_2129_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__30, &l_IO_waitAny___auto__1___closed__30_once, _init_l_IO_waitAny___auto__1___closed__30);
v___x_2130_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__9));
v___x_2131_ = lean_box(2);
v___x_2132_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v___x_2130_);
lean_ctor_set(v___x_2132_, 2, v___x_2129_);
return v___x_2132_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__32(void){
_start:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2133_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__31, &l_IO_waitAny___auto__1___closed__31_once, _init_l_IO_waitAny___auto__1___closed__31);
v___x_2134_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__23, &l_IO_waitAny___auto__1___closed__23_once, _init_l_IO_waitAny___auto__1___closed__23);
v___x_2135_ = lean_array_push(v___x_2134_, v___x_2133_);
return v___x_2135_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__33(void){
_start:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2136_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__32, &l_IO_waitAny___auto__1___closed__32_once, _init_l_IO_waitAny___auto__1___closed__32);
v___x_2137_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__16));
v___x_2138_ = lean_box(2);
v___x_2139_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
lean_ctor_set(v___x_2139_, 1, v___x_2137_);
lean_ctor_set(v___x_2139_, 2, v___x_2136_);
return v___x_2139_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__34(void){
_start:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2140_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__33, &l_IO_waitAny___auto__1___closed__33_once, _init_l_IO_waitAny___auto__1___closed__33);
v___x_2141_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__13, &l_IO_waitAny___auto__1___closed__13_once, _init_l_IO_waitAny___auto__1___closed__13);
v___x_2142_ = lean_array_push(v___x_2141_, v___x_2140_);
return v___x_2142_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__35(void){
_start:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2143_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__34, &l_IO_waitAny___auto__1___closed__34_once, _init_l_IO_waitAny___auto__1___closed__34);
v___x_2144_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__11));
v___x_2145_ = lean_box(2);
v___x_2146_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2145_);
lean_ctor_set(v___x_2146_, 1, v___x_2144_);
lean_ctor_set(v___x_2146_, 2, v___x_2143_);
return v___x_2146_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__36(void){
_start:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2147_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__35, &l_IO_waitAny___auto__1___closed__35_once, _init_l_IO_waitAny___auto__1___closed__35);
v___x_2148_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2149_ = lean_array_push(v___x_2148_, v___x_2147_);
return v___x_2149_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__37(void){
_start:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2150_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__36, &l_IO_waitAny___auto__1___closed__36_once, _init_l_IO_waitAny___auto__1___closed__36);
v___x_2151_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__9));
v___x_2152_ = lean_box(2);
v___x_2153_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2152_);
lean_ctor_set(v___x_2153_, 1, v___x_2151_);
lean_ctor_set(v___x_2153_, 2, v___x_2150_);
return v___x_2153_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__38(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__37, &l_IO_waitAny___auto__1___closed__37_once, _init_l_IO_waitAny___auto__1___closed__37);
v___x_2155_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2156_ = lean_array_push(v___x_2155_, v___x_2154_);
return v___x_2156_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__39(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2157_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__38, &l_IO_waitAny___auto__1___closed__38_once, _init_l_IO_waitAny___auto__1___closed__38);
v___x_2158_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__7));
v___x_2159_ = lean_box(2);
v___x_2160_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
lean_ctor_set(v___x_2160_, 1, v___x_2158_);
lean_ctor_set(v___x_2160_, 2, v___x_2157_);
return v___x_2160_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__40(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2161_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__39, &l_IO_waitAny___auto__1___closed__39_once, _init_l_IO_waitAny___auto__1___closed__39);
v___x_2162_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__5));
v___x_2163_ = lean_array_push(v___x_2162_, v___x_2161_);
return v___x_2163_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1___closed__41(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2164_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__40, &l_IO_waitAny___auto__1___closed__40_once, _init_l_IO_waitAny___auto__1___closed__40);
v___x_2165_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__4));
v___x_2166_ = lean_box(2);
v___x_2167_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2166_);
lean_ctor_set(v___x_2167_, 1, v___x_2165_);
lean_ctor_set(v___x_2167_, 2, v___x_2164_);
return v___x_2167_;
}
}
static lean_object* _init_l_IO_waitAny___auto__1(void){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__41, &l_IO_waitAny___auto__1___closed__41_once, _init_l_IO_waitAny___auto__1___closed__41);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_IO_waitAny___boxed(lean_object* v_00_u03b1_2173_, lean_object* v_tasks_2174_, lean_object* v_h_2175_, lean_object* v_a_00___x40___internal___hyg_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = lean_io_wait_any(v_tasks_2174_);
lean_dec(v_tasks_2174_);
return v_res_2177_;
}
}
static lean_object* _init_l_IO_waitAny_x27___auto__1(void){
_start:
{
lean_object* v___x_2178_; 
v___x_2178_ = lean_obj_once(&l_IO_waitAny___auto__1___closed__41, &l_IO_waitAny___auto__1___closed__41_once, _init_l_IO_waitAny___auto__1___closed__41);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg___lam__0(lean_object* v___x_2179_, lean_object* v_a_2180_){
_start:
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2179_);
lean_ctor_set(v___x_2181_, 1, v_a_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg(lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
if (!lean_is_scalar(v_a_2182_))
{
lean_object* v_head_2185_; lean_object* v_tail_2186_; lean_object* v___x_2187_; lean_object* v___f_2188_; lean_object* v___x_2189_; uint8_t v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
v_head_2185_ = lean_ctor_get(v_a_2182_, 0);
lean_inc(v_head_2185_);
v_tail_2186_ = lean_ctor_get(v_a_2182_, 1);
lean_inc(v_tail_2186_);
lean_dec_ref_known(v_a_2182_, 2);
v___x_2187_ = lean_array_get_size(v_a_2183_);
v___f_2188_ = lean_alloc_closure((void*)(l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2188_, 0, v___x_2187_);
v___x_2189_ = lean_unsigned_to_nat(0u);
v___x_2190_ = 1;
v___x_2191_ = lean_task_map(v___f_2188_, v_head_2185_, v___x_2189_, v___x_2190_);
v___x_2192_ = lean_array_push(v_a_2183_, v___x_2191_);
v_a_2182_ = v_tail_2186_;
v_a_2183_ = v___x_2192_;
goto _start;
}
else
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_array_to_list(v_a_2183_);
return v___x_2184_;
}
}
}
LEAN_EXPORT lean_object* l_IO_waitAny_x27___redArg(lean_object* v_tasks_2196_){
_start:
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_fst_2201_; lean_object* v_snd_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2210_; 
v___x_2198_ = ((lean_object*)(l_IO_waitAny_x27___redArg___closed__0));
lean_inc(v_tasks_2196_);
v___x_2199_ = l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg(v_tasks_2196_, v___x_2198_);
v___x_2200_ = lean_io_wait_any(v___x_2199_);
lean_dec(v___x_2199_);
v_fst_2201_ = lean_ctor_get(v___x_2200_, 0);
v_snd_2202_ = lean_ctor_get(v___x_2200_, 1);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2204_ = v___x_2200_;
v_isShared_2205_ = v_isSharedCheck_2210_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_snd_2202_);
lean_inc(v_fst_2201_);
lean_dec(v___x_2200_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2210_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
lean_inc(v_tasks_2196_);
v___x_2206_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_box(0), v_tasks_2196_, v_tasks_2196_, v_fst_2201_, v___x_2198_);
lean_dec(v_tasks_2196_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 1, v___x_2206_);
lean_ctor_set(v___x_2204_, 0, v_snd_2202_);
v___x_2208_ = v___x_2204_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_snd_2202_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_waitAny_x27___redArg___boxed(lean_object* v_tasks_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_IO_waitAny_x27___redArg(v_tasks_2211_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l_IO_waitAny_x27(lean_object* v_00_u03b1_2214_, lean_object* v_tasks_2215_, lean_object* v_h_2216_){
_start:
{
lean_object* v___x_2218_; 
v___x_2218_ = l_IO_waitAny_x27___redArg(v_tasks_2215_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_IO_waitAny_x27___boxed(lean_object* v_00_u03b1_2219_, lean_object* v_tasks_2220_, lean_object* v_h_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_IO_waitAny_x27(v_00_u03b1_2219_, v_tasks_2220_, v_h_2221_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0(lean_object* v_00_u03b1_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_){
_start:
{
lean_object* v___x_2227_; 
v___x_2227_ = l_List_mapIdx_go___at___00IO_waitAny_x27_spec__0___redArg(v_a_2225_, v_a_2226_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_IO_getNumHeartbeats___boxed(lean_object* v_a_00___x40___internal___hyg_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = lean_io_get_num_heartbeats();
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_IO_setNumHeartbeats___boxed(lean_object* v_count_2233_, lean_object* v_a_00___x40___internal___hyg_2234_){
_start:
{
lean_object* v_res_2235_; 
v_res_2235_ = lean_io_set_heartbeats(v_count_2233_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_IO_addHeartbeats(lean_object* v_count_2236_){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2238_ = lean_io_get_num_heartbeats();
v___x_2239_ = lean_nat_add(v___x_2238_, v_count_2236_);
lean_dec(v___x_2238_);
v___x_2240_ = lean_io_set_heartbeats(v___x_2239_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_IO_addHeartbeats___boxed(lean_object* v_count_2241_, lean_object* v_a_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_IO_addHeartbeats(v_count_2241_);
lean_dec(v_count_2241_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorIdx___impl(uint8_t v_x_2244_){
_start:
{
lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2245_ = lean_box(v_x_2244_);
v___x_2246_ = lean_obj_tag_nat(v___x_2245_);
lean_dec(v___x_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorIdx___impl___boxed(lean_object* v_x_2247_){
_start:
{
uint8_t v_x_4__boxed_2248_; lean_object* v_res_2249_; 
v_x_4__boxed_2248_ = lean_unbox(v_x_2247_);
v_res_2249_ = l_IO_FS_Mode_ctorIdx___impl(v_x_4__boxed_2248_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___redArg(lean_object* v_k_2250_){
_start:
{
lean_inc(v_k_2250_);
return v_k_2250_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___redArg___boxed(lean_object* v_k_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l_IO_FS_Mode_ctorElim___redArg(v_k_2251_);
lean_dec(v_k_2251_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim(lean_object* v_motive_2253_, lean_object* v_ctorIdx_2254_, uint8_t v_t_2255_, lean_object* v_h_2256_, lean_object* v_k_2257_){
_start:
{
lean_inc(v_k_2257_);
return v_k_2257_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_ctorElim___boxed(lean_object* v_motive_2258_, lean_object* v_ctorIdx_2259_, lean_object* v_t_2260_, lean_object* v_h_2261_, lean_object* v_k_2262_){
_start:
{
uint8_t v_t_boxed_2263_; lean_object* v_res_2264_; 
v_t_boxed_2263_ = lean_unbox(v_t_2260_);
v_res_2264_ = l_IO_FS_Mode_ctorElim(v_motive_2258_, v_ctorIdx_2259_, v_t_boxed_2263_, v_h_2261_, v_k_2262_);
lean_dec(v_k_2262_);
lean_dec(v_ctorIdx_2259_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___redArg(lean_object* v_read_2265_){
_start:
{
lean_inc(v_read_2265_);
return v_read_2265_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___redArg___boxed(lean_object* v_read_2266_){
_start:
{
lean_object* v_res_2267_; 
v_res_2267_ = l_IO_FS_Mode_read_elim___redArg(v_read_2266_);
lean_dec(v_read_2266_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim(lean_object* v_motive_2268_, uint8_t v_t_2269_, lean_object* v_h_2270_, lean_object* v_read_2271_){
_start:
{
lean_inc(v_read_2271_);
return v_read_2271_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_read_elim___boxed(lean_object* v_motive_2272_, lean_object* v_t_2273_, lean_object* v_h_2274_, lean_object* v_read_2275_){
_start:
{
uint8_t v_t_boxed_2276_; lean_object* v_res_2277_; 
v_t_boxed_2276_ = lean_unbox(v_t_2273_);
v_res_2277_ = l_IO_FS_Mode_read_elim(v_motive_2272_, v_t_boxed_2276_, v_h_2274_, v_read_2275_);
lean_dec(v_read_2275_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___redArg(lean_object* v_write_2278_){
_start:
{
lean_inc(v_write_2278_);
return v_write_2278_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___redArg___boxed(lean_object* v_write_2279_){
_start:
{
lean_object* v_res_2280_; 
v_res_2280_ = l_IO_FS_Mode_write_elim___redArg(v_write_2279_);
lean_dec(v_write_2279_);
return v_res_2280_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim(lean_object* v_motive_2281_, uint8_t v_t_2282_, lean_object* v_h_2283_, lean_object* v_write_2284_){
_start:
{
lean_inc(v_write_2284_);
return v_write_2284_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_write_elim___boxed(lean_object* v_motive_2285_, lean_object* v_t_2286_, lean_object* v_h_2287_, lean_object* v_write_2288_){
_start:
{
uint8_t v_t_boxed_2289_; lean_object* v_res_2290_; 
v_t_boxed_2289_ = lean_unbox(v_t_2286_);
v_res_2290_ = l_IO_FS_Mode_write_elim(v_motive_2285_, v_t_boxed_2289_, v_h_2287_, v_write_2288_);
lean_dec(v_write_2288_);
return v_res_2290_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___redArg(lean_object* v_writeNew_2291_){
_start:
{
lean_inc(v_writeNew_2291_);
return v_writeNew_2291_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___redArg___boxed(lean_object* v_writeNew_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l_IO_FS_Mode_writeNew_elim___redArg(v_writeNew_2292_);
lean_dec(v_writeNew_2292_);
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim(lean_object* v_motive_2294_, uint8_t v_t_2295_, lean_object* v_h_2296_, lean_object* v_writeNew_2297_){
_start:
{
lean_inc(v_writeNew_2297_);
return v_writeNew_2297_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_writeNew_elim___boxed(lean_object* v_motive_2298_, lean_object* v_t_2299_, lean_object* v_h_2300_, lean_object* v_writeNew_2301_){
_start:
{
uint8_t v_t_boxed_2302_; lean_object* v_res_2303_; 
v_t_boxed_2302_ = lean_unbox(v_t_2299_);
v_res_2303_ = l_IO_FS_Mode_writeNew_elim(v_motive_2298_, v_t_boxed_2302_, v_h_2300_, v_writeNew_2301_);
lean_dec(v_writeNew_2301_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___redArg(lean_object* v_readWrite_2304_){
_start:
{
lean_inc(v_readWrite_2304_);
return v_readWrite_2304_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___redArg___boxed(lean_object* v_readWrite_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l_IO_FS_Mode_readWrite_elim___redArg(v_readWrite_2305_);
lean_dec(v_readWrite_2305_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim(lean_object* v_motive_2307_, uint8_t v_t_2308_, lean_object* v_h_2309_, lean_object* v_readWrite_2310_){
_start:
{
lean_inc(v_readWrite_2310_);
return v_readWrite_2310_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_readWrite_elim___boxed(lean_object* v_motive_2311_, lean_object* v_t_2312_, lean_object* v_h_2313_, lean_object* v_readWrite_2314_){
_start:
{
uint8_t v_t_boxed_2315_; lean_object* v_res_2316_; 
v_t_boxed_2315_ = lean_unbox(v_t_2312_);
v_res_2316_ = l_IO_FS_Mode_readWrite_elim(v_motive_2311_, v_t_boxed_2315_, v_h_2313_, v_readWrite_2314_);
lean_dec(v_readWrite_2314_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___redArg(lean_object* v_append_2317_){
_start:
{
lean_inc(v_append_2317_);
return v_append_2317_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___redArg___boxed(lean_object* v_append_2318_){
_start:
{
lean_object* v_res_2319_; 
v_res_2319_ = l_IO_FS_Mode_append_elim___redArg(v_append_2318_);
lean_dec(v_append_2318_);
return v_res_2319_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim(lean_object* v_motive_2320_, uint8_t v_t_2321_, lean_object* v_h_2322_, lean_object* v_append_2323_){
_start:
{
lean_inc(v_append_2323_);
return v_append_2323_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Mode_append_elim___boxed(lean_object* v_motive_2324_, lean_object* v_t_2325_, lean_object* v_h_2326_, lean_object* v_append_2327_){
_start:
{
uint8_t v_t_boxed_2328_; lean_object* v_res_2329_; 
v_t_boxed_2328_ = lean_unbox(v_t_2325_);
v_res_2329_ = l_IO_FS_Mode_append_elim(v_motive_2324_, v_t_boxed_2328_, v_h_2326_, v_append_2327_);
lean_dec(v_append_2327_);
return v_res_2329_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__0(){
_start:
{
lean_object* v___x_2334_; uint8_t v_tag_2335_; 
v___x_2334_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___lam__0___closed__1));
v_tag_2335_ = 1;
struct lean_results_1 _res = {v___x_2334_, v_tag_2335_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__0___boxed(lean_object* v___y_2336_){
_start:
{
lean_object* v_res_2337_; 
{
struct lean_results_1 _res = l_IO_FS_instInhabitedStream_default___lam__0();
v_res_2337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2337_, 0, _res.v0);
}
return v_res_2337_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__1(){
_start:
{
lean_object* v___x_2339_; uint8_t v_tag_2340_; 
v___x_2339_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___lam__0___closed__1));
v_tag_2340_ = 1;
struct lean_results_1 _res = {v___x_2339_, v_tag_2340_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__1___boxed(lean_object* v___y_2341_){
_start:
{
lean_object* v_res_2342_; 
{
struct lean_results_1 _res = l_IO_FS_instInhabitedStream_default___lam__1();
v_res_2342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2342_, 0, _res.v0);
}
return v_res_2342_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__2(lean_object* v_x_2343_){
_start:
{
lean_object* v___x_2345_; uint8_t v_tag_2346_; 
v___x_2345_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___lam__0___closed__1));
v_tag_2346_ = 1;
struct lean_results_1 _res = {v___x_2345_, v_tag_2346_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__2___boxed(lean_object* v_x_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_res_2349_; 
{
struct lean_results_1 _res = l_IO_FS_instInhabitedStream_default___lam__2(v_x_2347_);
v_res_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2349_, 0, _res.v0);
}
lean_dec_ref(v_x_2347_);
return v_res_2349_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__3(lean_object* v_x_2350_){
_start:
{
lean_object* v___x_2352_; uint8_t v_tag_2353_; 
v___x_2352_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___lam__0___closed__1));
v_tag_2353_ = 1;
struct lean_results_1 _res = {v___x_2352_, v_tag_2353_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__3___boxed(lean_object* v_x_2354_, lean_object* v___y_2355_){
_start:
{
lean_object* v_res_2356_; 
{
struct lean_results_1 _res = l_IO_FS_instInhabitedStream_default___lam__3(v_x_2354_);
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
lean_dec_ref(v_x_2354_);
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_instInhabitedStream_default___lam__4(size_t v_x_2357_){
_start:
{
lean_object* v___x_2359_; uint8_t v_tag_2360_; 
v___x_2359_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___lam__0___closed__1));
v_tag_2360_ = 1;
struct lean_results_1 _res = {v___x_2359_, v_tag_2360_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__4___boxed(lean_object* v_x_2361_, lean_object* v___y_2362_){
_start:
{
size_t v_x_187__boxed_2363_; lean_object* v_res_2364_; 
v_x_187__boxed_2363_ = lean_unbox_usize(v_x_2361_);
lean_dec(v_x_2361_);
{
struct lean_results_1 _res = l_IO_FS_instInhabitedStream_default___lam__4(v_x_187__boxed_2363_);
v_res_2364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2364_, 0, _res.v0);
}
return v_res_2364_;
}
}
LEAN_EXPORT uint8_t l_IO_FS_instInhabitedStream_default___lam__5(uint8_t v___x_2365_){
_start:
{
return v___x_2365_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instInhabitedStream_default___lam__5___boxed(lean_object* v___x_2367_, lean_object* v___y_2368_){
_start:
{
uint8_t v___x_198__boxed_2369_; uint8_t v_res_2370_; lean_object* v_r_2371_; 
v___x_198__boxed_2369_ = lean_unbox(v___x_2367_);
v_res_2370_ = l_IO_FS_instInhabitedStream_default___lam__5(v___x_198__boxed_2369_);
v_r_2371_ = lean_box(v_res_2370_);
return v_r_2371_;
}
}
LEAN_EXPORT lean_object* l_IO_getStdin___boxed(lean_object* v_a_00___x40___internal___hyg_2390_){
_start:
{
lean_object* v_res_2391_; 
v_res_2391_ = lean_get_stdin();
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l_IO_getStdout___boxed(lean_object* v_a_00___x40___internal___hyg_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = lean_get_stdout();
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_IO_getStderr___boxed(lean_object* v_a_00___x40___internal___hyg_2396_){
_start:
{
lean_object* v_res_2397_; 
v_res_2397_ = lean_get_stderr();
return v_res_2397_;
}
}
LEAN_EXPORT lean_object* l_IO_setStdin___boxed(lean_object* v_a_00___x40___internal___hyg_2400_, lean_object* v_a_00___x40___internal___hyg_2401_){
_start:
{
lean_object* v_res_2402_; 
v_res_2402_ = lean_get_set_stdin(v_a_00___x40___internal___hyg_2400_);
return v_res_2402_;
}
}
LEAN_EXPORT lean_object* l_IO_setStdout___boxed(lean_object* v_a_00___x40___internal___hyg_2405_, lean_object* v_a_00___x40___internal___hyg_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = lean_get_set_stdout(v_a_00___x40___internal___hyg_2405_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l_IO_setStderr___boxed(lean_object* v_a_00___x40___internal___hyg_2410_, lean_object* v_a_00___x40___internal___hyg_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = lean_get_set_stderr(v_a_00___x40___internal___hyg_2410_);
return v_res_2412_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_iterate___redArg(lean_object* v_a_2413_, lean_object* v_f_2414_){
_start:
{
lean_object* v___x_2416_; 
lean_inc_ref(v_f_2414_);
v___x_2416_ = lean_apply_2(v_f_2414_, v_a_2413_, lean_box(0));
if (lean_ptr_tag(v___x_2416_) == 0)
{
lean_object* v_a_2417_; 
v_a_2417_ = lean_ctor_get(v___x_2416_, 0);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2416_, 1);
if (lean_obj_tag(v_a_2417_) == 0)
{
lean_object* v_val_2418_; 
v_val_2418_ = lean_ctor_get(v_a_2417_, 0);
lean_inc(v_val_2418_);
lean_dec_ref_known(v_a_2417_, 1);
v_a_2413_ = v_val_2418_;
goto _start;
}
else
{
lean_object* v_val_2421_; uint8_t v_tag_2422_; 
lean_dec_ref(v_f_2414_);
v_val_2421_ = lean_ctor_get(v_a_2417_, 0);
lean_inc(v_val_2421_);
lean_dec_ref_known(v_a_2417_, 1);
v_tag_2422_ = 0;
struct lean_results_1 _res = {v_val_2421_, v_tag_2422_};
return _res;
}
}
else
{
lean_object* v_a_2423_; uint8_t v_tag_2424_; 
lean_dec_ref(v_f_2414_);
v_a_2423_ = lean_ctor_get(v___x_2416_, 0);
lean_inc(v_a_2423_);
lean_dec_ref_known(v___x_2416_, 1);
v_tag_2424_ = 1;
struct lean_results_1 _res = {v_a_2423_, v_tag_2424_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_iterate___redArg___boxed(lean_object* v_a_2425_, lean_object* v_f_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v_res_2428_; 
{
struct lean_results_1 _res = l_IO_iterate___redArg(v_a_2425_, v_f_2426_);
v_res_2428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2428_, 0, _res.v0);
}
return v_res_2428_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_iterate(lean_object* v_00_u03b1_2429_, lean_object* v_00_u03b2_2430_, lean_object* v_a_2431_, lean_object* v_f_2432_){
_start:
{
return l_IO_iterate___redArg(v_a_2431_, v_f_2432_);
}
}
LEAN_EXPORT lean_object* l_IO_iterate___boxed(lean_object* v_00_u03b1_2436_, lean_object* v_00_u03b2_2437_, lean_object* v_a_2438_, lean_object* v_f_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_res_2441_; 
{
struct lean_results_1 _res = l_IO_iterate(v_00_u03b1_2436_, v_00_u03b2_2437_, v_a_2438_, v_f_2439_);
v_res_2441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2441_, 0, _res.v0);
}
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_mk___boxed(lean_object* v_fn_2445_, lean_object* v_mode_2446_, lean_object* v_a_00___x40___internal___hyg_2447_){
_start:
{
uint8_t v_mode_boxed_2448_; lean_object* v_res_2449_; 
v_mode_boxed_2448_ = lean_unbox(v_mode_2446_);
v_res_2449_ = lean_io_prim_handle_mk(v_fn_2445_, v_mode_boxed_2448_);
lean_dec_ref(v_fn_2445_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_lock___boxed(lean_object* v_h_2453_, lean_object* v_exclusive_2454_, lean_object* v_a_00___x40___internal___hyg_2455_){
_start:
{
uint8_t v_exclusive_boxed_2456_; lean_object* v_res_2457_; 
v_exclusive_boxed_2456_ = lean_unbox(v_exclusive_2454_);
v_res_2457_ = lean_io_prim_handle_lock(v_h_2453_, v_exclusive_boxed_2456_);
lean_dec(v_h_2453_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_tryLock___boxed(lean_object* v_h_2461_, lean_object* v_exclusive_2462_, lean_object* v_a_00___x40___internal___hyg_2463_){
_start:
{
uint8_t v_exclusive_boxed_2464_; lean_object* v_res_2465_; 
v_exclusive_boxed_2464_ = lean_unbox(v_exclusive_2462_);
v_res_2465_ = lean_io_prim_handle_try_lock(v_h_2461_, v_exclusive_boxed_2464_);
lean_dec(v_h_2461_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_unlock___boxed(lean_object* v_h_2468_, lean_object* v_a_00___x40___internal___hyg_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = lean_io_prim_handle_unlock(v_h_2468_);
lean_dec(v_h_2468_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_isTty___boxed(lean_object* v_h_2473_, lean_object* v_a_00___x40___internal___hyg_2474_){
_start:
{
uint8_t v_res_2475_; lean_object* v_r_2476_; 
v_res_2475_ = lean_io_prim_handle_is_tty(v_h_2473_);
lean_dec(v_h_2473_);
v_r_2476_ = lean_box(v_res_2475_);
return v_r_2476_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_flush___boxed(lean_object* v_h_2479_, lean_object* v_a_00___x40___internal___hyg_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = lean_io_prim_handle_flush(v_h_2479_);
lean_dec(v_h_2479_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_rewind___boxed(lean_object* v_h_2484_, lean_object* v_a_00___x40___internal___hyg_2485_){
_start:
{
lean_object* v_res_2486_; 
v_res_2486_ = lean_io_prim_handle_rewind(v_h_2484_);
lean_dec(v_h_2484_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_truncate___boxed(lean_object* v_h_2489_, lean_object* v_a_00___x40___internal___hyg_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = lean_io_prim_handle_truncate(v_h_2489_);
lean_dec(v_h_2489_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_read___boxed(lean_object* v_h_2495_, lean_object* v_bytes_2496_, lean_object* v_a_00___x40___internal___hyg_2497_){
_start:
{
size_t v_bytes_boxed_2498_; lean_object* v_res_2499_; 
v_bytes_boxed_2498_ = lean_unbox_usize(v_bytes_2496_);
lean_dec(v_bytes_2496_);
v_res_2499_ = lean_io_prim_handle_read(v_h_2495_, v_bytes_boxed_2498_);
lean_dec(v_h_2495_);
return v_res_2499_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_write___boxed(lean_object* v_h_2503_, lean_object* v_buffer_2504_, lean_object* v_a_00___x40___internal___hyg_2505_){
_start:
{
lean_object* v_res_2506_; 
v_res_2506_ = lean_io_prim_handle_write(v_h_2503_, v_buffer_2504_);
lean_dec_ref(v_buffer_2504_);
lean_dec(v_h_2503_);
return v_res_2506_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_getLine___boxed(lean_object* v_h_2509_, lean_object* v_a_00___x40___internal___hyg_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = lean_io_prim_handle_get_line(v_h_2509_);
lean_dec(v_h_2509_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_putStr___boxed(lean_object* v_h_2515_, lean_object* v_s_2516_, lean_object* v_a_00___x40___internal___hyg_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = lean_io_prim_handle_put_str(v_h_2515_, v_s_2516_);
lean_dec_ref(v_s_2516_);
lean_dec(v_h_2515_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_realPath___boxed(lean_object* v_fname_2521_, lean_object* v_a_00___x40___internal___hyg_2522_){
_start:
{
lean_object* v_res_2523_; 
v_res_2523_ = lean_io_realpath(v_fname_2521_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_removeFile___boxed(lean_object* v_fname_2526_, lean_object* v_a_00___x40___internal___hyg_2527_){
_start:
{
lean_object* v_res_2528_; 
v_res_2528_ = lean_io_remove_file(v_fname_2526_);
lean_dec_ref(v_fname_2526_);
return v_res_2528_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_removeDir___boxed(lean_object* v_a_00___x40___internal___hyg_2531_, lean_object* v_a_00___x40___internal___hyg_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = lean_io_remove_dir(v_a_00___x40___internal___hyg_2531_);
lean_dec_ref(v_a_00___x40___internal___hyg_2531_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_createDir___boxed(lean_object* v_a_00___x40___internal___hyg_2536_, lean_object* v_a_00___x40___internal___hyg_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = lean_io_create_dir(v_a_00___x40___internal___hyg_2536_);
lean_dec_ref(v_a_00___x40___internal___hyg_2536_);
return v_res_2538_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_rename___boxed(lean_object* v_old_2542_, lean_object* v_new_2543_, lean_object* v_a_00___x40___internal___hyg_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = lean_io_rename(v_old_2542_, v_new_2543_);
lean_dec_ref(v_new_2543_);
lean_dec_ref(v_old_2542_);
return v_res_2545_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_renameIfNew___boxed(lean_object* v_old_2549_, lean_object* v_new_2550_, lean_object* v_a_00___x40___internal___hyg_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = lean_io_rename_if_new(v_old_2549_, v_new_2550_);
lean_dec_ref(v_new_2550_);
lean_dec_ref(v_old_2549_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_hardLink___boxed(lean_object* v_orig_2556_, lean_object* v_link_2557_, lean_object* v_a_00___x40___internal___hyg_2558_){
_start:
{
lean_object* v_res_2559_; 
v_res_2559_ = lean_io_hard_link(v_orig_2556_, v_link_2557_);
lean_dec_ref(v_link_2557_);
lean_dec_ref(v_orig_2556_);
return v_res_2559_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_createTempFile___boxed(lean_object* v_a_00___x40___internal___hyg_2561_){
_start:
{
lean_object* v_res_2562_; 
v_res_2562_ = lean_io_create_tempfile();
return v_res_2562_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_createTempDir___boxed(lean_object* v_a_00___x40___internal___hyg_2564_){
_start:
{
lean_object* v_res_2565_; 
v_res_2565_ = lean_io_create_tempdir();
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l_IO_getEnv___boxed(lean_object* v_var_2568_, lean_object* v_a_00___x40___internal___hyg_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = lean_io_getenv(v_var_2568_);
lean_dec_ref(v_var_2568_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l_IO_appPath___boxed(lean_object* v_a_00___x40___internal___hyg_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = lean_io_app_path();
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l_IO_currentDir___boxed(lean_object* v_a_00___x40___internal___hyg_2575_){
_start:
{
lean_object* v_res_2576_; 
v_res_2576_ = lean_io_current_dir();
return v_res_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withFile___redArg(lean_object* v_fn_2577_, uint8_t v_mode_2578_, lean_object* v_f_2579_){
_start:
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_io_prim_handle_mk(v_fn_2577_, v_mode_2578_);
if (lean_ptr_tag(v___x_2581_) == 0)
{
lean_object* v_a_2582_; lean_object* v___x_2583_; 
v_a_2582_ = lean_ctor_get(v___x_2581_, 0);
lean_inc(v_a_2582_);
lean_dec_ref_known(v___x_2581_, 1);
v___x_2583_ = lean_apply_2(v_f_2579_, v_a_2582_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2583_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2583_);
lean_dec_ref(v___x_2583_);
return _res;
}
else
{
lean_object* v_a_2584_; uint8_t v_tag_2585_; 
lean_dec_ref(v_f_2579_);
v_a_2584_ = lean_ctor_get(v___x_2581_, 0);
lean_inc(v_a_2584_);
lean_dec_ref_known(v___x_2581_, 1);
v_tag_2585_ = 1;
struct lean_results_1 _res = {v_a_2584_, v_tag_2585_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withFile___redArg___boxed(lean_object* v_fn_2586_, lean_object* v_mode_2587_, lean_object* v_f_2588_, lean_object* v_a_2589_){
_start:
{
uint8_t v_mode_boxed_2590_; lean_object* v_res_2591_; 
v_mode_boxed_2590_ = lean_unbox(v_mode_2587_);
{
struct lean_results_1 _res = l_IO_FS_withFile___redArg(v_fn_2586_, v_mode_boxed_2590_, v_f_2588_);
v_res_2591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2591_, 0, _res.v0);
}
lean_dec_ref(v_fn_2586_);
return v_res_2591_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withFile(lean_object* v_00_u03b1_2592_, lean_object* v_fn_2593_, uint8_t v_mode_2594_, lean_object* v_f_2595_){
_start:
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_io_prim_handle_mk(v_fn_2593_, v_mode_2594_);
if (lean_ptr_tag(v___x_2597_) == 0)
{
lean_object* v_a_2598_; lean_object* v___x_2599_; 
v_a_2598_ = lean_ctor_get(v___x_2597_, 0);
lean_inc(v_a_2598_);
lean_dec_ref_known(v___x_2597_, 1);
v___x_2599_ = lean_apply_2(v_f_2595_, v_a_2598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2599_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2599_);
lean_dec_ref(v___x_2599_);
return _res;
}
else
{
lean_object* v_a_2600_; uint8_t v_tag_2601_; 
lean_dec_ref(v_f_2595_);
v_a_2600_ = lean_ctor_get(v___x_2597_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___x_2597_, 1);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v_a_2600_, v_tag_2601_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withFile___boxed(lean_object* v_00_u03b1_2602_, lean_object* v_fn_2603_, lean_object* v_mode_2604_, lean_object* v_f_2605_, lean_object* v_a_2606_){
_start:
{
uint8_t v_mode_boxed_2607_; lean_object* v_res_2608_; 
v_mode_boxed_2607_ = lean_unbox(v_mode_2604_);
{
struct lean_results_1 _res = l_IO_FS_withFile(v_00_u03b1_2602_, v_fn_2603_, v_mode_boxed_2607_, v_f_2605_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec_ref(v_fn_2603_);
return v_res_2608_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_putStrLn(lean_object* v_h_2609_, lean_object* v_s_2610_){
_start:
{
uint32_t v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2612_ = 10;
v___x_2613_ = lean_string_push(v_s_2610_, v___x_2612_);
v___x_2614_ = lean_io_prim_handle_put_str(v_h_2609_, v___x_2613_);
lean_dec_ref(v___x_2613_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2614_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2614_);
lean_dec_ref(v___x_2614_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_putStrLn___boxed(lean_object* v_h_2615_, lean_object* v_s_2616_, lean_object* v_a_2617_){
_start:
{
lean_object* v_res_2618_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_putStrLn(v_h_2615_, v_s_2616_);
v_res_2618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2618_, 0, _res.v0);
}
lean_dec(v_h_2615_);
return v_res_2618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(lean_object* v_h_2619_, lean_object* v_acc_2620_){
_start:
{
size_t v___x_2622_; lean_object* v___x_2623_; 
v___x_2622_ = ((size_t)1024ULL);
v___x_2623_ = lean_io_prim_handle_read(v_h_2619_, v___x_2622_);
if (lean_ptr_tag(v___x_2623_) == 0)
{
lean_object* v_a_2624_; uint8_t v___x_2625_; 
v_a_2624_ = lean_ctor_get(v___x_2623_, 0);
lean_inc(v_a_2624_);
lean_dec_ref_known(v___x_2623_, 1);
v___x_2625_ = l_ByteArray_isEmpty(v_a_2624_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2626_ = lean_unsigned_to_nat(0u);
v___x_2627_ = lean_byte_array_size(v_acc_2620_);
v___x_2628_ = lean_byte_array_size(v_a_2624_);
v___x_2629_ = lean_byte_array_copy_slice(v_a_2624_, v___x_2626_, v_acc_2620_, v___x_2627_, v___x_2628_, v___x_2625_);
lean_dec(v_a_2624_);
v_acc_2620_ = v___x_2629_;
goto _start;
}
else
{
uint8_t v_tag_2632_; 
lean_dec(v_a_2624_);
v_tag_2632_ = 0;
struct lean_results_1 _res = {v_acc_2620_, v_tag_2632_};
return _res;
}
}
else
{
lean_dec_ref(v_acc_2620_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2623_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2623_);
lean_dec_ref(v___x_2623_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop___boxed(lean_object* v_h_2633_, lean_object* v_acc_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v_res_2636_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(v_h_2633_, v_acc_2634_);
v_res_2636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2636_, 0, _res.v0);
}
lean_dec(v_h_2633_);
return v_res_2636_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readBinToEndInto(lean_object* v_h_2637_, lean_object* v_buf_2638_){
_start:
{
return l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(v_h_2637_, v_buf_2638_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_readBinToEndInto___boxed(lean_object* v_h_2642_, lean_object* v_buf_2643_, lean_object* v_a_2644_){
_start:
{
lean_object* v_res_2645_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEndInto(v_h_2642_, v_buf_2643_);
v_res_2645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2645_, 0, _res.v0);
}
lean_dec(v_h_2642_);
return v_res_2645_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readBinToEnd(lean_object* v_h_2646_){
_start:
{
lean_object* v___x_2648_; 
v___x_2648_ = l_ByteArray_empty;
return l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(v_h_2646_, v___x_2648_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_readBinToEnd___boxed(lean_object* v_h_2651_, lean_object* v_a_2652_){
_start:
{
lean_object* v_res_2653_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEnd(v_h_2651_);
v_res_2653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2653_, 0, _res.v0);
}
lean_dec(v_h_2651_);
return v_res_2653_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_readToEnd(lean_object* v_h_2657_){
_start:
{
lean_object* v___y_2659_; uint8_t v___y_2660_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEnd(v_h_2657_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
if (v___y_2660_ == 0)
{
uint8_t v___x_2661_; 
v___x_2661_ = lean_string_validate_utf8(v___y_2659_);
if (v___x_2661_ == 0)
{
lean_object* v___x_2662_; uint8_t v_tag_2663_; 
lean_dec(v___y_2659_);
v___x_2662_ = ((lean_object*)(l_IO_FS_Handle_readToEnd___closed__1));
v_tag_2663_ = 1;
struct lean_results_1 _res = {v___x_2662_, v_tag_2663_};
return _res;
}
else
{
lean_object* v___x_2664_; uint8_t v_tag_2665_; 
v___x_2664_ = lean_string_from_utf8_unchecked(v___y_2659_);
v_tag_2665_ = 0;
struct lean_results_1 _res = {v___x_2664_, v_tag_2665_};
return _res;
}
}
else
{
uint8_t v_tag_2666_; 
v_tag_2666_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2666_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_readToEnd___boxed(lean_object* v_h_2667_, lean_object* v_a_2668_){
_start:
{
lean_object* v_res_2669_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_readToEnd(v_h_2667_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec(v_h_2667_);
return v_res_2669_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Handle_lines_read(lean_object* v_h_2670_, lean_object* v_lines_2671_){
_start:
{
lean_object* v___x_2673_; 
v___x_2673_ = lean_io_prim_handle_get_line(v_h_2670_);
if (lean_ptr_tag(v___x_2673_) == 0)
{
lean_object* v_a_2674_; lean_object* v___y_2676_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; uint32_t v___y_2684_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; uint32_t v___y_2697_; lean_object* v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v_a_2674_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2674_);
lean_dec_ref_known(v___x_2673_, 1);
v___x_2716_ = lean_string_utf8_byte_size(v_a_2674_);
v___x_2717_ = lean_unsigned_to_nat(0u);
v___x_2718_ = lean_nat_dec_eq(v___x_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_object* v___x_2719_; lean_object* v___x_2720_; 
lean_inc(v_a_2674_);
v___x_2719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2719_, 0, v_a_2674_);
lean_ctor_set(v___x_2719_, 1, v___x_2717_);
lean_ctor_set(v___x_2719_, 2, v___x_2716_);
v___x_2720_ = l_String_Slice_Pos_prev_x3f(v___x_2719_, v___x_2716_);
lean_dec_ref_known(v___x_2719_, 3);
if (!lean_is_scalar(v___x_2720_))
{
lean_object* v_val_2721_; uint8_t v_decide_2722_; 
v_val_2721_ = lean_ctor_get(v___x_2720_, 0);
lean_inc(v_val_2721_);
lean_dec_ref_known(v___x_2720_, 1);
v_decide_2722_ = lean_nat_dec_eq(v_val_2721_, v___x_2716_);
if (v_decide_2722_ == 0)
{
uint32_t v___x_2723_; 
v___x_2723_ = lean_string_utf8_get_fast(v_a_2674_, v_val_2721_);
lean_dec(v_val_2721_);
v___y_2697_ = v___x_2723_;
goto v___jp_2696_;
}
else
{
lean_dec(v_val_2721_);
goto v___jp_2714_;
}
}
else
{
goto v___jp_2714_;
}
}
else
{
uint8_t v_tag_2724_; 
lean_dec(v_a_2674_);
v_tag_2724_ = 0;
struct lean_results_1 _res = {v_lines_2671_, v_tag_2724_};
return _res;
}
v___jp_2675_:
{
lean_object* v___x_2677_; 
v___x_2677_ = lean_array_push(v_lines_2671_, v___y_2676_);
v_lines_2671_ = v___x_2677_;
goto _start;
}
v___jp_2680_:
{
uint32_t v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = 13;
v___x_2686_ = lean_uint32_dec_eq(v___y_2684_, v___x_2685_);
if (v___x_2686_ == 0)
{
lean_dec(v___y_2683_);
lean_dec(v___y_2682_);
v___y_2676_ = v___y_2681_;
goto v___jp_2675_;
}
else
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; 
v___x_2687_ = lean_string_utf8_byte_size(v___y_2681_);
lean_inc(v___y_2683_);
lean_inc_ref(v___y_2681_);
v___x_2688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2688_, 0, v___y_2681_);
lean_ctor_set(v___x_2688_, 1, v___y_2683_);
lean_ctor_set(v___x_2688_, 2, v___x_2687_);
v___x_2689_ = l_String_Slice_Pos_prevn(v___x_2688_, v___x_2687_, v___y_2682_);
lean_dec_ref_known(v___x_2688_, 3);
v___x_2690_ = lean_string_utf8_extract_fast(v___y_2681_, v___y_2683_, v___x_2689_);
lean_dec(v___x_2689_);
lean_dec(v___y_2683_);
lean_dec_ref(v___y_2681_);
v___y_2676_ = v___x_2690_;
goto v___jp_2675_;
}
}
v___jp_2691_:
{
uint32_t v___x_2695_; 
v___x_2695_ = 65;
v___y_2681_ = v___y_2692_;
v___y_2682_ = v___y_2694_;
v___y_2683_ = v___y_2693_;
v___y_2684_ = v___x_2695_;
goto v___jp_2680_;
}
v___jp_2696_:
{
uint32_t v___x_2698_; uint8_t v___x_2699_; 
v___x_2698_ = 10;
v___x_2699_ = lean_uint32_dec_eq(v___y_2697_, v___x_2698_);
if (v___x_2699_ == 0)
{
lean_object* v___x_2700_; uint8_t v_tag_2701_; 
v___x_2700_ = lean_array_push(v_lines_2671_, v_a_2674_);
v_tag_2701_ = 0;
struct lean_results_1 _res = {v___x_2700_, v_tag_2701_};
return _res;
}
else
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2702_ = lean_unsigned_to_nat(1u);
v___x_2703_ = lean_unsigned_to_nat(0u);
v___x_2704_ = lean_string_utf8_byte_size(v_a_2674_);
lean_inc(v_a_2674_);
v___x_2705_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2705_, 0, v_a_2674_);
lean_ctor_set(v___x_2705_, 1, v___x_2703_);
lean_ctor_set(v___x_2705_, 2, v___x_2704_);
v___x_2706_ = l_String_Slice_Pos_prevn(v___x_2705_, v___x_2704_, v___x_2702_);
lean_dec_ref_known(v___x_2705_, 3);
v___x_2707_ = lean_string_utf8_extract_fast(v_a_2674_, v___x_2703_, v___x_2706_);
lean_dec(v___x_2706_);
lean_dec(v_a_2674_);
v___x_2708_ = lean_string_utf8_byte_size(v___x_2707_);
lean_inc_ref(v___x_2707_);
v___x_2709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2707_);
lean_ctor_set(v___x_2709_, 1, v___x_2703_);
lean_ctor_set(v___x_2709_, 2, v___x_2708_);
v___x_2710_ = l_String_Slice_Pos_prev_x3f(v___x_2709_, v___x_2708_);
lean_dec_ref_known(v___x_2709_, 3);
if (!lean_is_scalar(v___x_2710_))
{
lean_object* v_val_2711_; uint8_t v_decide_2712_; 
v_val_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_val_2711_);
lean_dec_ref_known(v___x_2710_, 1);
v_decide_2712_ = lean_nat_dec_eq(v_val_2711_, v___x_2708_);
if (v_decide_2712_ == 0)
{
uint32_t v___x_2713_; 
v___x_2713_ = lean_string_utf8_get_fast(v___x_2707_, v_val_2711_);
lean_dec(v_val_2711_);
v___y_2681_ = v___x_2707_;
v___y_2682_ = v___x_2702_;
v___y_2683_ = v___x_2703_;
v___y_2684_ = v___x_2713_;
goto v___jp_2680_;
}
else
{
lean_dec(v_val_2711_);
v___y_2692_ = v___x_2707_;
v___y_2693_ = v___x_2703_;
v___y_2694_ = v___x_2702_;
goto v___jp_2691_;
}
}
else
{
v___y_2692_ = v___x_2707_;
v___y_2693_ = v___x_2703_;
v___y_2694_ = v___x_2702_;
goto v___jp_2691_;
}
}
}
v___jp_2714_:
{
uint32_t v___x_2715_; 
v___x_2715_ = 65;
v___y_2697_ = v___x_2715_;
goto v___jp_2696_;
}
}
else
{
lean_object* v_a_2725_; uint8_t v_tag_2726_; 
lean_dec_ref(v_lines_2671_);
v_a_2725_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2725_);
lean_dec_ref_known(v___x_2673_, 1);
v_tag_2726_ = 1;
struct lean_results_1 _res = {v_a_2725_, v_tag_2726_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Handle_lines_read___boxed(lean_object* v_h_2727_, lean_object* v_lines_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v_res_2730_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Handle_lines_read(v_h_2727_, v_lines_2728_);
v_res_2730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2730_, 0, _res.v0);
}
lean_dec(v_h_2727_);
return v_res_2730_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Handle_lines(lean_object* v_h_2733_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = ((lean_object*)(l_IO_FS_Handle_lines___closed__0));
return l___private_Init_System_IO_0__IO_FS_Handle_lines_read(v_h_2733_, v___x_2735_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Handle_lines___boxed(lean_object* v_h_2738_, lean_object* v_a_2739_){
_start:
{
lean_object* v_res_2740_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_lines(v_h_2738_);
v_res_2740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2740_, 0, _res.v0);
}
lean_dec(v_h_2738_);
return v_res_2740_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_lines(lean_object* v_fname_2741_){
_start:
{
uint8_t v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = 0;
v___x_2744_ = lean_io_prim_handle_mk(v_fname_2741_, v___x_2743_);
if (lean_ptr_tag(v___x_2744_) == 0)
{
lean_object* v_a_2745_; lean_object* v___y_2746_; uint8_t v___y_2747_; 
v_a_2745_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_a_2745_);
lean_dec_ref_known(v___x_2744_, 1);
{
struct lean_results_1 _res = l_IO_FS_Handle_lines(v_a_2745_);
v___y_2746_ = _res.v0;
v___y_2747_ = _res.v1;
}
lean_dec(v_a_2745_);
struct lean_results_1 _res = {v___y_2746_, v___y_2747_};
return _res;
}
else
{
lean_object* v_a_2748_; uint8_t v_tag_2749_; 
v_a_2748_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_a_2748_);
lean_dec_ref_known(v___x_2744_, 1);
v_tag_2749_ = 1;
struct lean_results_1 _res = {v_a_2748_, v_tag_2749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_lines___boxed(lean_object* v_fname_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v_res_2752_; 
{
struct lean_results_1 _res = l_IO_FS_lines(v_fname_2750_);
v_res_2752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2752_, 0, _res.v0);
}
lean_dec_ref(v_fname_2750_);
return v_res_2752_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_writeBinFile(lean_object* v_fname_2753_, lean_object* v_content_2754_){
_start:
{
uint8_t v___x_2756_; lean_object* v___x_2757_; 
v___x_2756_ = 1;
v___x_2757_ = lean_io_prim_handle_mk(v_fname_2753_, v___x_2756_);
if (lean_ptr_tag(v___x_2757_) == 0)
{
lean_object* v_a_2758_; lean_object* v___x_2759_; 
v_a_2758_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_a_2758_);
lean_dec_ref_known(v___x_2757_, 1);
v___x_2759_ = lean_io_prim_handle_write(v_a_2758_, v_content_2754_);
lean_dec(v_a_2758_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2759_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2759_);
lean_dec_ref(v___x_2759_);
return _res;
}
else
{
lean_object* v_a_2760_; uint8_t v_tag_2761_; 
v_a_2760_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_a_2760_);
lean_dec_ref_known(v___x_2757_, 1);
v_tag_2761_ = 1;
struct lean_results_1 _res = {v_a_2760_, v_tag_2761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_writeBinFile___boxed(lean_object* v_fname_2762_, lean_object* v_content_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v_res_2765_; 
{
struct lean_results_1 _res = l_IO_FS_writeBinFile(v_fname_2762_, v_content_2763_);
v_res_2765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2765_, 0, _res.v0);
}
lean_dec_ref(v_content_2763_);
lean_dec_ref(v_fname_2762_);
return v_res_2765_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_writeFile(lean_object* v_fname_2766_, lean_object* v_content_2767_){
_start:
{
uint8_t v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = 1;
v___x_2770_ = lean_io_prim_handle_mk(v_fname_2766_, v___x_2769_);
if (lean_ptr_tag(v___x_2770_) == 0)
{
lean_object* v_a_2771_; lean_object* v___x_2772_; 
v_a_2771_ = lean_ctor_get(v___x_2770_, 0);
lean_inc(v_a_2771_);
lean_dec_ref_known(v___x_2770_, 1);
v___x_2772_ = lean_io_prim_handle_put_str(v_a_2771_, v_content_2767_);
lean_dec(v_a_2771_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2772_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2772_);
lean_dec_ref(v___x_2772_);
return _res;
}
else
{
lean_object* v_a_2773_; uint8_t v_tag_2774_; 
v_a_2773_ = lean_ctor_get(v___x_2770_, 0);
lean_inc(v_a_2773_);
lean_dec_ref_known(v___x_2770_, 1);
v_tag_2774_ = 1;
struct lean_results_1 _res = {v_a_2773_, v_tag_2774_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_writeFile___boxed(lean_object* v_fname_2775_, lean_object* v_content_2776_, lean_object* v_a_2777_){
_start:
{
lean_object* v_res_2778_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_fname_2775_, v_content_2776_);
v_res_2778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2778_, 0, _res.v0);
}
lean_dec_ref(v_content_2776_);
lean_dec_ref(v_fname_2775_);
return v_res_2778_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_putStrLn(lean_object* v_strm_2779_, lean_object* v_s_2780_){
_start:
{
lean_object* v_putStr_2782_; uint32_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v_putStr_2782_ = lean_ctor_get(v_strm_2779_, 4);
lean_inc_ref(v_putStr_2782_);
lean_dec_ref(v_strm_2779_);
v___x_2783_ = 10;
v___x_2784_ = lean_string_push(v_s_2780_, v___x_2783_);
v___x_2785_ = lean_apply_2(v_putStr_2782_, v___x_2784_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2785_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2785_);
lean_dec_ref(v___x_2785_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_putStrLn___boxed(lean_object* v_strm_2786_, lean_object* v_s_2787_, lean_object* v_a_2788_){
_start:
{
lean_object* v_res_2789_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_strm_2786_, v_s_2787_);
v_res_2789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2789_, 0, _res.v0);
}
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00IO_FS_instReprDirEntry_repr_spec__0(lean_object* v_a_2790_){
_start:
{
lean_object* v___x_2791_; 
v___x_2791_ = lean_nat_to_int(v_a_2790_);
return v___x_2791_;
}
}
static lean_object* _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; 
v___x_2805_ = lean_unsigned_to_nat(8u);
v___x_2806_ = lean_nat_to_int(v___x_2805_);
return v___x_2806_;
}
}
static lean_object* _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2816_ = lean_unsigned_to_nat(12u);
v___x_2817_ = lean_nat_to_int(v___x_2816_);
return v___x_2817_;
}
}
static lean_object* _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; 
v___x_2819_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__0));
v___x_2820_ = lean_string_length(v___x_2819_);
return v___x_2820_;
}
}
static lean_object* _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_2821_; lean_object* v___x_2822_; 
v___x_2821_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__16, &l_IO_FS_instReprDirEntry_repr___redArg___closed__16_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__16);
v___x_2822_ = lean_nat_to_int(v___x_2821_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr___redArg(lean_object* v_x_2827_){
_start:
{
lean_object* v_root_2828_; lean_object* v_fileName_2829_; lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2868_; 
v_root_2828_ = lean_ctor_get(v_x_2827_, 0);
v_fileName_2829_ = lean_ctor_get(v_x_2827_, 1);
v_isSharedCheck_2868_ = !lean_is_exclusive(v_x_2827_);
if (v_isSharedCheck_2868_ == 0)
{
v___x_2831_ = v_x_2827_;
v_isShared_2832_ = v_isSharedCheck_2868_;
goto v_resetjp_2830_;
}
else
{
lean_inc(v_fileName_2829_);
lean_inc(v_root_2828_);
lean_dec(v_x_2827_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2868_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2841_; 
v___x_2833_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__5));
v___x_2834_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__6));
v___x_2835_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__7, &l_IO_FS_instReprDirEntry_repr___redArg___closed__7_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__7);
v___x_2836_ = lean_unsigned_to_nat(0u);
v___x_2837_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__9));
v___x_2838_ = l_String_quote(v_root_2828_);
v___x_2839_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2838_);
if (v_isShared_2832_ == 0)
{
lean_ctor_set_tag(v___x_2831_, 5);
lean_ctor_set(v___x_2831_, 1, v___x_2839_);
lean_ctor_set(v___x_2831_, 0, v___x_2837_);
v___x_2841_ = v___x_2831_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v___x_2837_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v___x_2839_);
v___x_2841_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2842_ = l_Repr_addAppParen(v___x_2841_, v___x_2836_);
v___x_2843_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2835_);
lean_ctor_set(v___x_2843_, 1, v___x_2842_);
v___x_2844_ = 0;
v___x_2845_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2845_, 0, v___x_2843_);
lean_ctor_set_uint8(v___x_2845_, sizeof(void*)*1, v___x_2844_);
v___x_2846_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2834_);
lean_ctor_set(v___x_2846_, 1, v___x_2845_);
v___x_2847_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__11));
v___x_2848_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2848_, 0, v___x_2846_);
lean_ctor_set(v___x_2848_, 1, v___x_2847_);
v___x_2849_ = lean_box(1);
v___x_2850_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2850_, 0, v___x_2848_);
lean_ctor_set(v___x_2850_, 1, v___x_2849_);
v___x_2851_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__13));
v___x_2852_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2850_);
lean_ctor_set(v___x_2852_, 1, v___x_2851_);
v___x_2853_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2852_);
lean_ctor_set(v___x_2853_, 1, v___x_2833_);
v___x_2854_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__14, &l_IO_FS_instReprDirEntry_repr___redArg___closed__14_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__14);
v___x_2855_ = l_String_quote(v_fileName_2829_);
v___x_2856_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
v___x_2857_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2854_);
lean_ctor_set(v___x_2857_, 1, v___x_2856_);
v___x_2858_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2858_, 0, v___x_2857_);
lean_ctor_set_uint8(v___x_2858_, sizeof(void*)*1, v___x_2844_);
v___x_2859_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2859_, 0, v___x_2853_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
v___x_2860_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__17, &l_IO_FS_instReprDirEntry_repr___redArg___closed__17_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__17);
v___x_2861_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__18));
v___x_2862_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2862_, 0, v___x_2861_);
lean_ctor_set(v___x_2862_, 1, v___x_2859_);
v___x_2863_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__19));
v___x_2864_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2864_, 0, v___x_2862_);
lean_ctor_set(v___x_2864_, 1, v___x_2863_);
v___x_2865_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2860_);
lean_ctor_set(v___x_2865_, 1, v___x_2864_);
v___x_2866_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2866_, 0, v___x_2865_);
lean_ctor_set_uint8(v___x_2866_, sizeof(void*)*1, v___x_2844_);
return v___x_2866_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr(lean_object* v_x_2869_, lean_object* v_prec_2870_){
_start:
{
lean_object* v___x_2871_; 
v___x_2871_ = l_IO_FS_instReprDirEntry_repr___redArg(v_x_2869_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprDirEntry_repr___boxed(lean_object* v_x_2872_, lean_object* v_prec_2873_){
_start:
{
lean_object* v_res_2874_; 
v_res_2874_ = l_IO_FS_instReprDirEntry_repr(v_x_2872_, v_prec_2873_);
lean_dec(v_prec_2873_);
return v_res_2874_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_DirEntry_path(lean_object* v_entry_2877_){
_start:
{
lean_object* v_root_2878_; lean_object* v_fileName_2879_; lean_object* v___x_2880_; 
v_root_2878_ = lean_ctor_get(v_entry_2877_, 0);
lean_inc_ref(v_root_2878_);
v_fileName_2879_ = lean_ctor_get(v_entry_2877_, 1);
lean_inc_ref(v_fileName_2879_);
lean_dec_ref(v_entry_2877_);
v___x_2880_ = l_System_FilePath_join(v_root_2878_, v_fileName_2879_);
return v___x_2880_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorIdx___impl(uint8_t v_x_2881_){
_start:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; 
v___x_2882_ = lean_box(v_x_2881_);
v___x_2883_ = lean_obj_tag_nat(v___x_2882_);
lean_dec(v___x_2882_);
return v___x_2883_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorIdx___impl___boxed(lean_object* v_x_2884_){
_start:
{
uint8_t v_x_4__boxed_2885_; lean_object* v_res_2886_; 
v_x_4__boxed_2885_ = lean_unbox(v_x_2884_);
v_res_2886_ = l_IO_FS_FileType_ctorIdx___impl(v_x_4__boxed_2885_);
return v_res_2886_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___redArg(lean_object* v_k_2887_){
_start:
{
lean_inc(v_k_2887_);
return v_k_2887_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___redArg___boxed(lean_object* v_k_2888_){
_start:
{
lean_object* v_res_2889_; 
v_res_2889_ = l_IO_FS_FileType_ctorElim___redArg(v_k_2888_);
lean_dec(v_k_2888_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim(lean_object* v_motive_2890_, lean_object* v_ctorIdx_2891_, uint8_t v_t_2892_, lean_object* v_h_2893_, lean_object* v_k_2894_){
_start:
{
lean_inc(v_k_2894_);
return v_k_2894_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_ctorElim___boxed(lean_object* v_motive_2895_, lean_object* v_ctorIdx_2896_, lean_object* v_t_2897_, lean_object* v_h_2898_, lean_object* v_k_2899_){
_start:
{
uint8_t v_t_boxed_2900_; lean_object* v_res_2901_; 
v_t_boxed_2900_ = lean_unbox(v_t_2897_);
v_res_2901_ = l_IO_FS_FileType_ctorElim(v_motive_2895_, v_ctorIdx_2896_, v_t_boxed_2900_, v_h_2898_, v_k_2899_);
lean_dec(v_k_2899_);
lean_dec(v_ctorIdx_2896_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___redArg(lean_object* v_dir_2902_){
_start:
{
lean_inc(v_dir_2902_);
return v_dir_2902_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___redArg___boxed(lean_object* v_dir_2903_){
_start:
{
lean_object* v_res_2904_; 
v_res_2904_ = l_IO_FS_FileType_dir_elim___redArg(v_dir_2903_);
lean_dec(v_dir_2903_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim(lean_object* v_motive_2905_, uint8_t v_t_2906_, lean_object* v_h_2907_, lean_object* v_dir_2908_){
_start:
{
lean_inc(v_dir_2908_);
return v_dir_2908_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_dir_elim___boxed(lean_object* v_motive_2909_, lean_object* v_t_2910_, lean_object* v_h_2911_, lean_object* v_dir_2912_){
_start:
{
uint8_t v_t_boxed_2913_; lean_object* v_res_2914_; 
v_t_boxed_2913_ = lean_unbox(v_t_2910_);
v_res_2914_ = l_IO_FS_FileType_dir_elim(v_motive_2909_, v_t_boxed_2913_, v_h_2911_, v_dir_2912_);
lean_dec(v_dir_2912_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___redArg(lean_object* v_file_2915_){
_start:
{
lean_inc(v_file_2915_);
return v_file_2915_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___redArg___boxed(lean_object* v_file_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_IO_FS_FileType_file_elim___redArg(v_file_2916_);
lean_dec(v_file_2916_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim(lean_object* v_motive_2918_, uint8_t v_t_2919_, lean_object* v_h_2920_, lean_object* v_file_2921_){
_start:
{
lean_inc(v_file_2921_);
return v_file_2921_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_file_elim___boxed(lean_object* v_motive_2922_, lean_object* v_t_2923_, lean_object* v_h_2924_, lean_object* v_file_2925_){
_start:
{
uint8_t v_t_boxed_2926_; lean_object* v_res_2927_; 
v_t_boxed_2926_ = lean_unbox(v_t_2923_);
v_res_2927_ = l_IO_FS_FileType_file_elim(v_motive_2922_, v_t_boxed_2926_, v_h_2924_, v_file_2925_);
lean_dec(v_file_2925_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___redArg(lean_object* v_symlink_2928_){
_start:
{
lean_inc(v_symlink_2928_);
return v_symlink_2928_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___redArg___boxed(lean_object* v_symlink_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l_IO_FS_FileType_symlink_elim___redArg(v_symlink_2929_);
lean_dec(v_symlink_2929_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim(lean_object* v_motive_2931_, uint8_t v_t_2932_, lean_object* v_h_2933_, lean_object* v_symlink_2934_){
_start:
{
lean_inc(v_symlink_2934_);
return v_symlink_2934_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_symlink_elim___boxed(lean_object* v_motive_2935_, lean_object* v_t_2936_, lean_object* v_h_2937_, lean_object* v_symlink_2938_){
_start:
{
uint8_t v_t_boxed_2939_; lean_object* v_res_2940_; 
v_t_boxed_2939_ = lean_unbox(v_t_2936_);
v_res_2940_ = l_IO_FS_FileType_symlink_elim(v_motive_2935_, v_t_boxed_2939_, v_h_2937_, v_symlink_2938_);
lean_dec(v_symlink_2938_);
return v_res_2940_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___redArg(lean_object* v_other_2941_){
_start:
{
lean_inc(v_other_2941_);
return v_other_2941_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___redArg___boxed(lean_object* v_other_2942_){
_start:
{
lean_object* v_res_2943_; 
v_res_2943_ = l_IO_FS_FileType_other_elim___redArg(v_other_2942_);
lean_dec(v_other_2942_);
return v_res_2943_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim(lean_object* v_motive_2944_, uint8_t v_t_2945_, lean_object* v_h_2946_, lean_object* v_other_2947_){
_start:
{
lean_inc(v_other_2947_);
return v_other_2947_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_FileType_other_elim___boxed(lean_object* v_motive_2948_, lean_object* v_t_2949_, lean_object* v_h_2950_, lean_object* v_other_2951_){
_start:
{
uint8_t v_t_boxed_2952_; lean_object* v_res_2953_; 
v_t_boxed_2952_ = lean_unbox(v_t_2949_);
v_res_2953_ = l_IO_FS_FileType_other_elim(v_motive_2948_, v_t_boxed_2952_, v_h_2950_, v_other_2951_);
lean_dec(v_other_2951_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprFileType_repr(uint8_t v_x_2966_, lean_object* v_prec_2967_){
_start:
{
lean_object* v___y_2969_; lean_object* v___y_2976_; lean_object* v___y_2983_; lean_object* v___y_2990_; 
switch(v_x_2966_)
{
case 0:
{
lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = lean_unsigned_to_nat(1024u);
v___x_2997_ = lean_nat_dec_le(v___x_2996_, v_prec_2967_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; 
v___x_2998_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_2969_ = v___x_2998_;
goto v___jp_2968_;
}
else
{
lean_object* v___x_2999_; 
v___x_2999_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_2969_ = v___x_2999_;
goto v___jp_2968_;
}
}
case 1:
{
lean_object* v___x_3000_; uint8_t v___x_3001_; 
v___x_3000_ = lean_unsigned_to_nat(1024u);
v___x_3001_ = lean_nat_dec_le(v___x_3000_, v_prec_2967_);
if (v___x_3001_ == 0)
{
lean_object* v___x_3002_; 
v___x_3002_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_2976_ = v___x_3002_;
goto v___jp_2975_;
}
else
{
lean_object* v___x_3003_; 
v___x_3003_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_2976_ = v___x_3003_;
goto v___jp_2975_;
}
}
case 2:
{
lean_object* v___x_3004_; uint8_t v___x_3005_; 
v___x_3004_ = lean_unsigned_to_nat(1024u);
v___x_3005_ = lean_nat_dec_le(v___x_3004_, v_prec_2967_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; 
v___x_3006_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_2983_ = v___x_3006_;
goto v___jp_2982_;
}
else
{
lean_object* v___x_3007_; 
v___x_3007_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_2983_ = v___x_3007_;
goto v___jp_2982_;
}
}
case 3:
{
lean_object* v___x_3008_; uint8_t v___x_3009_; 
v___x_3008_ = lean_unsigned_to_nat(1024u);
v___x_3009_ = lean_nat_dec_le(v___x_3008_, v_prec_2967_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; 
v___x_3010_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__6, &l_IO_instReprTaskState_repr___closed__6_once, _init_l_IO_instReprTaskState_repr___closed__6);
v___y_2990_ = v___x_3010_;
goto v___jp_2989_;
}
else
{
lean_object* v___x_3011_; 
v___x_3011_ = lean_obj_once(&l_IO_instReprTaskState_repr___closed__7, &l_IO_instReprTaskState_repr___closed__7_once, _init_l_IO_instReprTaskState_repr___closed__7);
v___y_2990_ = v___x_3011_;
goto v___jp_2989_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2968_:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; uint8_t v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2970_ = ((lean_object*)(l_IO_FS_instReprFileType_repr___closed__1));
lean_inc(v___y_2969_);
v___x_2971_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___y_2969_);
lean_ctor_set(v___x_2971_, 1, v___x_2970_);
v___x_2972_ = 0;
v___x_2973_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2973_, 0, v___x_2971_);
lean_ctor_set_uint8(v___x_2973_, sizeof(void*)*1, v___x_2972_);
v___x_2974_ = l_Repr_addAppParen(v___x_2973_, v_prec_2967_);
return v___x_2974_;
}
v___jp_2975_:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; uint8_t v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v___x_2977_ = ((lean_object*)(l_IO_FS_instReprFileType_repr___closed__3));
lean_inc(v___y_2976_);
v___x_2978_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2978_, 0, v___y_2976_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
v___x_2979_ = 0;
v___x_2980_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2980_, 0, v___x_2978_);
lean_ctor_set_uint8(v___x_2980_, sizeof(void*)*1, v___x_2979_);
v___x_2981_ = l_Repr_addAppParen(v___x_2980_, v_prec_2967_);
return v___x_2981_;
}
v___jp_2982_:
{
lean_object* v___x_2984_; lean_object* v___x_2985_; uint8_t v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; 
v___x_2984_ = ((lean_object*)(l_IO_FS_instReprFileType_repr___closed__5));
lean_inc(v___y_2983_);
v___x_2985_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2985_, 0, v___y_2983_);
lean_ctor_set(v___x_2985_, 1, v___x_2984_);
v___x_2986_ = 0;
v___x_2987_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2987_, 0, v___x_2985_);
lean_ctor_set_uint8(v___x_2987_, sizeof(void*)*1, v___x_2986_);
v___x_2988_ = l_Repr_addAppParen(v___x_2987_, v_prec_2967_);
return v___x_2988_;
}
v___jp_2989_:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; uint8_t v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; 
v___x_2991_ = ((lean_object*)(l_IO_FS_instReprFileType_repr___closed__7));
lean_inc(v___y_2990_);
v___x_2992_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2992_, 0, v___y_2990_);
lean_ctor_set(v___x_2992_, 1, v___x_2991_);
v___x_2993_ = 0;
v___x_2994_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2994_, 0, v___x_2992_);
lean_ctor_set_uint8(v___x_2994_, sizeof(void*)*1, v___x_2993_);
v___x_2995_ = l_Repr_addAppParen(v___x_2994_, v_prec_2967_);
return v___x_2995_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprFileType_repr___boxed(lean_object* v_x_3012_, lean_object* v_prec_3013_){
_start:
{
uint8_t v_x_221__boxed_3014_; lean_object* v_res_3015_; 
v_x_221__boxed_3014_ = lean_unbox(v_x_3012_);
v_res_3015_ = l_IO_FS_instReprFileType_repr(v_x_221__boxed_3014_, v_prec_3013_);
lean_dec(v_prec_3013_);
return v_res_3015_;
}
}
LEAN_EXPORT uint8_t l_IO_FS_instBEqFileType_beq(uint8_t v_x_3018_, uint8_t v_y_3019_){
_start:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3020_ = lean_box(v_x_3018_);
v___x_3021_ = lean_obj_tag_nat(v___x_3020_);
lean_dec(v___x_3020_);
v___x_3022_ = lean_box(v_y_3019_);
v___x_3023_ = lean_obj_tag_nat(v___x_3022_);
lean_dec(v___x_3022_);
v___x_3024_ = lean_nat_dec_eq(v___x_3021_, v___x_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instBEqFileType_beq___boxed(lean_object* v_x_3025_, lean_object* v_y_3026_){
_start:
{
uint8_t v_x_24__boxed_3027_; uint8_t v_y_25__boxed_3028_; uint8_t v_res_3029_; lean_object* v_r_3030_; 
v_x_24__boxed_3027_ = lean_unbox(v_x_3025_);
v_y_25__boxed_3028_ = lean_unbox(v_y_3026_);
v_res_3029_ = l_IO_FS_instBEqFileType_beq(v_x_24__boxed_3027_, v_y_25__boxed_3028_);
v_r_3030_ = lean_box(v_res_3029_);
return v_r_3030_;
}
}
static lean_object* _init_l_IO_FS_instReprSystemTime_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = lean_unsigned_to_nat(7u);
v___x_3043_ = lean_nat_to_int(v___x_3042_);
return v___x_3043_;
}
}
static lean_object* _init_l_IO_FS_instReprSystemTime_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = lean_unsigned_to_nat(0u);
v___x_3048_ = lean_nat_to_int(v___x_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___redArg(lean_object* v_x_3049_){
_start:
{
lean_object* v_sec_3050_; uint32_t v_nsec_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___y_3056_; lean_object* v___x_3082_; lean_object* v___x_3083_; uint8_t v___x_3084_; 
v_sec_3050_ = lean_ctor_get(v_x_3049_, 0);
v_nsec_3051_ = lean_ctor_get_uint32(v_x_3049_, sizeof(void*)*1);
v___x_3052_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__5));
v___x_3053_ = ((lean_object*)(l_IO_FS_instReprSystemTime_repr___redArg___closed__3));
v___x_3054_ = lean_obj_once(&l_IO_FS_instReprSystemTime_repr___redArg___closed__4, &l_IO_FS_instReprSystemTime_repr___redArg___closed__4_once, _init_l_IO_FS_instReprSystemTime_repr___redArg___closed__4);
v___x_3082_ = lean_unsigned_to_nat(0u);
v___x_3083_ = lean_obj_once(&l_IO_FS_instReprSystemTime_repr___redArg___closed__7, &l_IO_FS_instReprSystemTime_repr___redArg___closed__7_once, _init_l_IO_FS_instReprSystemTime_repr___redArg___closed__7);
v___x_3084_ = lean_int_dec_lt(v_sec_3050_, v___x_3083_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3085_ = l_Int_repr(v_sec_3050_);
v___x_3086_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3086_, 0, v___x_3085_);
v___y_3056_ = v___x_3086_;
goto v___jp_3055_;
}
else
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3087_ = l_Int_repr(v_sec_3050_);
v___x_3088_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3088_, 0, v___x_3087_);
v___x_3089_ = l_Repr_addAppParen(v___x_3088_, v___x_3082_);
v___y_3056_ = v___x_3089_;
goto v___jp_3055_;
}
v___jp_3055_:
{
lean_object* v___x_3057_; uint8_t v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3057_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3054_);
lean_ctor_set(v___x_3057_, 1, v___y_3056_);
v___x_3058_ = 0;
v___x_3059_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3059_, 0, v___x_3057_);
lean_ctor_set_uint8(v___x_3059_, sizeof(void*)*1, v___x_3058_);
v___x_3060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3053_);
lean_ctor_set(v___x_3060_, 1, v___x_3059_);
v___x_3061_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__11));
v___x_3062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3060_);
lean_ctor_set(v___x_3062_, 1, v___x_3061_);
v___x_3063_ = lean_box(1);
v___x_3064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3064_, 0, v___x_3062_);
lean_ctor_set(v___x_3064_, 1, v___x_3063_);
v___x_3065_ = ((lean_object*)(l_IO_FS_instReprSystemTime_repr___redArg___closed__6));
v___x_3066_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3066_, 0, v___x_3064_);
lean_ctor_set(v___x_3066_, 1, v___x_3065_);
v___x_3067_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3066_);
lean_ctor_set(v___x_3067_, 1, v___x_3052_);
v___x_3068_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__7, &l_IO_FS_instReprDirEntry_repr___redArg___closed__7_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__7);
v___x_3069_ = lean_uint32_to_nat(v_nsec_3051_);
v___x_3070_ = l_Nat_reprFast(v___x_3069_);
lean_dec(v___x_3069_);
v___x_3071_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3070_);
v___x_3072_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3072_, 0, v___x_3068_);
lean_ctor_set(v___x_3072_, 1, v___x_3071_);
v___x_3073_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3073_, 0, v___x_3072_);
lean_ctor_set_uint8(v___x_3073_, sizeof(void*)*1, v___x_3058_);
v___x_3074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3067_);
lean_ctor_set(v___x_3074_, 1, v___x_3073_);
v___x_3075_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__17, &l_IO_FS_instReprDirEntry_repr___redArg___closed__17_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__17);
v___x_3076_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__18));
v___x_3077_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3077_, 0, v___x_3076_);
lean_ctor_set(v___x_3077_, 1, v___x_3074_);
v___x_3078_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__19));
v___x_3079_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3077_);
lean_ctor_set(v___x_3079_, 1, v___x_3078_);
v___x_3080_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3080_, 0, v___x_3075_);
lean_ctor_set(v___x_3080_, 1, v___x_3079_);
v___x_3081_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3081_, 0, v___x_3080_);
lean_ctor_set_uint8(v___x_3081_, sizeof(void*)*1, v___x_3058_);
return v___x_3081_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___redArg___boxed(lean_object* v_x_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l_IO_FS_instReprSystemTime_repr___redArg(v_x_3090_);
lean_dec_ref(v_x_3090_);
return v_res_3091_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr(lean_object* v_x_3092_, lean_object* v_prec_3093_){
_start:
{
lean_object* v___x_3094_; 
v___x_3094_ = l_IO_FS_instReprSystemTime_repr___redArg(v_x_3092_);
return v___x_3094_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprSystemTime_repr___boxed(lean_object* v_x_3095_, lean_object* v_prec_3096_){
_start:
{
lean_object* v_res_3097_; 
v_res_3097_ = l_IO_FS_instReprSystemTime_repr(v_x_3095_, v_prec_3096_);
lean_dec(v_prec_3096_);
lean_dec_ref(v_x_3095_);
return v_res_3097_;
}
}
LEAN_EXPORT uint8_t l_IO_FS_instBEqSystemTime_beq(lean_object* v_x_3100_, lean_object* v_x_3101_){
_start:
{
lean_object* v_sec_3102_; uint32_t v_nsec_3103_; lean_object* v_sec_3104_; uint32_t v_nsec_3105_; uint8_t v___x_3106_; 
v_sec_3102_ = lean_ctor_get(v_x_3100_, 0);
v_nsec_3103_ = lean_ctor_get_uint32(v_x_3100_, sizeof(void*)*1);
v_sec_3104_ = lean_ctor_get(v_x_3101_, 0);
v_nsec_3105_ = lean_ctor_get_uint32(v_x_3101_, sizeof(void*)*1);
v___x_3106_ = lean_int_dec_eq(v_sec_3102_, v_sec_3104_);
if (v___x_3106_ == 0)
{
return v___x_3106_;
}
else
{
uint8_t v___x_3107_; 
v___x_3107_ = lean_uint32_dec_eq(v_nsec_3103_, v_nsec_3105_);
return v___x_3107_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_instBEqSystemTime_beq___boxed(lean_object* v_x_3108_, lean_object* v_x_3109_){
_start:
{
uint8_t v_res_3110_; lean_object* v_r_3111_; 
v_res_3110_ = l_IO_FS_instBEqSystemTime_beq(v_x_3108_, v_x_3109_);
lean_dec_ref(v_x_3109_);
lean_dec_ref(v_x_3108_);
v_r_3111_ = lean_box(v_res_3110_);
return v_r_3111_;
}
}
LEAN_EXPORT uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object* v_x_3114_, lean_object* v_x_3115_){
_start:
{
lean_object* v_sec_3116_; uint32_t v_nsec_3117_; lean_object* v_sec_3118_; uint32_t v_nsec_3119_; uint8_t v___x_3120_; 
v_sec_3116_ = lean_ctor_get(v_x_3114_, 0);
v_nsec_3117_ = lean_ctor_get_uint32(v_x_3114_, sizeof(void*)*1);
v_sec_3118_ = lean_ctor_get(v_x_3115_, 0);
v_nsec_3119_ = lean_ctor_get_uint32(v_x_3115_, sizeof(void*)*1);
v___x_3120_ = lean_int_dec_lt(v_sec_3116_, v_sec_3118_);
if (v___x_3120_ == 0)
{
uint8_t v___x_3121_; 
v___x_3121_ = lean_int_dec_eq(v_sec_3116_, v_sec_3118_);
if (v___x_3121_ == 0)
{
uint8_t v___x_3122_; 
v___x_3122_ = 2;
return v___x_3122_;
}
else
{
uint8_t v___x_3123_; 
v___x_3123_ = lean_uint32_dec_lt(v_nsec_3117_, v_nsec_3119_);
if (v___x_3123_ == 0)
{
uint8_t v___x_3124_; 
v___x_3124_ = lean_uint32_dec_eq(v_nsec_3117_, v_nsec_3119_);
if (v___x_3124_ == 0)
{
uint8_t v___x_3125_; 
v___x_3125_ = 2;
return v___x_3125_;
}
else
{
uint8_t v___x_3126_; 
v___x_3126_ = 1;
return v___x_3126_;
}
}
else
{
uint8_t v___x_3127_; 
v___x_3127_ = 0;
return v___x_3127_;
}
}
}
else
{
uint8_t v___x_3128_; 
v___x_3128_ = 0;
return v___x_3128_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_instOrdSystemTime_ord___boxed(lean_object* v_x_3129_, lean_object* v_x_3130_){
_start:
{
uint8_t v_res_3131_; lean_object* v_r_3132_; 
v_res_3131_ = l_IO_FS_instOrdSystemTime_ord(v_x_3129_, v_x_3130_);
lean_dec_ref(v_x_3130_);
lean_dec_ref(v_x_3129_);
v_r_3132_ = lean_box(v_res_3131_);
return v_r_3132_;
}
}
static lean_object* _init_l_IO_FS_instInhabitedSystemTime_default___closed__0(void){
_start:
{
uint32_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
v___x_3135_ = 0;
v___x_3136_ = lean_obj_once(&l_IO_FS_instReprSystemTime_repr___redArg___closed__7, &l_IO_FS_instReprSystemTime_repr___redArg___closed__7_once, _init_l_IO_FS_instReprSystemTime_repr___redArg___closed__7);
v___x_3137_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set_uint32(v___x_3137_, sizeof(void*)*1, v___x_3135_);
return v___x_3137_;
}
}
static lean_object* _init_l_IO_FS_instInhabitedSystemTime_default(void){
_start:
{
lean_object* v___x_3138_; 
v___x_3138_ = lean_obj_once(&l_IO_FS_instInhabitedSystemTime_default___closed__0, &l_IO_FS_instInhabitedSystemTime_default___closed__0_once, _init_l_IO_FS_instInhabitedSystemTime_default___closed__0);
return v___x_3138_;
}
}
static lean_object* _init_l_IO_FS_instInhabitedSystemTime(void){
_start:
{
lean_object* v___x_3139_; 
v___x_3139_ = l_IO_FS_instInhabitedSystemTime_default;
return v___x_3139_;
}
}
static lean_object* _init_l_IO_FS_instLTSystemTime(void){
_start:
{
lean_object* v___x_3140_; 
v___x_3140_ = lean_box(0);
return v___x_3140_;
}
}
static lean_object* _init_l_IO_FS_instLESystemTime(void){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = lean_box(0);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___redArg(lean_object* v_x_3163_){
_start:
{
lean_object* v_accessed_3164_; lean_object* v_modified_3165_; uint64_t v_byteSize_3166_; uint8_t v_type_3167_; uint64_t v_numLinks_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; uint8_t v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
v_accessed_3164_ = lean_ctor_get(v_x_3163_, 0);
v_modified_3165_ = lean_ctor_get(v_x_3163_, 1);
v_byteSize_3166_ = lean_ctor_get_uint64(v_x_3163_, sizeof(void*)*2);
v_type_3167_ = lean_ctor_get_uint8(v_x_3163_, sizeof(void*)*2 + 16);
v_numLinks_3168_ = lean_ctor_get_uint64(v_x_3163_, sizeof(void*)*2 + 8);
v___x_3169_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__5));
v___x_3170_ = ((lean_object*)(l_IO_FS_instReprMetadata_repr___redArg___closed__3));
v___x_3171_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__14, &l_IO_FS_instReprDirEntry_repr___redArg___closed__14_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__14);
v___x_3172_ = lean_unsigned_to_nat(0u);
v___x_3173_ = l_IO_FS_instReprSystemTime_repr___redArg(v_accessed_3164_);
v___x_3174_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3171_);
lean_ctor_set(v___x_3174_, 1, v___x_3173_);
v___x_3175_ = 0;
v___x_3176_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3176_, 0, v___x_3174_);
lean_ctor_set_uint8(v___x_3176_, sizeof(void*)*1, v___x_3175_);
v___x_3177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3170_);
lean_ctor_set(v___x_3177_, 1, v___x_3176_);
v___x_3178_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__11));
v___x_3179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3177_);
lean_ctor_set(v___x_3179_, 1, v___x_3178_);
v___x_3180_ = lean_box(1);
v___x_3181_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3179_);
lean_ctor_set(v___x_3181_, 1, v___x_3180_);
v___x_3182_ = ((lean_object*)(l_IO_FS_instReprMetadata_repr___redArg___closed__5));
v___x_3183_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3181_);
lean_ctor_set(v___x_3183_, 1, v___x_3182_);
v___x_3184_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
lean_ctor_set(v___x_3184_, 1, v___x_3169_);
v___x_3185_ = l_IO_FS_instReprSystemTime_repr___redArg(v_modified_3165_);
v___x_3186_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3186_, 0, v___x_3171_);
lean_ctor_set(v___x_3186_, 1, v___x_3185_);
v___x_3187_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
lean_ctor_set_uint8(v___x_3187_, sizeof(void*)*1, v___x_3175_);
v___x_3188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3184_);
lean_ctor_set(v___x_3188_, 1, v___x_3187_);
v___x_3189_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3188_);
lean_ctor_set(v___x_3189_, 1, v___x_3178_);
v___x_3190_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3190_, 0, v___x_3189_);
lean_ctor_set(v___x_3190_, 1, v___x_3180_);
v___x_3191_ = ((lean_object*)(l_IO_FS_instReprMetadata_repr___redArg___closed__7));
v___x_3192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3190_);
lean_ctor_set(v___x_3192_, 1, v___x_3191_);
v___x_3193_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
lean_ctor_set(v___x_3193_, 1, v___x_3169_);
v___x_3194_ = lean_uint64_to_nat(v_byteSize_3166_);
v___x_3195_ = l_Nat_reprFast(v___x_3194_);
lean_dec(v___x_3194_);
v___x_3196_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3196_, 0, v___x_3195_);
v___x_3197_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3171_);
lean_ctor_set(v___x_3197_, 1, v___x_3196_);
v___x_3198_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3198_, 0, v___x_3197_);
lean_ctor_set_uint8(v___x_3198_, sizeof(void*)*1, v___x_3175_);
v___x_3199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3193_);
lean_ctor_set(v___x_3199_, 1, v___x_3198_);
v___x_3200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3200_, 0, v___x_3199_);
lean_ctor_set(v___x_3200_, 1, v___x_3178_);
v___x_3201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3201_, 0, v___x_3200_);
lean_ctor_set(v___x_3201_, 1, v___x_3180_);
v___x_3202_ = ((lean_object*)(l_IO_FS_instReprMetadata_repr___redArg___closed__9));
v___x_3203_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3203_, 0, v___x_3201_);
lean_ctor_set(v___x_3203_, 1, v___x_3202_);
v___x_3204_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3203_);
lean_ctor_set(v___x_3204_, 1, v___x_3169_);
v___x_3205_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__7, &l_IO_FS_instReprDirEntry_repr___redArg___closed__7_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__7);
v___x_3206_ = l_IO_FS_instReprFileType_repr(v_type_3167_, v___x_3172_);
v___x_3207_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3207_, 0, v___x_3205_);
lean_ctor_set(v___x_3207_, 1, v___x_3206_);
v___x_3208_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3208_, 0, v___x_3207_);
lean_ctor_set_uint8(v___x_3208_, sizeof(void*)*1, v___x_3175_);
v___x_3209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3209_, 0, v___x_3204_);
lean_ctor_set(v___x_3209_, 1, v___x_3208_);
v___x_3210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3209_);
lean_ctor_set(v___x_3210_, 1, v___x_3178_);
v___x_3211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
lean_ctor_set(v___x_3211_, 1, v___x_3180_);
v___x_3212_ = ((lean_object*)(l_IO_FS_instReprMetadata_repr___redArg___closed__11));
v___x_3213_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3213_, 0, v___x_3211_);
lean_ctor_set(v___x_3213_, 1, v___x_3212_);
v___x_3214_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
lean_ctor_set(v___x_3214_, 1, v___x_3169_);
v___x_3215_ = lean_uint64_to_nat(v_numLinks_3168_);
v___x_3216_ = l_Nat_reprFast(v___x_3215_);
lean_dec(v___x_3215_);
v___x_3217_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3217_, 0, v___x_3216_);
v___x_3218_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3171_);
lean_ctor_set(v___x_3218_, 1, v___x_3217_);
v___x_3219_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3219_, 0, v___x_3218_);
lean_ctor_set_uint8(v___x_3219_, sizeof(void*)*1, v___x_3175_);
v___x_3220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3214_);
lean_ctor_set(v___x_3220_, 1, v___x_3219_);
v___x_3221_ = lean_obj_once(&l_IO_FS_instReprDirEntry_repr___redArg___closed__17, &l_IO_FS_instReprDirEntry_repr___redArg___closed__17_once, _init_l_IO_FS_instReprDirEntry_repr___redArg___closed__17);
v___x_3222_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__18));
v___x_3223_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3223_, 0, v___x_3222_);
lean_ctor_set(v___x_3223_, 1, v___x_3220_);
v___x_3224_ = ((lean_object*)(l_IO_FS_instReprDirEntry_repr___redArg___closed__19));
v___x_3225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3223_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
v___x_3226_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3221_);
lean_ctor_set(v___x_3226_, 1, v___x_3225_);
v___x_3227_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3227_, 0, v___x_3226_);
lean_ctor_set_uint8(v___x_3227_, sizeof(void*)*1, v___x_3175_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___redArg___boxed(lean_object* v_x_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_IO_FS_instReprMetadata_repr___redArg(v_x_3228_);
lean_dec_ref(v_x_3228_);
return v_res_3229_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr(lean_object* v_x_3230_, lean_object* v_prec_3231_){
_start:
{
lean_object* v___x_3232_; 
v___x_3232_ = l_IO_FS_instReprMetadata_repr___redArg(v_x_3230_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_instReprMetadata_repr___boxed(lean_object* v_x_3233_, lean_object* v_prec_3234_){
_start:
{
lean_object* v_res_3235_; 
v_res_3235_ = l_IO_FS_instReprMetadata_repr(v_x_3233_, v_prec_3234_);
lean_dec(v_prec_3234_);
lean_dec_ref(v_x_3233_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_readDir___boxed(lean_object* v_a_00___x40___internal___hyg_3240_, lean_object* v_a_00___x40___internal___hyg_3241_){
_start:
{
lean_object* v_res_3242_; 
v_res_3242_ = lean_io_read_dir(v_a_00___x40___internal___hyg_3240_);
lean_dec_ref(v_a_00___x40___internal___hyg_3240_);
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_metadata___boxed(lean_object* v_a_00___x40___internal___hyg_3245_, lean_object* v_a_00___x40___internal___hyg_3246_){
_start:
{
lean_object* v_res_3247_; 
v_res_3247_ = lean_io_metadata(v_a_00___x40___internal___hyg_3245_);
lean_dec_ref(v_a_00___x40___internal___hyg_3245_);
return v_res_3247_;
}
}
LEAN_EXPORT lean_object* l_System_FilePath_symlinkMetadata___boxed(lean_object* v_a_00___x40___internal___hyg_3250_, lean_object* v_a_00___x40___internal___hyg_3251_){
_start:
{
lean_object* v_res_3252_; 
v_res_3252_ = lean_io_symlink_metadata(v_a_00___x40___internal___hyg_3250_);
lean_dec_ref(v_a_00___x40___internal___hyg_3250_);
return v_res_3252_;
}
}
LEAN_EXPORT uint8_t l_System_FilePath_isDir(lean_object* v_p_3253_){
_start:
{
lean_object* v___x_3255_; 
v___x_3255_ = lean_io_metadata(v_p_3253_);
if (lean_ptr_tag(v___x_3255_) == 0)
{
lean_object* v_a_3256_; uint8_t v_type_3257_; uint8_t v___x_3258_; uint8_t v___x_3259_; 
v_a_3256_ = lean_ctor_get(v___x_3255_, 0);
lean_inc(v_a_3256_);
lean_dec_ref_known(v___x_3255_, 1);
v_type_3257_ = lean_ctor_get_uint8(v_a_3256_, sizeof(void*)*2 + 16);
lean_dec(v_a_3256_);
v___x_3258_ = 0;
v___x_3259_ = l_IO_FS_instBEqFileType_beq(v_type_3257_, v___x_3258_);
return v___x_3259_;
}
else
{
uint8_t v___x_3260_; 
lean_dec_ref_known(v___x_3255_, 1);
v___x_3260_ = 0;
return v___x_3260_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_isDir___boxed(lean_object* v_p_3261_, lean_object* v_a_3262_){
_start:
{
uint8_t v_res_3263_; lean_object* v_r_3264_; 
v_res_3263_ = l_System_FilePath_isDir(v_p_3261_);
lean_dec_ref(v_p_3261_);
v_r_3264_ = lean_box(v_res_3263_);
return v_r_3264_;
}
}
LEAN_EXPORT uint8_t l_System_FilePath_pathExists(lean_object* v_p_3265_){
_start:
{
lean_object* v___x_3267_; 
v___x_3267_ = lean_io_metadata(v_p_3265_);
if (lean_ptr_tag(v___x_3267_) == 0)
{
uint8_t v___x_3268_; 
lean_dec_ref_known(v___x_3267_, 1);
v___x_3268_ = 1;
return v___x_3268_;
}
else
{
uint8_t v___x_3269_; 
lean_dec_ref_known(v___x_3267_, 1);
v___x_3269_ = 0;
return v___x_3269_;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_pathExists___boxed(lean_object* v_p_3270_, lean_object* v_a_3271_){
_start:
{
uint8_t v_res_3272_; lean_object* v_r_3273_; 
v_res_3272_ = l_System_FilePath_pathExists(v_p_3270_);
lean_dec_ref(v_p_3270_);
v_r_3273_ = lean_box(v_res_3272_);
return v_r_3273_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0(lean_object* v_enter_3274_, lean_object* v_p_3275_, lean_object* v_as_3276_, size_t v_sz_3277_, size_t v_i_3278_, lean_object* v_b_3279_, lean_object* v___y_3280_){
_start:
{
lean_object* v_a_3283_; lean_object* v_snd_3284_; uint8_t v___x_3289_; 
v___x_3289_ = lean_usize_dec_lt(v_i_3278_, v_sz_3277_);
if (v___x_3289_ == 0)
{
lean_object* v___x_3290_; uint8_t v_tag_3291_; 
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
v___x_3290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3290_, 0, v_b_3279_);
lean_ctor_set(v___x_3290_, 1, v___y_3280_);
v_tag_3291_ = 0;
struct lean_results_1 _res = {v___x_3290_, v_tag_3291_};
return _res;
}
else
{
lean_object* v___x_3292_; lean_object* v_a_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3292_ = lean_box(0);
v_a_3293_ = lean_array_uget_borrowed(v_as_3276_, v_i_3278_);
lean_inc(v_a_3293_);
v___x_3294_ = l_IO_FS_DirEntry_path(v_a_3293_);
lean_inc_ref(v___x_3294_);
v___x_3295_ = lean_array_push(v___y_3280_, v___x_3294_);
v___x_3296_ = lean_io_metadata(v___x_3294_);
if (lean_ptr_tag(v___x_3296_) == 0)
{
lean_object* v_a_3297_; uint8_t v_type_3298_; 
v_a_3297_ = lean_ctor_get(v___x_3296_, 0);
lean_inc(v_a_3297_);
lean_dec_ref_known(v___x_3296_, 1);
v_type_3298_ = lean_ctor_get_uint8(v_a_3297_, sizeof(void*)*2 + 16);
lean_dec(v_a_3297_);
switch(v_type_3298_)
{
case 0:
{
lean_object* v___y_3299_; uint8_t v___y_3300_; 
lean_inc_ref(v_enter_3274_);
{
struct lean_results_1 _res = l___private_Init_System_IO_0__System_FilePath_walkDir_go(v_enter_3274_, v___x_3294_, v___x_3295_);
v___y_3299_ = _res.v0;
v___y_3300_ = _res.v1;
}
if (v___y_3300_ == 0)
{
lean_object* v_snd_3301_; 
v_snd_3301_ = lean_ctor_get(v___y_3299_, 1);
lean_inc(v_snd_3301_);
lean_dec(v___y_3299_);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v_snd_3301_;
goto v___jp_3282_;
}
else
{
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
struct lean_results_1 _res = {v___y_3299_, v___y_3300_};
return _res;
}
}
case 2:
{
lean_object* v___x_3302_; 
v___x_3302_ = lean_io_realpath(v___x_3294_);
if (lean_ptr_tag(v___x_3302_) == 0)
{
lean_object* v_a_3303_; uint8_t v___x_3304_; 
v_a_3303_ = lean_ctor_get(v___x_3302_, 0);
lean_inc(v_a_3303_);
lean_dec_ref_known(v___x_3302_, 1);
v___x_3304_ = l_System_FilePath_isDir(v_a_3303_);
if (v___x_3304_ == 0)
{
lean_dec(v_a_3303_);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v___x_3295_;
goto v___jp_3282_;
}
else
{
lean_object* v___x_3305_; 
lean_inc_ref(v_enter_3274_);
lean_inc_ref(v_p_3275_);
v___x_3305_ = lean_apply_2(v_enter_3274_, v_p_3275_, lean_box(0));
if (lean_ptr_tag(v___x_3305_) == 0)
{
lean_object* v_a_3306_; uint8_t v___x_3307_; 
v_a_3306_ = lean_ctor_get(v___x_3305_, 0);
lean_inc(v_a_3306_);
lean_dec_ref_known(v___x_3305_, 1);
v___x_3307_ = lean_unbox(v_a_3306_);
lean_dec(v_a_3306_);
if (v___x_3307_ == 0)
{
lean_dec(v_a_3303_);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v___x_3295_;
goto v___jp_3282_;
}
else
{
lean_object* v___y_3308_; uint8_t v___y_3309_; 
lean_inc_ref(v_enter_3274_);
{
struct lean_results_1 _res = l___private_Init_System_IO_0__System_FilePath_walkDir_go(v_enter_3274_, v_a_3303_, v___x_3295_);
v___y_3308_ = _res.v0;
v___y_3309_ = _res.v1;
}
if (v___y_3309_ == 0)
{
lean_object* v_snd_3310_; 
v_snd_3310_ = lean_ctor_get(v___y_3308_, 1);
lean_inc(v_snd_3310_);
lean_dec(v___y_3308_);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v_snd_3310_;
goto v___jp_3282_;
}
else
{
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
struct lean_results_1 _res = {v___y_3308_, v___y_3309_};
return _res;
}
}
}
else
{
lean_object* v_a_3311_; uint8_t v_tag_3312_; 
lean_dec(v_a_3303_);
lean_dec_ref(v___x_3295_);
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
v_a_3311_ = lean_ctor_get(v___x_3305_, 0);
lean_inc(v_a_3311_);
lean_dec_ref_known(v___x_3305_, 1);
v_tag_3312_ = 1;
struct lean_results_1 _res = {v_a_3311_, v_tag_3312_};
return _res;
}
}
}
else
{
lean_object* v_a_3313_; uint8_t v_tag_3314_; 
lean_dec_ref(v___x_3295_);
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
v_a_3313_ = lean_ctor_get(v___x_3302_, 0);
lean_inc(v_a_3313_);
lean_dec_ref_known(v___x_3302_, 1);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v_a_3313_, v_tag_3314_};
return _res;
}
}
default: 
{
lean_dec_ref(v___x_3294_);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v___x_3295_;
goto v___jp_3282_;
}
}
}
else
{
lean_object* v_a_3315_; 
lean_dec_ref(v___x_3294_);
v_a_3315_ = lean_ctor_get(v___x_3296_, 0);
lean_inc(v_a_3315_);
lean_dec_ref_known(v___x_3296_, 1);
if (lean_obj_tag(v_a_3315_) == 11)
{
lean_dec_ref_known(v_a_3315_, 2);
v_a_3283_ = v___x_3292_;
v_snd_3284_ = v___x_3295_;
goto v___jp_3282_;
}
else
{
uint8_t v_tag_3316_; 
lean_dec_ref(v___x_3295_);
lean_dec_ref(v_p_3275_);
lean_dec_ref(v_enter_3274_);
v_tag_3316_ = 1;
struct lean_results_1 _res = {v_a_3315_, v_tag_3316_};
return _res;
}
}
}
v___jp_3282_:
{
size_t v___x_3285_; size_t v___x_3286_; 
v___x_3285_ = ((size_t)1ULL);
v___x_3286_ = lean_usize_add(v_i_3278_, v___x_3285_);
v_i_3278_ = v___x_3286_;
v_b_3279_ = v_a_3283_;
v___y_3280_ = v_snd_3284_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__System_FilePath_walkDir_go(lean_object* v_enter_3317_, lean_object* v_p_3318_, lean_object* v_a_3319_){
_start:
{
lean_object* v___x_3321_; 
lean_inc_ref(v_enter_3317_);
lean_inc_ref(v_p_3318_);
v___x_3321_ = lean_apply_2(v_enter_3317_, v_p_3318_, lean_box(0));
if (lean_ptr_tag(v___x_3321_) == 0)
{
lean_object* v_a_3322_; uint8_t v___x_3323_; 
v_a_3322_ = lean_ctor_get(v___x_3321_, 0);
lean_inc(v_a_3322_);
lean_dec_ref_known(v___x_3321_, 1);
v___x_3323_ = lean_unbox(v_a_3322_);
lean_dec(v_a_3322_);
if (v___x_3323_ == 0)
{
lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v_tag_3326_; 
lean_dec_ref(v_p_3318_);
lean_dec_ref(v_enter_3317_);
v___x_3324_ = lean_box(0);
v___x_3325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3325_, 0, v___x_3324_);
lean_ctor_set(v___x_3325_, 1, v_a_3319_);
v_tag_3326_ = 0;
struct lean_results_1 _res = {v___x_3325_, v_tag_3326_};
return _res;
}
else
{
lean_object* v___x_3327_; 
v___x_3327_ = lean_io_read_dir(v_p_3318_);
if (lean_ptr_tag(v___x_3327_) == 0)
{
lean_object* v_a_3328_; lean_object* v___x_3329_; size_t v_sz_3330_; size_t v___x_3331_; lean_object* v___y_3332_; uint8_t v___y_3333_; 
v_a_3328_ = lean_ctor_get(v___x_3327_, 0);
lean_inc(v_a_3328_);
lean_dec_ref_known(v___x_3327_, 1);
v___x_3329_ = lean_box(0);
v_sz_3330_ = lean_array_size(v_a_3328_);
v___x_3331_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0(v_enter_3317_, v_p_3318_, v_a_3328_, v_sz_3330_, v___x_3331_, v___x_3329_, v_a_3319_);
v___y_3332_ = _res.v0;
v___y_3333_ = _res.v1;
}
lean_dec(v_a_3328_);
if (v___y_3333_ == 0)
{
lean_object* v_snd_3334_; lean_object* v___x_3336_; uint8_t v_isShared_3337_; uint8_t v_isSharedCheck_3342_; 
v_snd_3334_ = lean_ctor_get(v___y_3332_, 1);
v_isSharedCheck_3342_ = !lean_is_exclusive(v___y_3332_);
if (v_isSharedCheck_3342_ == 0)
{
lean_object* v_unused_3343_; 
v_unused_3343_ = lean_ctor_get(v___y_3332_, 0);
lean_dec(v_unused_3343_);
v___x_3336_ = v___y_3332_;
v_isShared_3337_ = v_isSharedCheck_3342_;
goto v_resetjp_3335_;
}
else
{
lean_inc(v_snd_3334_);
lean_dec(v___y_3332_);
v___x_3336_ = lean_box(0);
v_isShared_3337_ = v_isSharedCheck_3342_;
goto v_resetjp_3335_;
}
v_resetjp_3335_:
{
lean_object* v___x_3339_; 
if (v_isShared_3337_ == 0)
{
lean_ctor_set(v___x_3336_, 0, v___x_3329_);
v___x_3339_ = v___x_3336_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3341_; 
v_reuseFailAlloc_3341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3341_, 0, v___x_3329_);
lean_ctor_set(v_reuseFailAlloc_3341_, 1, v_snd_3334_);
v___x_3339_ = v_reuseFailAlloc_3341_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
uint8_t v_tag_3340_; 
v_tag_3340_ = 0;
struct lean_results_1 _res = {v___x_3339_, v_tag_3340_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3332_, v___y_3333_};
return _res;
}
}
else
{
lean_object* v_a_3344_; uint8_t v_tag_3345_; 
lean_dec_ref(v_a_3319_);
lean_dec_ref(v_p_3318_);
lean_dec_ref(v_enter_3317_);
v_a_3344_ = lean_ctor_get(v___x_3327_, 0);
lean_inc(v_a_3344_);
lean_dec_ref_known(v___x_3327_, 1);
v_tag_3345_ = 1;
struct lean_results_1 _res = {v_a_3344_, v_tag_3345_};
return _res;
}
}
}
else
{
lean_object* v_a_3346_; uint8_t v_tag_3347_; 
lean_dec_ref(v_a_3319_);
lean_dec_ref(v_p_3318_);
lean_dec_ref(v_enter_3317_);
v_a_3346_ = lean_ctor_get(v___x_3321_, 0);
lean_inc(v_a_3346_);
lean_dec_ref_known(v___x_3321_, 1);
v_tag_3347_ = 1;
struct lean_results_1 _res = {v_a_3346_, v_tag_3347_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__System_FilePath_walkDir_go___boxed(lean_object* v_enter_3348_, lean_object* v_p_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_){
_start:
{
lean_object* v_res_3352_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__System_FilePath_walkDir_go(v_enter_3348_, v_p_3349_, v_a_3350_);
v_res_3352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3352_, 0, _res.v0);
}
return v_res_3352_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0___boxed(lean_object* v_enter_3353_, lean_object* v_p_3354_, lean_object* v_as_3355_, lean_object* v_sz_3356_, lean_object* v_i_3357_, lean_object* v_b_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_){
_start:
{
size_t v_sz_boxed_3361_; size_t v_i_boxed_3362_; lean_object* v_res_3363_; 
v_sz_boxed_3361_ = lean_unbox_usize(v_sz_3356_);
lean_dec(v_sz_3356_);
v_i_boxed_3362_ = lean_unbox_usize(v_i_3357_);
lean_dec(v_i_3357_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_System_IO_0__System_FilePath_walkDir_go_spec__0(v_enter_3353_, v_p_3354_, v_as_3355_, v_sz_boxed_3361_, v_i_boxed_3362_, v_b_3358_, v___y_3359_);
v_res_3363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3363_, 0, _res.v0);
}
lean_dec_ref(v_as_3355_);
return v_res_3363_;
}
}
LEAN_EXPORT struct lean_results_1 l_System_FilePath_walkDir(lean_object* v_p_3364_, lean_object* v_enter_3365_){
_start:
{
lean_object* v___x_3367_; lean_object* v___y_3368_; uint8_t v___y_3369_; 
v___x_3367_ = ((lean_object*)(l_IO_FS_Handle_lines___closed__0));
{
struct lean_results_1 _res = l___private_Init_System_IO_0__System_FilePath_walkDir_go(v_enter_3365_, v_p_3364_, v___x_3367_);
v___y_3368_ = _res.v0;
v___y_3369_ = _res.v1;
}
if (v___y_3369_ == 0)
{
lean_object* v_snd_3370_; uint8_t v_tag_3371_; 
v_snd_3370_ = lean_ctor_get(v___y_3368_, 1);
lean_inc(v_snd_3370_);
lean_dec(v___y_3368_);
v_tag_3371_ = 0;
struct lean_results_1 _res = {v_snd_3370_, v_tag_3371_};
return _res;
}
else
{
uint8_t v_tag_3372_; 
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3368_, v_tag_3372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_System_FilePath_walkDir___boxed(lean_object* v_p_3373_, lean_object* v_enter_3374_, lean_object* v_a_3375_){
_start:
{
lean_object* v_res_3376_; 
{
struct lean_results_1 _res = l_System_FilePath_walkDir(v_p_3373_, v_enter_3374_);
v_res_3376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3376_, 0, _res.v0);
}
return v_res_3376_;
}
}
static lean_object* _init_l_IO_FS_readBinFile___closed__0(void){
_start:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3377_ = lean_unsigned_to_nat(0u);
v___x_3378_ = lean_mk_empty_byte_array(v___x_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_readBinFile(lean_object* v_fname_3379_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = lean_io_metadata(v_fname_3379_);
if (lean_ptr_tag(v___x_3381_) == 0)
{
lean_object* v_a_3382_; uint64_t v_byteSize_3383_; size_t v___x_3384_; uint8_t v___x_3385_; lean_object* v___x_3386_; 
v_a_3382_ = lean_ctor_get(v___x_3381_, 0);
lean_inc(v_a_3382_);
lean_dec_ref_known(v___x_3381_, 1);
v_byteSize_3383_ = lean_ctor_get_uint64(v_a_3382_, sizeof(void*)*2);
lean_dec(v_a_3382_);
v___x_3384_ = lean_uint64_to_usize(v_byteSize_3383_);
v___x_3385_ = 0;
v___x_3386_ = lean_io_prim_handle_mk(v_fname_3379_, v___x_3385_);
if (lean_ptr_tag(v___x_3386_) == 0)
{
lean_object* v_a_3387_; size_t v___x_3388_; uint8_t v___x_3389_; 
v_a_3387_ = lean_ctor_get(v___x_3386_, 0);
lean_inc(v_a_3387_);
lean_dec_ref_known(v___x_3386_, 1);
v___x_3388_ = ((size_t)0ULL);
v___x_3389_ = lean_usize_dec_lt(v___x_3388_, v___x_3384_);
if (v___x_3389_ == 0)
{
lean_object* v___x_3390_; lean_object* v___y_3391_; uint8_t v___y_3392_; 
v___x_3390_ = lean_obj_once(&l_IO_FS_readBinFile___closed__0, &l_IO_FS_readBinFile___closed__0_once, _init_l_IO_FS_readBinFile___closed__0);
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(v_a_3387_, v___x_3390_);
v___y_3391_ = _res.v0;
v___y_3392_ = _res.v1;
}
lean_dec(v_a_3387_);
struct lean_results_1 _res = {v___y_3391_, v___y_3392_};
return _res;
}
else
{
lean_object* v___x_3393_; 
v___x_3393_ = lean_io_prim_handle_read(v_a_3387_, v___x_3384_);
if (lean_ptr_tag(v___x_3393_) == 0)
{
lean_object* v_a_3394_; lean_object* v___y_3395_; uint8_t v___y_3396_; 
v_a_3394_ = lean_ctor_get(v___x_3393_, 0);
lean_inc(v_a_3394_);
lean_dec_ref_known(v___x_3393_, 1);
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Handle_readBinToEndInto_loop(v_a_3387_, v_a_3394_);
v___y_3395_ = _res.v0;
v___y_3396_ = _res.v1;
}
lean_dec(v_a_3387_);
struct lean_results_1 _res = {v___y_3395_, v___y_3396_};
return _res;
}
else
{
lean_dec(v_a_3387_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3393_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3393_);
lean_dec_ref(v___x_3393_);
return _res;
}
}
}
else
{
lean_object* v_a_3397_; uint8_t v_tag_3398_; 
v_a_3397_ = lean_ctor_get(v___x_3386_, 0);
lean_inc(v_a_3397_);
lean_dec_ref_known(v___x_3386_, 1);
v_tag_3398_ = 1;
struct lean_results_1 _res = {v_a_3397_, v_tag_3398_};
return _res;
}
}
else
{
lean_object* v_a_3399_; uint8_t v_tag_3400_; 
v_a_3399_ = lean_ctor_get(v___x_3381_, 0);
lean_inc(v_a_3399_);
lean_dec_ref_known(v___x_3381_, 1);
v_tag_3400_ = 1;
struct lean_results_1 _res = {v_a_3399_, v_tag_3400_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_readBinFile___boxed(lean_object* v_fname_3401_, lean_object* v_a_3402_){
_start:
{
lean_object* v_res_3403_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_fname_3401_);
v_res_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3403_, 0, _res.v0);
}
lean_dec_ref(v_fname_3401_);
return v_res_3403_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_readFile(lean_object* v_fname_3406_){
_start:
{
lean_object* v___y_3408_; uint8_t v___y_3409_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_fname_3406_);
v___y_3408_ = _res.v0;
v___y_3409_ = _res.v1;
}
if (v___y_3409_ == 0)
{
uint8_t v___x_3410_; 
v___x_3410_ = lean_string_validate_utf8(v___y_3408_);
if (v___x_3410_ == 0)
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; uint8_t v_tag_3416_; 
lean_dec(v___y_3408_);
v___x_3411_ = ((lean_object*)(l_IO_FS_readFile___closed__0));
v___x_3412_ = lean_string_append(v___x_3411_, v_fname_3406_);
v___x_3413_ = ((lean_object*)(l_IO_FS_readFile___closed__1));
v___x_3414_ = lean_string_append(v___x_3412_, v___x_3413_);
v___x_3415_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3415_, 0, v___x_3414_);
v_tag_3416_ = 1;
struct lean_results_1 _res = {v___x_3415_, v_tag_3416_};
return _res;
}
else
{
lean_object* v___x_3417_; uint8_t v_tag_3418_; 
v___x_3417_ = lean_string_from_utf8_unchecked(v___y_3408_);
v_tag_3418_ = 0;
struct lean_results_1 _res = {v___x_3417_, v_tag_3418_};
return _res;
}
}
else
{
uint8_t v_tag_3419_; 
v_tag_3419_ = 1;
struct lean_results_1 _res = {v___y_3408_, v_tag_3419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_readFile___boxed(lean_object* v_fname_3420_, lean_object* v_a_3421_){
_start:
{
lean_object* v_res_3422_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_fname_3420_);
v_res_3422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3422_, 0, _res.v0);
}
lean_dec_ref(v_fname_3420_);
return v_res_3422_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__0(lean_object* v_x_3423_){
_start:
{
lean_object* v_fst_3424_; 
v_fst_3424_ = lean_ctor_get(v_x_3423_, 0);
lean_inc(v_fst_3424_);
return v_fst_3424_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__0___boxed(lean_object* v_x_3425_){
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l_IO_withStdin___redArg___lam__0(v_x_3425_);
lean_dec_ref(v_x_3425_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__1(lean_object* v___x_3427_, lean_object* v_x_3428_){
_start:
{
lean_inc(v___x_3427_);
return v___x_3427_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__1___boxed(lean_object* v___x_3429_, lean_object* v_x_3430_){
_start:
{
lean_object* v_res_3431_; 
v_res_3431_ = l_IO_withStdin___redArg___lam__1(v___x_3429_, v_x_3430_);
lean_dec(v_x_3430_);
lean_dec(v___x_3429_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg___lam__2(lean_object* v_toFunctor_3432_, lean_object* v_inst_3433_, lean_object* v_inst_3434_, lean_object* v_x_3435_, lean_object* v___f_3436_, lean_object* v_prev_3437_){
_start:
{
lean_object* v_map_3438_; lean_object* v_mapConst_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___f_3444_; lean_object* v_y_3445_; lean_object* v___x_3446_; 
v_map_3438_ = lean_ctor_get(v_toFunctor_3432_, 0);
lean_inc(v_map_3438_);
v_mapConst_3439_ = lean_ctor_get(v_toFunctor_3432_, 1);
lean_inc(v_mapConst_3439_);
lean_dec_ref(v_toFunctor_3432_);
v___x_3440_ = lean_alloc_closure((void*)(l_IO_setStdin___boxed), 2, 1);
lean_closure_set(v___x_3440_, 0, v_prev_3437_);
v___x_3441_ = lean_apply_2(v_inst_3433_, lean_box(0), v___x_3440_);
v___x_3442_ = lean_box(0);
v___x_3443_ = lean_apply_4(v_mapConst_3439_, lean_box(0), lean_box(0), v___x_3442_, v___x_3441_);
v___f_3444_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3444_, 0, v___x_3443_);
v_y_3445_ = lean_apply_4(v_inst_3434_, lean_box(0), lean_box(0), v_x_3435_, v___f_3444_);
v___x_3446_ = lean_apply_4(v_map_3438_, lean_box(0), lean_box(0), v___f_3436_, v_y_3445_);
return v___x_3446_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___redArg(lean_object* v_inst_3448_, lean_object* v_inst_3449_, lean_object* v_inst_3450_, lean_object* v_h_3451_, lean_object* v_x_3452_){
_start:
{
lean_object* v_toApplicative_3453_; lean_object* v_toBind_3454_; lean_object* v_toFunctor_3455_; lean_object* v___f_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___f_3459_; lean_object* v___x_3460_; 
v_toApplicative_3453_ = lean_ctor_get(v_inst_3448_, 0);
lean_inc_ref(v_toApplicative_3453_);
v_toBind_3454_ = lean_ctor_get(v_inst_3448_, 1);
lean_inc(v_toBind_3454_);
lean_dec_ref(v_inst_3448_);
v_toFunctor_3455_ = lean_ctor_get(v_toApplicative_3453_, 0);
lean_inc_ref(v_toFunctor_3455_);
lean_dec_ref(v_toApplicative_3453_);
v___f_3456_ = ((lean_object*)(l_IO_withStdin___redArg___closed__0));
v___x_3457_ = lean_alloc_closure((void*)(l_IO_setStdin___boxed), 2, 1);
lean_closure_set(v___x_3457_, 0, v_h_3451_);
lean_inc(v_inst_3450_);
v___x_3458_ = lean_apply_2(v_inst_3450_, lean_box(0), v___x_3457_);
v___f_3459_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3459_, 0, v_toFunctor_3455_);
lean_closure_set(v___f_3459_, 1, v_inst_3450_);
lean_closure_set(v___f_3459_, 2, v_inst_3449_);
lean_closure_set(v___f_3459_, 3, v_x_3452_);
lean_closure_set(v___f_3459_, 4, v___f_3456_);
v___x_3460_ = lean_apply_4(v_toBind_3454_, lean_box(0), lean_box(0), v___x_3458_, v___f_3459_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin(lean_object* v_m_3461_, lean_object* v_00_u03b1_3462_, lean_object* v_inst_3463_, lean_object* v_inst_3464_, lean_object* v_inst_3465_, lean_object* v_h_3466_, lean_object* v_x_3467_){
_start:
{
lean_object* v___x_3468_; 
v___x_3468_ = l_IO_withStdin___redArg(v_inst_3463_, v_inst_3464_, v_inst_3465_, v_h_3466_, v_x_3467_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___redArg___lam__2(lean_object* v_toFunctor_3469_, lean_object* v_inst_3470_, lean_object* v_inst_3471_, lean_object* v_x_3472_, lean_object* v___f_3473_, lean_object* v_prev_3474_){
_start:
{
lean_object* v_map_3475_; lean_object* v_mapConst_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___f_3481_; lean_object* v_y_3482_; lean_object* v___x_3483_; 
v_map_3475_ = lean_ctor_get(v_toFunctor_3469_, 0);
lean_inc(v_map_3475_);
v_mapConst_3476_ = lean_ctor_get(v_toFunctor_3469_, 1);
lean_inc(v_mapConst_3476_);
lean_dec_ref(v_toFunctor_3469_);
v___x_3477_ = lean_alloc_closure((void*)(l_IO_setStdout___boxed), 2, 1);
lean_closure_set(v___x_3477_, 0, v_prev_3474_);
v___x_3478_ = lean_apply_2(v_inst_3470_, lean_box(0), v___x_3477_);
v___x_3479_ = lean_box(0);
v___x_3480_ = lean_apply_4(v_mapConst_3476_, lean_box(0), lean_box(0), v___x_3479_, v___x_3478_);
v___f_3481_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3481_, 0, v___x_3480_);
v_y_3482_ = lean_apply_4(v_inst_3471_, lean_box(0), lean_box(0), v_x_3472_, v___f_3481_);
v___x_3483_ = lean_apply_4(v_map_3475_, lean_box(0), lean_box(0), v___f_3473_, v_y_3482_);
return v___x_3483_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___redArg(lean_object* v_inst_3484_, lean_object* v_inst_3485_, lean_object* v_inst_3486_, lean_object* v_h_3487_, lean_object* v_x_3488_){
_start:
{
lean_object* v_toApplicative_3489_; lean_object* v_toBind_3490_; lean_object* v_toFunctor_3491_; lean_object* v___f_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___f_3495_; lean_object* v___x_3496_; 
v_toApplicative_3489_ = lean_ctor_get(v_inst_3484_, 0);
lean_inc_ref(v_toApplicative_3489_);
v_toBind_3490_ = lean_ctor_get(v_inst_3484_, 1);
lean_inc(v_toBind_3490_);
lean_dec_ref(v_inst_3484_);
v_toFunctor_3491_ = lean_ctor_get(v_toApplicative_3489_, 0);
lean_inc_ref(v_toFunctor_3491_);
lean_dec_ref(v_toApplicative_3489_);
v___f_3492_ = ((lean_object*)(l_IO_withStdin___redArg___closed__0));
v___x_3493_ = lean_alloc_closure((void*)(l_IO_setStdout___boxed), 2, 1);
lean_closure_set(v___x_3493_, 0, v_h_3487_);
lean_inc(v_inst_3486_);
v___x_3494_ = lean_apply_2(v_inst_3486_, lean_box(0), v___x_3493_);
v___f_3495_ = lean_alloc_closure((void*)(l_IO_withStdout___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3495_, 0, v_toFunctor_3491_);
lean_closure_set(v___f_3495_, 1, v_inst_3486_);
lean_closure_set(v___f_3495_, 2, v_inst_3485_);
lean_closure_set(v___f_3495_, 3, v_x_3488_);
lean_closure_set(v___f_3495_, 4, v___f_3492_);
v___x_3496_ = lean_apply_4(v_toBind_3490_, lean_box(0), lean_box(0), v___x_3494_, v___f_3495_);
return v___x_3496_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout(lean_object* v_m_3497_, lean_object* v_00_u03b1_3498_, lean_object* v_inst_3499_, lean_object* v_inst_3500_, lean_object* v_inst_3501_, lean_object* v_h_3502_, lean_object* v_x_3503_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l_IO_withStdout___redArg(v_inst_3499_, v_inst_3500_, v_inst_3501_, v_h_3502_, v_x_3503_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___redArg___lam__2(lean_object* v_toFunctor_3505_, lean_object* v_inst_3506_, lean_object* v_inst_3507_, lean_object* v_x_3508_, lean_object* v___f_3509_, lean_object* v_prev_3510_){
_start:
{
lean_object* v_map_3511_; lean_object* v_mapConst_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___f_3517_; lean_object* v_y_3518_; lean_object* v___x_3519_; 
v_map_3511_ = lean_ctor_get(v_toFunctor_3505_, 0);
lean_inc(v_map_3511_);
v_mapConst_3512_ = lean_ctor_get(v_toFunctor_3505_, 1);
lean_inc(v_mapConst_3512_);
lean_dec_ref(v_toFunctor_3505_);
v___x_3513_ = lean_alloc_closure((void*)(l_IO_setStderr___boxed), 2, 1);
lean_closure_set(v___x_3513_, 0, v_prev_3510_);
v___x_3514_ = lean_apply_2(v_inst_3506_, lean_box(0), v___x_3513_);
v___x_3515_ = lean_box(0);
v___x_3516_ = lean_apply_4(v_mapConst_3512_, lean_box(0), lean_box(0), v___x_3515_, v___x_3514_);
v___f_3517_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3517_, 0, v___x_3516_);
v_y_3518_ = lean_apply_4(v_inst_3507_, lean_box(0), lean_box(0), v_x_3508_, v___f_3517_);
v___x_3519_ = lean_apply_4(v_map_3511_, lean_box(0), lean_box(0), v___f_3509_, v_y_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___redArg(lean_object* v_inst_3520_, lean_object* v_inst_3521_, lean_object* v_inst_3522_, lean_object* v_h_3523_, lean_object* v_x_3524_){
_start:
{
lean_object* v_toApplicative_3525_; lean_object* v_toBind_3526_; lean_object* v_toFunctor_3527_; lean_object* v___f_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___f_3531_; lean_object* v___x_3532_; 
v_toApplicative_3525_ = lean_ctor_get(v_inst_3520_, 0);
lean_inc_ref(v_toApplicative_3525_);
v_toBind_3526_ = lean_ctor_get(v_inst_3520_, 1);
lean_inc(v_toBind_3526_);
lean_dec_ref(v_inst_3520_);
v_toFunctor_3527_ = lean_ctor_get(v_toApplicative_3525_, 0);
lean_inc_ref(v_toFunctor_3527_);
lean_dec_ref(v_toApplicative_3525_);
v___f_3528_ = ((lean_object*)(l_IO_withStdin___redArg___closed__0));
v___x_3529_ = lean_alloc_closure((void*)(l_IO_setStderr___boxed), 2, 1);
lean_closure_set(v___x_3529_, 0, v_h_3523_);
lean_inc(v_inst_3522_);
v___x_3530_ = lean_apply_2(v_inst_3522_, lean_box(0), v___x_3529_);
v___f_3531_ = lean_alloc_closure((void*)(l_IO_withStderr___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3531_, 0, v_toFunctor_3527_);
lean_closure_set(v___f_3531_, 1, v_inst_3522_);
lean_closure_set(v___f_3531_, 2, v_inst_3521_);
lean_closure_set(v___f_3531_, 3, v_x_3524_);
lean_closure_set(v___f_3531_, 4, v___f_3528_);
v___x_3532_ = lean_apply_4(v_toBind_3526_, lean_box(0), lean_box(0), v___x_3530_, v___f_3531_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr(lean_object* v_m_3533_, lean_object* v_00_u03b1_3534_, lean_object* v_inst_3535_, lean_object* v_inst_3536_, lean_object* v_inst_3537_, lean_object* v_h_3538_, lean_object* v_x_3539_){
_start:
{
lean_object* v___x_3540_; 
v___x_3540_ = l_IO_withStderr___redArg(v_inst_3535_, v_inst_3536_, v_inst_3537_, v_h_3538_, v_x_3539_);
return v___x_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___redArg(lean_object* v_inst_3541_, lean_object* v_s_3542_){
_start:
{
lean_object* v___x_3544_; lean_object* v_putStr_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3544_ = lean_get_stdout();
v_putStr_3545_ = lean_ctor_get(v___x_3544_, 4);
lean_inc_ref(v_putStr_3545_);
lean_dec_ref(v___x_3544_);
v___x_3546_ = lean_apply_1(v_inst_3541_, v_s_3542_);
v___x_3547_ = lean_apply_2(v_putStr_3545_, v___x_3546_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3547_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3547_);
lean_dec_ref(v___x_3547_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___redArg___boxed(lean_object* v_inst_3548_, lean_object* v_s_3549_, lean_object* v_a_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l_IO_print___redArg(v_inst_3548_, v_s_3549_);
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
return v_res_3551_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print(lean_object* v_00_u03b1_3552_, lean_object* v_inst_3553_, lean_object* v_s_3554_){
_start:
{
return l_IO_print___redArg(v_inst_3553_, v_s_3554_);
}
}
LEAN_EXPORT lean_object* l_IO_print___boxed(lean_object* v_00_u03b1_3558_, lean_object* v_inst_3559_, lean_object* v_s_3560_, lean_object* v_a_3561_){
_start:
{
lean_object* v_res_3562_; 
{
struct lean_results_1 _res = l_IO_print(v_00_u03b1_3558_, v_inst_3559_, v_s_3560_);
v_res_3562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3562_, 0, _res.v0);
}
return v_res_3562_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___redArg(lean_object* v_inst_3564_, lean_object* v_s_3565_){
_start:
{
lean_object* v___f_3567_; lean_object* v___x_3568_; uint32_t v___x_3569_; lean_object* v___x_3570_; 
v___f_3567_ = ((lean_object*)(l_IO_println___redArg___closed__0));
v___x_3568_ = lean_apply_1(v_inst_3564_, v_s_3565_);
v___x_3569_ = 10;
v___x_3570_ = lean_string_push(v___x_3568_, v___x_3569_);
return l_IO_print___redArg(v___f_3567_, v___x_3570_);
}
}
LEAN_EXPORT lean_object* l_IO_println___redArg___boxed(lean_object* v_inst_3573_, lean_object* v_s_3574_, lean_object* v_a_3575_){
_start:
{
lean_object* v_res_3576_; 
{
struct lean_results_1 _res = l_IO_println___redArg(v_inst_3573_, v_s_3574_);
v_res_3576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3576_, 0, _res.v0);
}
return v_res_3576_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println(lean_object* v_00_u03b1_3577_, lean_object* v_inst_3578_, lean_object* v_s_3579_){
_start:
{
return l_IO_println___redArg(v_inst_3578_, v_s_3579_);
}
}
LEAN_EXPORT lean_object* l_IO_println___boxed(lean_object* v_00_u03b1_3583_, lean_object* v_inst_3584_, lean_object* v_s_3585_, lean_object* v_a_3586_){
_start:
{
lean_object* v_res_3587_; 
{
struct lean_results_1 _res = l_IO_println(v_00_u03b1_3583_, v_inst_3584_, v_s_3585_);
v_res_3587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3587_, 0, _res.v0);
}
return v_res_3587_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___redArg(lean_object* v_inst_3588_, lean_object* v_s_3589_){
_start:
{
lean_object* v___x_3591_; lean_object* v_putStr_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; 
v___x_3591_ = lean_get_stderr();
v_putStr_3592_ = lean_ctor_get(v___x_3591_, 4);
lean_inc_ref(v_putStr_3592_);
lean_dec_ref(v___x_3591_);
v___x_3593_ = lean_apply_1(v_inst_3588_, v_s_3589_);
v___x_3594_ = lean_apply_2(v_putStr_3592_, v___x_3593_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3594_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3594_);
lean_dec_ref(v___x_3594_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___redArg___boxed(lean_object* v_inst_3595_, lean_object* v_s_3596_, lean_object* v_a_3597_){
_start:
{
lean_object* v_res_3598_; 
{
struct lean_results_1 _res = l_IO_eprint___redArg(v_inst_3595_, v_s_3596_);
v_res_3598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3598_, 0, _res.v0);
}
return v_res_3598_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint(lean_object* v_00_u03b1_3599_, lean_object* v_inst_3600_, lean_object* v_s_3601_){
_start:
{
return l_IO_eprint___redArg(v_inst_3600_, v_s_3601_);
}
}
LEAN_EXPORT lean_object* l_IO_eprint___boxed(lean_object* v_00_u03b1_3605_, lean_object* v_inst_3606_, lean_object* v_s_3607_, lean_object* v_a_3608_){
_start:
{
lean_object* v_res_3609_; 
{
struct lean_results_1 _res = l_IO_eprint(v_00_u03b1_3605_, v_inst_3606_, v_s_3607_);
v_res_3609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3609_, 0, _res.v0);
}
return v_res_3609_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___redArg(lean_object* v_inst_3610_, lean_object* v_s_3611_){
_start:
{
lean_object* v___f_3613_; lean_object* v___x_3614_; uint32_t v___x_3615_; lean_object* v___x_3616_; 
v___f_3613_ = ((lean_object*)(l_IO_println___redArg___closed__0));
v___x_3614_ = lean_apply_1(v_inst_3610_, v_s_3611_);
v___x_3615_ = 10;
v___x_3616_ = lean_string_push(v___x_3614_, v___x_3615_);
return l_IO_eprint___redArg(v___f_3613_, v___x_3616_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___redArg___boxed(lean_object* v_inst_3619_, lean_object* v_s_3620_, lean_object* v_a_3621_){
_start:
{
lean_object* v_res_3622_; 
{
struct lean_results_1 _res = l_IO_eprintln___redArg(v_inst_3619_, v_s_3620_);
v_res_3622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3622_, 0, _res.v0);
}
return v_res_3622_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln(lean_object* v_00_u03b1_3623_, lean_object* v_inst_3624_, lean_object* v_s_3625_){
_start:
{
return l_IO_eprintln___redArg(v_inst_3624_, v_s_3625_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___boxed(lean_object* v_00_u03b1_3629_, lean_object* v_inst_3630_, lean_object* v_s_3631_, lean_object* v_a_3632_){
_start:
{
lean_object* v_res_3633_; 
{
struct lean_results_1 _res = l_IO_eprintln(v_00_u03b1_3629_, v_inst_3630_, v_s_3631_);
v_res_3633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3633_, 0, _res.v0);
}
return v_res_3633_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0(lean_object* v_s_3634_){
_start:
{
lean_object* v___x_3636_; lean_object* v_putStr_3637_; lean_object* v___x_3638_; 
v___x_3636_ = lean_get_stderr();
v_putStr_3637_ = lean_ctor_get(v___x_3636_, 4);
lean_inc_ref(v_putStr_3637_);
lean_dec_ref(v___x_3636_);
v___x_3638_ = lean_apply_2(v_putStr_3637_, v_s_3634_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3638_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3638_);
lean_dec_ref(v___x_3638_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0___boxed(lean_object* v_s_3639_, lean_object* v_a_3640_){
_start:
{
lean_object* v_res_3641_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0(v_s_3639_);
v_res_3641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3641_, 0, _res.v0);
}
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* lean_io_eprint(lean_object* v_s_3642_){
_start:
{
lean_object* v___x_3644_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0(v_s_3642_);
v___x_3644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3644_, 0, _res.v0);
}
return v___x_3644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_eprintAux___boxed(lean_object* v_s_3645_, lean_object* v_a_3646_){
_start:
{
lean_object* v_res_3647_; 
v_res_3647_ = lean_io_eprint(v_s_3645_);
return v_res_3647_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0(lean_object* v_s_3648_){
_start:
{
uint32_t v___x_3650_; lean_object* v___x_3651_; 
v___x_3650_ = 10;
v___x_3651_ = lean_string_push(v_s_3648_, v___x_3650_);
return l_IO_eprint___at___00__private_Init_System_IO_0__IO_eprintAux_spec__0(v___x_3651_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0___boxed(lean_object* v_s_3654_, lean_object* v_a_3655_){
_start:
{
lean_object* v_res_3656_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0(v_s_3654_);
v_res_3656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3656_, 0, _res.v0);
}
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* lean_io_eprintln(lean_object* v_s_3657_){
_start:
{
lean_object* v___x_3659_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Init_System_IO_0__IO_eprintlnAux_spec__0(v_s_3657_);
v___x_3659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3659_, 0, _res.v0);
}
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_eprintlnAux___boxed(lean_object* v_s_3660_, lean_object* v_a_3661_){
_start:
{
lean_object* v_res_3662_; 
v_res_3662_ = lean_io_eprintln(v_s_3660_);
return v_res_3662_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_appDir(){
_start:
{
lean_object* v___x_3666_; 
v___x_3666_ = lean_io_app_path();
if (lean_ptr_tag(v___x_3666_) == 0)
{
lean_object* v_a_3667_; lean_object* v___x_3668_; 
v_a_3667_ = lean_ctor_get(v___x_3666_, 0);
lean_inc_n(v_a_3667_, 2);
lean_dec_ref_known(v___x_3666_, 1);
v___x_3668_ = l_System_FilePath_parent(v_a_3667_);
if (!lean_is_scalar(v___x_3668_))
{
lean_object* v_val_3675_; lean_object* v___x_3676_; 
lean_dec(v_a_3667_);
v_val_3675_ = lean_ctor_get(v___x_3668_, 0);
lean_inc(v_val_3675_);
lean_dec_ref_known(v___x_3668_, 1);
v___x_3676_ = lean_io_realpath(v_val_3675_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3676_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3676_);
lean_dec_ref(v___x_3676_);
return _res;
}
else
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; uint8_t v_tag_3674_; 
v___x_3669_ = ((lean_object*)(l_IO_appDir___closed__0));
v___x_3670_ = lean_string_append(v___x_3669_, v_a_3667_);
lean_dec(v_a_3667_);
v___x_3671_ = ((lean_object*)(l_IO_appDir___closed__1));
v___x_3672_ = lean_string_append(v___x_3670_, v___x_3671_);
v___x_3673_ = lean_mk_io_user_error(v___x_3672_);
v_tag_3674_ = 1;
struct lean_results_1 _res = {v___x_3673_, v_tag_3674_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3666_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3666_);
lean_dec_ref(v___x_3666_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_appDir___boxed(lean_object* v_a_3677_){
_start:
{
lean_object* v_res_3678_; 
{
struct lean_results_1 _res = l_IO_appDir();
v_res_3678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3678_, 0, _res.v0);
}
return v_res_3678_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_createDirAll(lean_object* v_p_3679_){
_start:
{
uint8_t v___x_3688_; 
v___x_3688_ = l_System_FilePath_isDir(v_p_3679_);
if (v___x_3688_ == 0)
{
lean_object* v___x_3689_; 
lean_inc_ref(v_p_3679_);
v___x_3689_ = l_System_FilePath_parent(v_p_3679_);
if (!lean_is_scalar(v___x_3689_))
{
lean_object* v_val_3690_; lean_object* v___y_3691_; uint8_t v___y_3692_; 
v_val_3690_ = lean_ctor_get(v___x_3689_, 0);
lean_inc(v_val_3690_);
lean_dec_ref_known(v___x_3689_, 1);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_val_3690_);
v___y_3691_ = _res.v0;
v___y_3692_ = _res.v1;
}
if (v___y_3692_ == 0)
{
lean_dec(v___y_3691_);
goto v___jp_3681_;
}
else
{
lean_dec_ref(v_p_3679_);
struct lean_results_1 _res = {v___y_3691_, v___y_3692_};
return _res;
}
}
else
{
goto v___jp_3681_;
}
}
else
{
lean_object* v___x_3693_; uint8_t v_tag_3694_; 
lean_dec_ref(v_p_3679_);
v___x_3693_ = lean_box(0);
v_tag_3694_ = 0;
struct lean_results_1 _res = {v___x_3693_, v_tag_3694_};
return _res;
}
v___jp_3681_:
{
lean_object* v___x_3682_; 
v___x_3682_ = lean_io_create_dir(v_p_3679_);
if (lean_ptr_tag(v___x_3682_) == 0)
{
lean_dec_ref(v_p_3679_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3682_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3682_);
lean_dec_ref(v___x_3682_);
return _res;
}
else
{
lean_object* v_a_3683_; uint8_t v___x_3684_; 
v_a_3683_ = lean_ctor_get(v___x_3682_, 0);
lean_inc(v_a_3683_);
lean_dec_ref_known(v___x_3682_, 1);
v___x_3684_ = l_System_FilePath_isDir(v_p_3679_);
lean_dec_ref(v_p_3679_);
if (v___x_3684_ == 0)
{
uint8_t v_tag_3685_; 
v_tag_3685_ = 1;
struct lean_results_1 _res = {v_a_3683_, v_tag_3685_};
return _res;
}
else
{
lean_object* v___x_3686_; uint8_t v_tag_3687_; 
lean_dec(v_a_3683_);
v___x_3686_ = lean_box(0);
v_tag_3687_ = 0;
struct lean_results_1 _res = {v___x_3686_, v_tag_3687_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_createDirAll___boxed(lean_object* v_p_3695_, lean_object* v_a_3696_){
_start:
{
lean_object* v_res_3697_; 
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_p_3695_);
v_res_3697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3697_, 0, _res.v0);
}
return v_res_3697_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0(lean_object* v_as_3698_, size_t v_sz_3699_, size_t v_i_3700_, lean_object* v_b_3701_){
_start:
{
lean_object* v_a_3704_; uint8_t v___x_3709_; 
v___x_3709_ = lean_usize_dec_lt(v_i_3700_, v_sz_3699_);
if (v___x_3709_ == 0)
{
uint8_t v_tag_3710_; 
v_tag_3710_ = 0;
struct lean_results_1 _res = {v_b_3701_, v_tag_3710_};
return _res;
}
else
{
lean_object* v___x_3711_; lean_object* v_a_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; 
v___x_3711_ = lean_box(0);
v_a_3712_ = lean_array_uget_borrowed(v_as_3698_, v_i_3700_);
lean_inc(v_a_3712_);
v___x_3713_ = l_IO_FS_DirEntry_path(v_a_3712_);
v___x_3714_ = lean_io_symlink_metadata(v___x_3713_);
if (lean_ptr_tag(v___x_3714_) == 0)
{
lean_object* v_a_3715_; uint8_t v_type_3716_; uint8_t v___x_3717_; uint8_t v___x_3718_; 
v_a_3715_ = lean_ctor_get(v___x_3714_, 0);
lean_inc(v_a_3715_);
lean_dec_ref_known(v___x_3714_, 1);
v_type_3716_ = lean_ctor_get_uint8(v_a_3715_, sizeof(void*)*2 + 16);
lean_dec(v_a_3715_);
v___x_3717_ = 0;
v___x_3718_ = l_IO_FS_instBEqFileType_beq(v_type_3716_, v___x_3717_);
if (v___x_3718_ == 0)
{
lean_object* v___x_3719_; 
v___x_3719_ = lean_io_remove_file(v___x_3713_);
lean_dec_ref(v___x_3713_);
if (lean_ptr_tag(v___x_3719_) == 0)
{
lean_dec_ref_known(v___x_3719_, 1);
v_a_3704_ = v___x_3711_;
goto v___jp_3703_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3719_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3719_);
lean_dec_ref(v___x_3719_);
return _res;
}
}
else
{
lean_object* v___y_3720_; uint8_t v___y_3721_; 
{
struct lean_results_1 _res = l_IO_FS_removeDirAll(v___x_3713_);
v___y_3720_ = _res.v0;
v___y_3721_ = _res.v1;
}
lean_dec_ref(v___x_3713_);
if (v___y_3721_ == 0)
{
lean_dec(v___y_3720_);
v_a_3704_ = v___x_3711_;
goto v___jp_3703_;
}
else
{
struct lean_results_1 _res = {v___y_3720_, v___y_3721_};
return _res;
}
}
}
else
{
lean_object* v_a_3722_; uint8_t v_tag_3723_; 
lean_dec_ref(v___x_3713_);
v_a_3722_ = lean_ctor_get(v___x_3714_, 0);
lean_inc(v_a_3722_);
lean_dec_ref_known(v___x_3714_, 1);
v_tag_3723_ = 1;
struct lean_results_1 _res = {v_a_3722_, v_tag_3723_};
return _res;
}
}
v___jp_3703_:
{
size_t v___x_3705_; size_t v___x_3706_; 
v___x_3705_ = ((size_t)1ULL);
v___x_3706_ = lean_usize_add(v_i_3700_, v___x_3705_);
v_i_3700_ = v___x_3706_;
v_b_3701_ = v_a_3704_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_removeDirAll(lean_object* v_p_3724_){
_start:
{
lean_object* v___x_3726_; 
v___x_3726_ = lean_io_read_dir(v_p_3724_);
if (lean_ptr_tag(v___x_3726_) == 0)
{
lean_object* v_a_3727_; lean_object* v___x_3728_; size_t v_sz_3729_; size_t v___x_3730_; lean_object* v___y_3731_; uint8_t v___y_3732_; 
v_a_3727_ = lean_ctor_get(v___x_3726_, 0);
lean_inc(v_a_3727_);
lean_dec_ref_known(v___x_3726_, 1);
v___x_3728_ = lean_box(0);
v_sz_3729_ = lean_array_size(v_a_3727_);
v___x_3730_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0(v_a_3727_, v_sz_3729_, v___x_3730_, v___x_3728_);
v___y_3731_ = _res.v0;
v___y_3732_ = _res.v1;
}
lean_dec(v_a_3727_);
if (v___y_3732_ == 0)
{
lean_object* v___x_3733_; 
lean_dec(v___y_3731_);
v___x_3733_ = lean_io_remove_dir(v_p_3724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3733_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3733_);
lean_dec_ref(v___x_3733_);
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3731_, v___y_3732_};
return _res;
}
}
else
{
lean_object* v_a_3734_; uint8_t v_tag_3735_; 
v_a_3734_ = lean_ctor_get(v___x_3726_, 0);
lean_inc(v_a_3734_);
lean_dec_ref_known(v___x_3726_, 1);
v_tag_3735_ = 1;
struct lean_results_1 _res = {v_a_3734_, v_tag_3735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_removeDirAll___boxed(lean_object* v_p_3736_, lean_object* v_a_3737_){
_start:
{
lean_object* v_res_3738_; 
{
struct lean_results_1 _res = l_IO_FS_removeDirAll(v_p_3736_);
v_res_3738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3738_, 0, _res.v0);
}
lean_dec_ref(v_p_3736_);
return v_res_3738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0___boxed(lean_object* v_as_3739_, lean_object* v_sz_3740_, lean_object* v_i_3741_, lean_object* v_b_3742_, lean_object* v___y_3743_){
_start:
{
size_t v_sz_boxed_3744_; size_t v_i_boxed_3745_; lean_object* v_res_3746_; 
v_sz_boxed_3744_ = lean_unbox_usize(v_sz_3740_);
lean_dec(v_sz_3740_);
v_i_boxed_3745_ = lean_unbox_usize(v_i_3741_);
lean_dec(v_i_3741_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00IO_FS_removeDirAll_spec__0(v_as_3739_, v_sz_boxed_3744_, v_i_boxed_3745_, v_b_3742_);
v_res_3746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3746_, 0, _res.v0);
}
lean_dec_ref(v_as_3739_);
return v_res_3746_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___redArg___lam__2(lean_object* v_toFunctor_3747_, lean_object* v_f_3748_, lean_object* v_inst_3749_, lean_object* v_inst_3750_, lean_object* v___f_3751_, lean_object* v_____x_3752_){
_start:
{
lean_object* v_fst_3753_; lean_object* v_snd_3754_; lean_object* v_map_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___f_3759_; lean_object* v_y_3760_; lean_object* v___x_3761_; 
v_fst_3753_ = lean_ctor_get(v_____x_3752_, 0);
lean_inc(v_fst_3753_);
v_snd_3754_ = lean_ctor_get(v_____x_3752_, 1);
lean_inc_n(v_snd_3754_, 2);
lean_dec_ref(v_____x_3752_);
v_map_3755_ = lean_ctor_get(v_toFunctor_3747_, 0);
lean_inc(v_map_3755_);
lean_dec_ref(v_toFunctor_3747_);
v___x_3756_ = lean_apply_2(v_f_3748_, v_fst_3753_, v_snd_3754_);
v___x_3757_ = lean_alloc_closure((void*)(l_IO_FS_removeFile___boxed), 2, 1);
lean_closure_set(v___x_3757_, 0, v_snd_3754_);
v___x_3758_ = lean_apply_2(v_inst_3749_, lean_box(0), v___x_3757_);
v___f_3759_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3759_, 0, v___x_3758_);
v_y_3760_ = lean_apply_4(v_inst_3750_, lean_box(0), lean_box(0), v___x_3756_, v___f_3759_);
v___x_3761_ = lean_apply_4(v_map_3755_, lean_box(0), lean_box(0), v___f_3751_, v_y_3760_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___redArg(lean_object* v_inst_3763_, lean_object* v_inst_3764_, lean_object* v_inst_3765_, lean_object* v_f_3766_){
_start:
{
lean_object* v_toApplicative_3767_; lean_object* v_toBind_3768_; lean_object* v_toFunctor_3769_; lean_object* v___f_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___f_3773_; lean_object* v___x_3774_; 
v_toApplicative_3767_ = lean_ctor_get(v_inst_3763_, 0);
lean_inc_ref(v_toApplicative_3767_);
v_toBind_3768_ = lean_ctor_get(v_inst_3763_, 1);
lean_inc(v_toBind_3768_);
lean_dec_ref(v_inst_3763_);
v_toFunctor_3769_ = lean_ctor_get(v_toApplicative_3767_, 0);
lean_inc_ref(v_toFunctor_3769_);
lean_dec_ref(v_toApplicative_3767_);
v___f_3770_ = ((lean_object*)(l_IO_withStdin___redArg___closed__0));
v___x_3771_ = ((lean_object*)(l_IO_FS_withTempFile___redArg___closed__0));
lean_inc(v_inst_3765_);
v___x_3772_ = lean_apply_2(v_inst_3765_, lean_box(0), v___x_3771_);
v___f_3773_ = lean_alloc_closure((void*)(l_IO_FS_withTempFile___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3773_, 0, v_toFunctor_3769_);
lean_closure_set(v___f_3773_, 1, v_f_3766_);
lean_closure_set(v___f_3773_, 2, v_inst_3765_);
lean_closure_set(v___f_3773_, 3, v_inst_3764_);
lean_closure_set(v___f_3773_, 4, v___f_3770_);
v___x_3774_ = lean_apply_4(v_toBind_3768_, lean_box(0), lean_box(0), v___x_3772_, v___f_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile(lean_object* v_m_3775_, lean_object* v_00_u03b1_3776_, lean_object* v_inst_3777_, lean_object* v_inst_3778_, lean_object* v_inst_3779_, lean_object* v_f_3780_){
_start:
{
lean_object* v___x_3781_; 
v___x_3781_ = l_IO_FS_withTempFile___redArg(v_inst_3777_, v_inst_3778_, v_inst_3779_, v_f_3780_);
return v___x_3781_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___redArg___lam__2(lean_object* v_toFunctor_3782_, lean_object* v_f_3783_, lean_object* v_inst_3784_, lean_object* v_inst_3785_, lean_object* v___f_3786_, lean_object* v_path_3787_){
_start:
{
lean_object* v_map_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___f_3792_; lean_object* v_y_3793_; lean_object* v___x_3794_; 
v_map_3788_ = lean_ctor_get(v_toFunctor_3782_, 0);
lean_inc(v_map_3788_);
lean_dec_ref(v_toFunctor_3782_);
lean_inc_ref(v_path_3787_);
v___x_3789_ = lean_apply_1(v_f_3783_, v_path_3787_);
v___x_3790_ = lean_alloc_closure((void*)(l_IO_FS_removeDirAll___boxed), 2, 1);
lean_closure_set(v___x_3790_, 0, v_path_3787_);
v___x_3791_ = lean_apply_2(v_inst_3784_, lean_box(0), v___x_3790_);
v___f_3792_ = lean_alloc_closure((void*)(l_IO_withStdin___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3792_, 0, v___x_3791_);
v_y_3793_ = lean_apply_4(v_inst_3785_, lean_box(0), lean_box(0), v___x_3789_, v___f_3792_);
v___x_3794_ = lean_apply_4(v_map_3788_, lean_box(0), lean_box(0), v___f_3786_, v_y_3793_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___redArg(lean_object* v_inst_3796_, lean_object* v_inst_3797_, lean_object* v_inst_3798_, lean_object* v_f_3799_){
_start:
{
lean_object* v_toApplicative_3800_; lean_object* v_toBind_3801_; lean_object* v_toFunctor_3802_; lean_object* v___f_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___f_3806_; lean_object* v___x_3807_; 
v_toApplicative_3800_ = lean_ctor_get(v_inst_3796_, 0);
lean_inc_ref(v_toApplicative_3800_);
v_toBind_3801_ = lean_ctor_get(v_inst_3796_, 1);
lean_inc(v_toBind_3801_);
lean_dec_ref(v_inst_3796_);
v_toFunctor_3802_ = lean_ctor_get(v_toApplicative_3800_, 0);
lean_inc_ref(v_toFunctor_3802_);
lean_dec_ref(v_toApplicative_3800_);
v___f_3803_ = ((lean_object*)(l_IO_withStdin___redArg___closed__0));
v___x_3804_ = ((lean_object*)(l_IO_FS_withTempDir___redArg___closed__0));
lean_inc(v_inst_3798_);
v___x_3805_ = lean_apply_2(v_inst_3798_, lean_box(0), v___x_3804_);
v___f_3806_ = lean_alloc_closure((void*)(l_IO_FS_withTempDir___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3806_, 0, v_toFunctor_3802_);
lean_closure_set(v___f_3806_, 1, v_f_3799_);
lean_closure_set(v___f_3806_, 2, v_inst_3798_);
lean_closure_set(v___f_3806_, 3, v_inst_3797_);
lean_closure_set(v___f_3806_, 4, v___f_3803_);
v___x_3807_ = lean_apply_4(v_toBind_3801_, lean_box(0), lean_box(0), v___x_3805_, v___f_3806_);
return v___x_3807_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempDir(lean_object* v_m_3808_, lean_object* v_00_u03b1_3809_, lean_object* v_inst_3810_, lean_object* v_inst_3811_, lean_object* v_inst_3812_, lean_object* v_f_3813_){
_start:
{
lean_object* v___x_3814_; 
v___x_3814_ = l_IO_FS_withTempDir___redArg(v_inst_3810_, v_inst_3811_, v_inst_3812_, v_f_3813_);
return v___x_3814_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_getCurrentDir___boxed(lean_object* v_a_00___x40___internal___hyg_3816_){
_start:
{
lean_object* v_res_3817_; 
v_res_3817_ = lean_io_process_get_current_dir();
return v_res_3817_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_setCurrentDir___boxed(lean_object* v_path_3820_, lean_object* v_a_00___x40___internal___hyg_3821_){
_start:
{
lean_object* v_res_3822_; 
v_res_3822_ = lean_io_process_set_current_dir(v_path_3820_);
lean_dec_ref(v_path_3820_);
return v_res_3822_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_getPID___boxed(lean_object* v_a_00___x40___internal___hyg_3824_){
_start:
{
uint32_t v_res_3825_; lean_object* v_r_3826_; 
v_res_3825_ = lean_io_process_get_pid();
v_r_3826_ = lean_box_uint32(v_res_3825_);
return v_r_3826_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorIdx___impl(uint8_t v_x_3827_){
_start:
{
lean_object* v___x_3828_; lean_object* v___x_3829_; 
v___x_3828_ = lean_box(v_x_3827_);
v___x_3829_ = lean_obj_tag_nat(v___x_3828_);
lean_dec(v___x_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorIdx___impl___boxed(lean_object* v_x_3830_){
_start:
{
uint8_t v_x_4__boxed_3831_; lean_object* v_res_3832_; 
v_x_4__boxed_3831_ = lean_unbox(v_x_3830_);
v_res_3832_ = l_IO_Process_Stdio_ctorIdx___impl(v_x_4__boxed_3831_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___redArg(lean_object* v_k_3833_){
_start:
{
lean_inc(v_k_3833_);
return v_k_3833_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___redArg___boxed(lean_object* v_k_3834_){
_start:
{
lean_object* v_res_3835_; 
v_res_3835_ = l_IO_Process_Stdio_ctorElim___redArg(v_k_3834_);
lean_dec(v_k_3834_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim(lean_object* v_motive_3836_, lean_object* v_ctorIdx_3837_, uint8_t v_t_3838_, lean_object* v_h_3839_, lean_object* v_k_3840_){
_start:
{
lean_inc(v_k_3840_);
return v_k_3840_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_ctorElim___boxed(lean_object* v_motive_3841_, lean_object* v_ctorIdx_3842_, lean_object* v_t_3843_, lean_object* v_h_3844_, lean_object* v_k_3845_){
_start:
{
uint8_t v_t_boxed_3846_; lean_object* v_res_3847_; 
v_t_boxed_3846_ = lean_unbox(v_t_3843_);
v_res_3847_ = l_IO_Process_Stdio_ctorElim(v_motive_3841_, v_ctorIdx_3842_, v_t_boxed_3846_, v_h_3844_, v_k_3845_);
lean_dec(v_k_3845_);
lean_dec(v_ctorIdx_3842_);
return v_res_3847_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___redArg(lean_object* v_piped_3848_){
_start:
{
lean_inc(v_piped_3848_);
return v_piped_3848_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___redArg___boxed(lean_object* v_piped_3849_){
_start:
{
lean_object* v_res_3850_; 
v_res_3850_ = l_IO_Process_Stdio_piped_elim___redArg(v_piped_3849_);
lean_dec(v_piped_3849_);
return v_res_3850_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim(lean_object* v_motive_3851_, uint8_t v_t_3852_, lean_object* v_h_3853_, lean_object* v_piped_3854_){
_start:
{
lean_inc(v_piped_3854_);
return v_piped_3854_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_piped_elim___boxed(lean_object* v_motive_3855_, lean_object* v_t_3856_, lean_object* v_h_3857_, lean_object* v_piped_3858_){
_start:
{
uint8_t v_t_boxed_3859_; lean_object* v_res_3860_; 
v_t_boxed_3859_ = lean_unbox(v_t_3856_);
v_res_3860_ = l_IO_Process_Stdio_piped_elim(v_motive_3855_, v_t_boxed_3859_, v_h_3857_, v_piped_3858_);
lean_dec(v_piped_3858_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___redArg(lean_object* v_inherit_3861_){
_start:
{
lean_inc(v_inherit_3861_);
return v_inherit_3861_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___redArg___boxed(lean_object* v_inherit_3862_){
_start:
{
lean_object* v_res_3863_; 
v_res_3863_ = l_IO_Process_Stdio_inherit_elim___redArg(v_inherit_3862_);
lean_dec(v_inherit_3862_);
return v_res_3863_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim(lean_object* v_motive_3864_, uint8_t v_t_3865_, lean_object* v_h_3866_, lean_object* v_inherit_3867_){
_start:
{
lean_inc(v_inherit_3867_);
return v_inherit_3867_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_inherit_elim___boxed(lean_object* v_motive_3868_, lean_object* v_t_3869_, lean_object* v_h_3870_, lean_object* v_inherit_3871_){
_start:
{
uint8_t v_t_boxed_3872_; lean_object* v_res_3873_; 
v_t_boxed_3872_ = lean_unbox(v_t_3869_);
v_res_3873_ = l_IO_Process_Stdio_inherit_elim(v_motive_3868_, v_t_boxed_3872_, v_h_3870_, v_inherit_3871_);
lean_dec(v_inherit_3871_);
return v_res_3873_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___redArg(lean_object* v_null_3874_){
_start:
{
lean_inc(v_null_3874_);
return v_null_3874_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___redArg___boxed(lean_object* v_null_3875_){
_start:
{
lean_object* v_res_3876_; 
v_res_3876_ = l_IO_Process_Stdio_null_elim___redArg(v_null_3875_);
lean_dec(v_null_3875_);
return v_res_3876_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim(lean_object* v_motive_3877_, uint8_t v_t_3878_, lean_object* v_h_3879_, lean_object* v_null_3880_){
_start:
{
lean_inc(v_null_3880_);
return v_null_3880_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Stdio_null_elim___boxed(lean_object* v_motive_3881_, lean_object* v_t_3882_, lean_object* v_h_3883_, lean_object* v_null_3884_){
_start:
{
uint8_t v_t_boxed_3885_; lean_object* v_res_3886_; 
v_t_boxed_3885_ = lean_unbox(v_t_3882_);
v_res_3886_ = l_IO_Process_Stdio_null_elim(v_motive_3881_, v_t_boxed_3885_, v_h_3883_, v_null_3884_);
lean_dec(v_null_3884_);
return v_res_3886_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_spawn___boxed(lean_object* v_args_3889_, lean_object* v_a_00___x40___internal___hyg_3890_){
_start:
{
lean_object* v_res_3891_; 
v_res_3891_ = lean_io_process_spawn(v_args_3889_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_Process_Child_exitCode_x3f___boxed(lean_object* v_cfg_3895_, lean_object* v_a_00___x40___internal___hyg_3896_, lean_object* v_a_00___x40___internal___hyg_3897_){
_start:
{
lean_object* v_res_3898_; 
v_res_3898_ = lean_io_process_child_exit_code(v_cfg_3895_, v_a_00___x40___internal___hyg_3896_);
lean_dec_ref(v_a_00___x40___internal___hyg_3896_);
lean_dec_ref(v_cfg_3895_);
return v_res_3898_;
}
}
static lean_object* _init_l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3899_ = l_instInhabitedError;
v___x_3900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3900_, 0, v___x_3899_);
return v___x_3900_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00IO_Process_Child_exitCode_spec__0(lean_object* v_msg_3901_){
_start:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; 
v___x_3902_ = lean_obj_once(&l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0, &l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0_once, _init_l_panic___at___00IO_Process_Child_exitCode_spec__0___closed__0);
v___x_3903_ = lean_panic_fn_borrowed(v___x_3902_, v_msg_3901_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3903_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3903_);
lean_dec_ref(v___x_3903_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00IO_Process_Child_exitCode_spec__0___boxed(lean_object* v_msg_3904_){
_start:
{
lean_object* v_res_3905_; 
{
struct lean_results_1 _res = l_panic___at___00IO_Process_Child_exitCode_spec__0(v_msg_3904_);
v_res_3905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3905_, 0, _res.v0);
}
return v_res_3905_;
}
}
static lean_object* _init_l_IO_Process_Child_exitCode___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; 
v___x_3909_ = ((lean_object*)(l_IO_Process_Child_exitCode___lam__0___closed__2));
v___x_3910_ = lean_unsigned_to_nat(14u);
v___x_3911_ = lean_unsigned_to_nat(22u);
v___x_3912_ = ((lean_object*)(l_IO_Process_Child_exitCode___lam__0___closed__1));
v___x_3913_ = ((lean_object*)(l_IO_Process_Child_exitCode___lam__0___closed__0));
v___x_3914_ = l_mkPanicMessageWithDecl(v___x_3913_, v___x_3912_, v___x_3911_, v___x_3910_, v___x_3909_);
return v___x_3914_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_Process_Child_exitCode___lam__0(lean_object* v___y_3915_){
_start:
{
if (!lean_is_scalar(v___y_3915_))
{
lean_object* v_val_3919_; 
v_val_3919_ = lean_ctor_get(v___y_3915_, 0);
lean_inc(v_val_3919_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_3919_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_3919_);
lean_dec_ref(v_val_3919_);
return _res;
}
else
{
lean_object* v___x_3916_; 
v___x_3916_ = lean_obj_once(&l_IO_Process_Child_exitCode___lam__0___closed__3, &l_IO_Process_Child_exitCode___lam__0___closed__3_once, _init_l_IO_Process_Child_exitCode___lam__0___closed__3);
return l_panic___at___00IO_Process_Child_exitCode_spec__0(v___x_3916_);
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode___lam__0___boxed(lean_object* v___y_3920_){
_start:
{
lean_object* v_res_3921_; 
{
struct lean_results_1 _res = l_IO_Process_Child_exitCode___lam__0(v___y_3920_);
v_res_3921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3921_, 0, _res.v0);
}
lean_dec(v___y_3920_);
return v_res_3921_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode(lean_object* v_cfg_3923_, lean_object* v_child_3924_){
_start:
{
lean_object* v___f_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; uint8_t v___x_3929_; lean_object* v___x_3930_; 
v___f_3926_ = ((lean_object*)(l_IO_Process_Child_exitCode___closed__0));
v___x_3927_ = lean_io_process_child_exit_code(v_cfg_3923_, v_child_3924_);
v___x_3928_ = lean_unsigned_to_nat(0u);
v___x_3929_ = 1;
v___x_3930_ = lean_task_map(v___f_3926_, v___x_3927_, v___x_3928_, v___x_3929_);
return v___x_3930_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_exitCode___boxed(lean_object* v_cfg_3931_, lean_object* v_child_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l_IO_Process_Child_exitCode(v_cfg_3931_, v_child_3932_);
lean_dec_ref(v_child_3932_);
lean_dec_ref(v_cfg_3931_);
return v_res_3934_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(lean_object* v_x_3935_){
_start:
{
if (lean_ptr_tag(v_x_3935_) == 0)
{
lean_object* v_a_3937_; uint8_t v_tag_3938_; 
v_a_3937_ = lean_ctor_get(v_x_3935_, 0);
v_tag_3938_ = 1;
lean_inc(v_a_3937_);
struct lean_results_1 _res = {v_a_3937_, v_tag_3938_};
return _res;
}
else
{
lean_object* v_a_3939_; uint8_t v_tag_3940_; 
v_a_3939_ = lean_ctor_get(v_x_3935_, 0);
v_tag_3940_ = 0;
lean_inc(v_a_3939_);
struct lean_results_1 _res = {v_a_3939_, v_tag_3940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg___boxed(lean_object* v_x_3941_, lean_object* v___y_3942_){
_start:
{
lean_object* v_res_3943_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v_x_3941_);
v_res_3943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3943_, 0, _res.v0);
}
lean_dec_ref(v_x_3941_);
return v_res_3943_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0(lean_object* v_00_u03b1_3944_, lean_object* v_x_3945_){
_start:
{
return l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v_x_3945_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___boxed(lean_object* v_00_u03b1_3949_, lean_object* v_x_3950_, lean_object* v___y_3951_){
_start:
{
lean_object* v_res_3952_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0(v_00_u03b1_3949_, v_x_3950_);
v_res_3952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3952_, 0, _res.v0);
}
lean_dec_ref(v_x_3950_);
return v_res_3952_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_Process_Child_wait(lean_object* v_cfg_3953_, lean_object* v_child_3954_){
_start:
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___y_3958_; uint8_t v___y_3959_; 
v___x_3956_ = l_IO_Process_Child_exitCode(v_cfg_3953_, v_child_3954_);
v___x_3957_ = lean_io_wait(v___x_3956_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v___x_3957_);
v___y_3958_ = _res.v0;
v___y_3959_ = _res.v1;
}
lean_dec(v___x_3957_);
struct lean_results_1 _res = {v___y_3958_, v___y_3959_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_wait___boxed(lean_object* v_cfg_3960_, lean_object* v_child_3961_, lean_object* v_a_3962_){
_start:
{
lean_object* v_res_3963_; 
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v_cfg_3960_, v_child_3961_);
v_res_3963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3963_, 0, _res.v0);
}
lean_dec_ref(v_child_3961_);
lean_dec_ref(v_cfg_3960_);
return v_res_3963_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_tryWait___boxed(lean_object* v_cfg_3967_, lean_object* v_a_00___x40___internal___hyg_3968_, lean_object* v_a_00___x40___internal___hyg_3969_){
_start:
{
lean_object* v_res_3970_; 
v_res_3970_ = lean_io_process_child_try_wait(v_cfg_3967_, v_a_00___x40___internal___hyg_3968_);
lean_dec_ref(v_a_00___x40___internal___hyg_3968_);
lean_dec_ref(v_cfg_3967_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_kill___boxed(lean_object* v_cfg_3975_, lean_object* v_child_3976_, lean_object* v_force_3977_, lean_object* v_a_00___x40___internal___hyg_3978_){
_start:
{
uint8_t v_force_boxed_3979_; lean_object* v_res_3980_; 
v_force_boxed_3979_ = lean_unbox(v_force_3977_);
v_res_3980_ = lean_io_process_child_kill(v_cfg_3975_, v_child_3976_, v_force_boxed_3979_);
lean_dec_ref(v_child_3976_);
lean_dec_ref(v_cfg_3975_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_takeStdin___boxed(lean_object* v_cfg_3984_, lean_object* v_a_00___x40___internal___hyg_3985_, lean_object* v_a_00___x40___internal___hyg_3986_){
_start:
{
lean_object* v_res_3987_; 
v_res_3987_ = lean_io_process_child_take_stdin(v_cfg_3984_, v_a_00___x40___internal___hyg_3985_);
lean_dec_ref(v_cfg_3984_);
return v_res_3987_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_Child_pid___boxed(lean_object* v_cfg_3990_, lean_object* v_a_00___x40___internal___hyg_3991_){
_start:
{
uint32_t v_res_3992_; lean_object* v_r_3993_; 
v_res_3992_ = lean_io_process_child_pid(v_cfg_3990_, v_a_00___x40___internal___hyg_3991_);
lean_dec_ref(v_a_00___x40___internal___hyg_3991_);
lean_dec_ref(v_cfg_3990_);
v_r_3993_ = lean_box_uint32(v_res_3992_);
return v_r_3993_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__0(lean_object* v_stdout_3994_){
_start:
{
lean_object* v___y_3996_; uint8_t v___y_3997_; 
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEnd(v_stdout_3994_);
v___y_3996_ = _res.v0;
v___y_3997_ = _res.v1;
}
if (v___y_3997_ == 0)
{
lean_object* v___x_3998_; 
v___x_3998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3998_, 0, v___y_3996_);
return v___x_3998_;
}
else
{
lean_object* v___x_3999_; 
v___x_3999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3999_, 0, v___y_3996_);
return v___x_3999_;
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__0___boxed(lean_object* v_stdout_4000_, lean_object* v___y_4001_){
_start:
{
lean_object* v_res_4002_; 
v_res_4002_ = l_IO_Process_binOutput___lam__0(v_stdout_4000_);
lean_dec(v_stdout_4000_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__1(lean_object* v_fst_4003_, lean_object* v_val_4004_){
_start:
{
lean_object* v_a_4007_; lean_object* v_a_4010_; lean_object* v___x_4014_; 
v___x_4014_ = lean_io_prim_handle_write(v_fst_4003_, v_val_4004_);
if (lean_ptr_tag(v___x_4014_) == 0)
{
lean_object* v___x_4015_; 
lean_dec_ref_known(v___x_4014_, 1);
v___x_4015_ = lean_io_prim_handle_flush(v_fst_4003_);
if (lean_ptr_tag(v___x_4015_) == 0)
{
lean_object* v_a_4016_; 
v_a_4016_ = lean_ctor_get(v___x_4015_, 0);
lean_inc(v_a_4016_);
lean_dec_ref_known(v___x_4015_, 1);
v_a_4007_ = v_a_4016_;
goto v___jp_4006_;
}
else
{
lean_object* v_a_4017_; 
v_a_4017_ = lean_ctor_get(v___x_4015_, 0);
lean_inc(v_a_4017_);
lean_dec_ref_known(v___x_4015_, 1);
v_a_4010_ = v_a_4017_;
goto v___jp_4009_;
}
}
else
{
lean_object* v_a_4018_; 
v_a_4018_ = lean_ctor_get(v___x_4014_, 0);
lean_inc(v_a_4018_);
lean_dec_ref_known(v___x_4014_, 1);
v_a_4010_ = v_a_4018_;
goto v___jp_4009_;
}
v___jp_4006_:
{
lean_object* v___x_4008_; 
v___x_4008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4008_, 0, v_a_4007_);
return v___x_4008_;
}
v___jp_4009_:
{
switch(lean_obj_tag(v_a_4010_))
{
case 3:
{
lean_object* v___x_4011_; 
lean_dec_ref_known(v_a_4010_, 1);
v___x_4011_ = lean_box(0);
v_a_4007_ = v___x_4011_;
goto v___jp_4006_;
}
case 12:
{
lean_object* v___x_4012_; 
lean_dec_ref_known(v_a_4010_, 2);
v___x_4012_ = lean_box(0);
v_a_4007_ = v___x_4012_;
goto v___jp_4006_;
}
default: 
{
lean_object* v___x_4013_; 
v___x_4013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4013_, 0, v_a_4010_);
return v___x_4013_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_binOutput___lam__1___boxed(lean_object* v_fst_4019_, lean_object* v_val_4020_, lean_object* v___y_4021_){
_start:
{
lean_object* v_res_4022_; 
v_res_4022_ = l_IO_Process_binOutput___lam__1(v_fst_4019_, v_val_4020_);
lean_dec_ref(v_val_4020_);
lean_dec(v_fst_4019_);
return v_res_4022_;
}
}
static lean_object* _init_l_IO_Process_binOutput___closed__2(void){
_start:
{
lean_object* v___x_4028_; lean_object* v___x_4029_; 
v___x_4028_ = ((lean_object*)(l_IO_Process_binOutput___closed__1));
v___x_4029_ = lean_task_pure(v___x_4028_);
return v___x_4029_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_Process_binOutput(lean_object* v_args_4032_, lean_object* v_input_x3f_4033_){
_start:
{
lean_object* v___y_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v_val_4039_; lean_object* v_fst_4059_; lean_object* v_snd_4060_; 
if (!lean_is_scalar(v_input_x3f_4033_))
{
lean_object* v_val_4090_; lean_object* v___x_4091_; lean_object* v_cmd_4092_; lean_object* v_args_4093_; lean_object* v_cwd_4094_; lean_object* v_env_4095_; uint8_t v_inheritEnv_4096_; uint8_t v_setsid_4097_; lean_object* v___x_4099_; uint8_t v_isShared_4100_; uint8_t v_isSharedCheck_4117_; 
v_val_4090_ = lean_ctor_get(v_input_x3f_4033_, 0);
lean_inc(v_val_4090_);
lean_dec_ref_known(v_input_x3f_4033_, 1);
v___x_4091_ = ((lean_object*)(l_IO_Process_binOutput___closed__3));
v_cmd_4092_ = lean_ctor_get(v_args_4032_, 1);
v_args_4093_ = lean_ctor_get(v_args_4032_, 2);
v_cwd_4094_ = lean_ctor_get(v_args_4032_, 3);
v_env_4095_ = lean_ctor_get(v_args_4032_, 4);
v_inheritEnv_4096_ = lean_ctor_get_uint8(v_args_4032_, sizeof(void*)*5);
v_setsid_4097_ = lean_ctor_get_uint8(v_args_4032_, sizeof(void*)*5 + 1);
v_isSharedCheck_4117_ = !lean_is_exclusive(v_args_4032_);
if (v_isSharedCheck_4117_ == 0)
{
lean_object* v_unused_4118_; 
v_unused_4118_ = lean_ctor_get(v_args_4032_, 0);
lean_dec(v_unused_4118_);
v___x_4099_ = v_args_4032_;
v_isShared_4100_ = v_isSharedCheck_4117_;
goto v_resetjp_4098_;
}
else
{
lean_inc(v_env_4095_);
lean_inc(v_cwd_4094_);
lean_inc(v_args_4093_);
lean_inc(v_cmd_4092_);
lean_dec(v_args_4032_);
v___x_4099_ = lean_box(0);
v_isShared_4100_ = v_isSharedCheck_4117_;
goto v_resetjp_4098_;
}
v_resetjp_4098_:
{
lean_object* v___x_4102_; 
if (v_isShared_4100_ == 0)
{
lean_ctor_set(v___x_4099_, 0, v___x_4091_);
v___x_4102_ = v___x_4099_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4116_; 
v_reuseFailAlloc_4116_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4116_, 0, v___x_4091_);
lean_ctor_set(v_reuseFailAlloc_4116_, 1, v_cmd_4092_);
lean_ctor_set(v_reuseFailAlloc_4116_, 2, v_args_4093_);
lean_ctor_set(v_reuseFailAlloc_4116_, 3, v_cwd_4094_);
lean_ctor_set(v_reuseFailAlloc_4116_, 4, v_env_4095_);
lean_ctor_set_uint8(v_reuseFailAlloc_4116_, sizeof(void*)*5, v_inheritEnv_4096_);
lean_ctor_set_uint8(v_reuseFailAlloc_4116_, sizeof(void*)*5 + 1, v_setsid_4097_);
v___x_4102_ = v_reuseFailAlloc_4116_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
lean_object* v___x_4103_; 
v___x_4103_ = lean_io_process_spawn(v___x_4102_);
if (lean_ptr_tag(v___x_4103_) == 0)
{
lean_object* v_a_4104_; lean_object* v___x_4105_; 
v_a_4104_ = lean_ctor_get(v___x_4103_, 0);
lean_inc(v_a_4104_);
lean_dec_ref_known(v___x_4103_, 1);
v___x_4105_ = lean_io_process_child_take_stdin(v___x_4091_, v_a_4104_);
if (lean_ptr_tag(v___x_4105_) == 0)
{
lean_object* v_a_4106_; lean_object* v_fst_4107_; lean_object* v_snd_4108_; lean_object* v___f_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v_a_4106_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4106_);
lean_dec_ref_known(v___x_4105_, 1);
v_fst_4107_ = lean_ctor_get(v_a_4106_, 0);
lean_inc(v_fst_4107_);
v_snd_4108_ = lean_ctor_get(v_a_4106_, 1);
lean_inc(v_snd_4108_);
lean_dec(v_a_4106_);
v___f_4109_ = lean_alloc_closure((void*)(l_IO_Process_binOutput___lam__1___boxed), 3, 2);
lean_closure_set(v___f_4109_, 0, v_fst_4107_);
lean_closure_set(v___f_4109_, 1, v_val_4090_);
v___x_4110_ = lean_unsigned_to_nat(9u);
v___x_4111_ = lean_io_as_task(v___f_4109_, v___x_4110_);
v_fst_4059_ = v_snd_4108_;
v_snd_4060_ = v___x_4111_;
goto v___jp_4058_;
}
else
{
lean_object* v_a_4112_; uint8_t v_tag_4113_; 
lean_dec(v_val_4090_);
v_a_4112_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4112_);
lean_dec_ref_known(v___x_4105_, 1);
v_tag_4113_ = 1;
struct lean_results_1 _res = {v_a_4112_, v_tag_4113_};
return _res;
}
}
else
{
lean_object* v_a_4114_; uint8_t v_tag_4115_; 
lean_dec(v_val_4090_);
v_a_4114_ = lean_ctor_get(v___x_4103_, 0);
lean_inc(v_a_4114_);
lean_dec_ref_known(v___x_4103_, 1);
v_tag_4115_ = 1;
struct lean_results_1 _res = {v_a_4114_, v_tag_4115_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4070_; lean_object* v_cmd_4071_; lean_object* v_args_4072_; lean_object* v_cwd_4073_; lean_object* v_env_4074_; uint8_t v_inheritEnv_4075_; uint8_t v_setsid_4076_; lean_object* v___x_4078_; uint8_t v_isShared_4079_; uint8_t v_isSharedCheck_4088_; 
v___x_4070_ = ((lean_object*)(l_IO_Process_binOutput___closed__0));
v_cmd_4071_ = lean_ctor_get(v_args_4032_, 1);
v_args_4072_ = lean_ctor_get(v_args_4032_, 2);
v_cwd_4073_ = lean_ctor_get(v_args_4032_, 3);
v_env_4074_ = lean_ctor_get(v_args_4032_, 4);
v_inheritEnv_4075_ = lean_ctor_get_uint8(v_args_4032_, sizeof(void*)*5);
v_setsid_4076_ = lean_ctor_get_uint8(v_args_4032_, sizeof(void*)*5 + 1);
v_isSharedCheck_4088_ = !lean_is_exclusive(v_args_4032_);
if (v_isSharedCheck_4088_ == 0)
{
lean_object* v_unused_4089_; 
v_unused_4089_ = lean_ctor_get(v_args_4032_, 0);
lean_dec(v_unused_4089_);
v___x_4078_ = v_args_4032_;
v_isShared_4079_ = v_isSharedCheck_4088_;
goto v_resetjp_4077_;
}
else
{
lean_inc(v_env_4074_);
lean_inc(v_cwd_4073_);
lean_inc(v_args_4072_);
lean_inc(v_cmd_4071_);
lean_dec(v_args_4032_);
v___x_4078_ = lean_box(0);
v_isShared_4079_ = v_isSharedCheck_4088_;
goto v_resetjp_4077_;
}
v_resetjp_4077_:
{
lean_object* v___x_4081_; 
if (v_isShared_4079_ == 0)
{
lean_ctor_set(v___x_4078_, 0, v___x_4070_);
v___x_4081_ = v___x_4078_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v___x_4070_);
lean_ctor_set(v_reuseFailAlloc_4087_, 1, v_cmd_4071_);
lean_ctor_set(v_reuseFailAlloc_4087_, 2, v_args_4072_);
lean_ctor_set(v_reuseFailAlloc_4087_, 3, v_cwd_4073_);
lean_ctor_set(v_reuseFailAlloc_4087_, 4, v_env_4074_);
lean_ctor_set_uint8(v_reuseFailAlloc_4087_, sizeof(void*)*5, v_inheritEnv_4075_);
lean_ctor_set_uint8(v_reuseFailAlloc_4087_, sizeof(void*)*5 + 1, v_setsid_4076_);
v___x_4081_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
lean_object* v___x_4082_; 
v___x_4082_ = lean_io_process_spawn(v___x_4081_);
if (lean_ptr_tag(v___x_4082_) == 0)
{
lean_object* v_a_4083_; lean_object* v___x_4084_; 
v_a_4083_ = lean_ctor_get(v___x_4082_, 0);
lean_inc(v_a_4083_);
lean_dec_ref_known(v___x_4082_, 1);
v___x_4084_ = lean_obj_once(&l_IO_Process_binOutput___closed__2, &l_IO_Process_binOutput___closed__2_once, _init_l_IO_Process_binOutput___closed__2);
v_fst_4059_ = v_a_4083_;
v_snd_4060_ = v___x_4084_;
goto v___jp_4058_;
}
else
{
lean_object* v_a_4085_; uint8_t v_tag_4086_; 
v_a_4085_ = lean_ctor_get(v___x_4082_, 0);
lean_inc(v_a_4085_);
lean_dec_ref_known(v___x_4082_, 1);
v_tag_4086_ = 1;
struct lean_results_1 _res = {v_a_4085_, v_tag_4086_};
return _res;
}
}
}
}
v___jp_4035_:
{
lean_object* v___x_4040_; lean_object* v___y_4041_; uint8_t v___y_4042_; 
v___x_4040_ = ((lean_object*)(l_IO_Process_binOutput___closed__0));
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_4040_, v___y_4038_);
v___y_4041_ = _res.v0;
v___y_4042_ = _res.v1;
}
lean_dec_ref(v___y_4038_);
if (v___y_4042_ == 0)
{
lean_object* v___x_4043_; lean_object* v___y_4044_; uint8_t v___y_4045_; 
v___x_4043_ = lean_task_get_own(v___y_4036_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v___x_4043_);
v___y_4044_ = _res.v0;
v___y_4045_ = _res.v1;
}
lean_dec(v___x_4043_);
if (v___y_4045_ == 0)
{
lean_object* v___x_4046_; lean_object* v___y_4047_; uint8_t v___y_4048_; 
lean_dec(v___y_4044_);
v___x_4046_ = lean_task_get_own(v___y_4037_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v___x_4046_);
v___y_4047_ = _res.v0;
v___y_4048_ = _res.v1;
}
lean_dec(v___x_4046_);
if (v___y_4048_ == 0)
{
lean_object* v___y_4049_; uint8_t v___y_4050_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00IO_Process_Child_wait_spec__0___redArg(v_val_4039_);
v___y_4049_ = _res.v0;
v___y_4050_ = _res.v1;
}
lean_dec_ref(v_val_4039_);
if (v___y_4050_ == 0)
{
lean_object* v___x_4051_; uint32_t v___x_4052_; uint8_t v_tag_4053_; 
v___x_4051_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_4051_, 0, v___y_4047_);
lean_ctor_set(v___x_4051_, 1, v___y_4049_);
v___x_4052_ = lean_unbox_uint32(v___y_4041_);
lean_dec(v___y_4041_);
lean_ctor_set_uint32(v___x_4051_, sizeof(void*)*2, v___x_4052_);
v_tag_4053_ = 0;
struct lean_results_1 _res = {v___x_4051_, v_tag_4053_};
return _res;
}
else
{
uint8_t v_tag_4054_; 
lean_dec(v___y_4047_);
lean_dec(v___y_4041_);
v_tag_4054_ = 1;
struct lean_results_1 _res = {v___y_4049_, v_tag_4054_};
return _res;
}
}
else
{
uint8_t v_tag_4055_; 
lean_dec(v___y_4041_);
lean_dec_ref(v_val_4039_);
v_tag_4055_ = 1;
struct lean_results_1 _res = {v___y_4047_, v_tag_4055_};
return _res;
}
}
else
{
uint8_t v_tag_4056_; 
lean_dec(v___y_4041_);
lean_dec_ref(v_val_4039_);
lean_dec_ref(v___y_4037_);
v_tag_4056_ = 1;
struct lean_results_1 _res = {v___y_4044_, v_tag_4056_};
return _res;
}
}
else
{
uint8_t v_tag_4057_; 
lean_dec_ref(v_val_4039_);
lean_dec_ref(v___y_4037_);
lean_dec_ref(v___y_4036_);
v_tag_4057_ = 1;
struct lean_results_1 _res = {v___y_4041_, v_tag_4057_};
return _res;
}
}
v___jp_4058_:
{
lean_object* v_stdout_4061_; lean_object* v_stderr_4062_; lean_object* v___f_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___y_4066_; uint8_t v___y_4067_; 
v_stdout_4061_ = lean_ctor_get(v_fst_4059_, 1);
v_stderr_4062_ = lean_ctor_get(v_fst_4059_, 2);
lean_inc(v_stdout_4061_);
v___f_4063_ = lean_alloc_closure((void*)(l_IO_Process_binOutput___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4063_, 0, v_stdout_4061_);
v___x_4064_ = lean_unsigned_to_nat(9u);
v___x_4065_ = lean_io_as_task(v___f_4063_, v___x_4064_);
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEnd(v_stderr_4062_);
v___y_4066_ = _res.v0;
v___y_4067_ = _res.v1;
}
if (v___y_4067_ == 0)
{
lean_object* v___x_4068_; 
v___x_4068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4068_, 0, v___y_4066_);
v___y_4036_ = v_snd_4060_;
v___y_4037_ = v___x_4065_;
v___y_4038_ = v_fst_4059_;
v_val_4039_ = v___x_4068_;
goto v___jp_4035_;
}
else
{
lean_object* v___x_4069_; 
v___x_4069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4069_, 0, v___y_4066_);
v___y_4036_ = v_snd_4060_;
v___y_4037_ = v___x_4065_;
v___y_4038_ = v_fst_4059_;
v_val_4039_ = v___x_4069_;
goto v___jp_4035_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_binOutput___boxed(lean_object* v_args_4119_, lean_object* v_input_x3f_4120_, lean_object* v_a_4121_){
_start:
{
lean_object* v_res_4122_; 
{
struct lean_results_1 _res = l_IO_Process_binOutput(v_args_4119_, v_input_x3f_4120_);
v_res_4122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4122_, 0, _res.v0);
}
return v_res_4122_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_Process_decodeOutput(lean_object* v_cmd_4125_, lean_object* v_stream_4126_, lean_object* v_bytes_4127_){
_start:
{
uint8_t v___x_4129_; 
v___x_4129_ = lean_string_validate_utf8(v_bytes_4127_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; uint8_t v_tag_4136_; 
lean_dec_ref(v_bytes_4127_);
v___x_4130_ = ((lean_object*)(l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__0));
v___x_4131_ = lean_string_append(v___x_4130_, v_cmd_4125_);
v___x_4132_ = ((lean_object*)(l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__1));
v___x_4133_ = lean_string_append(v___x_4131_, v___x_4132_);
v___x_4134_ = lean_string_append(v___x_4133_, v_stream_4126_);
v___x_4135_ = lean_mk_io_user_error(v___x_4134_);
v_tag_4136_ = 1;
struct lean_results_1 _res = {v___x_4135_, v_tag_4136_};
return _res;
}
else
{
lean_object* v___x_4137_; uint8_t v_tag_4138_; 
v___x_4137_ = lean_string_from_utf8_unchecked(v_bytes_4127_);
v_tag_4138_ = 0;
struct lean_results_1 _res = {v___x_4137_, v_tag_4138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_Process_decodeOutput___boxed(lean_object* v_cmd_4139_, lean_object* v_stream_4140_, lean_object* v_bytes_4141_, lean_object* v_a_4142_){
_start:
{
lean_object* v_res_4143_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_Process_decodeOutput(v_cmd_4139_, v_stream_4140_, v_bytes_4141_);
v_res_4143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4143_, 0, _res.v0);
}
lean_dec_ref(v_stream_4140_);
lean_dec_ref(v_cmd_4139_);
return v_res_4143_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_Process_output(lean_object* v_args_4146_, lean_object* v_input_x3f_4147_){
_start:
{
lean_object* v___y_4150_; 
if (!lean_is_scalar(v_input_x3f_4147_))
{
lean_object* v_val_4175_; lean_object* v___x_4177_; uint8_t v_isShared_4178_; uint8_t v_isSharedCheck_4183_; 
v_val_4175_ = lean_ctor_get(v_input_x3f_4147_, 0);
v_isSharedCheck_4183_ = !lean_is_exclusive(v_input_x3f_4147_);
if (v_isSharedCheck_4183_ == 0)
{
v___x_4177_ = v_input_x3f_4147_;
v_isShared_4178_ = v_isSharedCheck_4183_;
goto v_resetjp_4176_;
}
else
{
lean_inc(v_val_4175_);
lean_dec(v_input_x3f_4147_);
v___x_4177_ = lean_box(0);
v_isShared_4178_ = v_isSharedCheck_4183_;
goto v_resetjp_4176_;
}
v_resetjp_4176_:
{
lean_object* v___x_4179_; lean_object* v___x_4181_; 
v___x_4179_ = lean_string_to_utf8(v_val_4175_);
if (v_isShared_4178_ == 0)
{
lean_ctor_set(v___x_4177_, 0, v___x_4179_);
v___x_4181_ = v___x_4177_;
goto v_reusejp_4180_;
}
else
{
lean_object* v_reuseFailAlloc_4182_; 
v_reuseFailAlloc_4182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4182_, 0, v___x_4179_);
v___x_4181_ = v_reuseFailAlloc_4182_;
goto v_reusejp_4180_;
}
v_reusejp_4180_:
{
v___y_4150_ = v___x_4181_;
goto v___jp_4149_;
}
}
}
else
{
lean_object* v___x_4174_; 
v___x_4174_ = lean_box(0);
v___y_4150_ = v___x_4174_;
goto v___jp_4149_;
}
v___jp_4149_:
{
lean_object* v___y_4151_; uint8_t v___y_4152_; 
lean_inc_ref(v_args_4146_);
{
struct lean_results_1 _res = l_IO_Process_binOutput(v_args_4146_, v___y_4150_);
v___y_4151_ = _res.v0;
v___y_4152_ = _res.v1;
}
if (v___y_4152_ == 0)
{
lean_object* v_cmd_4153_; uint32_t v_exitCode_4154_; lean_object* v_stdout_4155_; lean_object* v_stderr_4156_; lean_object* v___x_4158_; uint8_t v_isShared_4159_; uint8_t v_isSharedCheck_4172_; 
v_cmd_4153_ = lean_ctor_get(v_args_4146_, 1);
lean_inc_ref(v_cmd_4153_);
lean_dec_ref(v_args_4146_);
v_exitCode_4154_ = lean_ctor_get_uint32(v___y_4151_, sizeof(void*)*2);
v_stdout_4155_ = lean_ctor_get(v___y_4151_, 0);
v_stderr_4156_ = lean_ctor_get(v___y_4151_, 1);
v_isSharedCheck_4172_ = !lean_is_exclusive(v___y_4151_);
if (v_isSharedCheck_4172_ == 0)
{
v___x_4158_ = v___y_4151_;
v_isShared_4159_ = v_isSharedCheck_4172_;
goto v_resetjp_4157_;
}
else
{
lean_inc(v_stderr_4156_);
lean_inc(v_stdout_4155_);
lean_dec(v___y_4151_);
v___x_4158_ = lean_box(0);
v_isShared_4159_ = v_isSharedCheck_4172_;
goto v_resetjp_4157_;
}
v_resetjp_4157_:
{
lean_object* v___x_4160_; lean_object* v___y_4161_; uint8_t v___y_4162_; 
v___x_4160_ = ((lean_object*)(l_IO_Process_output___closed__0));
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_Process_decodeOutput(v_cmd_4153_, v___x_4160_, v_stdout_4155_);
v___y_4161_ = _res.v0;
v___y_4162_ = _res.v1;
}
if (v___y_4162_ == 0)
{
lean_object* v___x_4163_; lean_object* v___y_4164_; uint8_t v___y_4165_; 
v___x_4163_ = ((lean_object*)(l_IO_Process_output___closed__1));
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_Process_decodeOutput(v_cmd_4153_, v___x_4163_, v_stderr_4156_);
v___y_4164_ = _res.v0;
v___y_4165_ = _res.v1;
}
lean_dec_ref(v_cmd_4153_);
if (v___y_4165_ == 0)
{
lean_object* v___x_4167_; 
if (v_isShared_4159_ == 0)
{
lean_ctor_set(v___x_4158_, 1, v___y_4164_);
lean_ctor_set(v___x_4158_, 0, v___y_4161_);
v___x_4167_ = v___x_4158_;
goto v_reusejp_4166_;
}
else
{
lean_object* v_reuseFailAlloc_4169_; 
v_reuseFailAlloc_4169_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v_reuseFailAlloc_4169_, 0, v___y_4161_);
lean_ctor_set(v_reuseFailAlloc_4169_, 1, v___y_4164_);
lean_ctor_set_uint32(v_reuseFailAlloc_4169_, sizeof(void*)*2, v_exitCode_4154_);
v___x_4167_ = v_reuseFailAlloc_4169_;
goto v_reusejp_4166_;
}
v_reusejp_4166_:
{
uint8_t v_tag_4168_; 
v_tag_4168_ = 0;
struct lean_results_1 _res = {v___x_4167_, v_tag_4168_};
return _res;
}
}
else
{
uint8_t v_tag_4170_; 
lean_dec(v___y_4161_);
lean_del_object(v___x_4158_);
v_tag_4170_ = 1;
struct lean_results_1 _res = {v___y_4164_, v_tag_4170_};
return _res;
}
}
else
{
uint8_t v_tag_4171_; 
lean_del_object(v___x_4158_);
lean_dec_ref(v_stderr_4156_);
lean_dec_ref(v_cmd_4153_);
v_tag_4171_ = 1;
struct lean_results_1 _res = {v___y_4161_, v_tag_4171_};
return _res;
}
}
}
else
{
uint8_t v_tag_4173_; 
lean_dec_ref(v_args_4146_);
v_tag_4173_ = 1;
struct lean_results_1 _res = {v___y_4151_, v_tag_4173_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_output___boxed(lean_object* v_args_4184_, lean_object* v_input_x3f_4185_, lean_object* v_a_4186_){
_start:
{
lean_object* v_res_4187_; 
{
struct lean_results_1 _res = l_IO_Process_output(v_args_4184_, v_input_x3f_4185_);
v_res_4187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4187_, 0, _res.v0);
}
return v_res_4187_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_Process_run(lean_object* v_args_4191_, lean_object* v_input_x3f_4192_){
_start:
{
lean_object* v___y_4195_; 
if (!lean_is_scalar(v_input_x3f_4192_))
{
lean_object* v_val_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4233_; 
v_val_4225_ = lean_ctor_get(v_input_x3f_4192_, 0);
v_isSharedCheck_4233_ = !lean_is_exclusive(v_input_x3f_4192_);
if (v_isSharedCheck_4233_ == 0)
{
v___x_4227_ = v_input_x3f_4192_;
v_isShared_4228_ = v_isSharedCheck_4233_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_val_4225_);
lean_dec(v_input_x3f_4192_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4233_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___x_4229_; lean_object* v___x_4231_; 
v___x_4229_ = lean_string_to_utf8(v_val_4225_);
if (v_isShared_4228_ == 0)
{
lean_ctor_set(v___x_4227_, 0, v___x_4229_);
v___x_4231_ = v___x_4227_;
goto v_reusejp_4230_;
}
else
{
lean_object* v_reuseFailAlloc_4232_; 
v_reuseFailAlloc_4232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4232_, 0, v___x_4229_);
v___x_4231_ = v_reuseFailAlloc_4232_;
goto v_reusejp_4230_;
}
v_reusejp_4230_:
{
v___y_4195_ = v___x_4231_;
goto v___jp_4194_;
}
}
}
else
{
lean_object* v___x_4224_; 
v___x_4224_ = lean_box(0);
v___y_4195_ = v___x_4224_;
goto v___jp_4194_;
}
v___jp_4194_:
{
lean_object* v___y_4196_; uint8_t v___y_4197_; 
lean_inc_ref(v_args_4191_);
{
struct lean_results_1 _res = l_IO_Process_binOutput(v_args_4191_, v___y_4195_);
v___y_4196_ = _res.v0;
v___y_4197_ = _res.v1;
}
if (v___y_4197_ == 0)
{
uint32_t v_exitCode_4198_; lean_object* v_stdout_4199_; lean_object* v_stderr_4200_; uint32_t v___x_4201_; uint8_t v___x_4202_; 
v_exitCode_4198_ = lean_ctor_get_uint32(v___y_4196_, sizeof(void*)*2);
v_stdout_4199_ = lean_ctor_get(v___y_4196_, 0);
lean_inc_ref(v_stdout_4199_);
v_stderr_4200_ = lean_ctor_get(v___y_4196_, 1);
lean_inc_ref(v_stderr_4200_);
lean_dec(v___y_4196_);
v___x_4201_ = 0;
v___x_4202_ = lean_uint32_dec_eq(v_exitCode_4198_, v___x_4201_);
if (v___x_4202_ == 0)
{
lean_object* v_cmd_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; uint8_t v_tag_4218_; 
lean_dec_ref(v_stdout_4199_);
v_cmd_4203_ = lean_ctor_get(v_args_4191_, 1);
lean_inc_ref(v_cmd_4203_);
lean_dec_ref(v_args_4191_);
v___x_4204_ = ((lean_object*)(l___private_Init_System_IO_0__IO_Process_decodeOutput___closed__0));
v___x_4205_ = lean_string_append(v___x_4204_, v_cmd_4203_);
lean_dec_ref(v_cmd_4203_);
v___x_4206_ = ((lean_object*)(l_IO_Process_run___closed__0));
v___x_4207_ = lean_string_append(v___x_4205_, v___x_4206_);
v___x_4208_ = lean_uint32_to_nat(v_exitCode_4198_);
v___x_4209_ = l_Nat_reprFast(v___x_4208_);
lean_dec(v___x_4208_);
v___x_4210_ = lean_string_append(v___x_4207_, v___x_4209_);
lean_dec_ref(v___x_4209_);
v___x_4211_ = ((lean_object*)(l_IO_Process_run___closed__1));
v___x_4212_ = lean_string_append(v___x_4210_, v___x_4211_);
v___x_4213_ = lean_unsigned_to_nat(0u);
v___x_4214_ = ((lean_object*)(l_IO_Process_run___closed__2));
v___x_4215_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v_stderr_4200_, v___x_4213_, v___x_4214_);
lean_dec_ref(v_stderr_4200_);
v___x_4216_ = lean_string_append(v___x_4212_, v___x_4215_);
lean_dec_ref(v___x_4215_);
v___x_4217_ = lean_mk_io_user_error(v___x_4216_);
v_tag_4218_ = 1;
struct lean_results_1 _res = {v___x_4217_, v_tag_4218_};
return _res;
}
else
{
lean_object* v_cmd_4219_; lean_object* v___x_4220_; lean_object* v___y_4221_; uint8_t v___y_4222_; 
lean_dec_ref(v_stderr_4200_);
v_cmd_4219_ = lean_ctor_get(v_args_4191_, 1);
lean_inc_ref(v_cmd_4219_);
lean_dec_ref(v_args_4191_);
v___x_4220_ = ((lean_object*)(l_IO_Process_output___closed__0));
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_Process_decodeOutput(v_cmd_4219_, v___x_4220_, v_stdout_4199_);
v___y_4221_ = _res.v0;
v___y_4222_ = _res.v1;
}
lean_dec_ref(v_cmd_4219_);
struct lean_results_1 _res = {v___y_4221_, v___y_4222_};
return _res;
}
}
else
{
uint8_t v_tag_4223_; 
lean_dec_ref(v_args_4191_);
v_tag_4223_ = 1;
struct lean_results_1 _res = {v___y_4196_, v_tag_4223_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_Process_run___boxed(lean_object* v_args_4234_, lean_object* v_input_x3f_4235_, lean_object* v_a_4236_){
_start:
{
lean_object* v_res_4237_; 
{
struct lean_results_1 _res = l_IO_Process_run(v_args_4234_, v_input_x3f_4235_);
v_res_4237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4237_, 0, _res.v0);
}
return v_res_4237_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_exit___boxed(lean_object* v_00_u03b1_4242_, lean_object* v_code_4243_, lean_object* v_gracePeriodMs_4244_, lean_object* v_a_00___x40___internal___hyg_4245_){
_start:
{
uint8_t v_code_boxed_4246_; uint32_t v_gracePeriodMs_boxed_4247_; lean_object* v_res_4248_; 
v_code_boxed_4246_ = lean_unbox(v_code_4243_);
v_gracePeriodMs_boxed_4247_ = lean_unbox_uint32(v_gracePeriodMs_4244_);
lean_dec(v_gracePeriodMs_4244_);
v_res_4248_ = lean_io_exit(v_code_boxed_4246_, v_gracePeriodMs_boxed_4247_);
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l_IO_Process_forceExit___boxed(lean_object* v_00_u03b1_4252_, lean_object* v_a_00___x40___internal___hyg_4253_, lean_object* v_a_00___x40___internal___hyg_4254_){
_start:
{
uint8_t v_a_00___x40___internal___hyg_1__boxed_4255_; lean_object* v_res_4256_; 
v_a_00___x40___internal___hyg_1__boxed_4255_ = lean_unbox(v_a_00___x40___internal___hyg_4253_);
v_res_4256_ = lean_io_force_exit(v_a_00___x40___internal___hyg_1__boxed_4255_);
return v_res_4256_;
}
}
LEAN_EXPORT lean_object* l_IO_getTID___boxed(lean_object* v_a_00___x40___internal___hyg_4258_){
_start:
{
uint64_t v_res_4259_; lean_object* v_r_4260_; 
v_res_4259_ = lean_io_get_tid();
v_r_4260_ = lean_box_uint64(v_res_4259_);
return v_r_4260_;
}
}
LEAN_EXPORT uint32_t l_IO_AccessRight_flags(lean_object* v_acc_4261_){
_start:
{
uint32_t v___y_4263_; uint32_t v___y_4264_; uint32_t v___y_4265_; uint8_t v_read_4268_; uint8_t v_write_4269_; uint8_t v_execution_4270_; uint32_t v___y_4272_; uint32_t v___y_4273_; uint32_t v___y_4277_; 
v_read_4268_ = lean_ctor_get_uint8(v_acc_4261_, 0);
v_write_4269_ = lean_ctor_get_uint8(v_acc_4261_, 1);
v_execution_4270_ = lean_ctor_get_uint8(v_acc_4261_, 2);
if (v_read_4268_ == 0)
{
uint32_t v___x_4280_; 
v___x_4280_ = 0;
v___y_4277_ = v___x_4280_;
goto v___jp_4276_;
}
else
{
uint32_t v___x_4281_; 
v___x_4281_ = 4;
v___y_4277_ = v___x_4281_;
goto v___jp_4276_;
}
v___jp_4262_:
{
uint32_t v___x_4266_; uint32_t v___x_4267_; 
v___x_4266_ = lean_uint32_lor(v___y_4263_, v___y_4265_);
v___x_4267_ = lean_uint32_lor(v___y_4264_, v___x_4266_);
return v___x_4267_;
}
v___jp_4271_:
{
if (v_execution_4270_ == 0)
{
uint32_t v___x_4274_; 
v___x_4274_ = 0;
v___y_4263_ = v___y_4273_;
v___y_4264_ = v___y_4272_;
v___y_4265_ = v___x_4274_;
goto v___jp_4262_;
}
else
{
uint32_t v___x_4275_; 
v___x_4275_ = 1;
v___y_4263_ = v___y_4273_;
v___y_4264_ = v___y_4272_;
v___y_4265_ = v___x_4275_;
goto v___jp_4262_;
}
}
v___jp_4276_:
{
if (v_write_4269_ == 0)
{
uint32_t v___x_4278_; 
v___x_4278_ = 0;
v___y_4272_ = v___y_4277_;
v___y_4273_ = v___x_4278_;
goto v___jp_4271_;
}
else
{
uint32_t v___x_4279_; 
v___x_4279_ = 2;
v___y_4272_ = v___y_4277_;
v___y_4273_ = v___x_4279_;
goto v___jp_4271_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_AccessRight_flags___boxed(lean_object* v_acc_4282_){
_start:
{
uint32_t v_res_4283_; lean_object* v_r_4284_; 
v_res_4283_ = l_IO_AccessRight_flags(v_acc_4282_);
lean_dec_ref(v_acc_4282_);
v_r_4284_ = lean_box_uint32(v_res_4283_);
return v_r_4284_;
}
}
LEAN_EXPORT uint32_t l_IO_FileRight_flags(lean_object* v_acc_4285_){
_start:
{
lean_object* v_user_4286_; lean_object* v_group_4287_; lean_object* v_other_4288_; uint32_t v___x_4289_; uint32_t v___x_4290_; uint32_t v_u_4291_; uint32_t v___x_4292_; uint32_t v___x_4293_; uint32_t v_g_4294_; uint32_t v_o_4295_; uint32_t v___x_4296_; uint32_t v___x_4297_; 
v_user_4286_ = lean_ctor_get(v_acc_4285_, 0);
v_group_4287_ = lean_ctor_get(v_acc_4285_, 1);
v_other_4288_ = lean_ctor_get(v_acc_4285_, 2);
v___x_4289_ = l_IO_AccessRight_flags(v_user_4286_);
v___x_4290_ = 6;
v_u_4291_ = lean_uint32_shift_left(v___x_4289_, v___x_4290_);
v___x_4292_ = l_IO_AccessRight_flags(v_group_4287_);
v___x_4293_ = 3;
v_g_4294_ = lean_uint32_shift_left(v___x_4292_, v___x_4293_);
v_o_4295_ = l_IO_AccessRight_flags(v_other_4288_);
v___x_4296_ = lean_uint32_lor(v_g_4294_, v_o_4295_);
v___x_4297_ = lean_uint32_lor(v_u_4291_, v___x_4296_);
return v___x_4297_;
}
}
LEAN_EXPORT lean_object* l_IO_FileRight_flags___boxed(lean_object* v_acc_4298_){
_start:
{
uint32_t v_res_4299_; lean_object* v_r_4300_; 
v_res_4299_ = l_IO_FileRight_flags(v_acc_4298_);
lean_dec_ref(v_acc_4298_);
v_r_4300_ = lean_box_uint32(v_res_4299_);
return v_r_4300_;
}
}
LEAN_EXPORT lean_object* l_IO_Prim_setAccessRights___boxed(lean_object* v_filename_4304_, lean_object* v_mode_4305_, lean_object* v_a_00___x40___internal___hyg_4306_){
_start:
{
uint32_t v_mode_boxed_4307_; lean_object* v_res_4308_; 
v_mode_boxed_4307_ = lean_unbox_uint32(v_mode_4305_);
lean_dec(v_mode_4305_);
v_res_4308_ = lean_chmod(v_filename_4304_, v_mode_boxed_4307_);
lean_dec_ref(v_filename_4304_);
return v_res_4308_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_setAccessRights(lean_object* v_filename_4309_, lean_object* v_mode_4310_){
_start:
{
uint32_t v___x_4312_; lean_object* v___x_4313_; 
v___x_4312_ = l_IO_FileRight_flags(v_mode_4310_);
v___x_4313_ = lean_chmod(v_filename_4309_, v___x_4312_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4313_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4313_);
lean_dec_ref(v___x_4313_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_setAccessRights___boxed(lean_object* v_filename_4314_, lean_object* v_mode_4315_, lean_object* v_a_4316_){
_start:
{
lean_object* v_res_4317_; 
{
struct lean_results_1 _res = l_IO_setAccessRights(v_filename_4314_, v_mode_4315_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec_ref(v_mode_4315_);
lean_dec_ref(v_filename_4314_);
return v_res_4317_;
}
}
LEAN_EXPORT lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0(lean_object* v_00_u03b1_4318_, lean_object* v_mx_4319_){
_start:
{
lean_object* v___x_4321_; 
v___x_4321_ = lean_apply_1(v_mx_4319_, lean_box(0));
return v___x_4321_;
}
}
LEAN_EXPORT lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object* v_00_u03b1_4322_, lean_object* v_mx_4323_, lean_object* v_s_4324_){
_start:
{
lean_object* v_res_4325_; 
v_res_4325_ = l_IO_instMonadLiftSTRealWorldBaseIO___lam__0(v_00_u03b1_4322_, v_mx_4323_);
return v_res_4325_;
}
}
LEAN_EXPORT lean_object* l_IO_mkRef___redArg(lean_object* v_a_4328_){
_start:
{
lean_object* v___x_4330_; 
v___x_4330_ = lean_st_mk_ref(v_a_4328_);
return v___x_4330_;
}
}
LEAN_EXPORT lean_object* l_IO_mkRef___redArg___boxed(lean_object* v_a_4331_, lean_object* v_a_4332_){
_start:
{
lean_object* v_res_4333_; 
v_res_4333_ = l_IO_mkRef___redArg(v_a_4331_);
return v_res_4333_;
}
}
LEAN_EXPORT lean_object* l_IO_mkRef(lean_object* v_00_u03b1_4334_, lean_object* v_a_4335_){
_start:
{
lean_object* v___x_4337_; 
v___x_4337_ = lean_st_mk_ref(v_a_4335_);
return v___x_4337_;
}
}
LEAN_EXPORT lean_object* l_IO_mkRef___boxed(lean_object* v_00_u03b1_4338_, lean_object* v_a_4339_, lean_object* v_a_4340_){
_start:
{
lean_object* v_res_4341_; 
v_res_4341_ = l_IO_mkRef(v_00_u03b1_4338_, v_a_4339_);
return v_res_4341_;
}
}
LEAN_EXPORT lean_object* lean_stream_of_handle(lean_object* v_h_4342_){
_start:
{
lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; 
lean_inc_n(v_h_4342_, 5);
v___x_4343_ = lean_alloc_closure((void*)(l_IO_FS_Handle_flush___boxed), 2, 1);
lean_closure_set(v___x_4343_, 0, v_h_4342_);
v___x_4344_ = lean_alloc_closure((void*)(l_IO_FS_Handle_read___boxed), 3, 1);
lean_closure_set(v___x_4344_, 0, v_h_4342_);
v___x_4345_ = lean_alloc_closure((void*)(l_IO_FS_Handle_write___boxed), 3, 1);
lean_closure_set(v___x_4345_, 0, v_h_4342_);
v___x_4346_ = lean_alloc_closure((void*)(l_IO_FS_Handle_getLine___boxed), 2, 1);
lean_closure_set(v___x_4346_, 0, v_h_4342_);
v___x_4347_ = lean_alloc_closure((void*)(l_IO_FS_Handle_putStr___boxed), 3, 1);
lean_closure_set(v___x_4347_, 0, v_h_4342_);
v___x_4348_ = lean_alloc_closure((void*)(l_IO_FS_Handle_isTty___boxed), 2, 1);
lean_closure_set(v___x_4348_, 0, v_h_4342_);
v___x_4349_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4349_, 0, v___x_4343_);
lean_ctor_set(v___x_4349_, 1, v___x_4344_);
lean_ctor_set(v___x_4349_, 2, v___x_4345_);
lean_ctor_set(v___x_4349_, 3, v___x_4346_);
lean_ctor_set(v___x_4349_, 4, v___x_4347_);
lean_ctor_set(v___x_4349_, 5, v___x_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__0(lean_object* v_r_4350_, size_t v_n_4351_){
_start:
{
lean_object* v___x_4353_; lean_object* v_data_4354_; lean_object* v_pos_4355_; lean_object* v___x_4357_; uint8_t v_isShared_4358_; uint8_t v_isSharedCheck_4369_; 
v___x_4353_ = lean_st_ref_take(v_r_4350_);
v_data_4354_ = lean_ctor_get(v___x_4353_, 0);
v_pos_4355_ = lean_ctor_get(v___x_4353_, 1);
v_isSharedCheck_4369_ = !lean_is_exclusive(v___x_4353_);
if (v_isSharedCheck_4369_ == 0)
{
v___x_4357_ = v___x_4353_;
v_isShared_4358_ = v_isSharedCheck_4369_;
goto v_resetjp_4356_;
}
else
{
lean_inc(v_pos_4355_);
lean_inc(v_data_4354_);
lean_dec(v___x_4353_);
v___x_4357_ = lean_box(0);
v_isShared_4358_ = v_isSharedCheck_4369_;
goto v_resetjp_4356_;
}
v_resetjp_4356_:
{
lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v_data_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4365_; 
v___x_4359_ = lean_usize_to_nat(v_n_4351_);
v___x_4360_ = lean_nat_add(v_pos_4355_, v___x_4359_);
lean_dec(v___x_4359_);
v_data_4361_ = l_ByteArray_extract(v_data_4354_, v_pos_4355_, v___x_4360_);
lean_dec(v___x_4360_);
v___x_4362_ = lean_byte_array_size(v_data_4361_);
v___x_4363_ = lean_nat_add(v_pos_4355_, v___x_4362_);
lean_dec(v_pos_4355_);
if (v_isShared_4358_ == 0)
{
lean_ctor_set(v___x_4357_, 1, v___x_4363_);
v___x_4365_ = v___x_4357_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v_data_4354_);
lean_ctor_set(v_reuseFailAlloc_4368_, 1, v___x_4363_);
v___x_4365_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
lean_object* v___x_4366_; uint8_t v_tag_4367_; 
v___x_4366_ = lean_st_ref_put(v_r_4350_, v___x_4365_);
v_tag_4367_ = 0;
struct lean_results_1 _res = {v_data_4361_, v_tag_4367_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__0___boxed(lean_object* v_r_4370_, lean_object* v_n_4371_, lean_object* v___y_4372_){
_start:
{
size_t v_n_boxed_4373_; lean_object* v_res_4374_; 
v_n_boxed_4373_ = lean_unbox_usize(v_n_4371_);
lean_dec(v_n_4371_);
{
struct lean_results_1 _res = l_IO_FS_Stream_ofBuffer___lam__0(v_r_4370_, v_n_boxed_4373_);
v_res_4374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4374_, 0, _res.v0);
}
lean_dec(v_r_4370_);
return v_res_4374_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__1(lean_object* v_r_4375_, lean_object* v_data_4376_){
_start:
{
lean_object* v___x_4378_; lean_object* v_data_4379_; lean_object* v_pos_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4394_; 
v___x_4378_ = lean_st_ref_take(v_r_4375_);
v_data_4379_ = lean_ctor_get(v___x_4378_, 0);
v_pos_4380_ = lean_ctor_get(v___x_4378_, 1);
v_isSharedCheck_4394_ = !lean_is_exclusive(v___x_4378_);
if (v_isSharedCheck_4394_ == 0)
{
v___x_4382_ = v___x_4378_;
v_isShared_4383_ = v_isSharedCheck_4394_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_pos_4380_);
lean_inc(v_data_4379_);
lean_dec(v___x_4378_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4394_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v___x_4384_; lean_object* v___x_4385_; uint8_t v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4390_; 
v___x_4384_ = lean_unsigned_to_nat(0u);
v___x_4385_ = lean_byte_array_size(v_data_4376_);
v___x_4386_ = 0;
v___x_4387_ = lean_byte_array_copy_slice(v_data_4376_, v___x_4384_, v_data_4379_, v_pos_4380_, v___x_4385_, v___x_4386_);
v___x_4388_ = lean_nat_add(v_pos_4380_, v___x_4385_);
lean_dec(v_pos_4380_);
if (v_isShared_4383_ == 0)
{
lean_ctor_set(v___x_4382_, 1, v___x_4388_);
lean_ctor_set(v___x_4382_, 0, v___x_4387_);
v___x_4390_ = v___x_4382_;
goto v_reusejp_4389_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v___x_4387_);
lean_ctor_set(v_reuseFailAlloc_4393_, 1, v___x_4388_);
v___x_4390_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4389_;
}
v_reusejp_4389_:
{
lean_object* v___x_4391_; uint8_t v_tag_4392_; 
v___x_4391_ = lean_st_ref_put(v_r_4375_, v___x_4390_);
v_tag_4392_ = 0;
struct lean_results_1 _res = {v___x_4391_, v_tag_4392_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__1___boxed(lean_object* v_r_4395_, lean_object* v_data_4396_, lean_object* v___y_4397_){
_start:
{
lean_object* v_res_4398_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_ofBuffer___lam__1(v_r_4395_, v_data_4396_);
v_res_4398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4398_, 0, _res.v0);
}
lean_dec_ref(v_data_4396_);
lean_dec(v_r_4395_);
return v_res_4398_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__2(lean_object* v_r_4399_, lean_object* v_s_4400_){
_start:
{
lean_object* v___x_4402_; lean_object* v_data_4403_; lean_object* v_pos_4404_; lean_object* v___x_4406_; uint8_t v_isShared_4407_; uint8_t v_isSharedCheck_4419_; 
v___x_4402_ = lean_st_ref_take(v_r_4399_);
v_data_4403_ = lean_ctor_get(v___x_4402_, 0);
v_pos_4404_ = lean_ctor_get(v___x_4402_, 1);
v_isSharedCheck_4419_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4419_ == 0)
{
v___x_4406_ = v___x_4402_;
v_isShared_4407_ = v_isSharedCheck_4419_;
goto v_resetjp_4405_;
}
else
{
lean_inc(v_pos_4404_);
lean_inc(v_data_4403_);
lean_dec(v___x_4402_);
v___x_4406_ = lean_box(0);
v_isShared_4407_ = v_isSharedCheck_4419_;
goto v_resetjp_4405_;
}
v_resetjp_4405_:
{
lean_object* v_data_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; uint8_t v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4415_; 
v_data_4408_ = lean_string_to_utf8(v_s_4400_);
v___x_4409_ = lean_unsigned_to_nat(0u);
v___x_4410_ = lean_byte_array_size(v_data_4408_);
v___x_4411_ = 0;
v___x_4412_ = lean_byte_array_copy_slice(v_data_4408_, v___x_4409_, v_data_4403_, v_pos_4404_, v___x_4410_, v___x_4411_);
lean_dec_ref(v_data_4408_);
v___x_4413_ = lean_nat_add(v_pos_4404_, v___x_4410_);
lean_dec(v_pos_4404_);
if (v_isShared_4407_ == 0)
{
lean_ctor_set(v___x_4406_, 1, v___x_4413_);
lean_ctor_set(v___x_4406_, 0, v___x_4412_);
v___x_4415_ = v___x_4406_;
goto v_reusejp_4414_;
}
else
{
lean_object* v_reuseFailAlloc_4418_; 
v_reuseFailAlloc_4418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4418_, 0, v___x_4412_);
lean_ctor_set(v_reuseFailAlloc_4418_, 1, v___x_4413_);
v___x_4415_ = v_reuseFailAlloc_4418_;
goto v_reusejp_4414_;
}
v_reusejp_4414_:
{
lean_object* v___x_4416_; uint8_t v_tag_4417_; 
v___x_4416_ = lean_st_ref_put(v_r_4399_, v___x_4415_);
v_tag_4417_ = 0;
struct lean_results_1 _res = {v___x_4416_, v_tag_4417_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__2___boxed(lean_object* v_r_4420_, lean_object* v_s_4421_, lean_object* v___y_4422_){
_start:
{
lean_object* v_res_4423_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_ofBuffer___lam__2(v_r_4420_, v_s_4421_);
v_res_4423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4423_, 0, _res.v0);
}
lean_dec(v_r_4420_);
return v_res_4423_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0(lean_object* v_a_4424_, lean_object* v_i_4425_){
_start:
{
lean_object* v___x_4426_; uint8_t v___x_4427_; 
v___x_4426_ = lean_byte_array_size(v_a_4424_);
v___x_4427_ = lean_nat_dec_lt(v_i_4425_, v___x_4426_);
if (v___x_4427_ == 0)
{
lean_object* v___x_4428_; 
lean_dec(v_i_4425_);
v___x_4428_ = lean_box(0);
return v___x_4428_;
}
else
{
uint8_t v___x_4429_; uint8_t v___x_4430_; uint8_t v___x_4431_; 
v___x_4429_ = lean_byte_array_fget(v_a_4424_, v_i_4425_);
v___x_4430_ = 0;
v___x_4431_ = lean_uint8_dec_eq(v___x_4429_, v___x_4430_);
if (v___x_4431_ == 0)
{
uint8_t v___x_4432_; uint8_t v___x_4433_; 
v___x_4432_ = 10;
v___x_4433_ = lean_uint8_dec_eq(v___x_4429_, v___x_4432_);
if (v___x_4433_ == 0)
{
lean_object* v___x_4434_; lean_object* v___x_4435_; 
v___x_4434_ = lean_unsigned_to_nat(1u);
v___x_4435_ = lean_nat_add(v_i_4425_, v___x_4434_);
lean_dec(v_i_4425_);
v_i_4425_ = v___x_4435_;
goto _start;
}
else
{
lean_object* v___x_4437_; 
v___x_4437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4437_, 0, v_i_4425_);
return v___x_4437_;
}
}
else
{
lean_object* v___x_4438_; 
v___x_4438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4438_, 0, v_i_4425_);
return v___x_4438_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0___boxed(lean_object* v_a_4439_, lean_object* v_i_4440_){
_start:
{
lean_object* v_res_4441_; 
v_res_4441_ = l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0(v_a_4439_, v_i_4440_);
lean_dec_ref(v_a_4439_);
return v_res_4441_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__3(lean_object* v_r_4445_){
_start:
{
lean_object* v___x_4447_; lean_object* v_data_4448_; lean_object* v_pos_4449_; lean_object* v___x_4451_; uint8_t v_isShared_4452_; uint8_t v_isSharedCheck_4473_; 
v___x_4447_ = lean_st_ref_take(v_r_4445_);
v_data_4448_ = lean_ctor_get(v___x_4447_, 0);
v_pos_4449_ = lean_ctor_get(v___x_4447_, 1);
v_isSharedCheck_4473_ = !lean_is_exclusive(v___x_4447_);
if (v_isSharedCheck_4473_ == 0)
{
v___x_4451_ = v___x_4447_;
v_isShared_4452_ = v_isSharedCheck_4473_;
goto v_resetjp_4450_;
}
else
{
lean_inc(v_pos_4449_);
lean_inc(v_data_4448_);
lean_dec(v___x_4447_);
v___x_4451_ = lean_box(0);
v_isShared_4452_ = v_isSharedCheck_4473_;
goto v_resetjp_4450_;
}
v_resetjp_4450_:
{
lean_object* v___y_4454_; lean_object* v___x_4465_; 
lean_inc(v_pos_4449_);
v___x_4465_ = l_ByteArray_findIdx_x3f_loop___at___00IO_FS_Stream_ofBuffer_spec__0(v_data_4448_, v_pos_4449_);
if (!lean_is_scalar(v___x_4465_))
{
lean_object* v_val_4467_; uint8_t v___x_4468_; uint8_t v___x_4469_; uint8_t v___x_4470_; 
v_val_4467_ = lean_ctor_get(v___x_4465_, 0);
lean_inc(v_val_4467_);
lean_dec_ref_known(v___x_4465_, 1);
v___x_4468_ = lean_byte_array_get(v_data_4448_, v_val_4467_);
v___x_4469_ = 0;
v___x_4470_ = lean_uint8_dec_eq(v___x_4468_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4471_; lean_object* v___x_4472_; 
v___x_4471_ = lean_unsigned_to_nat(1u);
v___x_4472_ = lean_nat_add(v_val_4467_, v___x_4471_);
lean_dec(v_val_4467_);
v___y_4454_ = v___x_4472_;
goto v___jp_4453_;
}
else
{
v___y_4454_ = v_val_4467_;
goto v___jp_4453_;
}
}
else
{
lean_object* v___x_4466_; 
v___x_4466_ = lean_byte_array_size(v_data_4448_);
v___y_4454_ = v___x_4466_;
goto v___jp_4453_;
}
v___jp_4453_:
{
lean_object* v___x_4455_; lean_object* v___x_4457_; 
v___x_4455_ = l_ByteArray_extract(v_data_4448_, v_pos_4449_, v___y_4454_);
lean_dec(v_pos_4449_);
if (v_isShared_4452_ == 0)
{
lean_ctor_set(v___x_4451_, 1, v___y_4454_);
v___x_4457_ = v___x_4451_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v_data_4448_);
lean_ctor_set(v_reuseFailAlloc_4464_, 1, v___y_4454_);
v___x_4457_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4458_ = lean_st_ref_put(v_r_4445_, v___x_4457_);
v___x_4459_ = lean_string_validate_utf8(v___x_4455_);
if (v___x_4459_ == 0)
{
lean_object* v___x_4460_; uint8_t v_tag_4461_; 
lean_dec_ref(v___x_4455_);
v___x_4460_ = ((lean_object*)(l_IO_FS_Stream_ofBuffer___lam__3___closed__1));
v_tag_4461_ = 1;
struct lean_results_1 _res = {v___x_4460_, v_tag_4461_};
return _res;
}
else
{
lean_object* v___x_4462_; uint8_t v_tag_4463_; 
v___x_4462_ = lean_string_from_utf8_unchecked(v___x_4455_);
v_tag_4463_ = 0;
struct lean_results_1 _res = {v___x_4462_, v_tag_4463_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__3___boxed(lean_object* v_r_4474_, lean_object* v___y_4475_){
_start:
{
lean_object* v_res_4476_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_ofBuffer___lam__3(v_r_4474_);
v_res_4476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4476_, 0, _res.v0);
}
lean_dec(v_r_4474_);
return v_res_4476_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_ofBuffer___lam__4(lean_object* v___x_4477_){
_start:
{
uint8_t v_tag_4479_; 
v_tag_4479_ = 0;
struct lean_results_1 _res = {v___x_4477_, v_tag_4479_};
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer___lam__4___boxed(lean_object* v___x_4480_, lean_object* v___y_4481_){
_start:
{
lean_object* v_res_4482_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_ofBuffer___lam__4(v___x_4480_);
v_res_4482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4482_, 0, _res.v0);
}
return v_res_4482_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_ofBuffer(lean_object* v_r_4485_){
_start:
{
lean_object* v___f_4486_; lean_object* v___f_4487_; lean_object* v___f_4488_; lean_object* v___f_4489_; lean_object* v___f_4490_; lean_object* v___f_4491_; lean_object* v___x_4492_; 
lean_inc_n(v_r_4485_, 3);
v___f_4486_ = lean_alloc_closure((void*)(l_IO_FS_Stream_ofBuffer___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4486_, 0, v_r_4485_);
v___f_4487_ = lean_alloc_closure((void*)(l_IO_FS_Stream_ofBuffer___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4487_, 0, v_r_4485_);
v___f_4488_ = lean_alloc_closure((void*)(l_IO_FS_Stream_ofBuffer___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4488_, 0, v_r_4485_);
v___f_4489_ = lean_alloc_closure((void*)(l_IO_FS_Stream_ofBuffer___lam__3___boxed), 2, 1);
lean_closure_set(v___f_4489_, 0, v_r_4485_);
v___f_4490_ = ((lean_object*)(l_IO_FS_Stream_ofBuffer___closed__0));
v___f_4491_ = ((lean_object*)(l_IO_FS_instInhabitedStream_default___closed__5));
v___x_4492_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4492_, 0, v___f_4490_);
lean_ctor_set(v___x_4492_, 1, v___f_4486_);
lean_ctor_set(v___x_4492_, 2, v___f_4487_);
lean_ctor_set(v___x_4492_, 3, v___f_4489_);
lean_ctor_set(v___x_4492_, 4, v___f_4488_);
lean_ctor_set(v___x_4492_, 5, v___f_4491_);
return v___x_4492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop(lean_object* v_s_4495_, lean_object* v_acc_4496_){
_start:
{
lean_object* v_read_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; 
v_read_4498_ = lean_ctor_get(v_s_4495_, 1);
v___x_4499_ = ((lean_object*)(l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed__const__1));
lean_inc_ref(v_read_4498_);
v___x_4500_ = lean_apply_2(v_read_4498_, v___x_4499_, lean_box(0));
if (lean_ptr_tag(v___x_4500_) == 0)
{
lean_object* v_a_4501_; uint8_t v___x_4502_; 
v_a_4501_ = lean_ctor_get(v___x_4500_, 0);
lean_inc(v_a_4501_);
lean_dec_ref_known(v___x_4500_, 1);
v___x_4502_ = l_ByteArray_isEmpty(v_a_4501_);
if (v___x_4502_ == 0)
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; 
v___x_4503_ = lean_unsigned_to_nat(0u);
v___x_4504_ = lean_byte_array_size(v_acc_4496_);
v___x_4505_ = lean_byte_array_size(v_a_4501_);
v___x_4506_ = lean_byte_array_copy_slice(v_a_4501_, v___x_4503_, v_acc_4496_, v___x_4504_, v___x_4505_, v___x_4502_);
lean_dec(v_a_4501_);
v_acc_4496_ = v___x_4506_;
goto _start;
}
else
{
uint8_t v_tag_4509_; 
lean_dec(v_a_4501_);
lean_dec_ref(v_s_4495_);
v_tag_4509_ = 0;
struct lean_results_1 _res = {v_acc_4496_, v_tag_4509_};
return _res;
}
}
else
{
lean_dec_ref(v_acc_4496_);
lean_dec_ref(v_s_4495_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4500_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4500_);
lean_dec_ref(v___x_4500_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop___boxed(lean_object* v_s_4510_, lean_object* v_acc_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v_res_4513_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop(v_s_4510_, v_acc_4511_);
v_res_4513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4513_, 0, _res.v0);
}
return v_res_4513_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readBinToEndInto(lean_object* v_s_4514_, lean_object* v_buf_4515_){
_start:
{
return l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop(v_s_4514_, v_buf_4515_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_readBinToEndInto___boxed(lean_object* v_s_4519_, lean_object* v_buf_4520_, lean_object* v_a_4521_){
_start:
{
lean_object* v_res_4522_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_readBinToEndInto(v_s_4519_, v_buf_4520_);
v_res_4522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4522_, 0, _res.v0);
}
return v_res_4522_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readBinToEnd(lean_object* v_s_4523_){
_start:
{
lean_object* v___x_4525_; 
v___x_4525_ = l_ByteArray_empty;
return l___private_Init_System_IO_0__IO_FS_Stream_readBinToEndInto_loop(v_s_4523_, v___x_4525_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_readBinToEnd___boxed(lean_object* v_s_4528_, lean_object* v_a_4529_){
_start:
{
lean_object* v_res_4530_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_readBinToEnd(v_s_4528_);
v_res_4530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4530_, 0, _res.v0);
}
return v_res_4530_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_readToEnd(lean_object* v_s_4534_){
_start:
{
lean_object* v___y_4536_; uint8_t v___y_4537_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_readBinToEnd(v_s_4534_);
v___y_4536_ = _res.v0;
v___y_4537_ = _res.v1;
}
if (v___y_4537_ == 0)
{
uint8_t v___x_4538_; 
v___x_4538_ = lean_string_validate_utf8(v___y_4536_);
if (v___x_4538_ == 0)
{
lean_object* v___x_4539_; uint8_t v_tag_4540_; 
lean_dec(v___y_4536_);
v___x_4539_ = ((lean_object*)(l_IO_FS_Stream_readToEnd___closed__1));
v_tag_4540_ = 1;
struct lean_results_1 _res = {v___x_4539_, v_tag_4540_};
return _res;
}
else
{
lean_object* v___x_4541_; uint8_t v_tag_4542_; 
v___x_4541_ = lean_string_from_utf8_unchecked(v___y_4536_);
v_tag_4542_ = 0;
struct lean_results_1 _res = {v___x_4541_, v_tag_4542_};
return _res;
}
}
else
{
uint8_t v_tag_4543_; 
v_tag_4543_ = 1;
struct lean_results_1 _res = {v___y_4536_, v_tag_4543_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_readToEnd___boxed(lean_object* v_s_4544_, lean_object* v_a_4545_){
_start:
{
lean_object* v_res_4546_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_readToEnd(v_s_4544_);
v_res_4546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4546_, 0, _res.v0);
}
return v_res_4546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_System_IO_0__IO_FS_Stream_lines_read(lean_object* v_s_4547_, lean_object* v_lines_4548_){
_start:
{
lean_object* v_getLine_4550_; lean_object* v___x_4551_; 
v_getLine_4550_ = lean_ctor_get(v_s_4547_, 3);
lean_inc_ref(v_getLine_4550_);
v___x_4551_ = lean_apply_1(v_getLine_4550_, lean_box(0));
if (lean_ptr_tag(v___x_4551_) == 0)
{
lean_object* v_a_4552_; lean_object* v___y_4554_; lean_object* v___y_4559_; lean_object* v___y_4560_; lean_object* v___y_4561_; uint32_t v___y_4562_; lean_object* v___y_4570_; lean_object* v___y_4571_; lean_object* v___y_4572_; uint32_t v___y_4575_; lean_object* v___x_4594_; lean_object* v___x_4595_; uint8_t v___x_4596_; 
v_a_4552_ = lean_ctor_get(v___x_4551_, 0);
lean_inc(v_a_4552_);
lean_dec_ref_known(v___x_4551_, 1);
v___x_4594_ = lean_string_utf8_byte_size(v_a_4552_);
v___x_4595_ = lean_unsigned_to_nat(0u);
v___x_4596_ = lean_nat_dec_eq(v___x_4594_, v___x_4595_);
if (v___x_4596_ == 0)
{
lean_object* v___x_4597_; lean_object* v___x_4598_; 
lean_inc(v_a_4552_);
v___x_4597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4597_, 0, v_a_4552_);
lean_ctor_set(v___x_4597_, 1, v___x_4595_);
lean_ctor_set(v___x_4597_, 2, v___x_4594_);
v___x_4598_ = l_String_Slice_Pos_prev_x3f(v___x_4597_, v___x_4594_);
lean_dec_ref_known(v___x_4597_, 3);
if (!lean_is_scalar(v___x_4598_))
{
lean_object* v_val_4599_; uint8_t v_decide_4600_; 
v_val_4599_ = lean_ctor_get(v___x_4598_, 0);
lean_inc(v_val_4599_);
lean_dec_ref_known(v___x_4598_, 1);
v_decide_4600_ = lean_nat_dec_eq(v_val_4599_, v___x_4594_);
if (v_decide_4600_ == 0)
{
uint32_t v___x_4601_; 
v___x_4601_ = lean_string_utf8_get_fast(v_a_4552_, v_val_4599_);
lean_dec(v_val_4599_);
v___y_4575_ = v___x_4601_;
goto v___jp_4574_;
}
else
{
lean_dec(v_val_4599_);
goto v___jp_4592_;
}
}
else
{
goto v___jp_4592_;
}
}
else
{
uint8_t v_tag_4602_; 
lean_dec(v_a_4552_);
lean_dec_ref(v_s_4547_);
v_tag_4602_ = 0;
struct lean_results_1 _res = {v_lines_4548_, v_tag_4602_};
return _res;
}
v___jp_4553_:
{
lean_object* v___x_4555_; 
v___x_4555_ = lean_array_push(v_lines_4548_, v___y_4554_);
v_lines_4548_ = v___x_4555_;
goto _start;
}
v___jp_4558_:
{
uint32_t v___x_4563_; uint8_t v___x_4564_; 
v___x_4563_ = 13;
v___x_4564_ = lean_uint32_dec_eq(v___y_4562_, v___x_4563_);
if (v___x_4564_ == 0)
{
lean_dec(v___y_4561_);
lean_dec(v___y_4559_);
v___y_4554_ = v___y_4560_;
goto v___jp_4553_;
}
else
{
lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; 
v___x_4565_ = lean_string_utf8_byte_size(v___y_4560_);
lean_inc(v___y_4559_);
lean_inc_ref(v___y_4560_);
v___x_4566_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4566_, 0, v___y_4560_);
lean_ctor_set(v___x_4566_, 1, v___y_4559_);
lean_ctor_set(v___x_4566_, 2, v___x_4565_);
v___x_4567_ = l_String_Slice_Pos_prevn(v___x_4566_, v___x_4565_, v___y_4561_);
lean_dec_ref_known(v___x_4566_, 3);
v___x_4568_ = lean_string_utf8_extract_fast(v___y_4560_, v___y_4559_, v___x_4567_);
lean_dec(v___x_4567_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4560_);
v___y_4554_ = v___x_4568_;
goto v___jp_4553_;
}
}
v___jp_4569_:
{
uint32_t v___x_4573_; 
v___x_4573_ = 65;
v___y_4559_ = v___y_4571_;
v___y_4560_ = v___y_4570_;
v___y_4561_ = v___y_4572_;
v___y_4562_ = v___x_4573_;
goto v___jp_4558_;
}
v___jp_4574_:
{
uint32_t v___x_4576_; uint8_t v___x_4577_; 
v___x_4576_ = 10;
v___x_4577_ = lean_uint32_dec_eq(v___y_4575_, v___x_4576_);
if (v___x_4577_ == 0)
{
lean_object* v___x_4578_; uint8_t v_tag_4579_; 
lean_dec_ref(v_s_4547_);
v___x_4578_ = lean_array_push(v_lines_4548_, v_a_4552_);
v_tag_4579_ = 0;
struct lean_results_1 _res = {v___x_4578_, v_tag_4579_};
return _res;
}
else
{
lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; 
v___x_4580_ = lean_unsigned_to_nat(1u);
v___x_4581_ = lean_unsigned_to_nat(0u);
v___x_4582_ = lean_string_utf8_byte_size(v_a_4552_);
lean_inc(v_a_4552_);
v___x_4583_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4583_, 0, v_a_4552_);
lean_ctor_set(v___x_4583_, 1, v___x_4581_);
lean_ctor_set(v___x_4583_, 2, v___x_4582_);
v___x_4584_ = l_String_Slice_Pos_prevn(v___x_4583_, v___x_4582_, v___x_4580_);
lean_dec_ref_known(v___x_4583_, 3);
v___x_4585_ = lean_string_utf8_extract_fast(v_a_4552_, v___x_4581_, v___x_4584_);
lean_dec(v___x_4584_);
lean_dec(v_a_4552_);
v___x_4586_ = lean_string_utf8_byte_size(v___x_4585_);
lean_inc_ref(v___x_4585_);
v___x_4587_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4587_, 0, v___x_4585_);
lean_ctor_set(v___x_4587_, 1, v___x_4581_);
lean_ctor_set(v___x_4587_, 2, v___x_4586_);
v___x_4588_ = l_String_Slice_Pos_prev_x3f(v___x_4587_, v___x_4586_);
lean_dec_ref_known(v___x_4587_, 3);
if (!lean_is_scalar(v___x_4588_))
{
lean_object* v_val_4589_; uint8_t v_decide_4590_; 
v_val_4589_ = lean_ctor_get(v___x_4588_, 0);
lean_inc(v_val_4589_);
lean_dec_ref_known(v___x_4588_, 1);
v_decide_4590_ = lean_nat_dec_eq(v_val_4589_, v___x_4586_);
if (v_decide_4590_ == 0)
{
uint32_t v___x_4591_; 
v___x_4591_ = lean_string_utf8_get_fast(v___x_4585_, v_val_4589_);
lean_dec(v_val_4589_);
v___y_4559_ = v___x_4581_;
v___y_4560_ = v___x_4585_;
v___y_4561_ = v___x_4580_;
v___y_4562_ = v___x_4591_;
goto v___jp_4558_;
}
else
{
lean_dec(v_val_4589_);
v___y_4570_ = v___x_4585_;
v___y_4571_ = v___x_4581_;
v___y_4572_ = v___x_4580_;
goto v___jp_4569_;
}
}
else
{
v___y_4570_ = v___x_4585_;
v___y_4571_ = v___x_4581_;
v___y_4572_ = v___x_4580_;
goto v___jp_4569_;
}
}
}
v___jp_4592_:
{
uint32_t v___x_4593_; 
v___x_4593_ = 65;
v___y_4575_ = v___x_4593_;
goto v___jp_4574_;
}
}
else
{
lean_object* v_a_4603_; uint8_t v_tag_4604_; 
lean_dec_ref(v_lines_4548_);
lean_dec_ref(v_s_4547_);
v_a_4603_ = lean_ctor_get(v___x_4551_, 0);
lean_inc(v_a_4603_);
lean_dec_ref_known(v___x_4551_, 1);
v_tag_4604_ = 1;
struct lean_results_1 _res = {v_a_4603_, v_tag_4604_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_System_IO_0__IO_FS_Stream_lines_read___boxed(lean_object* v_s_4605_, lean_object* v_lines_4606_, lean_object* v_a_4607_){
_start:
{
lean_object* v_res_4608_; 
{
struct lean_results_1 _res = l___private_Init_System_IO_0__IO_FS_Stream_lines_read(v_s_4605_, v_lines_4606_);
v_res_4608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4608_, 0, _res.v0);
}
return v_res_4608_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_Stream_lines(lean_object* v_s_4609_){
_start:
{
lean_object* v___x_4611_; 
v___x_4611_ = ((lean_object*)(l_IO_FS_Handle_lines___closed__0));
return l___private_Init_System_IO_0__IO_FS_Stream_lines_read(v_s_4609_, v___x_4611_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_Stream_lines___boxed(lean_object* v_s_4614_, lean_object* v_a_4615_){
_start:
{
lean_object* v_res_4616_; 
{
struct lean_results_1 _res = l_IO_FS_Stream_lines(v_s_4614_);
v_res_4616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4616_, 0, _res.v0);
}
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__0(lean_object* v_bOut_4617_){
_start:
{
lean_object* v___x_4619_; 
v___x_4619_ = lean_st_ref_get(v_bOut_4617_);
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__0___boxed(lean_object* v_bOut_4620_, lean_object* v___y_4621_){
_start:
{
lean_object* v_res_4622_; 
v_res_4622_ = l_IO_FS_withIsolatedStreams___redArg___lam__0(v_bOut_4620_);
lean_dec(v_bOut_4620_);
return v_res_4622_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4626_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__2));
v___x_4627_ = lean_unsigned_to_nat(46u);
v___x_4628_ = lean_unsigned_to_nat(193u);
v___x_4629_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__1));
v___x_4630_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__0));
v___x_4631_ = l_mkPanicMessageWithDecl(v___x_4630_, v___x_4629_, v___x_4628_, v___x_4627_, v___x_4626_);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__1(lean_object* v_r_4632_, lean_object* v_toPure_4633_, lean_object* v_bOut_4634_){
_start:
{
lean_object* v___y_4636_; lean_object* v_data_4639_; uint8_t v___x_4640_; 
v_data_4639_ = lean_ctor_get(v_bOut_4634_, 0);
lean_inc_ref(v_data_4639_);
lean_dec_ref(v_bOut_4634_);
v___x_4640_ = lean_string_validate_utf8(v_data_4639_);
if (v___x_4640_ == 0)
{
lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; 
lean_dec_ref(v_data_4639_);
v___x_4641_ = ((lean_object*)(l_IO_Process_run___closed__2));
v___x_4642_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3, &l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3_once, _init_l_IO_FS_withIsolatedStreams___redArg___lam__1___closed__3);
v___x_4643_ = l_panic___redArg(v___x_4641_, v___x_4642_);
v___y_4636_ = v___x_4643_;
goto v___jp_4635_;
}
else
{
lean_object* v___x_4644_; 
v___x_4644_ = lean_string_from_utf8_unchecked(v_data_4639_);
v___y_4636_ = v___x_4644_;
goto v___jp_4635_;
}
v___jp_4635_:
{
lean_object* v___x_4637_; lean_object* v___x_4638_; 
v___x_4637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4637_, 0, v___y_4636_);
lean_ctor_set(v___x_4637_, 1, v_r_4632_);
v___x_4638_ = lean_apply_2(v_toPure_4633_, lean_box(0), v___x_4637_);
return v___x_4638_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__2(lean_object* v_toPure_4645_, lean_object* v_inst_4646_, lean_object* v___f_4647_, lean_object* v_toBind_4648_, lean_object* v_r_4649_){
_start:
{
lean_object* v___f_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; 
v___f_4650_ = lean_alloc_closure((void*)(l_IO_FS_withIsolatedStreams___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4650_, 0, v_r_4649_);
lean_closure_set(v___f_4650_, 1, v_toPure_4645_);
v___x_4651_ = lean_apply_2(v_inst_4646_, lean_box(0), v___f_4647_);
v___x_4652_ = lean_apply_4(v_toBind_4648_, lean_box(0), lean_box(0), v___x_4651_, v___f_4650_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__3(lean_object* v_toPure_4653_, lean_object* v_inst_4654_, lean_object* v_toBind_4655_, lean_object* v_bIn_4656_, lean_object* v_inst_4657_, lean_object* v_inst_4658_, uint8_t v_isolateStderr_4659_, lean_object* v_x_4660_, lean_object* v_bOut_4661_){
_start:
{
lean_object* v___f_4662_; lean_object* v___f_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___y_4667_; 
lean_inc(v_bOut_4661_);
v___f_4662_ = lean_alloc_closure((void*)(l_IO_FS_withIsolatedStreams___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4662_, 0, v_bOut_4661_);
lean_inc(v_toBind_4655_);
lean_inc(v_inst_4654_);
v___f_4663_ = lean_alloc_closure((void*)(l_IO_FS_withIsolatedStreams___redArg___lam__2), 5, 4);
lean_closure_set(v___f_4663_, 0, v_toPure_4653_);
lean_closure_set(v___f_4663_, 1, v_inst_4654_);
lean_closure_set(v___f_4663_, 2, v___f_4662_);
lean_closure_set(v___f_4663_, 3, v_toBind_4655_);
v___x_4664_ = l_IO_FS_Stream_ofBuffer(v_bIn_4656_);
v___x_4665_ = l_IO_FS_Stream_ofBuffer(v_bOut_4661_);
if (v_isolateStderr_4659_ == 0)
{
v___y_4667_ = v_x_4660_;
goto v___jp_4666_;
}
else
{
lean_object* v___x_4671_; 
lean_inc_ref(v___x_4665_);
lean_inc(v_inst_4654_);
lean_inc(v_inst_4658_);
lean_inc_ref(v_inst_4657_);
v___x_4671_ = l_IO_withStderr___redArg(v_inst_4657_, v_inst_4658_, v_inst_4654_, v___x_4665_, v_x_4660_);
v___y_4667_ = v___x_4671_;
goto v___jp_4666_;
}
v___jp_4666_:
{
lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; 
lean_inc(v_inst_4654_);
lean_inc(v_inst_4658_);
lean_inc_ref(v_inst_4657_);
v___x_4668_ = l_IO_withStdout___redArg(v_inst_4657_, v_inst_4658_, v_inst_4654_, v___x_4665_, v___y_4667_);
v___x_4669_ = l_IO_withStdin___redArg(v_inst_4657_, v_inst_4658_, v_inst_4654_, v___x_4664_, v___x_4668_);
v___x_4670_ = lean_apply_4(v_toBind_4655_, lean_box(0), lean_box(0), v___x_4669_, v___f_4663_);
return v___x_4670_;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__3___boxed(lean_object* v_toPure_4672_, lean_object* v_inst_4673_, lean_object* v_toBind_4674_, lean_object* v_bIn_4675_, lean_object* v_inst_4676_, lean_object* v_inst_4677_, lean_object* v_isolateStderr_4678_, lean_object* v_x_4679_, lean_object* v_bOut_4680_){
_start:
{
uint8_t v_isolateStderr_boxed_4681_; lean_object* v_res_4682_; 
v_isolateStderr_boxed_4681_ = lean_unbox(v_isolateStderr_4678_);
v_res_4682_ = l_IO_FS_withIsolatedStreams___redArg___lam__3(v_toPure_4672_, v_inst_4673_, v_toBind_4674_, v_bIn_4675_, v_inst_4676_, v_inst_4677_, v_isolateStderr_boxed_4681_, v_x_4679_, v_bOut_4680_);
return v_res_4682_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__4(lean_object* v_toPure_4683_, lean_object* v_inst_4684_, lean_object* v_toBind_4685_, lean_object* v_inst_4686_, lean_object* v_inst_4687_, uint8_t v_isolateStderr_4688_, lean_object* v_x_4689_, lean_object* v___x_4690_, lean_object* v_bIn_4691_){
_start:
{
lean_object* v___x_4692_; lean_object* v___f_4693_; lean_object* v___x_4694_; 
v___x_4692_ = lean_box(v_isolateStderr_4688_);
lean_inc(v_toBind_4685_);
v___f_4693_ = lean_alloc_closure((void*)(l_IO_FS_withIsolatedStreams___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_4693_, 0, v_toPure_4683_);
lean_closure_set(v___f_4693_, 1, v_inst_4684_);
lean_closure_set(v___f_4693_, 2, v_toBind_4685_);
lean_closure_set(v___f_4693_, 3, v_bIn_4691_);
lean_closure_set(v___f_4693_, 4, v_inst_4686_);
lean_closure_set(v___f_4693_, 5, v_inst_4687_);
lean_closure_set(v___f_4693_, 6, v___x_4692_);
lean_closure_set(v___f_4693_, 7, v_x_4689_);
v___x_4694_ = lean_apply_4(v_toBind_4685_, lean_box(0), lean_box(0), v___x_4690_, v___f_4693_);
return v___x_4694_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___lam__4___boxed(lean_object* v_toPure_4695_, lean_object* v_inst_4696_, lean_object* v_toBind_4697_, lean_object* v_inst_4698_, lean_object* v_inst_4699_, lean_object* v_isolateStderr_4700_, lean_object* v_x_4701_, lean_object* v___x_4702_, lean_object* v_bIn_4703_){
_start:
{
uint8_t v_isolateStderr_boxed_4704_; lean_object* v_res_4705_; 
v_isolateStderr_boxed_4704_ = lean_unbox(v_isolateStderr_4700_);
v_res_4705_ = l_IO_FS_withIsolatedStreams___redArg___lam__4(v_toPure_4695_, v_inst_4696_, v_toBind_4697_, v_inst_4698_, v_inst_4699_, v_isolateStderr_boxed_4704_, v_x_4701_, v___x_4702_, v_bIn_4703_);
return v_res_4705_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___redArg___closed__0(void){
_start:
{
lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; 
v___x_4706_ = lean_unsigned_to_nat(0u);
v___x_4707_ = l_ByteArray_empty;
v___x_4708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4708_, 0, v___x_4707_);
lean_ctor_set(v___x_4708_, 1, v___x_4706_);
return v___x_4708_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___redArg___closed__1(void){
_start:
{
lean_object* v___x_4709_; lean_object* v___x_4710_; 
v___x_4709_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___redArg___closed__0, &l_IO_FS_withIsolatedStreams___redArg___closed__0_once, _init_l_IO_FS_withIsolatedStreams___redArg___closed__0);
v___x_4710_ = lean_alloc_closure((void*)(l_IO_mkRef___boxed), 3, 2);
lean_closure_set(v___x_4710_, 0, lean_box(0));
lean_closure_set(v___x_4710_, 1, v___x_4709_);
return v___x_4710_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg(lean_object* v_inst_4711_, lean_object* v_inst_4712_, lean_object* v_inst_4713_, lean_object* v_x_4714_, uint8_t v_isolateStderr_4715_){
_start:
{
lean_object* v_toApplicative_4716_; lean_object* v_toBind_4717_; lean_object* v_toPure_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___f_4722_; lean_object* v___x_4723_; 
v_toApplicative_4716_ = lean_ctor_get(v_inst_4711_, 0);
v_toBind_4717_ = lean_ctor_get(v_inst_4711_, 1);
lean_inc_n(v_toBind_4717_, 2);
v_toPure_4718_ = lean_ctor_get(v_toApplicative_4716_, 1);
lean_inc(v_toPure_4718_);
v___x_4719_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___redArg___closed__1, &l_IO_FS_withIsolatedStreams___redArg___closed__1_once, _init_l_IO_FS_withIsolatedStreams___redArg___closed__1);
lean_inc(v_inst_4713_);
v___x_4720_ = lean_apply_2(v_inst_4713_, lean_box(0), v___x_4719_);
v___x_4721_ = lean_box(v_isolateStderr_4715_);
lean_inc(v___x_4720_);
v___f_4722_ = lean_alloc_closure((void*)(l_IO_FS_withIsolatedStreams___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_4722_, 0, v_toPure_4718_);
lean_closure_set(v___f_4722_, 1, v_inst_4713_);
lean_closure_set(v___f_4722_, 2, v_toBind_4717_);
lean_closure_set(v___f_4722_, 3, v_inst_4711_);
lean_closure_set(v___f_4722_, 4, v_inst_4712_);
lean_closure_set(v___f_4722_, 5, v___x_4721_);
lean_closure_set(v___f_4722_, 6, v_x_4714_);
lean_closure_set(v___f_4722_, 7, v___x_4720_);
v___x_4723_ = lean_apply_4(v_toBind_4717_, lean_box(0), lean_box(0), v___x_4720_, v___f_4722_);
return v___x_4723_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___redArg___boxed(lean_object* v_inst_4724_, lean_object* v_inst_4725_, lean_object* v_inst_4726_, lean_object* v_x_4727_, lean_object* v_isolateStderr_4728_){
_start:
{
uint8_t v_isolateStderr_boxed_4729_; lean_object* v_res_4730_; 
v_isolateStderr_boxed_4729_ = lean_unbox(v_isolateStderr_4728_);
v_res_4730_ = l_IO_FS_withIsolatedStreams___redArg(v_inst_4724_, v_inst_4725_, v_inst_4726_, v_x_4727_, v_isolateStderr_boxed_4729_);
return v_res_4730_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams(lean_object* v_m_4731_, lean_object* v_00_u03b1_4732_, lean_object* v_inst_4733_, lean_object* v_inst_4734_, lean_object* v_inst_4735_, lean_object* v_x_4736_, uint8_t v_isolateStderr_4737_){
_start:
{
lean_object* v___x_4738_; 
v___x_4738_ = l_IO_FS_withIsolatedStreams___redArg(v_inst_4733_, v_inst_4734_, v_inst_4735_, v_x_4736_, v_isolateStderr_4737_);
return v___x_4738_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___boxed(lean_object* v_m_4739_, lean_object* v_00_u03b1_4740_, lean_object* v_inst_4741_, lean_object* v_inst_4742_, lean_object* v_inst_4743_, lean_object* v_x_4744_, lean_object* v_isolateStderr_4745_){
_start:
{
uint8_t v_isolateStderr_boxed_4746_; lean_object* v_res_4747_; 
v_isolateStderr_boxed_4746_ = lean_unbox(v_isolateStderr_4745_);
v_res_4747_ = l_IO_FS_withIsolatedStreams(v_m_4739_, v_00_u03b1_4740_, v_inst_4741_, v_inst_4742_, v_inst_4743_, v_x_4744_, v_isolateStderr_boxed_4746_);
return v_res_4747_;
}
}
static lean_object* _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9(void){
_start:
{
lean_object* v___x_4804_; lean_object* v___x_4805_; 
v___x_4804_ = ((lean_object*)(l_IO_Process_run___closed__2));
v___x_4805_ = l_String_toRawSubstring_x27(v___x_4804_);
return v___x_4805_;
}
}
static lean_object* _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17(void){
_start:
{
lean_object* v___x_4820_; lean_object* v___x_4821_; 
v___x_4820_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__16));
v___x_4821_ = l_String_toRawSubstring_x27(v___x_4820_);
return v___x_4821_;
}
}
static lean_object* _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24(void){
_start:
{
lean_object* v___x_4834_; lean_object* v___x_4835_; 
v___x_4834_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__18));
v___x_4835_ = l_String_toRawSubstring_x27(v___x_4834_);
return v___x_4835_;
}
}
static lean_object* _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31(void){
_start:
{
lean_object* v___x_4850_; lean_object* v___x_4851_; 
v___x_4850_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__30));
v___x_4851_ = l_String_toRawSubstring_x27(v___x_4850_);
return v___x_4851_;
}
}
LEAN_EXPORT lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1(lean_object* v_x_4876_, lean_object* v_a_4877_, lean_object* v_a_4878_){
_start:
{
lean_object* v___x_4879_; uint8_t v___x_4880_; 
v___x_4879_ = ((lean_object*)(l_termPrintln_x21_____00__closed__1));
lean_inc(v_x_4876_);
v___x_4880_ = l_Lean_Syntax_isOfKind(v_x_4876_, v___x_4879_);
if (v___x_4880_ == 0)
{
lean_object* v___x_4881_; lean_object* v___x_4882_; 
lean_dec(v_x_4876_);
v___x_4881_ = lean_box(1);
v___x_4882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4882_, 0, v___x_4881_);
lean_ctor_set(v___x_4882_, 1, v_a_4878_);
return v___x_4882_;
}
else
{
lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; uint8_t v___x_4886_; 
v___x_4883_ = lean_unsigned_to_nat(1u);
v___x_4884_ = l_Lean_Syntax_getArg(v_x_4876_, v___x_4883_);
lean_dec(v_x_4876_);
v___x_4885_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__1));
lean_inc(v___x_4884_);
v___x_4886_ = l_Lean_Syntax_isOfKind(v___x_4884_, v___x_4885_);
if (v___x_4886_ == 0)
{
lean_object* v_quotContext_4887_; lean_object* v_currMacroScope_4888_; lean_object* v_ref_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; 
v_quotContext_4887_ = lean_ctor_get(v_a_4877_, 1);
v_currMacroScope_4888_ = lean_ctor_get(v_a_4877_, 2);
v_ref_4889_ = lean_ctor_get(v_a_4877_, 5);
v___x_4890_ = l_Lean_SourceInfo_fromRef(v_ref_4889_, v___x_4886_);
v___x_4891_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3));
v___x_4892_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5));
v___x_4893_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__6));
lean_inc_n(v___x_4890_, 14);
v___x_4894_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4894_, 0, v___x_4890_);
lean_ctor_set(v___x_4894_, 1, v___x_4893_);
v___x_4895_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__8));
v___x_4896_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9);
v___x_4897_ = lean_box(0);
lean_inc_n(v_currMacroScope_4888_, 4);
lean_inc_n(v_quotContext_4887_, 4);
v___x_4898_ = l_Lean_addMacroScope(v_quotContext_4887_, v___x_4897_, v_currMacroScope_4888_);
v___x_4899_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__15));
v___x_4900_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4900_, 0, v___x_4890_);
lean_ctor_set(v___x_4900_, 1, v___x_4896_);
lean_ctor_set(v___x_4900_, 2, v___x_4898_);
lean_ctor_set(v___x_4900_, 3, v___x_4899_);
v___x_4901_ = l_Lean_Syntax_node1(v___x_4890_, v___x_4895_, v___x_4900_);
v___x_4902_ = l_Lean_Syntax_node2(v___x_4890_, v___x_4892_, v___x_4894_, v___x_4901_);
v___x_4903_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__16));
v___x_4904_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17);
v___x_4905_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20));
v___x_4906_ = l_Lean_addMacroScope(v_quotContext_4887_, v___x_4905_, v_currMacroScope_4888_);
v___x_4907_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__22));
v___x_4908_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4908_, 0, v___x_4890_);
lean_ctor_set(v___x_4908_, 1, v___x_4904_);
lean_ctor_set(v___x_4908_, 2, v___x_4906_);
lean_ctor_set(v___x_4908_, 3, v___x_4907_);
v___x_4909_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__9));
v___x_4910_ = l_Lean_Syntax_node1(v___x_4890_, v___x_4909_, v___x_4884_);
v___x_4911_ = l_Lean_Syntax_node2(v___x_4890_, v___x_4903_, v___x_4908_, v___x_4910_);
v___x_4912_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__23));
v___x_4913_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4913_, 0, v___x_4890_);
lean_ctor_set(v___x_4913_, 1, v___x_4912_);
v___x_4914_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24);
v___x_4915_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25));
v___x_4916_ = l_Lean_addMacroScope(v_quotContext_4887_, v___x_4915_, v_currMacroScope_4888_);
v___x_4917_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__29));
v___x_4918_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4918_, 0, v___x_4890_);
lean_ctor_set(v___x_4918_, 1, v___x_4914_);
lean_ctor_set(v___x_4918_, 2, v___x_4916_);
lean_ctor_set(v___x_4918_, 3, v___x_4917_);
v___x_4919_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31);
v___x_4920_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32));
v___x_4921_ = l_Lean_addMacroScope(v_quotContext_4887_, v___x_4920_, v_currMacroScope_4888_);
v___x_4922_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__36));
v___x_4923_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4923_, 0, v___x_4890_);
lean_ctor_set(v___x_4923_, 1, v___x_4919_);
lean_ctor_set(v___x_4923_, 2, v___x_4921_);
lean_ctor_set(v___x_4923_, 3, v___x_4922_);
v___x_4924_ = l_Lean_Syntax_node1(v___x_4890_, v___x_4909_, v___x_4923_);
v___x_4925_ = l_Lean_Syntax_node2(v___x_4890_, v___x_4903_, v___x_4918_, v___x_4924_);
v___x_4926_ = l_Lean_Syntax_node1(v___x_4890_, v___x_4909_, v___x_4925_);
v___x_4927_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__37));
v___x_4928_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4928_, 0, v___x_4890_);
lean_ctor_set(v___x_4928_, 1, v___x_4927_);
v___x_4929_ = l_Lean_Syntax_node5(v___x_4890_, v___x_4891_, v___x_4902_, v___x_4911_, v___x_4913_, v___x_4926_, v___x_4928_);
v___x_4930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4929_);
lean_ctor_set(v___x_4930_, 1, v_a_4878_);
return v___x_4930_;
}
else
{
lean_object* v_quotContext_4931_; lean_object* v_currMacroScope_4932_; lean_object* v_ref_4933_; uint8_t v___x_4934_; lean_object* v___x_4935_; lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4944_; lean_object* v___x_4945_; lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v_quotContext_4931_ = lean_ctor_get(v_a_4877_, 1);
v_currMacroScope_4932_ = lean_ctor_get(v_a_4877_, 2);
v_ref_4933_ = lean_ctor_get(v_a_4877_, 5);
v___x_4934_ = 0;
v___x_4935_ = l_Lean_SourceInfo_fromRef(v_ref_4933_, v___x_4934_);
v___x_4936_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__3));
v___x_4937_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__5));
v___x_4938_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__6));
lean_inc_n(v___x_4935_, 17);
v___x_4939_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4939_, 0, v___x_4935_);
lean_ctor_set(v___x_4939_, 1, v___x_4938_);
v___x_4940_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__8));
v___x_4941_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__9);
v___x_4942_ = lean_box(0);
lean_inc_n(v_currMacroScope_4932_, 4);
lean_inc_n(v_quotContext_4931_, 4);
v___x_4943_ = l_Lean_addMacroScope(v_quotContext_4931_, v___x_4942_, v_currMacroScope_4932_);
v___x_4944_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__15));
v___x_4945_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4945_, 0, v___x_4935_);
lean_ctor_set(v___x_4945_, 1, v___x_4941_);
lean_ctor_set(v___x_4945_, 2, v___x_4943_);
lean_ctor_set(v___x_4945_, 3, v___x_4944_);
v___x_4946_ = l_Lean_Syntax_node1(v___x_4935_, v___x_4940_, v___x_4945_);
v___x_4947_ = l_Lean_Syntax_node2(v___x_4935_, v___x_4937_, v___x_4939_, v___x_4946_);
v___x_4948_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__16));
v___x_4949_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__17);
v___x_4950_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__20));
v___x_4951_ = l_Lean_addMacroScope(v_quotContext_4931_, v___x_4950_, v_currMacroScope_4932_);
v___x_4952_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__22));
v___x_4953_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4953_, 0, v___x_4935_);
lean_ctor_set(v___x_4953_, 1, v___x_4949_);
lean_ctor_set(v___x_4953_, 2, v___x_4951_);
lean_ctor_set(v___x_4953_, 3, v___x_4952_);
v___x_4954_ = ((lean_object*)(l_IO_waitAny___auto__1___closed__9));
v___x_4955_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__39));
v___x_4956_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__41));
v___x_4957_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__42));
v___x_4958_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4958_, 0, v___x_4935_);
lean_ctor_set(v___x_4958_, 1, v___x_4957_);
v___x_4959_ = l_Lean_Syntax_node2(v___x_4935_, v___x_4956_, v___x_4958_, v___x_4884_);
v___x_4960_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__37));
v___x_4961_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4961_, 0, v___x_4935_);
lean_ctor_set(v___x_4961_, 1, v___x_4960_);
lean_inc_ref(v___x_4961_);
lean_inc(v___x_4947_);
v___x_4962_ = l_Lean_Syntax_node3(v___x_4935_, v___x_4955_, v___x_4947_, v___x_4959_, v___x_4961_);
v___x_4963_ = l_Lean_Syntax_node1(v___x_4935_, v___x_4954_, v___x_4962_);
v___x_4964_ = l_Lean_Syntax_node2(v___x_4935_, v___x_4948_, v___x_4953_, v___x_4963_);
v___x_4965_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__23));
v___x_4966_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4966_, 0, v___x_4935_);
lean_ctor_set(v___x_4966_, 1, v___x_4965_);
v___x_4967_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__24);
v___x_4968_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__25));
v___x_4969_ = l_Lean_addMacroScope(v_quotContext_4931_, v___x_4968_, v_currMacroScope_4932_);
v___x_4970_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__29));
v___x_4971_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4971_, 0, v___x_4935_);
lean_ctor_set(v___x_4971_, 1, v___x_4967_);
lean_ctor_set(v___x_4971_, 2, v___x_4969_);
lean_ctor_set(v___x_4971_, 3, v___x_4970_);
v___x_4972_ = lean_obj_once(&l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31, &l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31_once, _init_l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__31);
v___x_4973_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__32));
v___x_4974_ = l_Lean_addMacroScope(v_quotContext_4931_, v___x_4973_, v_currMacroScope_4932_);
v___x_4975_ = ((lean_object*)(l___aux__Init__System__IO______macroRules__termPrintln_x21______1___closed__36));
v___x_4976_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4976_, 0, v___x_4935_);
lean_ctor_set(v___x_4976_, 1, v___x_4972_);
lean_ctor_set(v___x_4976_, 2, v___x_4974_);
lean_ctor_set(v___x_4976_, 3, v___x_4975_);
v___x_4977_ = l_Lean_Syntax_node1(v___x_4935_, v___x_4954_, v___x_4976_);
v___x_4978_ = l_Lean_Syntax_node2(v___x_4935_, v___x_4948_, v___x_4971_, v___x_4977_);
v___x_4979_ = l_Lean_Syntax_node1(v___x_4935_, v___x_4954_, v___x_4978_);
v___x_4980_ = l_Lean_Syntax_node5(v___x_4935_, v___x_4936_, v___x_4947_, v___x_4964_, v___x_4966_, v___x_4979_, v___x_4961_);
v___x_4981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4981_, 0, v___x_4980_);
lean_ctor_set(v___x_4981_, 1, v_a_4878_);
return v___x_4981_;
}
}
}
}
LEAN_EXPORT lean_object* l___aux__Init__System__IO______macroRules__termPrintln_x21______1___boxed(lean_object* v_x_4982_, lean_object* v_a_4983_, lean_object* v_a_4984_){
_start:
{
lean_object* v_res_4985_; 
v_res_4985_ = l___aux__Init__System__IO______macroRules__termPrintln_x21______1(v_x_4982_, v_a_4983_, v_a_4984_);
lean_dec_ref(v_a_4983_);
return v_res_4985_;
}
}
LEAN_EXPORT lean_object* l_Runtime_markMultiThreaded___boxed(lean_object* v_00_u03b1_4989_, lean_object* v_a_4990_, lean_object* v_a_00___x40___internal___hyg_4991_){
_start:
{
lean_object* v_res_4992_; 
v_res_4992_ = lean_runtime_mark_multi_threaded(v_a_4990_);
return v_res_4992_;
}
}
LEAN_EXPORT lean_object* l_Runtime_markPersistent___boxed(lean_object* v_00_u03b1_4996_, lean_object* v_a_4997_, lean_object* v_a_00___x40___internal___hyg_4998_){
_start:
{
lean_object* v_res_4999_; 
v_res_4999_ = lean_runtime_mark_persistent(v_a_4997_);
return v_res_4999_;
}
}
LEAN_EXPORT lean_object* l_Runtime_markPersistentUnshared___boxed(lean_object* v_00_u03b1_5003_, lean_object* v_a_5004_, lean_object* v_a_00___x40___internal___hyg_5005_){
_start:
{
lean_object* v_res_5006_; 
v_res_5006_ = lean_runtime_mark_persistent_unshared(v_a_5004_);
return v_res_5006_;
}
}
LEAN_EXPORT lean_object* l_Runtime_forget___boxed(lean_object* v_00_u03b1_5010_, lean_object* v_a_5011_, lean_object* v_a_00___x40___internal___hyg_5012_){
_start:
{
lean_object* v_res_5013_; 
v_res_5013_ = lean_runtime_forget(v_a_5011_);
return v_res_5013_;
}
}
LEAN_EXPORT lean_object* l_Runtime_releaseFreeMemory___boxed(lean_object* v_a_00___x40___internal___hyg_5015_){
_start:
{
lean_object* v_res_5016_; 
v_res_5016_ = lean_runtime_release_free_memory();
return v_res_5016_;
}
}
LEAN_EXPORT lean_object* l_Runtime_hold___boxed(lean_object* v_00_u03b1_5020_, lean_object* v_a_5021_, lean_object* v_a_00___x40___internal___hyg_5022_){
_start:
{
lean_object* v_res_5023_; 
v_res_5023_ = lean_runtime_hold(v_a_5021_);
lean_dec(v_a_5021_);
return v_res_5023_;
}
}
LEAN_EXPORT lean_object* l_Runtime_deepCopy___boxed(lean_object* v_00_u03b1_5027_, lean_object* v_a_5028_, lean_object* v_a_00___x40___internal___hyg_5029_){
_start:
{
lean_object* v_res_5030_; 
v_res_5030_ = lean_runtime_deep_copy(v_a_5028_);
lean_dec(v_a_5028_);
return v_res_5030_;
}
}
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IOError(uint8_t builtin);
lean_object* runtime_initialize_Init_System_FilePath(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lossy(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_System_IO(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IOError(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_IO_RealWorld_nonemptyType = _init_l_IO_RealWorld_nonemptyType();
l_IO_instInhabitedTaskState_default = _init_l_IO_instInhabitedTaskState_default();
l_IO_instInhabitedTaskState = _init_l_IO_instInhabitedTaskState();
l_IO_instLTTaskState = _init_l_IO_instLTTaskState();
lean_mark_persistent(l_IO_instLTTaskState);
l_IO_instLETaskState = _init_l_IO_instLETaskState();
lean_mark_persistent(l_IO_instLETaskState);
l_IO_FS_instInhabitedSystemTime_default = _init_l_IO_FS_instInhabitedSystemTime_default();
lean_mark_persistent(l_IO_FS_instInhabitedSystemTime_default);
l_IO_FS_instInhabitedSystemTime = _init_l_IO_FS_instInhabitedSystemTime();
lean_mark_persistent(l_IO_FS_instInhabitedSystemTime);
l_IO_FS_instLTSystemTime = _init_l_IO_FS_instLTSystemTime();
lean_mark_persistent(l_IO_FS_instLTSystemTime);
l_IO_FS_instLESystemTime = _init_l_IO_FS_instLESystemTime();
lean_mark_persistent(l_IO_FS_instLESystemTime);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_System_IO(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_IO_waitAny___auto__1 = _init_l_IO_waitAny___auto__1();
lean_mark_persistent(l_IO_waitAny___auto__1);
l_IO_waitAny_x27___auto__1 = _init_l_IO_waitAny_x27___auto__1();
lean_mark_persistent(l_IO_waitAny_x27___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Init_System_IOError(uint8_t builtin);
lean_object* initialize_Init_System_FilePath(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lossy(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_System_IO(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IOError(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_System_IO(builtin);
}
#ifdef __cplusplus
}
#endif
