// Lean compiler output
// Module: Lean.Widget.TaggedText
// Imports: public import Lean.Server.Rpc.Basic import Init.Data.Array.GetLit import Init.Data.String.Length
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
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_string_pushn(lean_object*, uint32_t, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Std_Format_FlattenAllowability_shouldFlatten(lean_object*);
uint8_t l_Std_Format_instBEqFlattenBehavior_beq(uint8_t, uint8_t);
lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_posof(lean_object*, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint8_t l_Std_Format_instBEqFlattenAllowability_beq(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
lean_object* l_StateT_get(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Array_repr___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_text_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_append_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_append_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_tag_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_tag_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__1 = (const lean_object*)&l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedTaggedText_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText___redArg();
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText_beq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Widget_instBEqTaggedText_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Widget_instBEqTaggedText_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Widget.TaggedText.text"};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3;
static lean_once_cell_t l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4;
static const lean_string_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Widget.TaggedText.append"};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__7_value;
static const lean_string_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Widget.TaggedText.tag"};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Widget_instReprTaggedText_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__0_value)}};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__1 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__1_value;
static const lean_string_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "append"};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__2 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__2_value;
static const lean_string_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "text"};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__3 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__3_value;
static const lean_string_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tag"};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__4 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__4_value;
static const lean_string_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__5 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__5_value)}};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__6 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendText___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendText(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendTag___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendTag(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_map(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewrite___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewrite(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__0_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__1 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__1_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__2 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__2_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__3 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__3_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__4 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__4_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__5 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__5_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__6 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__0_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__1_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__7 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__7_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__2_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__3_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__4_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__5_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__8 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__8_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__6_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__10 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__10_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__4, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__11 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__11_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__12 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__12_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__9, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__13 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__13_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_map, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__14 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__14_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__10_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__15 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__15_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_pure, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__16 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__16_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__15_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__16_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__11_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__12_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__13_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__17 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__17_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__18 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__17_value),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__18_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__19 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__19_value;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__20 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__20_value;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30;
static lean_once_cell_t l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31;
static const lean_closure_object l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__32 = (const lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__32_value;
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0 = (const lean_object*)&l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0_value;
static const lean_ctor_object l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1 = (const lean_object*)&l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_TaggedText_instInhabitedTaggedState_default = (const lean_object*)&l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instInhabitedTaggedState = (const lean_object*)&l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__5(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__0 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__0_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__1 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__1_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__2 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__2_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__4, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__3 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__3_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__5, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__4 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__4_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__4_value)} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__5 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__5_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_get, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value)} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__6 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__6_value;
static const lean_closure_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*7, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 7, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__6_value),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__2_value)} };
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__7 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__7_value;
static const lean_ctor_object l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__0_value),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__1_value),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__7_value),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__3_value),((lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__5_value)}};
static const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__8 = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__8_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState = (const lean_object*)&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___closed__8_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unreachable"};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_prettyTagged(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_prettyTagged___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_stripTags___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_stripTags(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Widget_TaggedText_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Widget_TaggedText_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
if (lean_ptr_tag(v_t_11_) == 2)
{
lean_object* v_a_13_; lean_object* v_a_14_; lean_object* v___x_15_; 
v_a_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_13_);
v_a_14_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_a_14_);
lean_dec_ref_known(v_t_11_, 2);
v___x_15_ = lean_apply_2(v_k_12_, v_a_13_, v_a_14_);
return v___x_15_;
}
else
{
lean_object* v_a_16_; lean_object* v___x_17_; 
v_a_16_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_a_16_);
lean_dec_ref(v_t_11_);
v___x_17_ = lean_apply_1(v_k_12_, v_a_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim(lean_object* v_00_u03b1_18_, lean_object* v_motive__1_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_21_, v_k_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_ctorElim___boxed(lean_object* v_00_u03b1_25_, lean_object* v_motive__1_26_, lean_object* v_ctorIdx_27_, lean_object* v_t_28_, lean_object* v_h_29_, lean_object* v_k_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_Widget_TaggedText_ctorElim(v_00_u03b1_25_, v_motive__1_26_, v_ctorIdx_27_, v_t_28_, v_h_29_, v_k_30_);
lean_dec(v_ctorIdx_27_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_text_elim___redArg(lean_object* v_t_32_, lean_object* v_text_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_32_, v_text_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_text_elim(lean_object* v_00_u03b1_35_, lean_object* v_motive__1_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_text_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_37_, v_text_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_append_elim___redArg(lean_object* v_t_41_, lean_object* v_append_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_41_, v_append_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_append_elim(lean_object* v_00_u03b1_44_, lean_object* v_motive__1_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_append_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_46_, v_append_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_tag_elim___redArg(lean_object* v_t_50_, lean_object* v_tag_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_50_, v_tag_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_tag_elim(lean_object* v_00_u03b1_53_, lean_object* v_motive__1_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_tag_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Widget_TaggedText_ctorElim___redArg(v_t_55_, v_tag_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg(){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = ((lean_object*)(l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__1));
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg___boxed(lean_object* v___dummy_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Widget_instInhabitedTaggedText_default___redArg();
return v_res_65_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0(void){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Widget_instInhabitedTaggedText_default___redArg();
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText_default(lean_object* v_00_u03b1_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_obj_once(&l_Lean_Widget_instInhabitedTaggedText_default___closed__0, &l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once, _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText___redArg(){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = lean_obj_once(&l_Lean_Widget_instInhabitedTaggedText_default___closed__0, &l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once, _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText___redArg___boxed(lean_object* v___dummy_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_Widget_instInhabitedTaggedText___redArg();
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedTaggedText(lean_object* v_a_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_obj_once(&l_Lean_Widget_instInhabitedTaggedText_default___closed__0, &l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once, _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText_beq___redArg___boxed(lean_object* v_inst_75_, lean_object* v_x_76_, lean_object* v_x_77_){
_start:
{
uint8_t v_res_78_; lean_object* v_r_79_; 
v_res_78_ = l_Lean_Widget_instBEqTaggedText_beq___redArg(v_inst_75_, v_x_76_, v_x_77_);
v_r_79_ = lean_box(v_res_78_);
return v_r_79_;
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_instBEqTaggedText_beq___redArg(lean_object* v_inst_80_, lean_object* v_x_81_, lean_object* v_x_82_){
_start:
{
switch(lean_ptr_tag(v_x_81_))
{
case 0:
{
lean_dec_ref(v_inst_80_);
if (lean_ptr_tag(v_x_82_) == 0)
{
lean_object* v_a_83_; lean_object* v_a_84_; uint8_t v___x_85_; 
v_a_83_ = lean_ctor_get(v_x_81_, 0);
lean_inc_ref(v_a_83_);
lean_dec_ref_known(v_x_81_, 1);
v_a_84_ = lean_ctor_get(v_x_82_, 0);
lean_inc_ref(v_a_84_);
lean_dec_ref_known(v_x_82_, 1);
v___x_85_ = lean_string_dec_eq(v_a_83_, v_a_84_);
lean_dec_ref(v_a_84_);
lean_dec_ref(v_a_83_);
return v___x_85_;
}
else
{
uint8_t v___x_86_; 
lean_dec_ref_known(v_x_81_, 1);
lean_dec_ref(v_x_82_);
v___x_86_ = 0;
return v___x_86_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_82_) == 1)
{
lean_object* v_a_87_; lean_object* v_a_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v_a_87_ = lean_ctor_get(v_x_81_, 0);
lean_inc_ref(v_a_87_);
lean_dec_ref_known(v_x_81_, 1);
v_a_88_ = lean_ctor_get(v_x_82_, 0);
lean_inc_ref(v_a_88_);
lean_dec_ref_known(v_x_82_, 1);
v___x_89_ = lean_array_get_size(v_a_87_);
v___x_90_ = lean_array_get_size(v_a_88_);
v___x_91_ = lean_nat_dec_eq(v___x_89_, v___x_90_);
if (v___x_91_ == 0)
{
lean_dec_ref(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec_ref(v_inst_80_);
return v___x_91_;
}
else
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = lean_alloc_closure((void*)(l_Lean_Widget_instBEqTaggedText_beq___redArg___boxed), 3, 1);
lean_closure_set(v___x_92_, 0, v_inst_80_);
v___x_93_ = l_Array_isEqvAux___redArg(v_a_87_, v_a_88_, v___x_92_, v___x_89_);
lean_dec_ref(v_a_88_);
lean_dec_ref(v_a_87_);
return v___x_93_;
}
}
else
{
uint8_t v___x_94_; 
lean_dec_ref_known(v_x_81_, 1);
lean_dec_ref(v_x_82_);
lean_dec_ref(v_inst_80_);
v___x_94_ = 0;
return v___x_94_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_82_) == 2)
{
lean_object* v_a_95_; lean_object* v_a_96_; lean_object* v_a_97_; lean_object* v_a_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_a_95_ = lean_ctor_get(v_x_81_, 0);
lean_inc(v_a_95_);
v_a_96_ = lean_ctor_get(v_x_81_, 1);
lean_inc_ref(v_a_96_);
lean_dec_ref_known(v_x_81_, 2);
v_a_97_ = lean_ctor_get(v_x_82_, 0);
lean_inc(v_a_97_);
v_a_98_ = lean_ctor_get(v_x_82_, 1);
lean_inc_ref(v_a_98_);
lean_dec_ref_known(v_x_82_, 2);
lean_inc_ref(v_inst_80_);
v___x_99_ = lean_apply_2(v_inst_80_, v_a_95_, v_a_97_);
v___x_100_ = lean_unbox(v___x_99_);
if (v___x_100_ == 0)
{
uint8_t v___x_101_; 
lean_dec_ref(v_a_98_);
lean_dec_ref(v_a_96_);
lean_dec_ref(v_inst_80_);
v___x_101_ = lean_unbox(v___x_99_);
return v___x_101_;
}
else
{
v_x_81_ = v_a_96_;
v_x_82_ = v_a_98_;
goto _start;
}
}
else
{
uint8_t v___x_103_; 
lean_dec_ref_known(v_x_81_, 2);
lean_dec_ref(v_x_82_);
lean_dec_ref(v_inst_80_);
v___x_103_ = 0;
return v___x_103_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_instBEqTaggedText_beq(lean_object* v_00_u03b1_104_, lean_object* v_inst_105_, lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
uint8_t v___x_108_; 
v___x_108_ = l_Lean_Widget_instBEqTaggedText_beq___redArg(v_inst_105_, v_x_106_, v_x_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText_beq___boxed(lean_object* v_00_u03b1_109_, lean_object* v_inst_110_, lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
uint8_t v_res_113_; lean_object* v_r_114_; 
v_res_113_ = l_Lean_Widget_instBEqTaggedText_beq(v_00_u03b1_109_, v_inst_110_, v_x_111_, v_x_112_);
v_r_114_ = lean_box(v_res_113_);
return v_r_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText___redArg(lean_object* v_inst_115_){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = lean_alloc_closure((void*)(l_Lean_Widget_instBEqTaggedText_beq___boxed), 4, 2);
lean_closure_set(v___x_116_, 0, lean_box(0));
lean_closure_set(v___x_116_, 1, v_inst_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instBEqTaggedText(lean_object* v_00_u03b1_117_, lean_object* v_inst_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_alloc_closure((void*)(l_Lean_Widget_instBEqTaggedText_beq___boxed), 4, 2);
lean_closure_set(v___x_119_, 0, lean_box(0));
lean_closure_set(v___x_119_, 1, v_inst_118_);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_unsigned_to_nat(2u);
v___x_127_ = lean_nat_to_int(v___x_126_);
return v___x_127_;
}
}
static lean_object* _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(1u);
v___x_129_ = lean_nat_to_int(v___x_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg___boxed(lean_object* v_inst_142_, lean_object* v_x_143_, lean_object* v_prec_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_Widget_instReprTaggedText_repr___redArg(v_inst_142_, v_x_143_, v_prec_144_);
lean_dec(v_prec_144_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___redArg(lean_object* v_inst_146_, lean_object* v_x_147_, lean_object* v_prec_148_){
_start:
{
switch(lean_ptr_tag(v_x_147_))
{
case 0:
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_169_; 
lean_dec_ref(v_inst_146_);
v_a_149_ = lean_ctor_get(v_x_147_, 0);
v_isSharedCheck_169_ = !lean_is_exclusive(v_x_147_);
if (v_isSharedCheck_169_ == 0)
{
v___x_151_ = v_x_147_;
v_isShared_152_ = v_isSharedCheck_169_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v_x_147_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_169_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___y_154_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_165_ = lean_unsigned_to_nat(1024u);
v___x_166_ = lean_nat_dec_le(v___x_165_, v_prec_148_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
v___x_167_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3);
v___y_154_ = v___x_167_;
goto v___jp_153_;
}
else
{
lean_object* v___x_168_; 
v___x_168_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4);
v___y_154_ = v___x_168_;
goto v___jp_153_;
}
v___jp_153_:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_155_ = ((lean_object*)(l_Lean_Widget_instReprTaggedText_repr___redArg___closed__2));
v___x_156_ = l_String_quote(v_a_149_);
if (v_isShared_152_ == 0)
{
lean_ctor_set_tag(v___x_151_, 3);
lean_ctor_set(v___x_151_, 0, v___x_156_);
v___x_158_ = v___x_151_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_156_);
v___x_158_ = v_reuseFailAlloc_164_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_155_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
lean_inc(v___y_154_);
v___x_160_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_160_, 0, v___y_154_);
lean_ctor_set(v___x_160_, 1, v___x_159_);
v___x_161_ = 0;
v___x_162_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set_uint8(v___x_162_, sizeof(void*)*1, v___x_161_);
v___x_163_ = l_Repr_addAppParen(v___x_162_, v_prec_148_);
return v___x_163_;
}
}
}
}
case 1:
{
lean_object* v_a_170_; lean_object* v_localinst_171_; lean_object* v___y_173_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_a_170_ = lean_ctor_get(v_x_147_, 0);
lean_inc_ref(v_a_170_);
lean_dec_ref_known(v_x_147_, 1);
v_localinst_171_ = lean_alloc_closure((void*)(l_Lean_Widget_instReprTaggedText_repr___redArg___boxed), 3, 1);
lean_closure_set(v_localinst_171_, 0, v_inst_146_);
v___x_181_ = lean_unsigned_to_nat(1024u);
v___x_182_ = lean_nat_dec_le(v___x_181_, v_prec_148_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; 
v___x_183_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3);
v___y_173_ = v___x_183_;
goto v___jp_172_;
}
else
{
lean_object* v___x_184_; 
v___x_184_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4);
v___y_173_ = v___x_184_;
goto v___jp_172_;
}
v___jp_172_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_174_ = ((lean_object*)(l_Lean_Widget_instReprTaggedText_repr___redArg___closed__7));
v___x_175_ = l_Array_repr___redArg(v_localinst_171_, v_a_170_);
v___x_176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_174_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
lean_inc(v___y_173_);
v___x_177_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_177_, 0, v___y_173_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
v___x_178_ = 0;
v___x_179_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_179_, 0, v___x_177_);
lean_ctor_set_uint8(v___x_179_, sizeof(void*)*1, v___x_178_);
v___x_180_ = l_Repr_addAppParen(v___x_179_, v_prec_148_);
return v___x_180_;
}
}
case 2:
{
lean_object* v_a_185_; lean_object* v_a_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_209_; 
v_a_185_ = lean_ctor_get(v_x_147_, 0);
v_a_186_ = lean_ctor_get(v_x_147_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_147_);
if (v_isSharedCheck_209_ == 0)
{
v___x_188_ = v_x_147_;
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_a_186_);
lean_inc(v_a_185_);
lean_dec(v_x_147_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; lean_object* v___y_192_; uint8_t v___x_206_; 
v___x_190_ = lean_unsigned_to_nat(1024u);
v___x_206_ = lean_nat_dec_le(v___x_190_, v_prec_148_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; 
v___x_207_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__3);
v___y_192_ = v___x_207_;
goto v___jp_191_;
}
else
{
lean_object* v___x_208_; 
v___x_208_ = lean_obj_once(&l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4, &l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4_once, _init_l_Lean_Widget_instReprTaggedText_repr___redArg___closed__4);
v___y_192_ = v___x_208_;
goto v___jp_191_;
}
v___jp_191_:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_193_ = lean_box(1);
v___x_194_ = ((lean_object*)(l_Lean_Widget_instReprTaggedText_repr___redArg___closed__10));
lean_inc_ref(v_inst_146_);
v___x_195_ = lean_apply_2(v_inst_146_, v_a_185_, v___x_190_);
if (v_isShared_189_ == 0)
{
lean_ctor_set_tag(v___x_188_, 5);
lean_ctor_set(v___x_188_, 1, v___x_195_);
lean_ctor_set(v___x_188_, 0, v___x_194_);
v___x_197_ = v___x_188_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_195_);
v___x_197_ = v_reuseFailAlloc_205_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v___x_193_);
v___x_199_ = l_Lean_Widget_instReprTaggedText_repr___redArg(v_inst_146_, v_a_186_, v___x_190_);
v___x_200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_198_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
lean_inc(v___y_192_);
v___x_201_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_201_, 0, v___y_192_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
v___x_202_ = 0;
v___x_203_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_203_, 0, v___x_201_);
lean_ctor_set_uint8(v___x_203_, sizeof(void*)*1, v___x_202_);
v___x_204_ = l_Repr_addAppParen(v___x_203_, v_prec_148_);
return v___x_204_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr(lean_object* v_00_u03b1_210_, lean_object* v_inst_211_, lean_object* v_x_212_, lean_object* v_prec_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_Widget_instReprTaggedText_repr___redArg(v_inst_211_, v_x_212_, v_prec_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText_repr___boxed(lean_object* v_00_u03b1_215_, lean_object* v_inst_216_, lean_object* v_x_217_, lean_object* v_prec_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Lean_Widget_instReprTaggedText_repr(v_00_u03b1_215_, v_inst_216_, v_x_217_, v_prec_218_);
lean_dec(v_prec_218_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText___redArg(lean_object* v_inst_220_){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = lean_alloc_closure((void*)(l_Lean_Widget_instReprTaggedText_repr___boxed), 4, 2);
lean_closure_set(v___x_221_, 0, lean_box(0));
lean_closure_set(v___x_221_, 1, v_inst_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instReprTaggedText(lean_object* v_00_u03b1_222_, lean_object* v_inst_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_alloc_closure((void*)(l_Lean_Widget_instReprTaggedText_repr___boxed), 4, 2);
lean_closure_set(v___x_224_, 0, lean_box(0));
lean_closure_set(v___x_224_, 1, v_inst_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___boxed(lean_object* v_inst_234_, lean_object* v_json_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(v_inst_234_, v_json_235_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(lean_object* v_inst_237_, lean_object* v_json_238_){
_start:
{
lean_object* v___x_239_; 
lean_inc(v_json_238_);
v___x_239_ = l_Lean_Json_getTag_x3f(v_json_238_);
if (!lean_is_scalar(v___x_239_))
{
lean_object* v_val_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_299_; 
v_val_241_ = lean_ctor_get(v___x_239_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v___x_239_);
if (v_isSharedCheck_299_ == 0)
{
v___x_243_ = v___x_239_;
v_isShared_244_ = v_isSharedCheck_299_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_val_241_);
lean_dec(v___x_239_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_299_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_245_ = lean_box(0);
v___x_246_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__2));
v___x_247_ = lean_string_dec_eq(v_val_241_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; uint8_t v___x_249_; 
v___x_248_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__3));
v___x_249_ = lean_string_dec_eq(v_val_241_, v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; uint8_t v___x_251_; 
lean_del_object(v___x_243_);
v___x_250_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__4));
v___x_251_ = lean_string_dec_eq(v_val_241_, v___x_250_);
lean_dec(v_val_241_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; 
lean_dec(v_json_238_);
lean_dec_ref(v_inst_237_);
v___x_252_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_252_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_252_);
lean_dec_ref(v___x_252_);
return _res;
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___y_255_; uint8_t v___y_256_; 
v___x_253_ = lean_unsigned_to_nat(2u);
v___x_254_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_238_, v___x_250_, v___x_253_, v___x_254_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
lean_dec(v_json_238_);
if (v___y_256_ == 0)
{
uint8_t v_tag_257_; 
lean_dec_ref(v_inst_237_);
v_tag_257_ = 0;
struct lean_results_1 _res = {v___y_255_, v_tag_257_};
return _res;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_array_get_borrowed(v___x_245_, v___y_255_, v___x_258_);
lean_inc_ref(v_inst_237_);
lean_inc(v___x_259_);
v___x_260_ = lean_apply_1(v_inst_237_, v___x_259_);
if (lean_ptr_tag(v___x_260_) == 0)
{
lean_object* v_a_261_; uint8_t v_tag_262_; 
lean_dec(v___y_255_);
lean_dec_ref(v_inst_237_);
v_a_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_a_261_);
lean_dec_ref_known(v___x_260_, 1);
v_tag_262_ = 0;
struct lean_results_1 _res = {v_a_261_, v_tag_262_};
return _res;
}
else
{
lean_object* v_a_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v_a_263_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_a_263_);
lean_dec_ref_known(v___x_260_, 1);
v___x_264_ = lean_unsigned_to_nat(1u);
v___x_265_ = lean_array_get(v___x_245_, v___y_255_, v___x_264_);
lean_dec(v___y_255_);
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(v_inst_237_, v___x_265_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_dec(v_a_263_);
struct lean_results_1 _res = {v___y_266_, v___y_267_};
return _res;
}
else
{
lean_object* v___x_268_; uint8_t v_tag_269_; 
v___x_268_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_268_, 0, v_a_263_);
lean_ctor_set(v___x_268_, 1, v___y_266_);
v_tag_269_ = 1;
struct lean_results_1 _res = {v___x_268_, v_tag_269_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___y_272_; uint8_t v___y_273_; 
lean_dec(v_val_241_);
lean_dec_ref(v_inst_237_);
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_238_, v___x_248_, v___x_270_, v___x_271_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
lean_dec(v_json_238_);
if (v___y_273_ == 0)
{
uint8_t v_tag_274_; 
lean_del_object(v___x_243_);
v_tag_274_ = 0;
struct lean_results_1 _res = {v___y_272_, v_tag_274_};
return _res;
}
else
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
v___x_275_ = lean_unsigned_to_nat(0u);
v___x_276_ = lean_array_get(v___x_245_, v___y_272_, v___x_275_);
lean_dec(v___y_272_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_276_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
lean_dec(v___x_276_);
if (v___y_278_ == 0)
{
uint8_t v_tag_279_; 
lean_del_object(v___x_243_);
v_tag_279_ = 0;
struct lean_results_1 _res = {v___y_277_, v_tag_279_};
return _res;
}
else
{
lean_object* v___x_281_; 
if (v_isShared_244_ == 0)
{
lean_ctor_set_tag(v___x_243_, 0);
lean_ctor_set(v___x_243_, 0, v___y_277_);
v___x_281_ = v___x_243_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___y_277_);
v___x_281_ = v_reuseFailAlloc_283_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
uint8_t v_tag_282_; 
v_tag_282_ = 1;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
lean_dec(v_val_241_);
v___x_284_ = lean_unsigned_to_nat(1u);
v___x_285_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_238_, v___x_246_, v___x_284_, v___x_285_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
lean_dec(v_json_238_);
if (v___y_287_ == 0)
{
uint8_t v_tag_288_; 
lean_del_object(v___x_243_);
lean_dec_ref(v_inst_237_);
v_tag_288_ = 0;
struct lean_results_1 _res = {v___y_286_, v_tag_288_};
return _res;
}
else
{
lean_object* v_localinst_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_292_; uint8_t v___y_293_; 
v_localinst_289_ = lean_alloc_closure((void*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___boxed), 2, 1);
lean_closure_set(v_localinst_289_, 0, v_inst_237_);
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = lean_array_get(v___x_245_, v___y_286_, v___x_290_);
lean_dec(v___y_286_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v_localinst_289_, v___x_291_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
if (v___y_293_ == 0)
{
uint8_t v_tag_294_; 
lean_del_object(v___x_243_);
v_tag_294_ = 0;
struct lean_results_1 _res = {v___y_292_, v_tag_294_};
return _res;
}
else
{
lean_object* v___x_296_; 
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 0, v___y_292_);
v___x_296_ = v___x_243_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___y_292_);
v___x_296_ = v_reuseFailAlloc_298_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
uint8_t v_tag_297_; 
v_tag_297_ = 1;
struct lean_results_1 _res = {v___x_296_, v_tag_297_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_240_; 
lean_dec(v_json_238_);
lean_dec_ref(v_inst_237_);
v___x_240_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_240_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_240_);
lean_dec_ref(v___x_240_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson(lean_object* v_00_u03b1_300_, lean_object* v_inst_301_, lean_object* v_json_302_){
_start:
{
return l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(v_inst_301_, v_json_302_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___boxed(lean_object* v_00_u03b1_305_, lean_object* v_inst_306_, lean_object* v_json_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson(v_00_u03b1_305_, v_inst_306_, v_json_307_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText___redArg(lean_object* v_inst_309_){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = lean_alloc_closure((void*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___boxed), 3, 2);
lean_closure_set(v___x_310_, 0, lean_box(0));
lean_closure_set(v___x_310_, 1, v_inst_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText(lean_object* v_00_u03b1_311_, lean_object* v_inst_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = lean_alloc_closure((void*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___boxed), 3, 2);
lean_closure_set(v___x_313_, 0, lean_box(0));
lean_closure_set(v___x_313_, 1, v_inst_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___redArg(lean_object* v_inst_314_, lean_object* v_x_315_){
_start:
{
switch(lean_ptr_tag(v_x_315_))
{
case 0:
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_328_; 
lean_dec_ref(v_inst_314_);
v_a_316_ = lean_ctor_get(v_x_315_, 0);
v_isSharedCheck_328_ = !lean_is_exclusive(v_x_315_);
if (v_isSharedCheck_328_ == 0)
{
v___x_318_ = v_x_315_;
v_isShared_319_ = v_isSharedCheck_328_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v_x_315_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_328_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_322_; 
v___x_320_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__3));
if (v_isShared_319_ == 0)
{
lean_ctor_set_tag(v___x_318_, 3);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v_a_316_);
v___x_322_ = v_reuseFailAlloc_327_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_320_);
lean_ctor_set(v___x_323_, 1, v___x_322_);
v___x_324_ = lean_box(0);
v___x_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_325_, 0, v___x_323_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
v___x_326_ = l_Lean_Json_mkObj(v___x_325_);
lean_dec_ref_known(v___x_325_, 2);
return v___x_326_;
}
}
}
case 1:
{
lean_object* v_a_329_; lean_object* v_localinst_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v_a_329_ = lean_ctor_get(v_x_315_, 0);
lean_inc_ref(v_a_329_);
lean_dec_ref_known(v_x_315_, 1);
v_localinst_330_ = lean_alloc_closure((void*)(l_Lean_Widget_instToJsonTaggedText_toJson___redArg), 2, 1);
lean_closure_set(v_localinst_330_, 0, v_inst_314_);
v___x_331_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__2));
v___x_332_ = l_Lean_Array_toJson___redArg(v_localinst_330_, v_a_329_);
v___x_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_333_, 0, v___x_331_);
lean_ctor_set(v___x_333_, 1, v___x_332_);
v___x_334_ = lean_box(0);
v___x_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_333_);
lean_ctor_set(v___x_335_, 1, v___x_334_);
v___x_336_ = l_Lean_Json_mkObj(v___x_335_);
lean_dec_ref_known(v___x_335_, 2);
return v___x_336_;
}
case 2:
{
lean_object* v_a_337_; lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_356_; 
v_a_337_ = lean_ctor_get(v_x_315_, 0);
v_a_338_ = lean_ctor_get(v_x_315_, 1);
v_isSharedCheck_356_ = !lean_is_exclusive(v_x_315_);
if (v_isSharedCheck_356_ == 0)
{
v___x_340_ = v_x_315_;
v_isShared_341_ = v_isSharedCheck_356_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_inc(v_a_337_);
lean_dec(v_x_315_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_356_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_351_; 
v___x_342_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg___closed__4));
lean_inc_ref(v_inst_314_);
v___x_343_ = lean_apply_1(v_inst_314_, v_a_337_);
v___x_344_ = l_Lean_Widget_instToJsonTaggedText_toJson___redArg(v_inst_314_, v_a_338_);
v___x_345_ = lean_unsigned_to_nat(2u);
v___x_346_ = lean_mk_empty_array_with_capacity(v___x_345_);
v___x_347_ = lean_array_push(v___x_346_, v___x_343_);
v___x_348_ = lean_array_push(v___x_347_, v___x_344_);
v___x_349_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_349_, 0, v___x_348_);
if (v_isShared_341_ == 0)
{
lean_ctor_set_tag(v___x_340_, 0);
lean_ctor_set(v___x_340_, 1, v___x_349_);
lean_ctor_set(v___x_340_, 0, v___x_342_);
v___x_351_ = v___x_340_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v___x_349_);
v___x_351_ = v_reuseFailAlloc_355_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_352_ = lean_box(0);
v___x_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_351_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
v___x_354_ = l_Lean_Json_mkObj(v___x_353_);
lean_dec_ref_known(v___x_353_, 2);
return v___x_354_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson(lean_object* v_00_u03b1_357_, lean_object* v_inst_358_, lean_object* v_x_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_Widget_instToJsonTaggedText_toJson___redArg(v_inst_358_, v_x_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText___redArg(lean_object* v_inst_361_){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = lean_alloc_closure((void*)(l_Lean_Widget_instToJsonTaggedText_toJson), 3, 2);
lean_closure_set(v___x_362_, 0, lean_box(0));
lean_closure_set(v___x_362_, 1, v_inst_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText(lean_object* v_00_u03b1_363_, lean_object* v_inst_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_alloc_closure((void*)(l_Lean_Widget_instToJsonTaggedText_toJson), 3, 2);
lean_closure_set(v___x_365_, 0, lean_box(0));
lean_closure_set(v___x_365_, 1, v_inst_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendText___redArg(lean_object* v_s_u2080_366_, lean_object* v_x_367_){
_start:
{
switch(lean_ptr_tag(v_x_367_))
{
case 0:
{
lean_object* v_a_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_376_; 
v_a_368_ = lean_ctor_get(v_x_367_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v_x_367_);
if (v_isSharedCheck_376_ == 0)
{
v___x_370_ = v_x_367_;
v_isShared_371_ = v_isSharedCheck_376_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_a_368_);
lean_dec(v_x_367_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_376_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_372_ = lean_string_append(v_a_368_, v_s_u2080_366_);
lean_dec_ref(v_s_u2080_366_);
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 0, v___x_372_);
v___x_374_ = v___x_370_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
case 1:
{
lean_object* v_a_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_404_; 
v_a_377_ = lean_ctor_get(v_x_367_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v_x_367_);
if (v_isSharedCheck_404_ == 0)
{
v___x_379_ = v_x_367_;
v_isShared_380_ = v_isSharedCheck_404_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_a_377_);
lean_dec(v_x_367_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_404_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_381_ = lean_obj_once(&l_Lean_Widget_instInhabitedTaggedText_default___closed__0, &l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once, _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0);
v___x_382_ = lean_array_get_size(v_a_377_);
v___x_383_ = lean_unsigned_to_nat(1u);
v___x_384_ = lean_nat_sub(v___x_382_, v___x_383_);
v___x_385_ = lean_array_get(v___x_381_, v_a_377_, v___x_384_);
if (lean_obj_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_398_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_398_ == 0)
{
v___x_388_ = v___x_385_;
v_isShared_389_ = v_isSharedCheck_398_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_a_386_);
lean_dec(v___x_385_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_398_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = lean_string_append(v_a_386_, v_s_u2080_366_);
lean_dec_ref(v_s_u2080_366_);
if (v_isShared_389_ == 0)
{
lean_ctor_set(v___x_388_, 0, v___x_390_);
v___x_392_ = v___x_388_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_390_);
v___x_392_ = v_reuseFailAlloc_397_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_393_ = lean_array_set(v_a_377_, v___x_384_, v___x_392_);
lean_dec(v___x_384_);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_393_);
v___x_395_ = v___x_379_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_393_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
else
{
lean_object* v___x_400_; 
lean_dec(v___x_385_);
lean_dec(v___x_384_);
if (v_isShared_380_ == 0)
{
lean_ctor_set_tag(v___x_379_, 0);
lean_ctor_set(v___x_379_, 0, v_s_u2080_366_);
v___x_400_ = v___x_379_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_s_u2080_366_);
v___x_400_ = v_reuseFailAlloc_403_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_array_push(v_a_377_, v___x_400_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
}
}
default: 
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_405_, 0, v_s_u2080_366_);
v___x_406_ = lean_unsigned_to_nat(2u);
v___x_407_ = lean_mk_empty_array_with_capacity(v___x_406_);
v___x_408_ = lean_array_push(v___x_407_, v_x_367_);
v___x_409_ = lean_array_push(v___x_408_, v___x_405_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
return v___x_410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendText(lean_object* v_00_u03b1_411_, lean_object* v_s_u2080_412_, lean_object* v_x_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_Widget_TaggedText_appendText___redArg(v_s_u2080_412_, v_x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendTag___redArg(lean_object* v_acc_415_, lean_object* v_t_u2080_416_, lean_object* v_a_u2080_417_){
_start:
{
lean_object* v_a_419_; 
switch(lean_ptr_tag(v_acc_415_))
{
case 1:
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_435_; 
v_a_426_ = lean_ctor_get(v_acc_415_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v_acc_415_);
if (v_isSharedCheck_435_ == 0)
{
v___x_428_ = v_acc_415_;
v_isShared_429_ = v_isSharedCheck_435_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v_acc_415_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_435_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_430_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_430_, 0, v_t_u2080_416_);
lean_ctor_set(v___x_430_, 1, v_a_u2080_417_);
v___x_431_ = lean_array_push(v_a_426_, v___x_430_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 0, v___x_431_);
v___x_433_ = v___x_428_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_431_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
case 0:
{
lean_object* v_a_436_; lean_object* v___x_437_; uint8_t v___x_438_; 
v_a_436_ = lean_ctor_get(v_acc_415_, 0);
v___x_437_ = ((lean_object*)(l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0));
v___x_438_ = lean_string_dec_eq(v_a_436_, v___x_437_);
if (v___x_438_ == 0)
{
v_a_419_ = v_acc_415_;
goto v___jp_418_;
}
else
{
lean_object* v___x_439_; 
lean_dec_ref_known(v_acc_415_, 1);
v___x_439_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_439_, 0, v_t_u2080_416_);
lean_ctor_set(v___x_439_, 1, v_a_u2080_417_);
return v___x_439_;
}
}
default: 
{
v_a_419_ = v_acc_415_;
goto v___jp_418_;
}
}
v___jp_418_:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_420_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_420_, 0, v_t_u2080_416_);
lean_ctor_set(v___x_420_, 1, v_a_u2080_417_);
v___x_421_ = lean_unsigned_to_nat(2u);
v___x_422_ = lean_mk_empty_array_with_capacity(v___x_421_);
v___x_423_ = lean_array_push(v___x_422_, v_a_419_);
v___x_424_ = lean_array_push(v___x_423_, v___x_420_);
v___x_425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_appendTag(lean_object* v_00_u03b1_440_, lean_object* v_acc_441_, lean_object* v_t_u2080_442_, lean_object* v_a_u2080_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Lean_Widget_TaggedText_appendTag___redArg(v_acc_441_, v_t_u2080_442_, v_a_u2080_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg(lean_object* v_f_445_, size_t v_sz_446_, size_t v_i_447_, lean_object* v_bs_448_){
_start:
{
uint8_t v___x_449_; 
v___x_449_ = lean_usize_dec_lt(v_i_447_, v_sz_446_);
if (v___x_449_ == 0)
{
lean_dec(v_f_445_);
return v_bs_448_;
}
else
{
lean_object* v_v_450_; lean_object* v___x_451_; lean_object* v_bs_x27_452_; lean_object* v___x_453_; size_t v___x_454_; size_t v___x_455_; lean_object* v___x_456_; 
v_v_450_ = lean_array_uget(v_bs_448_, v_i_447_);
v___x_451_ = lean_unsigned_to_nat(0u);
v_bs_x27_452_ = lean_array_uset(v_bs_448_, v_i_447_, v___x_451_);
lean_inc(v_f_445_);
v___x_453_ = l_Lean_Widget_TaggedText_map___redArg(v_f_445_, v_v_450_);
v___x_454_ = ((size_t)1ULL);
v___x_455_ = lean_usize_add(v_i_447_, v___x_454_);
v___x_456_ = lean_array_uset(v_bs_x27_452_, v_i_447_, v___x_453_);
v_i_447_ = v___x_455_;
v_bs_448_ = v___x_456_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_map___redArg(lean_object* v_f_458_, lean_object* v_x_459_){
_start:
{
switch(lean_ptr_tag(v_x_459_))
{
case 0:
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_f_458_);
v_a_460_ = lean_ctor_get(v_x_459_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v_x_459_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v_x_459_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v_x_459_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
case 1:
{
lean_object* v_a_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_478_; 
v_a_468_ = lean_ctor_get(v_x_459_, 0);
v_isSharedCheck_478_ = !lean_is_exclusive(v_x_459_);
if (v_isSharedCheck_478_ == 0)
{
v___x_470_ = v_x_459_;
v_isShared_471_ = v_isSharedCheck_478_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_a_468_);
lean_dec(v_x_459_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_478_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
size_t v_sz_472_; size_t v___x_473_; lean_object* v___x_474_; lean_object* v___x_476_; 
v_sz_472_ = lean_array_size(v_a_468_);
v___x_473_ = ((size_t)0ULL);
v___x_474_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg(v_f_458_, v_sz_472_, v___x_473_, v_a_468_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 0, v___x_474_);
v___x_476_ = v___x_470_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_474_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
case 2:
{
lean_object* v_a_479_; lean_object* v_a_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_489_; 
v_a_479_ = lean_ctor_get(v_x_459_, 0);
v_a_480_ = lean_ctor_get(v_x_459_, 1);
v_isSharedCheck_489_ = !lean_is_exclusive(v_x_459_);
if (v_isSharedCheck_489_ == 0)
{
v___x_482_ = v_x_459_;
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_a_480_);
lean_inc(v_a_479_);
lean_dec(v_x_459_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
lean_inc(v_f_458_);
v___x_484_ = lean_apply_1(v_f_458_, v_a_479_);
v___x_485_ = l_Lean_Widget_TaggedText_map___redArg(v_f_458_, v_a_480_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v___x_485_);
lean_ctor_set(v___x_482_, 0, v___x_484_);
v___x_487_ = v___x_482_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v___x_485_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg___boxed(lean_object* v_f_490_, lean_object* v_sz_491_, lean_object* v_i_492_, lean_object* v_bs_493_){
_start:
{
size_t v_sz_boxed_494_; size_t v_i_boxed_495_; lean_object* v_res_496_; 
v_sz_boxed_494_ = lean_unbox_usize(v_sz_491_);
lean_dec(v_sz_491_);
v_i_boxed_495_ = lean_unbox_usize(v_i_492_);
lean_dec(v_i_492_);
v_res_496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg(v_f_490_, v_sz_boxed_494_, v_i_boxed_495_, v_bs_493_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_map(lean_object* v_00_u03b1_497_, lean_object* v_00_u03b2_498_, lean_object* v_f_499_, lean_object* v_x_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Widget_TaggedText_map___redArg(v_f_499_, v_x_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0(lean_object* v_00_u03b1_502_, lean_object* v_00_u03b2_503_, lean_object* v_f_504_, size_t v_sz_505_, size_t v_i_506_, lean_object* v_bs_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___redArg(v_f_504_, v_sz_505_, v_i_506_, v_bs_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0___boxed(lean_object* v_00_u03b1_509_, lean_object* v_00_u03b2_510_, lean_object* v_f_511_, lean_object* v_sz_512_, lean_object* v_i_513_, lean_object* v_bs_514_){
_start:
{
size_t v_sz_boxed_515_; size_t v_i_boxed_516_; lean_object* v_res_517_; 
v_sz_boxed_515_ = lean_unbox_usize(v_sz_512_);
lean_dec(v_sz_512_);
v_i_boxed_516_ = lean_unbox_usize(v_i_513_);
lean_dec(v_i_513_);
v_res_517_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_map_spec__0(v_00_u03b1_509_, v_00_u03b2_510_, v_f_511_, v_sz_boxed_515_, v_i_boxed_516_, v_bs_514_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__0(lean_object* v_toPure_518_, lean_object* v_____do__lift_519_){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_520_, 0, v_____do__lift_519_);
v___x_521_ = lean_apply_2(v_toPure_518_, lean_box(0), v___x_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__1(lean_object* v_____do__lift_522_, lean_object* v_toPure_523_, lean_object* v_____do__lift_524_){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_525_, 0, v_____do__lift_522_);
lean_ctor_set(v___x_525_, 1, v_____do__lift_524_);
v___x_526_ = lean_apply_2(v_toPure_523_, lean_box(0), v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg(lean_object* v_inst_527_, lean_object* v_f_528_, lean_object* v_x_529_){
_start:
{
switch(lean_ptr_tag(v_x_529_))
{
case 0:
{
lean_object* v_toApplicative_530_; lean_object* v_toPure_531_; lean_object* v_a_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_540_; 
v_toApplicative_530_ = lean_ctor_get(v_inst_527_, 0);
lean_inc_ref(v_toApplicative_530_);
lean_dec(v_f_528_);
lean_dec_ref(v_inst_527_);
v_toPure_531_ = lean_ctor_get(v_toApplicative_530_, 1);
lean_inc(v_toPure_531_);
lean_dec_ref(v_toApplicative_530_);
v_a_532_ = lean_ctor_get(v_x_529_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v_x_529_);
if (v_isSharedCheck_540_ == 0)
{
v___x_534_ = v_x_529_;
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_a_532_);
lean_dec(v_x_529_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_a_532_);
v___x_537_ = v_reuseFailAlloc_539_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
lean_object* v___x_538_; 
v___x_538_ = lean_apply_2(v_toPure_531_, lean_box(0), v___x_537_);
return v___x_538_;
}
}
}
case 1:
{
lean_object* v_toApplicative_541_; lean_object* v_toBind_542_; lean_object* v_toPure_543_; lean_object* v_a_544_; lean_object* v___f_545_; lean_object* v___x_546_; size_t v_sz_547_; size_t v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v_toApplicative_541_ = lean_ctor_get(v_inst_527_, 0);
v_toBind_542_ = lean_ctor_get(v_inst_527_, 1);
lean_inc(v_toBind_542_);
v_toPure_543_ = lean_ctor_get(v_toApplicative_541_, 1);
v_a_544_ = lean_ctor_get(v_x_529_, 0);
lean_inc_ref(v_a_544_);
lean_dec_ref_known(v_x_529_, 1);
lean_inc(v_toPure_543_);
v___f_545_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_mapM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_545_, 0, v_toPure_543_);
lean_inc_ref(v_inst_527_);
v___x_546_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_mapM___redArg), 3, 2);
lean_closure_set(v___x_546_, 0, v_inst_527_);
lean_closure_set(v___x_546_, 1, v_f_528_);
v_sz_547_ = lean_array_size(v_a_544_);
v___x_548_ = ((size_t)0ULL);
v___x_549_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_527_, v___x_546_, v_sz_547_, v___x_548_, v_a_544_);
v___x_550_ = lean_apply_4(v_toBind_542_, lean_box(0), lean_box(0), v___x_549_, v___f_545_);
return v___x_550_;
}
case 2:
{
lean_object* v_toApplicative_551_; lean_object* v_toBind_552_; lean_object* v_toPure_553_; lean_object* v_a_554_; lean_object* v_a_555_; lean_object* v___f_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v_toApplicative_551_ = lean_ctor_get(v_inst_527_, 0);
v_toBind_552_ = lean_ctor_get(v_inst_527_, 1);
lean_inc_n(v_toBind_552_, 2);
v_toPure_553_ = lean_ctor_get(v_toApplicative_551_, 1);
lean_inc(v_toPure_553_);
v_a_554_ = lean_ctor_get(v_x_529_, 0);
lean_inc(v_a_554_);
v_a_555_ = lean_ctor_get(v_x_529_, 1);
lean_inc_ref(v_a_555_);
lean_dec_ref_known(v_x_529_, 2);
lean_inc(v_f_528_);
v___f_556_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_mapM___redArg___lam__2), 6, 5);
lean_closure_set(v___f_556_, 0, v_toPure_553_);
lean_closure_set(v___f_556_, 1, v_inst_527_);
lean_closure_set(v___f_556_, 2, v_f_528_);
lean_closure_set(v___f_556_, 3, v_a_555_);
lean_closure_set(v___f_556_, 4, v_toBind_552_);
v___x_557_ = lean_apply_1(v_f_528_, v_a_554_);
v___x_558_ = lean_apply_4(v_toBind_552_, lean_box(0), lean_box(0), v___x_557_, v___f_556_);
return v___x_558_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___redArg___lam__2(lean_object* v_toPure_559_, lean_object* v_inst_560_, lean_object* v_f_561_, lean_object* v_a_562_, lean_object* v_toBind_563_, lean_object* v_____do__lift_564_){
_start:
{
lean_object* v___f_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___f_565_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_mapM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_565_, 0, v_____do__lift_564_);
lean_closure_set(v___f_565_, 1, v_toPure_559_);
v___x_566_ = l_Lean_Widget_TaggedText_mapM___redArg(v_inst_560_, v_f_561_, v_a_562_);
v___x_567_ = lean_apply_4(v_toBind_563_, lean_box(0), lean_box(0), v___x_566_, v___f_565_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM(lean_object* v_m_568_, lean_object* v_00_u03b1_569_, lean_object* v_00_u03b2_570_, lean_object* v_inst_571_, lean_object* v_f_572_, lean_object* v_x_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Widget_TaggedText_mapM___redArg(v_inst_571_, v_f_572_, v_x_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg___lam__1(lean_object* v_inst_575_, lean_object* v_f_576_, lean_object* v_a_577_, lean_object* v_____r_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_Widget_TaggedText_forM___redArg(v_inst_575_, v_f_576_, v_a_577_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg(lean_object* v_inst_580_, lean_object* v_f_581_, lean_object* v_x_582_){
_start:
{
switch(lean_ptr_tag(v_x_582_))
{
case 0:
{
lean_object* v_toApplicative_583_; lean_object* v_toPure_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v_toApplicative_583_ = lean_ctor_get(v_inst_580_, 0);
lean_inc_ref(v_toApplicative_583_);
lean_dec_ref_known(v_x_582_, 1);
lean_dec(v_f_581_);
lean_dec_ref(v_inst_580_);
v_toPure_584_ = lean_ctor_get(v_toApplicative_583_, 1);
lean_inc(v_toPure_584_);
lean_dec_ref(v_toApplicative_583_);
v___x_585_ = lean_box(0);
v___x_586_ = lean_apply_2(v_toPure_584_, lean_box(0), v___x_585_);
return v___x_586_;
}
case 1:
{
lean_object* v_toApplicative_587_; lean_object* v_toPure_588_; lean_object* v_a_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v_toApplicative_587_ = lean_ctor_get(v_inst_580_, 0);
v_toPure_588_ = lean_ctor_get(v_toApplicative_587_, 1);
v_a_589_ = lean_ctor_get(v_x_582_, 0);
lean_inc_ref(v_a_589_);
lean_dec_ref_known(v_x_582_, 1);
v___x_590_ = lean_unsigned_to_nat(0u);
v___x_591_ = lean_array_get_size(v_a_589_);
v___x_592_ = lean_box(0);
v___x_593_ = lean_nat_dec_lt(v___x_590_, v___x_591_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; 
lean_inc(v_toPure_588_);
lean_dec_ref(v_a_589_);
lean_dec(v_f_581_);
lean_dec_ref(v_inst_580_);
v___x_594_ = lean_apply_2(v_toPure_588_, lean_box(0), v___x_592_);
return v___x_594_;
}
else
{
lean_object* v___f_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; 
lean_inc_ref(v_inst_580_);
v___f_595_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_forM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_595_, 0, v_inst_580_);
lean_closure_set(v___f_595_, 1, v_f_581_);
v___x_596_ = ((size_t)0ULL);
v___x_597_ = lean_usize_of_nat(v___x_591_);
v___x_598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_580_, v___f_595_, v_a_589_, v___x_596_, v___x_597_, v___x_592_);
return v___x_598_;
}
}
case 2:
{
lean_object* v_toBind_599_; lean_object* v_a_600_; lean_object* v_a_601_; lean_object* v___f_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v_toBind_599_ = lean_ctor_get(v_inst_580_, 1);
lean_inc(v_toBind_599_);
v_a_600_ = lean_ctor_get(v_x_582_, 0);
lean_inc(v_a_600_);
v_a_601_ = lean_ctor_get(v_x_582_, 1);
lean_inc_ref_n(v_a_601_, 2);
lean_dec_ref_known(v_x_582_, 2);
lean_inc(v_f_581_);
v___f_602_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_forM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_602_, 0, v_inst_580_);
lean_closure_set(v___f_602_, 1, v_f_581_);
lean_closure_set(v___f_602_, 2, v_a_601_);
v___x_603_ = lean_apply_2(v_f_581_, v_a_600_, v_a_601_);
v___x_604_ = lean_apply_4(v_toBind_599_, lean_box(0), lean_box(0), v___x_603_, v___f_602_);
return v___x_604_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM___redArg___lam__0(lean_object* v_inst_605_, lean_object* v_f_606_, lean_object* v_x_607_, lean_object* v___y_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_Widget_TaggedText_forM___redArg(v_inst_605_, v_f_606_, v___y_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_forM(lean_object* v_m_610_, lean_object* v_00_u03b1_611_, lean_object* v_inst_612_, lean_object* v_f_613_, lean_object* v_x_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = l_Lean_Widget_TaggedText_forM___redArg(v_inst_612_, v_f_613_, v_x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg(lean_object* v_f_616_, size_t v_sz_617_, size_t v_i_618_, lean_object* v_bs_619_){
_start:
{
uint8_t v___x_620_; 
v___x_620_ = lean_usize_dec_lt(v_i_618_, v_sz_617_);
if (v___x_620_ == 0)
{
lean_dec_ref(v_f_616_);
return v_bs_619_;
}
else
{
lean_object* v_v_621_; lean_object* v___x_622_; lean_object* v_bs_x27_623_; lean_object* v___x_624_; size_t v___x_625_; size_t v___x_626_; lean_object* v___x_627_; 
v_v_621_ = lean_array_uget(v_bs_619_, v_i_618_);
v___x_622_ = lean_unsigned_to_nat(0u);
v_bs_x27_623_ = lean_array_uset(v_bs_619_, v_i_618_, v___x_622_);
lean_inc_ref(v_f_616_);
v___x_624_ = l_Lean_Widget_TaggedText_rewrite___redArg(v_f_616_, v_v_621_);
v___x_625_ = ((size_t)1ULL);
v___x_626_ = lean_usize_add(v_i_618_, v___x_625_);
v___x_627_ = lean_array_uset(v_bs_x27_623_, v_i_618_, v___x_624_);
v_i_618_ = v___x_626_;
v_bs_619_ = v___x_627_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewrite___redArg(lean_object* v_f_629_, lean_object* v_x_630_){
_start:
{
switch(lean_ptr_tag(v_x_630_))
{
case 0:
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_638_; 
lean_dec_ref(v_f_629_);
v_a_631_ = lean_ctor_get(v_x_630_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v_x_630_);
if (v_isSharedCheck_638_ == 0)
{
v___x_633_ = v_x_630_;
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v_x_630_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_636_; 
if (v_isShared_634_ == 0)
{
v___x_636_ = v___x_633_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_a_631_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
case 1:
{
lean_object* v_a_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_649_; 
v_a_639_ = lean_ctor_get(v_x_630_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v_x_630_);
if (v_isSharedCheck_649_ == 0)
{
v___x_641_ = v_x_630_;
v_isShared_642_ = v_isSharedCheck_649_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_a_639_);
lean_dec(v_x_630_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_649_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
size_t v_sz_643_; size_t v___x_644_; lean_object* v___x_645_; lean_object* v___x_647_; 
v_sz_643_ = lean_array_size(v_a_639_);
v___x_644_ = ((size_t)0ULL);
v___x_645_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg(v_f_629_, v_sz_643_, v___x_644_, v_a_639_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 0, v___x_645_);
v___x_647_ = v___x_641_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
case 2:
{
lean_object* v_a_650_; lean_object* v_a_651_; lean_object* v___x_652_; 
v_a_650_ = lean_ctor_get(v_x_630_, 0);
lean_inc(v_a_650_);
v_a_651_ = lean_ctor_get(v_x_630_, 1);
lean_inc_ref(v_a_651_);
lean_dec_ref_known(v_x_630_, 2);
v___x_652_ = lean_apply_2(v_f_629_, v_a_650_, v_a_651_);
return v___x_652_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg___boxed(lean_object* v_f_653_, lean_object* v_sz_654_, lean_object* v_i_655_, lean_object* v_bs_656_){
_start:
{
size_t v_sz_boxed_657_; size_t v_i_boxed_658_; lean_object* v_res_659_; 
v_sz_boxed_657_ = lean_unbox_usize(v_sz_654_);
lean_dec(v_sz_654_);
v_i_boxed_658_ = lean_unbox_usize(v_i_655_);
lean_dec(v_i_655_);
v_res_659_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg(v_f_653_, v_sz_boxed_657_, v_i_boxed_658_, v_bs_656_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewrite(lean_object* v_00_u03b1_660_, lean_object* v_00_u03b2_661_, lean_object* v_f_662_, lean_object* v_x_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l_Lean_Widget_TaggedText_rewrite___redArg(v_f_662_, v_x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0(lean_object* v_00_u03b1_665_, lean_object* v_00_u03b2_666_, lean_object* v_f_667_, size_t v_sz_668_, size_t v_i_669_, lean_object* v_bs_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___redArg(v_f_667_, v_sz_668_, v_i_669_, v_bs_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0___boxed(lean_object* v_00_u03b1_672_, lean_object* v_00_u03b2_673_, lean_object* v_f_674_, lean_object* v_sz_675_, lean_object* v_i_676_, lean_object* v_bs_677_){
_start:
{
size_t v_sz_boxed_678_; size_t v_i_boxed_679_; lean_object* v_res_680_; 
v_sz_boxed_678_ = lean_unbox_usize(v_sz_675_);
lean_dec(v_sz_675_);
v_i_boxed_679_ = lean_unbox_usize(v_i_676_);
lean_dec(v_i_676_);
v_res_680_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewrite_spec__0(v_00_u03b1_672_, v_00_u03b2_673_, v_f_674_, v_sz_boxed_678_, v_i_boxed_679_, v_bs_677_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___redArg(lean_object* v_inst_681_, lean_object* v_f_682_, lean_object* v_x_683_){
_start:
{
switch(lean_ptr_tag(v_x_683_))
{
case 0:
{
lean_object* v_toApplicative_684_; lean_object* v_toPure_685_; lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_694_; 
v_toApplicative_684_ = lean_ctor_get(v_inst_681_, 0);
lean_inc_ref(v_toApplicative_684_);
lean_dec(v_f_682_);
lean_dec_ref(v_inst_681_);
v_toPure_685_ = lean_ctor_get(v_toApplicative_684_, 1);
lean_inc(v_toPure_685_);
lean_dec_ref(v_toApplicative_684_);
v_a_686_ = lean_ctor_get(v_x_683_, 0);
v_isSharedCheck_694_ = !lean_is_exclusive(v_x_683_);
if (v_isSharedCheck_694_ == 0)
{
v___x_688_ = v_x_683_;
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_dec(v_x_683_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_691_; 
if (v_isShared_689_ == 0)
{
v___x_691_ = v___x_688_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_a_686_);
v___x_691_ = v_reuseFailAlloc_693_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
lean_object* v___x_692_; 
v___x_692_ = lean_apply_2(v_toPure_685_, lean_box(0), v___x_691_);
return v___x_692_;
}
}
}
case 1:
{
lean_object* v_toApplicative_695_; lean_object* v_toBind_696_; lean_object* v_toPure_697_; lean_object* v_a_698_; lean_object* v___f_699_; lean_object* v___x_700_; size_t v_sz_701_; size_t v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v_toApplicative_695_ = lean_ctor_get(v_inst_681_, 0);
v_toBind_696_ = lean_ctor_get(v_inst_681_, 1);
lean_inc(v_toBind_696_);
v_toPure_697_ = lean_ctor_get(v_toApplicative_695_, 1);
v_a_698_ = lean_ctor_get(v_x_683_, 0);
lean_inc_ref(v_a_698_);
lean_dec_ref_known(v_x_683_, 1);
lean_inc(v_toPure_697_);
v___f_699_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_mapM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_699_, 0, v_toPure_697_);
lean_inc_ref(v_inst_681_);
v___x_700_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_rewriteM___redArg), 3, 2);
lean_closure_set(v___x_700_, 0, v_inst_681_);
lean_closure_set(v___x_700_, 1, v_f_682_);
v_sz_701_ = lean_array_size(v_a_698_);
v___x_702_ = ((size_t)0ULL);
v___x_703_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_681_, v___x_700_, v_sz_701_, v___x_702_, v_a_698_);
v___x_704_ = lean_apply_4(v_toBind_696_, lean_box(0), lean_box(0), v___x_703_, v___f_699_);
return v___x_704_;
}
case 2:
{
lean_object* v_a_705_; lean_object* v_a_706_; lean_object* v___x_707_; 
lean_dec_ref(v_inst_681_);
v_a_705_ = lean_ctor_get(v_x_683_, 0);
lean_inc(v_a_705_);
v_a_706_ = lean_ctor_get(v_x_683_, 1);
lean_inc_ref(v_a_706_);
lean_dec_ref_known(v_x_683_, 2);
v___x_707_ = lean_apply_2(v_f_682_, v_a_705_, v_a_706_);
return v___x_707_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM(lean_object* v_m_708_, lean_object* v_00_u03b1_709_, lean_object* v_00_u03b2_710_, lean_object* v_inst_711_, lean_object* v_f_712_, lean_object* v_x_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_Widget_TaggedText_rewriteM___redArg(v_inst_711_, v_f_712_, v_x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__0(lean_object* v_inst_715_, lean_object* v___x_716_, lean_object* v___x_717_, lean_object* v_a_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_rpcEncode_720_; lean_object* v___x_232__overap_721_; lean_object* v___x_722_; lean_object* v_fst_723_; lean_object* v_snd_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_732_; 
v_rpcEncode_720_ = lean_ctor_get(v_inst_715_, 0);
lean_inc_ref(v_rpcEncode_720_);
lean_dec_ref(v_inst_715_);
v___x_232__overap_721_ = l_Lean_Widget_TaggedText_mapM___redArg(v___x_716_, v_rpcEncode_720_, v_a_718_);
v___x_722_ = lean_apply_1(v___x_232__overap_721_, v___y_719_);
v_fst_723_ = lean_ctor_get(v___x_722_, 0);
v_snd_724_ = lean_ctor_get(v___x_722_, 1);
v_isSharedCheck_732_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_732_ == 0)
{
v___x_726_ = v___x_722_;
v_isShared_727_ = v_isSharedCheck_732_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_snd_724_);
lean_inc(v_fst_723_);
lean_dec(v___x_722_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_732_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v___x_730_; 
v___x_728_ = l_Lean_Widget_instToJsonTaggedText_toJson___redArg(v___x_717_, v_fst_723_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_728_);
v___x_730_ = v___x_726_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_728_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_snd_724_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1(lean_object* v___f_733_, lean_object* v_inst_734_, lean_object* v___x_735_, lean_object* v_a_736_, lean_object* v___y_737_){
_start:
{
lean_object* v___y_738_; uint8_t v___y_739_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg(v___f_733_, v_a_736_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
uint8_t v_tag_740_; 
lean_dec_ref(v___x_735_);
lean_dec_ref(v_inst_734_);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___y_738_, v_tag_740_};
return _res;
}
else
{
lean_object* v_rpcDecode_741_; lean_object* v___x_245__overap_742_; lean_object* v___x_743_; 
v_rpcDecode_741_ = lean_ctor_get(v_inst_734_, 1);
lean_inc_ref(v_rpcDecode_741_);
lean_dec_ref(v_inst_734_);
v___x_245__overap_742_ = l_Lean_Widget_TaggedText_mapM___redArg(v___x_735_, v_rpcDecode_741_, v___y_738_);
lean_inc_ref(v___y_737_);
v___x_743_ = lean_apply_1(v___x_245__overap_742_, v___y_737_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_743_);
lean_dec_ref(v___x_743_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1___boxed(lean_object* v___f_744_, lean_object* v_inst_745_, lean_object* v___x_746_, lean_object* v_a_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1(v___f_744_, v_inst_745_, v___x_746_, v_a_747_, v___y_748_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec_ref(v___y_748_);
return v_res_749_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = ((lean_object*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__9));
v___x_797_ = l_ReaderT_instMonad___redArg(v___x_796_);
return v___x_797_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22(void){
_start:
{
lean_object* v___x_798_; lean_object* v___f_799_; 
v___x_798_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___f_799_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_799_, 0, v___x_798_);
return v___f_799_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23(void){
_start:
{
lean_object* v___x_800_; lean_object* v___f_801_; 
v___x_800_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___f_801_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_801_, 0, v___x_800_);
return v___f_801_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24(void){
_start:
{
lean_object* v___x_802_; lean_object* v___f_803_; 
v___x_802_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___f_803_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_803_, 0, v___x_802_);
return v___f_803_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25(void){
_start:
{
lean_object* v___x_804_; lean_object* v___f_805_; 
v___x_804_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___f_805_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_805_, 0, v___x_804_);
return v___f_805_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26(void){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___x_807_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_807_, 0, lean_box(0));
lean_closure_set(v___x_807_, 1, lean_box(0));
lean_closure_set(v___x_807_, 2, v___x_806_);
return v___x_807_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27(void){
_start:
{
lean_object* v___f_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___f_808_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__22);
v___x_809_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__26);
v___x_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
lean_ctor_set(v___x_810_, 1, v___f_808_);
return v___x_810_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28(void){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___x_812_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_812_, 0, lean_box(0));
lean_closure_set(v___x_812_, 1, lean_box(0));
lean_closure_set(v___x_812_, 2, v___x_811_);
return v___x_812_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29(void){
_start:
{
lean_object* v___f_813_; lean_object* v___f_814_; lean_object* v___f_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___f_813_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__25);
v___f_814_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__24);
v___f_815_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__23);
v___x_816_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__28);
v___x_817_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__27);
v___x_818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v___x_816_);
lean_ctor_set(v___x_818_, 2, v___f_815_);
lean_ctor_set(v___x_818_, 3, v___f_814_);
lean_ctor_set(v___x_818_, 4, v___f_813_);
return v___x_818_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30(void){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__21);
v___x_820_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_820_, 0, lean_box(0));
lean_closure_set(v___x_820_, 1, lean_box(0));
lean_closure_set(v___x_820_, 2, v___x_819_);
return v___x_820_;
}
}
static lean_object* _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_821_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__30);
v___x_822_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__29);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v___x_821_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable___redArg(lean_object* v_inst_825_){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___f_828_; lean_object* v___x_829_; lean_object* v___f_830_; lean_object* v___f_831_; lean_object* v___x_832_; 
v___x_826_ = ((lean_object*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__19));
v___x_827_ = ((lean_object*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__20));
lean_inc_ref(v_inst_825_);
v___f_828_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__0), 5, 3);
lean_closure_set(v___f_828_, 0, v_inst_825_);
lean_closure_set(v___f_828_, 1, v___x_826_);
lean_closure_set(v___f_828_, 2, v___x_827_);
v___x_829_ = lean_obj_once(&l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31, &l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31_once, _init_l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__31);
v___f_830_ = ((lean_object*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__32));
v___f_831_ = lean_alloc_closure((void*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_831_, 0, v___f_830_);
lean_closure_set(v___f_831_, 1, v_inst_825_);
lean_closure_set(v___f_831_, 2, v___x_829_);
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v___f_828_);
lean_ctor_set(v___x_832_, 1, v___f_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_instRpcEncodable(lean_object* v_00_u03b1_833_, lean_object* v_inst_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_Widget_TaggedText_instRpcEncodable___redArg(v_inst_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__0(lean_object* v_s_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_out_846_; lean_object* v_tagStack_847_; lean_object* v_column_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_860_; 
v_out_846_ = lean_ctor_get(v___y_845_, 0);
v_tagStack_847_ = lean_ctor_get(v___y_845_, 1);
v_column_848_ = lean_ctor_get(v___y_845_, 2);
v_isSharedCheck_860_ = !lean_is_exclusive(v___y_845_);
if (v_isSharedCheck_860_ == 0)
{
v___x_850_ = v___y_845_;
v_isShared_851_ = v_isSharedCheck_860_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_column_848_);
lean_inc(v_tagStack_847_);
lean_inc(v_out_846_);
lean_dec(v___y_845_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_860_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_857_; 
v___x_852_ = lean_box(0);
lean_inc_ref(v_s_844_);
v___x_853_ = l_Lean_Widget_TaggedText_appendText___redArg(v_s_844_, v_out_846_);
v___x_854_ = lean_string_length(v_s_844_);
lean_dec_ref(v_s_844_);
v___x_855_ = lean_nat_add(v_column_848_, v___x_854_);
lean_dec(v_column_848_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 2, v___x_855_);
lean_ctor_set(v___x_850_, 0, v___x_853_);
v___x_857_ = v___x_850_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_859_, 1, v_tagStack_847_);
lean_ctor_set(v_reuseFailAlloc_859_, 2, v___x_855_);
v___x_857_ = v_reuseFailAlloc_859_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_858_; 
v___x_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_858_, 0, v___x_852_);
lean_ctor_set(v___x_858_, 1, v___x_857_);
return v___x_858_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1(uint32_t v___x_861_, lean_object* v_s_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = lean_string_push(v_s_862_, v___x_861_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1___boxed(lean_object* v___x_864_, lean_object* v_s_865_){
_start:
{
uint32_t v___x_464__boxed_866_; lean_object* v_res_867_; 
v___x_464__boxed_866_ = lean_unbox_uint32(v___x_864_);
lean_dec(v___x_864_);
v_res_867_ = l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1(v___x_464__boxed_866_, v_s_865_);
return v_res_867_;
}
}
static lean_object* _init_l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_869_; lean_object* v___x_870_; 
v___x_869_ = 32;
v___x_870_ = lean_box_uint32(v___x_869_);
return v___x_870_;
}
}
static lean_object* _init_l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1(void){
_start:
{
lean_object* v___x_871_; lean_object* v___f_872_; 
v___x_871_ = l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1;
v___f_872_ = lean_alloc_closure((void*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__1___boxed), 2, 1);
lean_closure_set(v___f_872_, 0, v___x_871_);
return v___f_872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2(lean_object* v_indent_873_, lean_object* v___y_874_){
_start:
{
lean_object* v_out_875_; lean_object* v_tagStack_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_889_; 
v_out_875_ = lean_ctor_get(v___y_874_, 0);
v_tagStack_876_ = lean_ctor_get(v___y_874_, 1);
v_isSharedCheck_889_ = !lean_is_exclusive(v___y_874_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v___y_874_, 2);
lean_dec(v_unused_890_);
v___x_878_ = v___y_874_;
v_isShared_879_ = v_isSharedCheck_889_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_tagStack_876_);
lean_inc(v_out_875_);
lean_dec(v___y_874_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_889_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___f_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_886_; 
v___x_880_ = lean_box(0);
v___x_881_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
v___f_882_ = lean_obj_once(&l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1, &l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1_once, _init_l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1);
lean_inc(v_indent_873_);
v___x_883_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_882_, v_indent_873_, v___x_881_);
v___x_884_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_883_, v_out_875_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 2, v_indent_873_);
lean_ctor_set(v___x_878_, 0, v___x_884_);
v___x_886_ = v___x_878_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_884_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v_tagStack_876_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_indent_873_);
v___x_886_ = v_reuseFailAlloc_888_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
lean_object* v___x_887_; 
v___x_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_880_);
lean_ctor_set(v___x_887_, 1, v___x_886_);
return v___x_887_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3(lean_object* v_____do__lift_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_column_893_; lean_object* v___x_894_; 
v_column_893_ = lean_ctor_get(v_____do__lift_891_, 2);
lean_inc(v_column_893_);
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_column_893_);
lean_ctor_set(v___x_894_, 1, v___y_892_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3___boxed(lean_object* v_____do__lift_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__3(v_____do__lift_895_, v___y_896_);
lean_dec_ref(v_____do__lift_895_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__4(lean_object* v_n_898_, lean_object* v___y_899_){
_start:
{
lean_object* v_out_900_; lean_object* v_tagStack_901_; lean_object* v_column_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_915_; 
v_out_900_ = lean_ctor_get(v___y_899_, 0);
v_tagStack_901_ = lean_ctor_get(v___y_899_, 1);
v_column_902_ = lean_ctor_get(v___y_899_, 2);
v_isSharedCheck_915_ = !lean_is_exclusive(v___y_899_);
if (v_isSharedCheck_915_ == 0)
{
v___x_904_ = v___y_899_;
v_isShared_905_ = v_isSharedCheck_915_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_column_902_);
lean_inc(v_tagStack_901_);
lean_inc(v_out_900_);
lean_dec(v___y_899_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_915_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_912_; 
v___x_906_ = lean_box(0);
v___x_907_ = ((lean_object*)(l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0));
lean_inc(v_column_902_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v_column_902_);
lean_ctor_set(v___x_908_, 1, v_out_900_);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v_n_898_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v_tagStack_901_);
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 1, v___x_910_);
lean_ctor_set(v___x_904_, 0, v___x_907_);
v___x_912_ = v___x_904_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___x_907_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v___x_910_);
lean_ctor_set(v_reuseFailAlloc_914_, 2, v_column_902_);
v___x_912_ = v_reuseFailAlloc_914_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_913_; 
v___x_913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_906_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
return v___x_913_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__5(lean_object* v_acc_916_, lean_object* v_x_917_){
_start:
{
lean_object* v_snd_918_; lean_object* v_fst_919_; lean_object* v_fst_920_; lean_object* v_snd_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_929_; 
v_snd_918_ = lean_ctor_get(v_x_917_, 1);
lean_inc(v_snd_918_);
v_fst_919_ = lean_ctor_get(v_x_917_, 0);
lean_inc(v_fst_919_);
lean_dec_ref(v_x_917_);
v_fst_920_ = lean_ctor_get(v_snd_918_, 0);
v_snd_921_ = lean_ctor_get(v_snd_918_, 1);
v_isSharedCheck_929_ = !lean_is_exclusive(v_snd_918_);
if (v_isSharedCheck_929_ == 0)
{
v___x_923_ = v_snd_918_;
v_isShared_924_ = v_isSharedCheck_929_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_snd_921_);
lean_inc(v_fst_920_);
lean_dec(v_snd_918_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_929_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_926_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v_fst_920_);
lean_ctor_set(v___x_923_, 0, v_fst_919_);
v___x_926_ = v___x_923_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_fst_919_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_fst_920_);
v___x_926_ = v_reuseFailAlloc_928_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
lean_object* v___x_927_; 
v___x_927_ = l_Lean_Widget_TaggedText_appendTag___redArg(v_snd_921_, v___x_926_, v_acc_916_);
return v___x_927_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6(lean_object* v___f_932_, lean_object* v_n_933_, lean_object* v___y_934_){
_start:
{
lean_object* v_out_935_; lean_object* v_tagStack_936_; lean_object* v_column_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_950_; 
v_out_935_ = lean_ctor_get(v___y_934_, 0);
v_tagStack_936_ = lean_ctor_get(v___y_934_, 1);
v_column_937_ = lean_ctor_get(v___y_934_, 2);
v_isSharedCheck_950_ = !lean_is_exclusive(v___y_934_);
if (v_isSharedCheck_950_ == 0)
{
v___x_939_ = v___y_934_;
v_isShared_940_ = v_isSharedCheck_950_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_column_937_);
lean_inc(v_tagStack_936_);
lean_inc(v_out_935_);
lean_dec(v___y_934_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_950_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v_out_x27_945_; lean_object* v___x_947_; 
v___x_941_ = lean_box(0);
v___x_942_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_n_933_);
lean_inc(v_tagStack_936_);
v___x_943_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_936_, v_tagStack_936_, v_n_933_, v___x_942_);
v___x_944_ = l_List_drop___redArg(v_n_933_, v_tagStack_936_);
lean_dec(v_tagStack_936_);
v_out_x27_945_ = l_List_foldl___redArg(v___f_932_, v_out_935_, v___x_943_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v___x_944_);
lean_ctor_set(v___x_939_, 0, v_out_x27_945_);
v___x_947_ = v___x_939_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_out_x27_945_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_949_, 2, v_column_937_);
v___x_947_ = v_reuseFailAlloc_949_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
lean_object* v___x_948_; 
v___x_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_941_);
lean_ctor_set(v___x_948_, 1, v___x_947_);
return v___x_948_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(lean_object* v_fla_971_, uint8_t v_flb_972_, lean_object* v_tail_973_, lean_object* v_is_x27_974_){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_975_, 0, v_fla_971_);
lean_ctor_set(v___x_975_, 1, v_is_x27_974_);
lean_ctor_set_uint8(v___x_975_, sizeof(void*)*2, v_flb_972_);
v___x_976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v_tail_973_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0___boxed(lean_object* v_fla_977_, lean_object* v_flb_978_, lean_object* v_tail_979_, lean_object* v_is_x27_980_){
_start:
{
uint8_t v_flb_2965__boxed_981_; lean_object* v_res_982_; 
v_flb_2965__boxed_981_ = lean_unbox(v_flb_978_);
v_res_982_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_977_, v_flb_2965__boxed_981_, v_tail_979_, v_is_x27_980_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(uint8_t v_flb_983_, lean_object* v_items_984_, lean_object* v_gs_985_, lean_object* v_w_986_, lean_object* v___y_987_){
_start:
{
uint8_t v___y_989_; lean_object* v_column_994_; uint8_t v___x_995_; uint8_t v___x_996_; lean_object* v___x_997_; lean_object* v_g_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v_r_1002_; uint8_t v_foundLine_1003_; uint8_t v_foundFlattenedHardLine_1004_; lean_object* v_space_1005_; lean_object* v___y_1007_; uint8_t v___x_1011_; 
v_column_994_ = lean_ctor_get(v___y_987_, 2);
v___x_995_ = 0;
v___x_996_ = l_Std_Format_instBEqFlattenBehavior_beq(v_flb_983_, v___x_995_);
v___x_997_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_997_, 0, v___x_996_);
lean_inc(v_items_984_);
v_g_998_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_g_998_, 0, v___x_997_);
lean_ctor_set(v_g_998_, 1, v_items_984_);
lean_ctor_set_uint8(v_g_998_, sizeof(void*)*2, v_flb_983_);
v___x_999_ = lean_box(0);
v___x_1000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1000_, 0, v_g_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_nat_sub(v_w_986_, v_column_994_);
lean_inc(v___x_1001_);
lean_inc(v_column_994_);
v_r_1002_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v___x_1000_, v_column_994_, v___x_1001_);
v_foundLine_1003_ = lean_ctor_get_uint8(v_r_1002_, sizeof(void*)*1);
v_foundFlattenedHardLine_1004_ = lean_ctor_get_uint8(v_r_1002_, sizeof(void*)*1 + 1);
v_space_1005_ = lean_ctor_get(v_r_1002_, 0);
v___x_1011_ = lean_nat_dec_lt(v___x_1001_, v_space_1005_);
if (v___x_1011_ == 0)
{
if (v_foundLine_1003_ == 0)
{
lean_object* v___x_1012_; lean_object* v_r_u2082_1013_; uint8_t v_foundLine_1014_; uint8_t v_foundFlattenedHardLine_1015_; lean_object* v_space_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1024_; 
lean_inc(v_space_1005_);
lean_dec_ref(v_r_1002_);
v___x_1012_ = lean_nat_sub(v___x_1001_, v_space_1005_);
lean_inc(v_column_994_);
lean_inc(v_gs_985_);
v_r_u2082_1013_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v_gs_985_, v_column_994_, v___x_1012_);
v_foundLine_1014_ = lean_ctor_get_uint8(v_r_u2082_1013_, sizeof(void*)*1);
v_foundFlattenedHardLine_1015_ = lean_ctor_get_uint8(v_r_u2082_1013_, sizeof(void*)*1 + 1);
v_space_1016_ = lean_ctor_get(v_r_u2082_1013_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_r_u2082_1013_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1018_ = v_r_u2082_1013_;
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_space_1016_);
lean_dec(v_r_u2082_1013_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1020_; lean_object* v___x_1022_; 
v___x_1020_ = lean_nat_add(v_space_1005_, v_space_1016_);
lean_dec(v_space_1016_);
lean_dec(v_space_1005_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 0, v___x_1020_);
v___x_1022_ = v___x_1018_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
lean_ctor_set_uint8(v_reuseFailAlloc_1023_, sizeof(void*)*1, v_foundLine_1014_);
lean_ctor_set_uint8(v_reuseFailAlloc_1023_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_1015_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
v___y_1007_ = v___x_1022_;
goto v___jp_1006_;
}
}
}
else
{
v___y_1007_ = v_r_1002_;
goto v___jp_1006_;
}
}
else
{
v___y_1007_ = v_r_1002_;
goto v___jp_1006_;
}
v___jp_988_:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_990_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_990_, 0, v___y_989_);
v___x_991_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v_items_984_);
lean_ctor_set_uint8(v___x_991_, sizeof(void*)*2, v_flb_983_);
v___x_992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v_gs_985_);
v___x_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v___y_987_);
return v___x_993_;
}
v___jp_1006_:
{
if (v_foundFlattenedHardLine_1004_ == 0)
{
lean_object* v_space_1008_; uint8_t v___x_1009_; 
v_space_1008_ = lean_ctor_get(v___y_1007_, 0);
lean_inc(v_space_1008_);
lean_dec_ref(v___y_1007_);
v___x_1009_ = lean_nat_dec_le(v_space_1008_, v___x_1001_);
lean_dec(v___x_1001_);
lean_dec(v_space_1008_);
v___y_989_ = v___x_1009_;
goto v___jp_988_;
}
else
{
uint8_t v___x_1010_; 
lean_dec_ref(v___y_1007_);
lean_dec(v___x_1001_);
v___x_1010_ = 0;
v___y_989_ = v___x_1010_;
goto v___jp_988_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4___boxed(lean_object* v_flb_1025_, lean_object* v_items_1026_, lean_object* v_gs_1027_, lean_object* v_w_1028_, lean_object* v___y_1029_){
_start:
{
uint8_t v_flb_boxed_1030_; lean_object* v_res_1031_; 
v_flb_boxed_1030_ = lean_unbox(v_flb_1025_);
v_res_1031_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_flb_boxed_1030_, v_items_1026_, v_gs_1027_, v_w_1028_, v___y_1029_);
lean_dec(v_w_1028_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(lean_object* v_x_1032_, lean_object* v_x_1033_){
_start:
{
lean_object* v_zero_1034_; uint8_t v_isZero_1035_; 
v_zero_1034_ = lean_unsigned_to_nat(0u);
v_isZero_1035_ = lean_nat_dec_eq(v_x_1032_, v_zero_1034_);
if (v_isZero_1035_ == 1)
{
lean_dec(v_x_1032_);
return v_x_1033_;
}
else
{
uint32_t v___x_1036_; lean_object* v_one_1037_; lean_object* v_n_1038_; lean_object* v___x_1039_; 
v___x_1036_ = 32;
v_one_1037_ = lean_unsigned_to_nat(1u);
v_n_1038_ = lean_nat_sub(v_x_1032_, v_one_1037_);
lean_dec(v_x_1032_);
v___x_1039_ = lean_string_push(v_x_1033_, v___x_1036_);
v_x_1032_ = v_n_1038_;
v_x_1033_ = v___x_1039_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(lean_object* v_x_1041_, lean_object* v_x_1042_){
_start:
{
if (!lean_is_scalar(v_x_1042_))
{
lean_object* v_head_1043_; lean_object* v_snd_1044_; lean_object* v_tail_1045_; lean_object* v_fst_1046_; lean_object* v_fst_1047_; lean_object* v_snd_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1057_; 
v_head_1043_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_head_1043_);
v_snd_1044_ = lean_ctor_get(v_head_1043_, 1);
lean_inc(v_snd_1044_);
v_tail_1045_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_tail_1045_);
lean_dec_ref_known(v_x_1042_, 2);
v_fst_1046_ = lean_ctor_get(v_head_1043_, 0);
lean_inc(v_fst_1046_);
lean_dec(v_head_1043_);
v_fst_1047_ = lean_ctor_get(v_snd_1044_, 0);
v_snd_1048_ = lean_ctor_get(v_snd_1044_, 1);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_snd_1044_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1050_ = v_snd_1044_;
v_isShared_1051_ = v_isSharedCheck_1057_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_snd_1048_);
lean_inc(v_fst_1047_);
lean_dec(v_snd_1044_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1057_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1053_; 
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v_fst_1047_);
lean_ctor_set(v___x_1050_, 0, v_fst_1046_);
v___x_1053_ = v___x_1050_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_fst_1046_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_fst_1047_);
v___x_1053_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1054_; 
v___x_1054_ = l_Lean_Widget_TaggedText_appendTag___redArg(v_snd_1048_, v___x_1053_, v_x_1041_);
v_x_1041_ = v___x_1054_;
v_x_1042_ = v_tail_1045_;
goto _start;
}
}
}
else
{
return v_x_1041_;
}
}
}
static lean_object* _init_l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = lean_box(0);
v___x_1059_ = ((lean_object*)(l_Lean_Widget_TaggedText_instRpcEncodable___redArg___closed__19));
v___x_1060_ = l_instInhabitedOfMonad___redArg(v___x_1059_, v___x_1058_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5(lean_object* v_msg_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_2882__overap_1064_; lean_object* v___x_1065_; 
v___x_1063_ = lean_obj_once(&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0, &l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0_once, _init_l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5___closed__0);
v___x_2882__overap_1064_ = lean_panic_fn_borrowed(v___x_1063_, v_msg_1061_);
v___x_1065_ = lean_apply_1(v___x_2882__overap_1064_, v___y_1062_);
return v___x_1065_;
}
}
static lean_object* _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1067_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0));
v___x_1068_ = lean_string_length(v___x_1067_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1(lean_object* v_w_1070_, lean_object* v_x_1071_, lean_object* v___y_1072_){
_start:
{
if (!lean_is_scalar(v_x_1071_))
{
lean_object* v_head_1075_; lean_object* v_items_1076_; 
v_head_1075_ = lean_ctor_get(v_x_1071_, 0);
v_items_1076_ = lean_ctor_get(v_head_1075_, 1);
lean_inc(v_items_1076_);
if (!lean_is_scalar(v_items_1076_))
{
lean_object* v_head_1079_; lean_object* v_tail_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1429_; 
lean_inc(v_head_1075_);
v_head_1079_ = lean_ctor_get(v_items_1076_, 0);
lean_inc(v_head_1079_);
v_tail_1080_ = lean_ctor_get(v_x_1071_, 1);
v_isSharedCheck_1429_ = !lean_is_exclusive(v_x_1071_);
if (v_isSharedCheck_1429_ == 0)
{
lean_object* v_unused_1430_; 
v_unused_1430_ = lean_ctor_get(v_x_1071_, 0);
lean_dec(v_unused_1430_);
v___x_1082_ = v_x_1071_;
v_isShared_1083_ = v_isSharedCheck_1429_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_tail_1080_);
lean_dec(v_x_1071_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1429_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v_fla_1084_; uint8_t v_flb_1085_; lean_object* v_tail_1086_; lean_object* v___x_1088_; uint8_t v_isShared_1089_; uint8_t v_isSharedCheck_1427_; 
v_fla_1084_ = lean_ctor_get(v_head_1075_, 0);
lean_inc(v_fla_1084_);
v_flb_1085_ = lean_ctor_get_uint8(v_head_1075_, sizeof(void*)*2);
lean_dec(v_head_1075_);
v_tail_1086_ = lean_ctor_get(v_items_1076_, 1);
v_isSharedCheck_1427_ = !lean_is_exclusive(v_items_1076_);
if (v_isSharedCheck_1427_ == 0)
{
lean_object* v_unused_1428_; 
v_unused_1428_ = lean_ctor_get(v_items_1076_, 0);
lean_dec(v_unused_1428_);
v___x_1088_ = v_items_1076_;
v_isShared_1089_ = v_isSharedCheck_1427_;
goto v_resetjp_1087_;
}
else
{
lean_inc(v_tail_1086_);
lean_dec(v_items_1076_);
v___x_1088_ = lean_box(0);
v_isShared_1089_ = v_isSharedCheck_1427_;
goto v_resetjp_1087_;
}
v_resetjp_1087_:
{
lean_object* v_f_1090_; lean_object* v_indent_1091_; lean_object* v_activeTags_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1426_; 
v_f_1090_ = lean_ctor_get(v_head_1079_, 0);
v_indent_1091_ = lean_ctor_get(v_head_1079_, 1);
v_activeTags_1092_ = lean_ctor_get(v_head_1079_, 2);
v_isSharedCheck_1426_ = !lean_is_exclusive(v_head_1079_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1094_ = v_head_1079_;
v_isShared_1095_ = v_isSharedCheck_1426_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_activeTags_1092_);
lean_inc(v_indent_1091_);
lean_inc(v_f_1090_);
lean_dec(v_head_1079_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1426_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
switch(lean_obj_tag(v_f_1090_))
{
case 0:
{
lean_object* v_out_1136_; lean_object* v_tagStack_1137_; lean_object* v_column_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1151_; 
lean_del_object(v___x_1094_);
lean_dec(v_indent_1091_);
lean_del_object(v___x_1088_);
lean_del_object(v___x_1082_);
v_out_1136_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1137_ = lean_ctor_get(v___y_1072_, 1);
v_column_1138_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1140_ = v___y_1072_;
v_isShared_1141_ = v_isSharedCheck_1151_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_column_1138_);
lean_inc(v_tagStack_1137_);
lean_inc(v_out_1136_);
lean_dec(v___y_1072_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1151_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v_out_x27_1145_; lean_object* v___x_1147_; 
v___x_1142_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1137_);
v___x_1143_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1137_, v_tagStack_1137_, v_activeTags_1092_, v___x_1142_);
v___x_1144_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1137_);
lean_dec(v_tagStack_1137_);
v_out_x27_1145_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v_out_1136_, v___x_1143_);
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 1, v___x_1144_);
lean_ctor_set(v___x_1140_, 0, v_out_x27_1145_);
v___x_1147_ = v___x_1140_;
goto v_reusejp_1146_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_out_x27_1145_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v___x_1144_);
lean_ctor_set(v_reuseFailAlloc_1150_, 2, v_column_1138_);
v___x_1147_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1146_;
}
v_reusejp_1146_:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1148_;
v___y_1072_ = v___x_1147_;
goto _start;
}
}
}
case 1:
{
lean_del_object(v___x_1094_);
lean_del_object(v___x_1088_);
lean_del_object(v___x_1082_);
if (v_flb_1085_ == 0)
{
uint8_t v___x_1152_; 
v___x_1152_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1084_);
if (v___x_1152_ == 0)
{
lean_object* v_out_1153_; lean_object* v_tagStack_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1171_; 
v_out_1153_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1154_ = lean_ctor_get(v___y_1072_, 1);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1171_ == 0)
{
lean_object* v_unused_1172_; 
v_unused_1172_ = lean_ctor_get(v___y_1072_, 2);
lean_dec(v_unused_1172_);
v___x_1156_ = v___y_1072_;
v_isShared_1157_ = v_isSharedCheck_1171_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_tagStack_1154_);
lean_inc(v_out_1153_);
lean_dec(v___y_1072_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1171_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v_out_x27_1165_; lean_object* v___x_1167_; 
v___x_1158_ = l_Int_toNat(v_indent_1091_);
lean_dec(v_indent_1091_);
v___x_1159_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
lean_inc(v___x_1158_);
v___x_1160_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(v___x_1158_, v___x_1159_);
v___x_1161_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1160_, v_out_1153_);
v___x_1162_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1154_);
v___x_1163_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1154_, v_tagStack_1154_, v_activeTags_1092_, v___x_1162_);
v___x_1164_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1154_);
lean_dec(v_tagStack_1154_);
v_out_x27_1165_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1161_, v___x_1163_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 2, v___x_1158_);
lean_ctor_set(v___x_1156_, 1, v___x_1164_);
lean_ctor_set(v___x_1156_, 0, v_out_x27_1165_);
v___x_1167_ = v___x_1156_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_out_x27_1165_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1170_, 2, v___x_1158_);
v___x_1167_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1168_; 
v___x_1168_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1168_;
v___y_1072_ = v___x_1167_;
goto _start;
}
}
}
else
{
lean_object* v_out_1173_; lean_object* v_tagStack_1174_; lean_object* v_column_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1192_; 
lean_dec(v_indent_1091_);
v_out_1173_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1174_ = lean_ctor_get(v___y_1072_, 1);
v_column_1175_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1177_ = v___y_1072_;
v_isShared_1178_ = v_isSharedCheck_1192_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_column_1175_);
lean_inc(v_tagStack_1174_);
lean_inc(v_out_1173_);
lean_dec(v___y_1072_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1192_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v_out_x27_1186_; lean_object* v___x_1188_; 
v___x_1179_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0));
v___x_1180_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1179_, v_out_1173_);
v___x_1181_ = lean_unsigned_to_nat(1u);
v___x_1182_ = lean_nat_add(v_column_1175_, v___x_1181_);
lean_dec(v_column_1175_);
v___x_1183_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1174_);
v___x_1184_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1174_, v_tagStack_1174_, v_activeTags_1092_, v___x_1183_);
v___x_1185_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1174_);
lean_dec(v_tagStack_1174_);
v_out_x27_1186_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1180_, v___x_1184_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 2, v___x_1182_);
lean_ctor_set(v___x_1177_, 1, v___x_1185_);
lean_ctor_set(v___x_1177_, 0, v_out_x27_1186_);
v___x_1188_ = v___x_1177_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_out_x27_1186_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v___x_1182_);
v___x_1188_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
lean_object* v___x_1189_; 
v___x_1189_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1189_;
v___y_1072_ = v___x_1188_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = l_Int_toNat(v_indent_1091_);
lean_dec(v_indent_1091_);
v___x_1194_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1084_);
lean_dec(v_fla_1084_);
if (v___x_1194_ == 0)
{
lean_object* v_out_1195_; lean_object* v_tagStack_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1214_; 
v_out_1195_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1196_ = lean_ctor_get(v___y_1072_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1214_ == 0)
{
lean_object* v_unused_1215_; 
v_unused_1215_ = lean_ctor_get(v___y_1072_, 2);
lean_dec(v_unused_1215_);
v___x_1198_ = v___y_1072_;
v_isShared_1199_ = v_isSharedCheck_1214_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_tagStack_1196_);
lean_inc(v_out_1195_);
lean_dec(v___y_1072_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1214_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_out_x27_1206_; lean_object* v___x_1208_; 
v___x_1200_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
lean_inc(v___x_1193_);
v___x_1201_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(v___x_1193_, v___x_1200_);
v___x_1202_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1201_, v_out_1195_);
v___x_1203_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1196_);
v___x_1204_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1196_, v_tagStack_1196_, v_activeTags_1092_, v___x_1203_);
v___x_1205_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1196_);
lean_dec(v_tagStack_1196_);
v_out_x27_1206_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1202_, v___x_1204_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 2, v___x_1193_);
lean_ctor_set(v___x_1198_, 1, v___x_1205_);
lean_ctor_set(v___x_1198_, 0, v_out_x27_1206_);
v___x_1208_ = v___x_1198_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_out_x27_1206_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1213_, 2, v___x_1193_);
v___x_1208_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1209_; lean_object* v_fst_1210_; lean_object* v_snd_1211_; 
v___x_1209_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_flb_1085_, v_tail_1086_, v_tail_1080_, v_w_1070_, v___x_1208_);
v_fst_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_fst_1210_);
v_snd_1211_ = lean_ctor_get(v___x_1209_, 1);
lean_inc(v_snd_1211_);
lean_dec_ref(v___x_1209_);
v_x_1071_ = v_fst_1210_;
v___y_1072_ = v_snd_1211_;
goto _start;
}
}
}
else
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v_fst_1220_; 
v___x_1216_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__0));
v___x_1217_ = lean_obj_once(&l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1, &l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1_once, _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__1);
v___x_1218_ = lean_nat_sub(v_w_1070_, v___x_1217_);
lean_inc(v_tail_1080_);
lean_inc(v_tail_1086_);
v___x_1219_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_flb_1085_, v_tail_1086_, v_tail_1080_, v___x_1218_, v___y_1072_);
lean_dec(v___x_1218_);
v_fst_1220_ = lean_ctor_get(v___x_1219_, 0);
if (!lean_is_scalar(v_fst_1220_))
{
lean_object* v_head_1224_; lean_object* v_snd_1225_; lean_object* v_fla_1226_; uint8_t v___x_1227_; 
lean_inc_ref(v_fst_1220_);
v_head_1224_ = lean_ctor_get(v_fst_1220_, 0);
v_snd_1225_ = lean_ctor_get(v___x_1219_, 1);
lean_inc(v_snd_1225_);
lean_dec_ref(v___x_1219_);
v_fla_1226_ = lean_ctor_get(v_head_1224_, 0);
v___x_1227_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1226_);
if (v___x_1227_ == 0)
{
lean_object* v_out_1228_; lean_object* v_tagStack_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1247_; 
lean_dec_ref_known(v_fst_1220_, 2);
v_out_1228_ = lean_ctor_get(v_snd_1225_, 0);
v_tagStack_1229_ = lean_ctor_get(v_snd_1225_, 1);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_snd_1225_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; 
v_unused_1248_ = lean_ctor_get(v_snd_1225_, 2);
lean_dec(v_unused_1248_);
v___x_1231_ = v_snd_1225_;
v_isShared_1232_ = v_isSharedCheck_1247_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_tagStack_1229_);
lean_inc(v_out_1228_);
lean_dec(v_snd_1225_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1247_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v_out_x27_1239_; lean_object* v___x_1241_; 
v___x_1233_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
lean_inc(v___x_1193_);
v___x_1234_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(v___x_1193_, v___x_1233_);
v___x_1235_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1234_, v_out_1228_);
v___x_1236_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1229_);
v___x_1237_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1229_, v_tagStack_1229_, v_activeTags_1092_, v___x_1236_);
v___x_1238_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1229_);
lean_dec(v_tagStack_1229_);
v_out_x27_1239_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1235_, v___x_1237_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 2, v___x_1193_);
lean_ctor_set(v___x_1231_, 1, v___x_1238_);
lean_ctor_set(v___x_1231_, 0, v_out_x27_1239_);
v___x_1241_ = v___x_1231_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_out_x27_1239_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v___x_1238_);
lean_ctor_set(v_reuseFailAlloc_1246_, 2, v___x_1193_);
v___x_1241_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
lean_object* v___x_1242_; lean_object* v_fst_1243_; lean_object* v_snd_1244_; 
v___x_1242_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_flb_1085_, v_tail_1086_, v_tail_1080_, v_w_1070_, v___x_1241_);
v_fst_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_fst_1243_);
v_snd_1244_ = lean_ctor_get(v___x_1242_, 1);
lean_inc(v_snd_1244_);
lean_dec_ref(v___x_1242_);
v_x_1071_ = v_fst_1243_;
v___y_1072_ = v_snd_1244_;
goto _start;
}
}
}
else
{
lean_object* v_out_1249_; lean_object* v_tagStack_1250_; lean_object* v_column_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1266_; 
lean_dec(v___x_1193_);
lean_dec(v_tail_1086_);
lean_dec(v_tail_1080_);
v_out_1249_ = lean_ctor_get(v_snd_1225_, 0);
v_tagStack_1250_ = lean_ctor_get(v_snd_1225_, 1);
v_column_1251_ = lean_ctor_get(v_snd_1225_, 2);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_snd_1225_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1253_ = v_snd_1225_;
v_isShared_1254_ = v_isSharedCheck_1266_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_column_1251_);
lean_inc(v_tagStack_1250_);
lean_inc(v_out_1249_);
lean_dec(v_snd_1225_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1266_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v_out_x27_1261_; lean_object* v___x_1263_; 
v___x_1255_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1216_, v_out_1249_);
v___x_1256_ = lean_unsigned_to_nat(1u);
v___x_1257_ = lean_nat_add(v_column_1251_, v___x_1256_);
lean_dec(v_column_1251_);
v___x_1258_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1250_);
v___x_1259_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1250_, v_tagStack_1250_, v_activeTags_1092_, v___x_1258_);
v___x_1260_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1250_);
lean_dec(v_tagStack_1250_);
v_out_x27_1261_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1255_, v___x_1259_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 2, v___x_1257_);
lean_ctor_set(v___x_1253_, 1, v___x_1260_);
lean_ctor_set(v___x_1253_, 0, v_out_x27_1261_);
v___x_1263_ = v___x_1253_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_out_x27_1261_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v___x_1257_);
v___x_1263_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
v_x_1071_ = v_fst_1220_;
v___y_1072_ = v___x_1263_;
goto _start;
}
}
}
}
else
{
lean_object* v_snd_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
lean_dec(v___x_1193_);
lean_dec(v_activeTags_1092_);
lean_dec(v_tail_1086_);
lean_dec(v_tail_1080_);
v_snd_1221_ = lean_ctor_get(v___x_1219_, 1);
lean_inc(v_snd_1221_);
lean_dec_ref(v___x_1219_);
v___x_1222_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___closed__2));
v___x_1223_ = l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__5(v___x_1222_, v_snd_1221_);
return v___x_1223_;
}
}
}
}
case 2:
{
uint8_t v_force_1267_; uint8_t v___x_1268_; 
lean_del_object(v___x_1094_);
lean_del_object(v___x_1088_);
lean_del_object(v___x_1082_);
v_force_1267_ = lean_ctor_get_uint8(v_f_1090_, 0);
lean_dec_ref_known(v_f_1090_, 0);
v___x_1268_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1084_);
if (v___x_1268_ == 0)
{
goto v___jp_1096_;
}
else
{
if (v_force_1267_ == 0)
{
lean_object* v_out_1269_; lean_object* v_tagStack_1270_; lean_object* v_column_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1284_; 
lean_dec(v_indent_1091_);
v_out_1269_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1270_ = lean_ctor_get(v___y_1072_, 1);
v_column_1271_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1273_ = v___y_1072_;
v_isShared_1274_ = v_isSharedCheck_1284_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_column_1271_);
lean_inc(v_tagStack_1270_);
lean_inc(v_out_1269_);
lean_dec(v___y_1072_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1284_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v_out_x27_1278_; lean_object* v___x_1280_; 
v___x_1275_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1270_);
v___x_1276_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1270_, v_tagStack_1270_, v_activeTags_1092_, v___x_1275_);
v___x_1277_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1270_);
lean_dec(v_tagStack_1270_);
v_out_x27_1278_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v_out_1269_, v___x_1276_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 1, v___x_1277_);
lean_ctor_set(v___x_1273_, 0, v_out_x27_1278_);
v___x_1280_ = v___x_1273_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_out_x27_1278_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v___x_1277_);
lean_ctor_set(v_reuseFailAlloc_1283_, 2, v_column_1271_);
v___x_1280_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1281_; 
v___x_1281_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1281_;
v___y_1072_ = v___x_1280_;
goto _start;
}
}
}
else
{
goto v___jp_1096_;
}
}
}
case 3:
{
lean_object* v_a_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1348_; 
lean_del_object(v___x_1082_);
v_a_1285_ = lean_ctor_get(v_f_1090_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_f_1090_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1287_ = v_f_1090_;
v_isShared_1288_ = v_isSharedCheck_1348_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_a_1285_);
lean_dec(v_f_1090_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1348_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
uint32_t v___x_1289_; lean_object* v_p_1290_; lean_object* v___x_1291_; uint8_t v_decide_1292_; 
v___x_1289_ = 10;
lean_inc_ref(v_a_1285_);
v_p_1290_ = lean_string_posof(v_a_1285_, v___x_1289_);
v___x_1291_ = lean_string_utf8_byte_size(v_a_1285_);
v_decide_1292_ = lean_nat_dec_eq(v_p_1290_, v___x_1291_);
if (v_decide_1292_ == 0)
{
lean_object* v_out_1293_; lean_object* v_tagStack_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1327_; 
v_out_1293_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1294_ = lean_ctor_get(v___y_1072_, 1);
v_isSharedCheck_1327_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1327_ == 0)
{
lean_object* v_unused_1328_; 
v_unused_1328_ = lean_ctor_get(v___y_1072_, 2);
lean_dec(v_unused_1328_);
v___x_1296_ = v___y_1072_;
v_isShared_1297_ = v_isSharedCheck_1327_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_tagStack_1294_);
lean_inc(v_out_1293_);
lean_dec(v___y_1072_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1327_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_string_utf8_extract(v_a_1285_, v___x_1298_, v_p_1290_);
v___x_1300_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1299_, v_out_1293_);
v___x_1301_ = l_Int_toNat(v_indent_1091_);
v___x_1302_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
lean_inc(v___x_1301_);
v___x_1303_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(v___x_1301_, v___x_1302_);
v___x_1304_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1303_, v___x_1300_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 2, v___x_1301_);
lean_ctor_set(v___x_1296_, 0, v___x_1304_);
v___x_1306_ = v___x_1296_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_tagStack_1294_);
lean_ctor_set(v_reuseFailAlloc_1326_, 2, v___x_1301_);
v___x_1306_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1307_ = lean_string_utf8_next(v_a_1285_, v_p_1290_);
lean_dec(v_p_1290_);
v___x_1308_ = lean_string_utf8_extract(v_a_1285_, v___x_1307_, v___x_1291_);
lean_dec(v___x_1307_);
lean_dec_ref(v_a_1285_);
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v___x_1308_);
v___x_1310_ = v___x_1287_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1312_; 
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 0, v___x_1310_);
v___x_1312_ = v___x_1094_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1310_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_indent_1091_);
lean_ctor_set(v_reuseFailAlloc_1324_, 2, v_activeTags_1092_);
v___x_1312_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
lean_object* v_is_1314_; 
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 0, v___x_1312_);
v_is_1314_ = v___x_1088_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v_tail_1086_);
v_is_1314_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1315_ = lean_box(1);
v___x_1316_ = l_Std_Format_instBEqFlattenAllowability_beq(v_fla_1084_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_object* v___x_1317_; lean_object* v_fst_1318_; lean_object* v_snd_1319_; 
lean_dec(v_fla_1084_);
v___x_1317_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_flb_1085_, v_is_1314_, v_tail_1080_, v_w_1070_, v___x_1306_);
v_fst_1318_ = lean_ctor_get(v___x_1317_, 0);
lean_inc(v_fst_1318_);
v_snd_1319_ = lean_ctor_get(v___x_1317_, 1);
lean_inc(v_snd_1319_);
lean_dec_ref(v___x_1317_);
v_x_1071_ = v_fst_1318_;
v___y_1072_ = v_snd_1319_;
goto _start;
}
else
{
lean_object* v___x_1321_; 
v___x_1321_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_is_1314_);
v_x_1071_ = v___x_1321_;
v___y_1072_ = v___x_1306_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_object* v_out_1329_; lean_object* v_tagStack_1330_; lean_object* v_column_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1347_; 
lean_dec(v_p_1290_);
lean_del_object(v___x_1287_);
lean_del_object(v___x_1094_);
lean_dec(v_indent_1091_);
lean_del_object(v___x_1088_);
v_out_1329_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1330_ = lean_ctor_get(v___y_1072_, 1);
v_column_1331_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1333_ = v___y_1072_;
v_isShared_1334_ = v_isSharedCheck_1347_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_column_1331_);
lean_inc(v_tagStack_1330_);
lean_inc(v_out_1329_);
lean_dec(v___y_1072_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1347_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v_out_x27_1341_; lean_object* v___x_1343_; 
lean_inc_ref(v_a_1285_);
v___x_1335_ = l_Lean_Widget_TaggedText_appendText___redArg(v_a_1285_, v_out_1329_);
v___x_1336_ = lean_string_length(v_a_1285_);
lean_dec_ref(v_a_1285_);
v___x_1337_ = lean_nat_add(v_column_1331_, v___x_1336_);
lean_dec(v_column_1331_);
v___x_1338_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1330_);
v___x_1339_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1330_, v_tagStack_1330_, v_activeTags_1092_, v___x_1338_);
v___x_1340_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1330_);
lean_dec(v_tagStack_1330_);
v_out_x27_1341_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1335_, v___x_1339_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 2, v___x_1337_);
lean_ctor_set(v___x_1333_, 1, v___x_1340_);
lean_ctor_set(v___x_1333_, 0, v_out_x27_1341_);
v___x_1343_ = v___x_1333_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_out_x27_1341_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v___x_1337_);
v___x_1343_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; 
v___x_1344_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1344_;
v___y_1072_ = v___x_1343_;
goto _start;
}
}
}
}
}
case 4:
{
lean_object* v_indent_1349_; lean_object* v_f_1350_; lean_object* v___x_1351_; lean_object* v___x_1353_; 
lean_del_object(v___x_1082_);
v_indent_1349_ = lean_ctor_get(v_f_1090_, 0);
lean_inc(v_indent_1349_);
v_f_1350_ = lean_ctor_get(v_f_1090_, 1);
lean_inc(v_f_1350_);
lean_dec_ref_known(v_f_1090_, 2);
v___x_1351_ = lean_int_add(v_indent_1091_, v_indent_1349_);
lean_dec(v_indent_1349_);
lean_dec(v_indent_1091_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 1, v___x_1351_);
lean_ctor_set(v___x_1094_, 0, v_f_1350_);
v___x_1353_ = v___x_1094_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_f_1350_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v___x_1351_);
lean_ctor_set(v_reuseFailAlloc_1359_, 2, v_activeTags_1092_);
v___x_1353_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_object* v___x_1355_; 
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 0, v___x_1353_);
v___x_1355_ = v___x_1088_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v___x_1353_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v_tail_1086_);
v___x_1355_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
lean_object* v___x_1356_; 
v___x_1356_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v___x_1355_);
v_x_1071_ = v___x_1356_;
goto _start;
}
}
}
case 5:
{
lean_object* v_a_1360_; lean_object* v_a_1361_; lean_object* v___x_1362_; lean_object* v___x_1364_; 
v_a_1360_ = lean_ctor_get(v_f_1090_, 0);
lean_inc(v_a_1360_);
v_a_1361_ = lean_ctor_get(v_f_1090_, 1);
lean_inc(v_a_1361_);
lean_dec_ref_known(v_f_1090_, 2);
v___x_1362_ = lean_unsigned_to_nat(0u);
lean_inc(v_indent_1091_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 2, v___x_1362_);
lean_ctor_set(v___x_1094_, 0, v_a_1360_);
v___x_1364_ = v___x_1094_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_a_1360_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_indent_1091_);
lean_ctor_set(v_reuseFailAlloc_1374_, 2, v___x_1362_);
v___x_1364_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1365_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1365_, 0, v_a_1361_);
lean_ctor_set(v___x_1365_, 1, v_indent_1091_);
lean_ctor_set(v___x_1365_, 2, v_activeTags_1092_);
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 0, v___x_1365_);
v___x_1367_ = v___x_1088_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_tail_1086_);
v___x_1367_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1369_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v___x_1367_);
lean_ctor_set(v___x_1082_, 0, v___x_1364_);
v___x_1369_ = v___x_1082_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v___x_1367_);
v___x_1369_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; 
v___x_1370_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v___x_1369_);
v_x_1071_ = v___x_1370_;
goto _start;
}
}
}
}
case 6:
{
lean_object* v_a_1375_; uint8_t v_behavior_1376_; uint8_t v___x_1377_; 
lean_del_object(v___x_1082_);
v_a_1375_ = lean_ctor_get(v_f_1090_, 0);
lean_inc(v_a_1375_);
v_behavior_1376_ = lean_ctor_get_uint8(v_f_1090_, sizeof(void*)*1);
lean_dec_ref_known(v_f_1090_, 1);
v___x_1377_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1084_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1379_; 
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 0, v_a_1375_);
v___x_1379_ = v___x_1094_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_a_1375_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v_indent_1091_);
lean_ctor_set(v_reuseFailAlloc_1389_, 2, v_activeTags_1092_);
v___x_1379_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; lean_object* v___x_1382_; 
v___x_1380_ = lean_box(0);
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 1, v___x_1380_);
lean_ctor_set(v___x_1088_, 0, v___x_1379_);
v___x_1382_ = v___x_1088_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1379_);
lean_ctor_set(v_reuseFailAlloc_1388_, 1, v___x_1380_);
v___x_1382_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v_fst_1385_; lean_object* v_snd_1386_; 
v___x_1383_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v___x_1384_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__4(v_behavior_1376_, v___x_1382_, v___x_1383_, v_w_1070_, v___y_1072_);
v_fst_1385_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_fst_1385_);
v_snd_1386_ = lean_ctor_get(v___x_1384_, 1);
lean_inc(v_snd_1386_);
lean_dec_ref(v___x_1384_);
v_x_1071_ = v_fst_1385_;
v___y_1072_ = v_snd_1386_;
goto _start;
}
}
}
else
{
lean_object* v___x_1391_; 
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 0, v_a_1375_);
v___x_1391_ = v___x_1094_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_a_1375_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_indent_1091_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_activeTags_1092_);
v___x_1391_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1393_; 
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 0, v___x_1391_);
v___x_1393_ = v___x_1088_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_tail_1086_);
v___x_1393_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; 
v___x_1394_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v___x_1393_);
v_x_1071_ = v___x_1394_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_a_1398_; lean_object* v_a_1399_; lean_object* v_out_1400_; lean_object* v_tagStack_1401_; lean_object* v_column_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1425_; 
v_a_1398_ = lean_ctor_get(v_f_1090_, 0);
lean_inc(v_a_1398_);
v_a_1399_ = lean_ctor_get(v_f_1090_, 1);
lean_inc(v_a_1399_);
lean_dec_ref_known(v_f_1090_, 2);
v_out_1400_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1401_ = lean_ctor_get(v___y_1072_, 1);
v_column_1402_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1404_ = v___y_1072_;
v_isShared_1405_ = v_isSharedCheck_1425_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_column_1402_);
lean_inc(v_tagStack_1401_);
lean_inc(v_out_1400_);
lean_dec(v___y_1072_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1425_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1406_ = ((lean_object*)(l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__0));
lean_inc(v_column_1402_);
v___x_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1407_, 0, v_column_1402_);
lean_ctor_set(v___x_1407_, 1, v_out_1400_);
v___x_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1408_, 0, v_a_1398_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 1, v_tagStack_1401_);
lean_ctor_set(v___x_1088_, 0, v___x_1408_);
v___x_1410_ = v___x_1088_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_tagStack_1401_);
v___x_1410_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 1, v___x_1410_);
lean_ctor_set(v___x_1404_, 0, v___x_1406_);
v___x_1412_ = v___x_1404_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1423_, 1, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1423_, 2, v_column_1402_);
v___x_1412_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1416_; 
v___x_1413_ = lean_unsigned_to_nat(1u);
v___x_1414_ = lean_nat_add(v_activeTags_1092_, v___x_1413_);
lean_dec(v_activeTags_1092_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 2, v___x_1414_);
lean_ctor_set(v___x_1094_, 0, v_a_1399_);
v___x_1416_ = v___x_1094_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_a_1399_);
lean_ctor_set(v_reuseFailAlloc_1422_, 1, v_indent_1091_);
lean_ctor_set(v_reuseFailAlloc_1422_, 2, v___x_1414_);
v___x_1416_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
lean_object* v___x_1418_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v_tail_1086_);
lean_ctor_set(v___x_1082_, 0, v___x_1416_);
v___x_1418_ = v___x_1082_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1416_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_tail_1086_);
v___x_1418_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
lean_object* v___x_1419_; 
v___x_1419_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v___x_1418_);
v_x_1071_ = v___x_1419_;
v___y_1072_ = v___x_1412_;
goto _start;
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1096_:
{
lean_object* v_out_1097_; lean_object* v_tagStack_1098_; lean_object* v_column_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1135_; 
v_out_1097_ = lean_ctor_get(v___y_1072_, 0);
v_tagStack_1098_ = lean_ctor_get(v___y_1072_, 1);
v_column_1099_ = lean_ctor_get(v___y_1072_, 2);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___y_1072_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1101_ = v___y_1072_;
v_isShared_1102_ = v_isSharedCheck_1135_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_column_1099_);
lean_inc(v_tagStack_1098_);
lean_inc(v_out_1097_);
lean_dec(v___y_1072_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1135_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1103_; uint8_t v___x_1104_; 
lean_inc(v_column_1099_);
v___x_1103_ = lean_nat_to_int(v_column_1099_);
v___x_1104_ = lean_int_dec_lt(v___x_1103_, v_indent_1091_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_out_x27_1112_; lean_object* v___x_1114_; 
lean_dec(v___x_1103_);
lean_dec(v_column_1099_);
v___x_1105_ = l_Int_toNat(v_indent_1091_);
lean_dec(v_indent_1091_);
v___x_1106_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__0));
lean_inc(v___x_1105_);
v___x_1107_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__2(v___x_1105_, v___x_1106_);
v___x_1108_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1107_, v_out_1097_);
v___x_1109_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1098_);
v___x_1110_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1098_, v_tagStack_1098_, v_activeTags_1092_, v___x_1109_);
v___x_1111_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1098_);
lean_dec(v_tagStack_1098_);
v_out_x27_1112_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1108_, v___x_1110_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 2, v___x_1105_);
lean_ctor_set(v___x_1101_, 1, v___x_1111_);
lean_ctor_set(v___x_1101_, 0, v_out_x27_1112_);
v___x_1114_ = v___x_1101_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_out_x27_1112_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v___x_1111_);
lean_ctor_set(v_reuseFailAlloc_1117_, 2, v___x_1105_);
v___x_1114_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1115_; 
v___x_1115_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1115_;
v___y_1072_ = v___x_1114_;
goto _start;
}
}
else
{
lean_object* v___x_1118_; uint32_t v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v_out_x27_1129_; lean_object* v___x_1131_; 
v___x_1118_ = ((lean_object*)(l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0));
v___x_1119_ = 32;
v___x_1120_ = lean_int_sub(v_indent_1091_, v___x_1103_);
lean_dec(v___x_1103_);
lean_dec(v_indent_1091_);
v___x_1121_ = l_Int_toNat(v___x_1120_);
lean_dec(v___x_1120_);
v___x_1122_ = lean_string_pushn(v___x_1118_, v___x_1119_, v___x_1121_);
lean_inc_ref(v___x_1122_);
v___x_1123_ = l_Lean_Widget_TaggedText_appendText___redArg(v___x_1122_, v_out_1097_);
v___x_1124_ = lean_string_length(v___x_1122_);
lean_dec_ref(v___x_1122_);
v___x_1125_ = lean_nat_add(v_column_1099_, v___x_1124_);
lean_dec(v_column_1099_);
v___x_1126_ = ((lean_object*)(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__6___closed__0));
lean_inc(v_activeTags_1092_);
lean_inc(v_tagStack_1098_);
v___x_1127_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_tagStack_1098_, v_tagStack_1098_, v_activeTags_1092_, v___x_1126_);
v___x_1128_ = l_List_drop___redArg(v_activeTags_1092_, v_tagStack_1098_);
lean_dec(v_tagStack_1098_);
v_out_x27_1129_ = l_List_foldl___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1_spec__3(v___x_1123_, v___x_1127_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 2, v___x_1125_);
lean_ctor_set(v___x_1101_, 1, v___x_1128_);
lean_ctor_set(v___x_1101_, 0, v_out_x27_1129_);
v___x_1131_ = v___x_1101_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_out_x27_1129_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v___x_1125_);
v___x_1131_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___x_1132_; 
v___x_1132_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___lam__0(v_fla_1084_, v_flb_1085_, v_tail_1080_, v_tail_1086_);
v_x_1071_ = v___x_1132_;
v___y_1072_ = v___x_1131_;
goto _start;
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
lean_object* v_tail_1077_; 
v_tail_1077_ = lean_ctor_get(v_x_1071_, 1);
lean_inc(v_tail_1077_);
lean_dec_ref_known(v_x_1071_, 2);
v_x_1071_ = v_tail_1077_;
goto _start;
}
}
else
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_box(0);
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
lean_ctor_set(v___x_1074_, 1, v___y_1072_);
return v___x_1074_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1___boxed(lean_object* v_w_1431_, lean_object* v_x_1432_, lean_object* v___y_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1(v_w_1431_, v_x_1432_, v___y_1433_);
lean_dec(v_w_1431_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0(lean_object* v_f_1435_, lean_object* v_w_1436_, lean_object* v_indent_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v___x_1439_; uint8_t v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1439_ = lean_box(1);
v___x_1440_ = 0;
v___x_1441_ = lean_nat_to_int(v_indent_1437_);
v___x_1442_ = lean_unsigned_to_nat(0u);
v___x_1443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1443_, 0, v_f_1435_);
lean_ctor_set(v___x_1443_, 1, v___x_1441_);
lean_ctor_set(v___x_1443_, 2, v___x_1442_);
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1446_, 0, v___x_1439_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
lean_ctor_set_uint8(v___x_1446_, sizeof(void*)*2, v___x_1440_);
v___x_1447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1446_);
lean_ctor_set(v___x_1447_, 1, v___x_1444_);
v___x_1448_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__1(v_w_1436_, v___x_1447_, v___y_1438_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0___boxed(lean_object* v_f_1449_, lean_object* v_w_1450_, lean_object* v_indent_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0(v_f_1449_, v_w_1450_, v_indent_1451_, v___y_1452_);
lean_dec(v_w_1450_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_prettyTagged(lean_object* v_f_1454_, lean_object* v_indent_1455_, lean_object* v_w_1456_){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v_snd_1459_; lean_object* v_out_1460_; 
v___x_1457_ = ((lean_object*)(l_Lean_Widget_TaggedText_instInhabitedTaggedState_default___closed__1));
v___x_1458_ = l_Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0(v_f_1454_, v_w_1456_, v_indent_1455_, v___x_1457_);
v_snd_1459_ = lean_ctor_get(v___x_1458_, 1);
lean_inc(v_snd_1459_);
lean_dec_ref(v___x_1458_);
v_out_1460_ = lean_ctor_get(v_snd_1459_, 0);
lean_inc_ref(v_out_1460_);
lean_dec(v_snd_1459_);
return v_out_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_prettyTagged___boxed(lean_object* v_f_1461_, lean_object* v_indent_1462_, lean_object* v_w_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_Lean_Widget_TaggedText_prettyTagged(v_f_1461_, v_indent_1462_, v_w_1463_);
lean_dec(v_w_1463_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Format_prettyM___at___00Lean_Widget_TaggedText_prettyTagged_spec__0_spec__0(lean_object* v_a_1465_){
_start:
{
lean_object* v___x_1466_; 
v___x_1466_ = lean_nat_to_int(v_a_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go___redArg(lean_object* v_acc_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v___x_1469_; lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1469_ = lean_array_get_size(v_a_1468_);
v___x_1470_ = lean_unsigned_to_nat(0u);
v___x_1471_ = lean_nat_dec_eq(v___x_1469_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1472_ = lean_obj_once(&l_Lean_Widget_instInhabitedTaggedText_default___closed__0, &l_Lean_Widget_instInhabitedTaggedText_default___closed__0_once, _init_l_Lean_Widget_instInhabitedTaggedText_default___closed__0);
v___x_1473_ = lean_unsigned_to_nat(1u);
v___x_1474_ = lean_nat_sub(v___x_1469_, v___x_1473_);
v___x_1475_ = lean_array_get_borrowed(v___x_1472_, v_a_1468_, v___x_1474_);
switch(lean_obj_tag(v___x_1475_))
{
case 0:
{
lean_object* v_a_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
lean_dec(v___x_1474_);
v_a_1476_ = lean_ctor_get(v___x_1475_, 0);
v___x_1477_ = lean_string_append(v_acc_1467_, v_a_1476_);
v___x_1478_ = lean_array_pop(v_a_1468_);
v_acc_1467_ = v___x_1477_;
v_a_1468_ = v___x_1478_;
goto _start;
}
case 1:
{
lean_object* v_a_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
lean_dec(v___x_1474_);
v_a_1480_ = lean_ctor_get(v___x_1475_, 0);
lean_inc_ref(v_a_1480_);
v___x_1481_ = lean_array_pop(v_a_1468_);
v___x_1482_ = l_Array_reverse___redArg(v_a_1480_);
v___x_1483_ = l_Array_append___redArg(v___x_1481_, v___x_1482_);
lean_dec_ref(v___x_1482_);
v_a_1468_ = v___x_1483_;
goto _start;
}
case 2:
{
lean_object* v_a_1485_; lean_object* v___x_1486_; 
v_a_1485_ = lean_ctor_get(v___x_1475_, 1);
lean_inc_ref(v_a_1485_);
v___x_1486_ = lean_array_set(v_a_1468_, v___x_1474_, v_a_1485_);
lean_dec(v___x_1474_);
v_a_1468_ = v___x_1486_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec_ref(v_a_1468_);
return v_acc_1467_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go(lean_object* v_00_u03b1_1488_, lean_object* v_acc_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go___redArg(v_acc_1489_, v_a_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_stripTags___redArg(lean_object* v_tt_1492_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1493_ = ((lean_object*)(l_Lean_Widget_instInhabitedTaggedText_default___redArg___closed__0));
v___x_1494_ = lean_unsigned_to_nat(1u);
v___x_1495_ = lean_mk_empty_array_with_capacity(v___x_1494_);
v___x_1496_ = lean_array_push(v___x_1495_, v_tt_1492_);
v___x_1497_ = l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_stripTags_go___redArg(v___x_1493_, v___x_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_stripTags(lean_object* v_00_u03b1_1498_, lean_object* v_tt_1499_){
_start:
{
lean_object* v___x_1500_; 
v___x_1500_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_tt_1499_);
return v___x_1500_;
}
}
lean_object* runtime_initialize_Lean_Server_Rpc_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_TaggedText(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1 = _init_l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Widget_TaggedText_0__Lean_Widget_TaggedText_instMonadPrettyFormatStateMTaggedState___lam__2___closed__1___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_TaggedText(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Rpc_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_TaggedText(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_TaggedText(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_TaggedText(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_TaggedText(builtin);
}
#ifdef __cplusplus
}
#endif
