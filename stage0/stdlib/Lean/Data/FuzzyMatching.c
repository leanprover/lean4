// Lean compiler output
// Module: Lean.Data.FuzzyMatching
// Imports: public import Init.Data.Range.Polymorphic.Iterators public import Init.Data.Range.Polymorphic.Nat public import Init.Data.OfScientific public import Init.Data.Option.Coe public import Init.Data.Range import Lean.Server.Completion.CompletionUtils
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
uint16_t lean_int16_of_nat(lean_object*);
uint16_t lean_int16_neg(uint16_t);
uint8_t lean_int16_dec_eq(uint16_t, uint16_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint16_t lean_int16_add(uint16_t, uint16_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
uint8_t lean_int16_dec_le(uint16_t, uint16_t);
extern uint16_t l_instInhabitedInt16;
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint16_t lean_int16_sub(uint16_t, uint16_t);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int16_to_int(uint16_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
double l_Float_ofInt(lean_object*);
double lean_float_div(double, double);
double lean_float_maximum(double, double);
double lean_float_minimum(double, double);
uint8_t l_Lean_String_charactersIn(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_float_decLt(double, double);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__1 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__1_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__2 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__3 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__4 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__5 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__6 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__0_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__1_value)}};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__7 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__7_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__2_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__3_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__4_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__5_value)}};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__8 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__8_value),((lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__6_value)}};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__9 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__9_value;
static const lean_array_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__10 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_charType(uint32_t);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_charType___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_instInhabitedCharRole_default;
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_instInhabitedCharRole;
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_charRole(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_charRole___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(uint8_t, lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0;
LEAN_EXPORT uint16_t l_Lean_FuzzyMatching_instInhabitedScore_default;
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_instInhabitedScore;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1;
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful;
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_isAwful(uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_isAwful___boxed(lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map(uint16_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt16_x3f(uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt16_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt_x3f(uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Data.FuzzyMatching"};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__0 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__0_value;
static const lean_string_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.ofInt16!"};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__1 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__1_value;
static const lean_string_object l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: x != awful.inner\n  "};
static const lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__2 = (const lean_object*)&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__2_value;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3;
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21(uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___boxed(lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_selectBest(uint16_t, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_selectBest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getDoubleIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getDoubleIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMiss(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMiss___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMatch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_set(lean_object*, lean_object*, lean_object*, lean_object*, uint16_t, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1;
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch(uint32_t, uint32_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1;
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1___boxed(lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint16_t, uint16_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0;
static lean_once_cell_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_FuzzyMatching_fuzzyMatchScore_x3f_spec__0(lean_object*);
static lean_once_cell_t l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0;
static lean_once_cell_t l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1;
static lean_once_cell_t l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2;
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1;
static lean_once_cell_t l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f(lean_object*, lean_object*, double);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_fuzzyMatch(lean_object*, lean_object*, double);
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatch___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0(lean_object* v___x_1_, lean_object* v_string_2_, lean_object* v___x_3_, lean_object* v_f_4_, lean_object* v_a_5_, lean_object* v_x_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_8_; uint32_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; uint32_t v___x_13_; uint32_t v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_8_ = lean_nat_sub(v_a_5_, v___x_1_);
v___x_9_ = lean_string_utf8_get(v_string_2_, v___x_8_);
lean_dec(v___x_8_);
v___x_10_ = lean_box_uint32(v___x_9_);
v___x_11_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
v___x_12_ = lean_nat_sub(v_a_5_, v___x_3_);
v___x_13_ = lean_string_utf8_get(v_string_2_, v___x_12_);
lean_dec(v___x_12_);
v___x_14_ = lean_string_utf8_get(v_string_2_, v_a_5_);
v___x_15_ = lean_box_uint32(v___x_14_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
v___x_17_ = lean_box_uint32(v___x_13_);
v___x_18_ = lean_apply_3(v_f_4_, v___x_11_, v___x_17_, v___x_16_);
v___x_19_ = lean_array_push(v___y_7_, v___x_18_);
v___x_20_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_20_, 0, v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0___boxed(lean_object* v___x_21_, lean_object* v_string_22_, lean_object* v___x_23_, lean_object* v_f_24_, lean_object* v_a_25_, lean_object* v_x_26_, lean_object* v___y_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0(v___x_21_, v_string_22_, v___x_23_, v_f_24_, v_a_25_, v_x_26_, v___y_27_);
lean_dec(v_a_25_);
lean_dec(v___x_23_);
lean_dec_ref(v_string_22_);
lean_dec(v___x_21_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg(lean_object* v_f_50_, lean_object* v_string_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_52_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__9));
v___x_53_ = lean_string_utf8_byte_size(v_string_51_);
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = lean_nat_dec_eq(v___x_53_, v___x_54_);
if (v___x_55_ == 0)
{
lean_object* v___x_56_; lean_object* v___x_57_; uint8_t v___x_58_; 
v___x_56_ = lean_string_length(v_string_51_);
v___x_57_ = lean_unsigned_to_nat(1u);
v___x_58_ = lean_nat_dec_eq(v___x_56_, v___x_57_);
if (v___x_58_ == 0)
{
lean_object* v_result_59_; lean_object* v___x_60_; uint32_t v___x_61_; uint32_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v_result_67_; lean_object* v___x_68_; lean_object* v___f_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; uint32_t v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint32_t v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v_result_59_ = lean_mk_empty_array_with_capacity(v___x_56_);
v___x_60_ = lean_box(0);
v___x_61_ = lean_string_utf8_get(v_string_51_, v___x_54_);
v___x_62_ = lean_string_utf8_get(v_string_51_, v___x_57_);
v___x_63_ = lean_box_uint32(v___x_62_);
v___x_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
v___x_65_ = lean_box_uint32(v___x_61_);
lean_inc_n(v_f_50_, 2);
v___x_66_ = lean_apply_3(v_f_50_, v___x_60_, v___x_65_, v___x_64_);
v_result_67_ = lean_array_push(v_result_59_, v___x_66_);
v___x_68_ = lean_unsigned_to_nat(2u);
lean_inc_ref(v_string_51_);
v___f_69_ = lean_alloc_closure((void*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_69_, 0, v___x_68_);
lean_closure_set(v___f_69_, 1, v_string_51_);
lean_closure_set(v___f_69_, 2, v___x_57_);
lean_closure_set(v___f_69_, 3, v_f_50_);
v___x_70_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_70_, 0, v___x_68_);
lean_ctor_set(v___x_70_, 1, v___x_56_);
lean_ctor_set(v___x_70_, 2, v___x_57_);
v___x_71_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_52_, v___x_70_, v___f_69_, v_result_67_, v___x_68_, lean_box(0), lean_box(0));
v___x_72_ = lean_nat_sub(v___x_56_, v___x_68_);
v___x_73_ = lean_string_utf8_get(v_string_51_, v___x_72_);
lean_dec(v___x_72_);
v___x_74_ = lean_box_uint32(v___x_73_);
v___x_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
v___x_76_ = lean_nat_sub(v___x_56_, v___x_57_);
v___x_77_ = lean_string_utf8_get(v_string_51_, v___x_76_);
lean_dec(v___x_76_);
lean_dec_ref(v_string_51_);
v___x_78_ = lean_box_uint32(v___x_77_);
v___x_79_ = lean_apply_3(v_f_50_, v___x_75_, v___x_78_, v___x_60_);
v___x_80_ = lean_array_push(v___x_71_, v___x_79_);
return v___x_80_;
}
else
{
lean_object* v___x_81_; uint32_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_81_ = lean_box(0);
v___x_82_ = lean_string_utf8_get(v_string_51_, v___x_54_);
lean_dec_ref(v_string_51_);
v___x_83_ = lean_box_uint32(v___x_82_);
v___x_84_ = lean_apply_3(v_f_50_, v___x_81_, v___x_83_, v___x_81_);
v___x_85_ = lean_mk_empty_array_with_capacity(v___x_57_);
v___x_86_ = lean_array_push(v___x_85_, v___x_84_);
return v___x_86_;
}
}
else
{
lean_object* v___x_87_; 
lean_dec_ref(v_string_51_);
lean_dec(v_f_50_);
v___x_87_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg___closed__10));
return v___x_87_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround(lean_object* v_00_u03b1_88_, lean_object* v_f_89_, lean_object* v_string_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___redArg(v_f_89_, v_string_90_);
return v___x_91_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go(lean_object* v_a_92_, lean_object* v_b_93_, lean_object* v_aPos_94_, lean_object* v_bPos_95_){
_start:
{
uint8_t v___x_96_; 
v___x_96_ = lean_string_utf8_at_end(v_a_92_, v_aPos_94_);
if (v___x_96_ == 0)
{
uint8_t v___x_97_; 
v___x_97_ = lean_string_utf8_at_end(v_b_93_, v_bPos_95_);
if (v___x_97_ == 0)
{
uint32_t v_ac_98_; uint32_t v_bc_99_; lean_object* v_bPos_100_; uint32_t v___y_102_; uint32_t v___y_103_; uint32_t v___y_109_; uint32_t v___x_116_; uint8_t v___x_117_; 
v_ac_98_ = lean_string_utf8_get_fast(v_a_92_, v_aPos_94_);
v_bc_99_ = lean_string_utf8_get_fast(v_b_93_, v_bPos_95_);
v_bPos_100_ = lean_string_utf8_next_fast(v_b_93_, v_bPos_95_);
lean_dec(v_bPos_95_);
v___x_116_ = 65;
v___x_117_ = lean_uint32_dec_le(v___x_116_, v_ac_98_);
if (v___x_117_ == 0)
{
v___y_109_ = v_ac_98_;
goto v___jp_108_;
}
else
{
uint32_t v___x_118_; uint8_t v___x_119_; 
v___x_118_ = 90;
v___x_119_ = lean_uint32_dec_le(v_ac_98_, v___x_118_);
if (v___x_119_ == 0)
{
v___y_109_ = v_ac_98_;
goto v___jp_108_;
}
else
{
uint32_t v___x_120_; uint32_t v___x_121_; 
v___x_120_ = 32;
v___x_121_ = lean_uint32_add(v_ac_98_, v___x_120_);
v___y_109_ = v___x_121_;
goto v___jp_108_;
}
}
v___jp_101_:
{
uint8_t v___x_104_; 
v___x_104_ = lean_uint32_dec_eq(v___y_102_, v___y_103_);
if (v___x_104_ == 0)
{
v_bPos_95_ = v_bPos_100_;
goto _start;
}
else
{
lean_object* v_aPos_106_; 
v_aPos_106_ = lean_string_utf8_next_fast(v_a_92_, v_aPos_94_);
lean_dec(v_aPos_94_);
v_aPos_94_ = v_aPos_106_;
v_bPos_95_ = v_bPos_100_;
goto _start;
}
}
v___jp_108_:
{
uint32_t v___x_110_; uint8_t v___x_111_; 
v___x_110_ = 65;
v___x_111_ = lean_uint32_dec_le(v___x_110_, v_bc_99_);
if (v___x_111_ == 0)
{
v___y_102_ = v___y_109_;
v___y_103_ = v_bc_99_;
goto v___jp_101_;
}
else
{
uint32_t v___x_112_; uint8_t v___x_113_; 
v___x_112_ = 90;
v___x_113_ = lean_uint32_dec_le(v_bc_99_, v___x_112_);
if (v___x_113_ == 0)
{
v___y_102_ = v___y_109_;
v___y_103_ = v_bc_99_;
goto v___jp_101_;
}
else
{
uint32_t v___x_114_; uint32_t v___x_115_; 
v___x_114_ = 32;
v___x_115_ = lean_uint32_add(v_bc_99_, v___x_114_);
v___y_102_ = v___y_109_;
v___y_103_ = v___x_115_;
goto v___jp_101_;
}
}
}
}
else
{
lean_dec(v_bPos_95_);
lean_dec(v_aPos_94_);
return v___x_96_;
}
}
else
{
lean_dec(v_bPos_95_);
lean_dec(v_aPos_94_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go___boxed(lean_object* v_a_122_, lean_object* v_b_123_, lean_object* v_aPos_124_, lean_object* v_bPos_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go(v_a_122_, v_b_123_, v_aPos_124_, v_bPos_125_);
lean_dec_ref(v_b_123_);
lean_dec_ref(v_a_122_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower(lean_object* v_a_128_, lean_object* v_b_129_){
_start:
{
lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower_go(v_a_128_, v_b_129_, v___x_130_, v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower___boxed(lean_object* v_a_132_, lean_object* v_b_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_containsInOrderLower(v_a_132_, v_b_133_);
lean_dec_ref(v_b_133_);
lean_dec_ref(v_a_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorIdx___impl(uint8_t v_x_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_box(v_x_136_);
v___x_138_ = lean_obj_tag_nat(v___x_137_);
lean_dec(v___x_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorIdx___impl___boxed(lean_object* v_x_139_){
_start:
{
uint8_t v_x_4__boxed_140_; lean_object* v_res_141_; 
v_x_4__boxed_140_ = lean_unbox(v_x_139_);
v_res_141_ = l_Lean_FuzzyMatching_CharType_ctorIdx___impl(v_x_4__boxed_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___redArg(lean_object* v_k_142_){
_start:
{
lean_inc(v_k_142_);
return v_k_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___redArg___boxed(lean_object* v_k_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_FuzzyMatching_CharType_ctorElim___redArg(v_k_143_);
lean_dec(v_k_143_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim(lean_object* v_motive_145_, lean_object* v_ctorIdx_146_, uint8_t v_t_147_, lean_object* v_h_148_, lean_object* v_k_149_){
_start:
{
lean_inc(v_k_149_);
return v_k_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_ctorElim___boxed(lean_object* v_motive_150_, lean_object* v_ctorIdx_151_, lean_object* v_t_152_, lean_object* v_h_153_, lean_object* v_k_154_){
_start:
{
uint8_t v_t_boxed_155_; lean_object* v_res_156_; 
v_t_boxed_155_ = lean_unbox(v_t_152_);
v_res_156_ = l_Lean_FuzzyMatching_CharType_ctorElim(v_motive_150_, v_ctorIdx_151_, v_t_boxed_155_, v_h_153_, v_k_154_);
lean_dec(v_k_154_);
lean_dec(v_ctorIdx_151_);
return v_res_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___redArg(lean_object* v_lower_157_){
_start:
{
lean_inc(v_lower_157_);
return v_lower_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___redArg___boxed(lean_object* v_lower_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l_Lean_FuzzyMatching_CharType_lower_elim___redArg(v_lower_158_);
lean_dec(v_lower_158_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim(lean_object* v_motive_160_, uint8_t v_t_161_, lean_object* v_h_162_, lean_object* v_lower_163_){
_start:
{
lean_inc(v_lower_163_);
return v_lower_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_lower_elim___boxed(lean_object* v_motive_164_, lean_object* v_t_165_, lean_object* v_h_166_, lean_object* v_lower_167_){
_start:
{
uint8_t v_t_boxed_168_; lean_object* v_res_169_; 
v_t_boxed_168_ = lean_unbox(v_t_165_);
v_res_169_ = l_Lean_FuzzyMatching_CharType_lower_elim(v_motive_164_, v_t_boxed_168_, v_h_166_, v_lower_167_);
lean_dec(v_lower_167_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___redArg(lean_object* v_upper_170_){
_start:
{
lean_inc(v_upper_170_);
return v_upper_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___redArg___boxed(lean_object* v_upper_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_FuzzyMatching_CharType_upper_elim___redArg(v_upper_171_);
lean_dec(v_upper_171_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim(lean_object* v_motive_173_, uint8_t v_t_174_, lean_object* v_h_175_, lean_object* v_upper_176_){
_start:
{
lean_inc(v_upper_176_);
return v_upper_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_upper_elim___boxed(lean_object* v_motive_177_, lean_object* v_t_178_, lean_object* v_h_179_, lean_object* v_upper_180_){
_start:
{
uint8_t v_t_boxed_181_; lean_object* v_res_182_; 
v_t_boxed_181_ = lean_unbox(v_t_178_);
v_res_182_ = l_Lean_FuzzyMatching_CharType_upper_elim(v_motive_177_, v_t_boxed_181_, v_h_179_, v_upper_180_);
lean_dec(v_upper_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___redArg(lean_object* v_separator_183_){
_start:
{
lean_inc(v_separator_183_);
return v_separator_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___redArg___boxed(lean_object* v_separator_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_Lean_FuzzyMatching_CharType_separator_elim___redArg(v_separator_184_);
lean_dec(v_separator_184_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim(lean_object* v_motive_186_, uint8_t v_t_187_, lean_object* v_h_188_, lean_object* v_separator_189_){
_start:
{
lean_inc(v_separator_189_);
return v_separator_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharType_separator_elim___boxed(lean_object* v_motive_190_, lean_object* v_t_191_, lean_object* v_h_192_, lean_object* v_separator_193_){
_start:
{
uint8_t v_t_boxed_194_; lean_object* v_res_195_; 
v_t_boxed_194_ = lean_unbox(v_t_191_);
v_res_195_ = l_Lean_FuzzyMatching_CharType_separator_elim(v_motive_190_, v_t_boxed_194_, v_h_192_, v_separator_193_);
lean_dec(v_separator_193_);
return v_res_195_;
}
}
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_charType(uint32_t v_c_196_){
_start:
{
uint32_t v___x_217_; uint8_t v___x_218_; 
v___x_217_ = 65;
v___x_218_ = lean_uint32_dec_le(v___x_217_, v_c_196_);
if (v___x_218_ == 0)
{
goto v___jp_212_;
}
else
{
uint32_t v___x_219_; uint8_t v___x_220_; 
v___x_219_ = 90;
v___x_220_ = lean_uint32_dec_le(v_c_196_, v___x_219_);
if (v___x_220_ == 0)
{
goto v___jp_212_;
}
else
{
goto v___jp_197_;
}
}
v___jp_197_:
{
uint32_t v___x_198_; uint8_t v___x_199_; 
v___x_198_ = 65;
v___x_199_ = lean_uint32_dec_le(v___x_198_, v_c_196_);
if (v___x_199_ == 0)
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
else
{
uint32_t v___x_201_; uint8_t v___x_202_; 
v___x_201_ = 90;
v___x_202_ = lean_uint32_dec_le(v_c_196_, v___x_201_);
if (v___x_202_ == 0)
{
uint8_t v___x_203_; 
v___x_203_ = 0;
return v___x_203_;
}
else
{
uint8_t v___x_204_; 
v___x_204_ = 1;
return v___x_204_;
}
}
}
v___jp_205_:
{
uint32_t v___x_206_; uint8_t v___x_207_; 
v___x_206_ = 48;
v___x_207_ = lean_uint32_dec_le(v___x_206_, v_c_196_);
if (v___x_207_ == 0)
{
uint8_t v___x_208_; 
v___x_208_ = 2;
return v___x_208_;
}
else
{
uint32_t v___x_209_; uint8_t v___x_210_; 
v___x_209_ = 57;
v___x_210_ = lean_uint32_dec_le(v_c_196_, v___x_209_);
if (v___x_210_ == 0)
{
uint8_t v___x_211_; 
v___x_211_ = 2;
return v___x_211_;
}
else
{
goto v___jp_197_;
}
}
}
v___jp_212_:
{
uint32_t v___x_213_; uint8_t v___x_214_; 
v___x_213_ = 97;
v___x_214_ = lean_uint32_dec_le(v___x_213_, v_c_196_);
if (v___x_214_ == 0)
{
goto v___jp_205_;
}
else
{
uint32_t v___x_215_; uint8_t v___x_216_; 
v___x_215_ = 122;
v___x_216_ = lean_uint32_dec_le(v_c_196_, v___x_215_);
if (v___x_216_ == 0)
{
goto v___jp_205_;
}
else
{
goto v___jp_197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_charType___boxed(lean_object* v_c_221_){
_start:
{
uint32_t v_c_boxed_222_; uint8_t v_res_223_; lean_object* v_r_224_; 
v_c_boxed_222_ = lean_unbox_uint32(v_c_221_);
lean_dec(v_c_221_);
v_res_223_ = l_Lean_FuzzyMatching_charType(v_c_boxed_222_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorIdx___impl(uint8_t v_x_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_box(v_x_225_);
v___x_227_ = lean_obj_tag_nat(v___x_226_);
lean_dec(v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorIdx___impl___boxed(lean_object* v_x_228_){
_start:
{
uint8_t v_x_4__boxed_229_; lean_object* v_res_230_; 
v_x_4__boxed_229_ = lean_unbox(v_x_228_);
v_res_230_ = l_Lean_FuzzyMatching_CharRole_ctorIdx___impl(v_x_4__boxed_229_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___redArg(lean_object* v_k_231_){
_start:
{
lean_inc(v_k_231_);
return v_k_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___redArg___boxed(lean_object* v_k_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_FuzzyMatching_CharRole_ctorElim___redArg(v_k_232_);
lean_dec(v_k_232_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim(lean_object* v_motive_234_, lean_object* v_ctorIdx_235_, uint8_t v_t_236_, lean_object* v_h_237_, lean_object* v_k_238_){
_start:
{
lean_inc(v_k_238_);
return v_k_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_ctorElim___boxed(lean_object* v_motive_239_, lean_object* v_ctorIdx_240_, lean_object* v_t_241_, lean_object* v_h_242_, lean_object* v_k_243_){
_start:
{
uint8_t v_t_boxed_244_; lean_object* v_res_245_; 
v_t_boxed_244_ = lean_unbox(v_t_241_);
v_res_245_ = l_Lean_FuzzyMatching_CharRole_ctorElim(v_motive_239_, v_ctorIdx_240_, v_t_boxed_244_, v_h_242_, v_k_243_);
lean_dec(v_k_243_);
lean_dec(v_ctorIdx_240_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___redArg(lean_object* v_head_246_){
_start:
{
lean_inc(v_head_246_);
return v_head_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___redArg___boxed(lean_object* v_head_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_FuzzyMatching_CharRole_head_elim___redArg(v_head_247_);
lean_dec(v_head_247_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim(lean_object* v_motive_249_, uint8_t v_t_250_, lean_object* v_h_251_, lean_object* v_head_252_){
_start:
{
lean_inc(v_head_252_);
return v_head_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_head_elim___boxed(lean_object* v_motive_253_, lean_object* v_t_254_, lean_object* v_h_255_, lean_object* v_head_256_){
_start:
{
uint8_t v_t_boxed_257_; lean_object* v_res_258_; 
v_t_boxed_257_ = lean_unbox(v_t_254_);
v_res_258_ = l_Lean_FuzzyMatching_CharRole_head_elim(v_motive_253_, v_t_boxed_257_, v_h_255_, v_head_256_);
lean_dec(v_head_256_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___redArg(lean_object* v_tail_259_){
_start:
{
lean_inc(v_tail_259_);
return v_tail_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___redArg___boxed(lean_object* v_tail_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Lean_FuzzyMatching_CharRole_tail_elim___redArg(v_tail_260_);
lean_dec(v_tail_260_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim(lean_object* v_motive_262_, uint8_t v_t_263_, lean_object* v_h_264_, lean_object* v_tail_265_){
_start:
{
lean_inc(v_tail_265_);
return v_tail_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_tail_elim___boxed(lean_object* v_motive_266_, lean_object* v_t_267_, lean_object* v_h_268_, lean_object* v_tail_269_){
_start:
{
uint8_t v_t_boxed_270_; lean_object* v_res_271_; 
v_t_boxed_270_ = lean_unbox(v_t_267_);
v_res_271_ = l_Lean_FuzzyMatching_CharRole_tail_elim(v_motive_266_, v_t_boxed_270_, v_h_268_, v_tail_269_);
lean_dec(v_tail_269_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___redArg(lean_object* v_separator_272_){
_start:
{
lean_inc(v_separator_272_);
return v_separator_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___redArg___boxed(lean_object* v_separator_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_FuzzyMatching_CharRole_separator_elim___redArg(v_separator_273_);
lean_dec(v_separator_273_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim(lean_object* v_motive_275_, uint8_t v_t_276_, lean_object* v_h_277_, lean_object* v_separator_278_){
_start:
{
lean_inc(v_separator_278_);
return v_separator_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_CharRole_separator_elim___boxed(lean_object* v_motive_279_, lean_object* v_t_280_, lean_object* v_h_281_, lean_object* v_separator_282_){
_start:
{
uint8_t v_t_boxed_283_; lean_object* v_res_284_; 
v_t_boxed_283_ = lean_unbox(v_t_280_);
v_res_284_ = l_Lean_FuzzyMatching_CharRole_separator_elim(v_motive_279_, v_t_boxed_283_, v_h_281_, v_separator_282_);
lean_dec(v_separator_282_);
return v_res_284_;
}
}
static uint8_t _init_l_Lean_FuzzyMatching_instInhabitedCharRole_default(void){
_start:
{
uint8_t v___x_285_; 
v___x_285_ = 0;
return v___x_285_;
}
}
static uint8_t _init_l_Lean_FuzzyMatching_instInhabitedCharRole(void){
_start:
{
uint8_t v___x_286_; 
v___x_286_ = 0;
return v___x_286_;
}
}
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_charRole(lean_object* v_prev_x3f_287_, uint8_t v_curr_288_, lean_object* v_next_x3f_289_){
_start:
{
uint8_t v___y_291_; 
if (v_curr_288_ == 2)
{
uint8_t v___x_297_; 
v___x_297_ = 2;
return v___x_297_;
}
else
{
if (lean_obj_tag(v_prev_x3f_287_) == 0)
{
uint8_t v___x_298_; 
v___x_298_ = 0;
return v___x_298_;
}
else
{
lean_object* v_val_299_; uint8_t v___y_301_; uint8_t v___x_304_; 
v_val_299_ = lean_ctor_get(v_prev_x3f_287_, 0);
v___x_304_ = lean_unbox(v_val_299_);
if (v___x_304_ == 2)
{
uint8_t v___x_305_; 
v___x_305_ = 0;
return v___x_305_;
}
else
{
uint8_t v___x_306_; 
v___x_306_ = 0;
if (v_curr_288_ == 0)
{
uint8_t v___x_307_; 
v___x_307_ = 1;
return v___x_307_;
}
else
{
v___y_301_ = v___x_306_;
goto v___jp_300_;
}
}
v___jp_300_:
{
uint8_t v___x_302_; 
v___x_302_ = lean_unbox(v_val_299_);
if (v___x_302_ == 1)
{
v___y_291_ = v___y_301_;
goto v___jp_290_;
}
else
{
uint8_t v___x_303_; 
v___x_303_ = 0;
return v___x_303_;
}
}
}
}
v___jp_290_:
{
if (lean_obj_tag(v_next_x3f_289_) == 0)
{
uint8_t v___x_292_; 
v___x_292_ = 1;
return v___x_292_;
}
else
{
lean_object* v_val_293_; uint8_t v___x_294_; 
v_val_293_ = lean_ctor_get(v_next_x3f_289_, 0);
v___x_294_ = lean_unbox(v_val_293_);
if (v___x_294_ == 0)
{
uint8_t v___x_295_; 
v___x_295_ = 0;
return v___x_295_;
}
else
{
uint8_t v___x_296_; 
v___x_296_ = 1;
return v___x_296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_charRole___boxed(lean_object* v_prev_x3f_308_, lean_object* v_curr_309_, lean_object* v_next_x3f_310_){
_start:
{
uint8_t v_curr_boxed_311_; uint8_t v_res_312_; lean_object* v_r_313_; 
v_curr_boxed_311_ = lean_unbox(v_curr_309_);
v_res_312_ = l_Lean_FuzzyMatching_charRole(v_prev_x3f_308_, v_curr_boxed_311_, v_next_x3f_310_);
lean_dec(v_next_x3f_310_);
lean_dec(v_prev_x3f_308_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg(lean_object* v_string_314_, lean_object* v_range_315_, lean_object* v_b_316_, lean_object* v_i_317_){
_start:
{
lean_object* v_stop_318_; lean_object* v_step_319_; uint8_t v___y_321_; uint8_t v___x_326_; 
v_stop_318_ = lean_ctor_get(v_range_315_, 1);
v_step_319_ = lean_ctor_get(v_range_315_, 2);
v___x_326_ = lean_nat_dec_lt(v_i_317_, v_stop_318_);
if (v___x_326_ == 0)
{
lean_dec(v_i_317_);
return v_b_316_;
}
else
{
lean_object* v___x_327_; lean_object* v___x_328_; uint32_t v___x_329_; uint8_t v___x_330_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_nat_sub(v_i_317_, v___x_327_);
v___x_329_ = lean_string_utf8_get(v_string_314_, v___x_328_);
lean_dec(v___x_328_);
v___x_330_ = l_Lean_FuzzyMatching_charType(v___x_329_);
if (v___x_330_ == 2)
{
uint8_t v___x_331_; 
v___x_331_ = 2;
v___y_321_ = v___x_331_;
goto v___jp_320_;
}
else
{
lean_object* v___x_332_; lean_object* v___x_333_; uint32_t v___x_334_; uint8_t v___x_335_; 
v___x_332_ = lean_unsigned_to_nat(2u);
v___x_333_ = lean_nat_sub(v_i_317_, v___x_332_);
v___x_334_ = lean_string_utf8_get(v_string_314_, v___x_333_);
lean_dec(v___x_333_);
v___x_335_ = l_Lean_FuzzyMatching_charType(v___x_334_);
if (v___x_335_ == 2)
{
uint8_t v___x_336_; 
v___x_336_ = 0;
v___y_321_ = v___x_336_;
goto v___jp_320_;
}
else
{
uint32_t v___x_337_; uint8_t v___x_338_; uint8_t v___y_340_; uint8_t v___y_344_; uint8_t v___x_346_; 
v___x_337_ = lean_string_utf8_get(v_string_314_, v_i_317_);
v___x_338_ = l_Lean_FuzzyMatching_charType(v___x_337_);
v___x_346_ = 0;
if (v___x_330_ == 0)
{
uint8_t v___x_347_; 
v___x_347_ = 1;
v___y_321_ = v___x_347_;
goto v___jp_320_;
}
else
{
v___y_344_ = v___x_346_;
goto v___jp_343_;
}
v___jp_339_:
{
if (v___x_338_ == 0)
{
uint8_t v___x_341_; 
v___x_341_ = 0;
v___y_321_ = v___x_341_;
goto v___jp_320_;
}
else
{
uint8_t v___x_342_; 
v___x_342_ = 1;
v___y_321_ = v___x_342_;
goto v___jp_320_;
}
}
v___jp_343_:
{
if (v___x_335_ == 1)
{
v___y_340_ = v___y_344_;
goto v___jp_339_;
}
else
{
uint8_t v___x_345_; 
v___x_345_ = 0;
v___y_321_ = v___x_345_;
goto v___jp_320_;
}
}
}
}
}
v___jp_320_:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_322_ = lean_box(v___y_321_);
v___x_323_ = lean_array_push(v_b_316_, v___x_322_);
v___x_324_ = lean_nat_add(v_i_317_, v_step_319_);
lean_dec(v_i_317_);
v_b_316_ = v___x_323_;
v_i_317_ = v___x_324_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_string_348_, lean_object* v_range_349_, lean_object* v_b_350_, lean_object* v_i_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg(v_string_348_, v_range_349_, v_b_350_, v_i_351_);
lean_dec_ref(v_range_349_);
lean_dec_ref(v_string_348_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg(lean_object* v_string_353_, lean_object* v_range_354_, lean_object* v_b_355_, lean_object* v_i_356_){
_start:
{
lean_object* v_stop_357_; lean_object* v_step_358_; uint8_t v___y_360_; uint8_t v___x_365_; 
v_stop_357_ = lean_ctor_get(v_range_354_, 1);
v_step_358_ = lean_ctor_get(v_range_354_, 2);
v___x_365_ = lean_nat_dec_lt(v_i_356_, v_stop_357_);
if (v___x_365_ == 0)
{
return v_b_355_;
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; uint32_t v___x_368_; uint8_t v___x_369_; 
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = lean_nat_sub(v_i_356_, v___x_366_);
v___x_368_ = lean_string_utf8_get(v_string_353_, v___x_367_);
lean_dec(v___x_367_);
v___x_369_ = l_Lean_FuzzyMatching_charType(v___x_368_);
if (v___x_369_ == 2)
{
uint8_t v___x_370_; 
v___x_370_ = 2;
v___y_360_ = v___x_370_;
goto v___jp_359_;
}
else
{
lean_object* v___x_371_; lean_object* v___x_372_; uint32_t v___x_373_; uint8_t v___x_374_; 
v___x_371_ = lean_unsigned_to_nat(2u);
v___x_372_ = lean_nat_sub(v_i_356_, v___x_371_);
v___x_373_ = lean_string_utf8_get(v_string_353_, v___x_372_);
lean_dec(v___x_372_);
v___x_374_ = l_Lean_FuzzyMatching_charType(v___x_373_);
if (v___x_374_ == 2)
{
uint8_t v___x_375_; 
v___x_375_ = 0;
v___y_360_ = v___x_375_;
goto v___jp_359_;
}
else
{
uint32_t v___x_376_; uint8_t v___x_377_; uint8_t v___y_379_; uint8_t v___y_383_; uint8_t v___x_385_; 
v___x_376_ = lean_string_utf8_get(v_string_353_, v_i_356_);
v___x_377_ = l_Lean_FuzzyMatching_charType(v___x_376_);
v___x_385_ = 0;
if (v___x_369_ == 0)
{
uint8_t v___x_386_; 
v___x_386_ = 1;
v___y_360_ = v___x_386_;
goto v___jp_359_;
}
else
{
v___y_383_ = v___x_385_;
goto v___jp_382_;
}
v___jp_378_:
{
if (v___x_377_ == 0)
{
uint8_t v___x_380_; 
v___x_380_ = 0;
v___y_360_ = v___x_380_;
goto v___jp_359_;
}
else
{
uint8_t v___x_381_; 
v___x_381_ = 1;
v___y_360_ = v___x_381_;
goto v___jp_359_;
}
}
v___jp_382_:
{
if (v___x_374_ == 1)
{
v___y_379_ = v___y_383_;
goto v___jp_378_;
}
else
{
uint8_t v___x_384_; 
v___x_384_ = 0;
v___y_360_ = v___x_384_;
goto v___jp_359_;
}
}
}
}
}
v___jp_359_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_361_ = lean_box(v___y_360_);
v___x_362_ = lean_array_push(v_b_355_, v___x_361_);
v___x_363_ = lean_nat_add(v_i_356_, v_step_358_);
v___x_364_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg(v_string_353_, v_range_354_, v___x_362_, v___x_363_);
return v___x_364_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg___boxed(lean_object* v_string_387_, lean_object* v_range_388_, lean_object* v_b_389_, lean_object* v_i_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg(v_string_387_, v_range_388_, v_b_389_, v_i_390_);
lean_dec(v_i_390_);
lean_dec_ref(v_range_388_);
lean_dec_ref(v_string_387_);
return v_res_391_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(uint8_t v___x_392_, lean_object* v_prev_x3f_393_, uint32_t v_curr_394_, lean_object* v_next_x3f_395_){
_start:
{
uint8_t v___y_397_; lean_object* v___y_398_; uint8_t v___y_406_; lean_object* v___y_407_; uint8_t v___y_408_; lean_object* v___y_411_; uint8_t v___y_412_; lean_object* v___y_413_; lean_object* v___y_422_; 
if (lean_obj_tag(v_prev_x3f_393_) == 0)
{
lean_object* v___x_436_; 
v___x_436_ = lean_box(0);
v___y_422_ = v___x_436_;
goto v___jp_421_;
}
else
{
lean_object* v_val_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_447_; 
v_val_437_ = lean_ctor_get(v_prev_x3f_393_, 0);
v_isSharedCheck_447_ = !lean_is_exclusive(v_prev_x3f_393_);
if (v_isSharedCheck_447_ == 0)
{
v___x_439_ = v_prev_x3f_393_;
v_isShared_440_ = v_isSharedCheck_447_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_val_437_);
lean_dec(v_prev_x3f_393_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_447_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
uint32_t v___x_441_; uint8_t v___x_442_; lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_441_ = lean_unbox_uint32(v_val_437_);
lean_dec(v_val_437_);
v___x_442_ = l_Lean_FuzzyMatching_charType(v___x_441_);
v___x_443_ = lean_box(v___x_442_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 0, v___x_443_);
v___x_445_ = v___x_439_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_443_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
v___y_422_ = v___x_445_;
goto v___jp_421_;
}
}
}
v___jp_396_:
{
if (lean_obj_tag(v___y_398_) == 0)
{
uint8_t v___x_399_; 
v___x_399_ = 1;
return v___x_399_;
}
else
{
lean_object* v_val_400_; uint8_t v___x_401_; 
v_val_400_ = lean_ctor_get(v___y_398_, 0);
lean_inc(v_val_400_);
lean_dec_ref_known(v___y_398_, 1);
v___x_401_ = lean_unbox(v_val_400_);
lean_dec(v_val_400_);
if (v___x_401_ == 0)
{
if (v___y_397_ == 0)
{
uint8_t v___x_402_; 
v___x_402_ = 0;
return v___x_402_;
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 1;
return v___x_403_;
}
}
else
{
uint8_t v___x_404_; 
v___x_404_ = 1;
return v___x_404_;
}
}
}
v___jp_405_:
{
if (v___y_406_ == 1)
{
v___y_397_ = v___y_408_;
v___y_398_ = v___y_407_;
goto v___jp_396_;
}
else
{
if (v___y_408_ == 0)
{
uint8_t v___x_409_; 
lean_dec(v___y_407_);
v___x_409_ = 0;
return v___x_409_;
}
else
{
v___y_397_ = v___y_408_;
v___y_398_ = v___y_407_;
goto v___jp_396_;
}
}
}
v___jp_410_:
{
if (v___y_412_ == 2)
{
uint8_t v___x_414_; 
lean_dec(v___y_413_);
lean_dec(v___y_411_);
v___x_414_ = 2;
return v___x_414_;
}
else
{
if (lean_obj_tag(v___y_411_) == 0)
{
uint8_t v___x_415_; 
lean_dec(v___y_413_);
v___x_415_ = 0;
return v___x_415_;
}
else
{
lean_object* v_val_416_; uint8_t v___x_417_; 
v_val_416_ = lean_ctor_get(v___y_411_, 0);
lean_inc(v_val_416_);
lean_dec_ref_known(v___y_411_, 1);
v___x_417_ = lean_unbox(v_val_416_);
if (v___x_417_ == 2)
{
uint8_t v___x_418_; 
lean_dec(v_val_416_);
lean_dec(v___y_413_);
v___x_418_ = 0;
return v___x_418_;
}
else
{
if (v___y_412_ == 0)
{
uint8_t v___x_419_; 
lean_dec(v_val_416_);
lean_dec(v___y_413_);
v___x_419_ = 1;
return v___x_419_;
}
else
{
uint8_t v___x_420_; 
v___x_420_ = lean_unbox(v_val_416_);
lean_dec(v_val_416_);
v___y_406_ = v___x_420_;
v___y_407_ = v___y_413_;
v___y_408_ = v___x_392_;
goto v___jp_405_;
}
}
}
}
}
v___jp_421_:
{
uint8_t v___x_423_; 
v___x_423_ = l_Lean_FuzzyMatching_charType(v_curr_394_);
if (lean_obj_tag(v_next_x3f_395_) == 0)
{
lean_object* v___x_424_; 
v___x_424_ = lean_box(0);
v___y_411_ = v___y_422_;
v___y_412_ = v___x_423_;
v___y_413_ = v___x_424_;
goto v___jp_410_;
}
else
{
lean_object* v_val_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_435_; 
v_val_425_ = lean_ctor_get(v_next_x3f_395_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v_next_x3f_395_);
if (v_isSharedCheck_435_ == 0)
{
v___x_427_ = v_next_x3f_395_;
v_isShared_428_ = v_isSharedCheck_435_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_val_425_);
lean_dec(v_next_x3f_395_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_435_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
uint32_t v___x_429_; uint8_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_429_ = lean_unbox_uint32(v_val_425_);
lean_dec(v_val_425_);
v___x_430_ = l_Lean_FuzzyMatching_charType(v___x_429_);
v___x_431_ = lean_box(v___x_430_);
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 0, v___x_431_);
v___x_433_ = v___x_427_;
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
v___y_411_ = v___y_422_;
v___y_412_ = v___x_423_;
v___y_413_ = v___x_433_;
goto v___jp_410_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0___boxed(lean_object* v___x_448_, lean_object* v_prev_x3f_449_, lean_object* v_curr_450_, lean_object* v_next_x3f_451_){
_start:
{
uint8_t v___x_882__boxed_452_; uint32_t v_curr_boxed_453_; uint8_t v_res_454_; lean_object* v_r_455_; 
v___x_882__boxed_452_ = lean_unbox(v___x_448_);
v_curr_boxed_453_ = lean_unbox_uint32(v_curr_450_);
lean_dec(v_curr_450_);
v_res_454_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(v___x_882__boxed_452_, v_prev_x3f_449_, v_curr_boxed_453_, v_next_x3f_451_);
v_r_455_ = lean_box(v_res_454_);
return v_r_455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(lean_object* v_string_458_){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v___x_459_ = lean_string_utf8_byte_size(v_string_458_);
v___x_460_ = lean_unsigned_to_nat(0u);
v___x_461_ = lean_nat_dec_eq(v___x_459_, v___x_460_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_462_ = lean_string_length(v_string_458_);
v___x_463_ = lean_unsigned_to_nat(1u);
v___x_464_ = lean_nat_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v_result_465_; lean_object* v___x_466_; uint32_t v___x_467_; uint32_t v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v_result_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint32_t v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; uint32_t v___x_482_; uint8_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_result_465_ = lean_mk_empty_array_with_capacity(v___x_462_);
v___x_466_ = lean_box(0);
v___x_467_ = lean_string_utf8_get(v_string_458_, v___x_460_);
v___x_468_ = lean_string_utf8_get(v_string_458_, v___x_463_);
v___x_469_ = lean_box_uint32(v___x_468_);
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
v___x_471_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(v___x_461_, v___x_466_, v___x_467_, v___x_470_);
v___x_472_ = lean_box(v___x_471_);
v_result_473_ = lean_array_push(v_result_465_, v___x_472_);
v___x_474_ = lean_unsigned_to_nat(2u);
v___x_475_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
lean_ctor_set(v___x_475_, 1, v___x_462_);
lean_ctor_set(v___x_475_, 2, v___x_463_);
v___x_476_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg(v_string_458_, v___x_475_, v_result_473_, v___x_474_);
lean_dec_ref_known(v___x_475_, 3);
v___x_477_ = lean_nat_sub(v___x_462_, v___x_474_);
v___x_478_ = lean_string_utf8_get(v_string_458_, v___x_477_);
lean_dec(v___x_477_);
v___x_479_ = lean_box_uint32(v___x_478_);
v___x_480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
v___x_481_ = lean_nat_sub(v___x_462_, v___x_463_);
v___x_482_ = lean_string_utf8_get(v_string_458_, v___x_481_);
lean_dec(v___x_481_);
v___x_483_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(v___x_461_, v___x_480_, v___x_482_, v___x_466_);
v___x_484_ = lean_box(v___x_483_);
v___x_485_ = lean_array_push(v___x_476_, v___x_484_);
return v___x_485_;
}
else
{
lean_object* v___x_486_; uint32_t v___x_487_; uint8_t v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_486_ = lean_box(0);
v___x_487_ = lean_string_utf8_get(v_string_458_, v___x_460_);
v___x_488_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___lam__0(v___x_461_, v___x_486_, v___x_487_, v___x_486_);
v___x_489_ = lean_mk_empty_array_with_capacity(v___x_463_);
v___x_490_ = lean_box(v___x_488_);
v___x_491_ = lean_array_push(v___x_489_, v___x_490_);
return v___x_491_;
}
}
else
{
lean_object* v___x_492_; 
v___x_492_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___closed__0));
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0___boxed(lean_object* v_string_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(v_string_493_);
lean_dec_ref(v_string_493_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo(lean_object* v_s_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(v_s_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo___boxed(lean_object* v_s_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo(v_s_497_);
lean_dec_ref(v_s_497_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0(lean_object* v_string_499_, lean_object* v_range_500_, lean_object* v_b_501_, lean_object* v_i_502_, lean_object* v_hs_503_, lean_object* v_hl_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___redArg(v_string_499_, v_range_500_, v_b_501_, v_i_502_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0___boxed(lean_object* v_string_506_, lean_object* v_range_507_, lean_object* v_b_508_, lean_object* v_i_509_, lean_object* v_hs_510_, lean_object* v_hl_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0(v_string_506_, v_range_507_, v_b_508_, v_i_509_, v_hs_510_, v_hl_511_);
lean_dec(v_i_509_);
lean_dec_ref(v_range_507_);
lean_dec_ref(v_string_506_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1(lean_object* v_string_513_, lean_object* v_range_514_, lean_object* v_b_515_, lean_object* v_i_516_, lean_object* v_hs_517_, lean_object* v_hl_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___redArg(v_string_513_, v_range_514_, v_b_515_, v_i_516_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_string_520_, lean_object* v_range_521_, lean_object* v_b_522_, lean_object* v_i_523_, lean_object* v_hs_524_, lean_object* v_hl_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0_spec__0_spec__1(v_string_520_, v_range_521_, v_b_522_, v_i_523_, v_hs_524_, v_hl_525_);
lean_dec_ref(v_range_521_);
lean_dec_ref(v_string_520_);
return v_res_526_;
}
}
static uint16_t _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0(void){
_start:
{
lean_object* v___x_527_; uint16_t v___x_528_; 
v___x_527_ = lean_unsigned_to_nat(0u);
v___x_528_ = lean_int16_of_nat(v___x_527_);
return v___x_528_;
}
}
static uint16_t _init_l_Lean_FuzzyMatching_instInhabitedScore_default(void){
_start:
{
uint16_t v___x_529_; 
v___x_529_ = lean_uint16_once(&l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0, &l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once, _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0);
return v___x_529_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_instInhabitedScore(void){
_start:
{
uint16_t v___x_530_; 
v___x_530_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
return v___x_530_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0(void){
_start:
{
lean_object* v___x_531_; uint16_t v___x_532_; 
v___x_531_ = lean_unsigned_to_nat(32768u);
v___x_532_ = lean_int16_of_nat(v___x_531_);
return v___x_532_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1(void){
_start:
{
uint16_t v___x_533_; uint16_t v___x_534_; 
v___x_533_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__0);
v___x_534_ = lean_int16_neg(v___x_533_);
return v___x_534_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful(void){
_start:
{
uint16_t v___x_535_; 
v___x_535_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
return v___x_535_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_isAwful(uint16_t v_x_536_){
_start:
{
uint16_t v___x_537_; uint8_t v___x_538_; 
v___x_537_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_538_ = lean_int16_dec_le(v_x_536_, v___x_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_isAwful___boxed(lean_object* v_x_539_){
_start:
{
uint16_t v_x_boxed_540_; uint8_t v_res_541_; lean_object* v_r_542_; 
v_x_boxed_540_ = lean_unbox(v_x_539_);
v_res_541_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_isAwful(v_x_boxed_540_);
v_r_542_ = lean_box(v_res_541_);
return v_r_542_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map(uint16_t v_x_543_, lean_object* v_f_544_){
_start:
{
uint16_t v___x_545_; uint8_t v___x_546_; 
v___x_545_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_546_ = lean_int16_dec_le(v_x_543_, v___x_545_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; lean_object* v___x_548_; uint16_t v___x_549_; 
v___x_547_ = lean_box(v_x_543_);
v___x_548_ = lean_apply_1(v_f_544_, v___x_547_);
v___x_549_ = lean_unbox(v___x_548_);
return v___x_549_;
}
else
{
lean_dec_ref(v_f_544_);
return v_x_543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___boxed(lean_object* v_x_550_, lean_object* v_f_551_){
_start:
{
uint16_t v_x_boxed_552_; uint16_t v_res_553_; lean_object* v_r_554_; 
v_x_boxed_552_ = lean_unbox(v_x_550_);
v_res_553_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map(v_x_boxed_552_, v_f_551_);
v_r_554_ = lean_box(v_res_553_);
return v_r_554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt16_x3f(uint16_t v_x_555_){
_start:
{
uint16_t v___x_556_; uint8_t v___x_557_; 
v___x_556_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_557_ = lean_int16_dec_le(v_x_555_, v___x_556_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = lean_box(v_x_555_);
v___x_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_559_, 0, v___x_558_);
return v___x_559_;
}
else
{
lean_object* v___x_560_; 
v___x_560_ = lean_box(0);
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt16_x3f___boxed(lean_object* v_x_561_){
_start:
{
uint16_t v_x_boxed_562_; lean_object* v_res_563_; 
v_x_boxed_562_ = lean_unbox(v_x_561_);
v_res_563_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt16_x3f(v_x_boxed_562_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt_x3f(uint16_t v_x_564_){
_start:
{
uint16_t v___x_565_; uint8_t v___x_566_; 
v___x_565_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_566_ = lean_int16_dec_le(v_x_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = lean_int16_to_int(v_x_564_);
v___x_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; 
v___x_569_ = lean_box(0);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt_x3f___boxed(lean_object* v_x_570_){
_start:
{
uint16_t v_x_boxed_571_; lean_object* v_res_572_; 
v_x_boxed_571_ = lean_unbox(v_x_570_);
v_res_572_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_toInt_x3f(v_x_boxed_571_);
return v_res_572_;
}
}
static lean_object* _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_576_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__2));
v___x_577_ = lean_unsigned_to_nat(2u);
v___x_578_ = lean_unsigned_to_nat(127u);
v___x_579_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__1));
v___x_580_ = ((lean_object*)(l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__0));
v___x_581_ = l_mkPanicMessageWithDecl(v___x_580_, v___x_579_, v___x_578_, v___x_577_, v___x_576_);
return v___x_581_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21(uint16_t v_x_582_){
_start:
{
uint16_t v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_584_ = lean_int16_dec_eq(v_x_582_, v___x_583_);
if (v___x_584_ == 0)
{
return v_x_582_;
}
else
{
uint16_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint16_t v___x_589_; 
v___x_585_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_586_ = lean_obj_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3);
v___x_587_ = lean_box(v___x_585_);
v___x_588_ = l_panic___redArg(v___x_587_, v___x_586_);
lean_dec(v___x_587_);
v___x_589_ = lean_unbox(v___x_588_);
lean_dec(v___x_588_);
return v___x_589_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___boxed(lean_object* v_x_590_){
_start:
{
uint16_t v_x_boxed_591_; uint16_t v_res_592_; lean_object* v_r_593_; 
v_x_boxed_591_ = lean_unbox(v_x_590_);
v_res_592_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21(v_x_boxed_591_);
v_r_593_ = lean_box(v_res_592_);
return v_r_593_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_selectBest(uint16_t v_missScore_594_, uint16_t v_matchScore_595_){
_start:
{
uint8_t v___x_596_; 
v___x_596_ = lean_int16_dec_le(v_missScore_594_, v_matchScore_595_);
if (v___x_596_ == 0)
{
return v_missScore_594_;
}
else
{
return v_matchScore_595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_selectBest___boxed(lean_object* v_missScore_597_, lean_object* v_matchScore_598_){
_start:
{
uint16_t v_missScore_boxed_599_; uint16_t v_matchScore_boxed_600_; uint16_t v_res_601_; lean_object* v_r_602_; 
v_missScore_boxed_599_ = lean_unbox(v_missScore_597_);
v_matchScore_boxed_600_ = lean_unbox(v_matchScore_598_);
v_res_601_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_selectBest(v_missScore_boxed_599_, v_matchScore_boxed_600_);
v_r_602_ = lean_box(v_res_601_);
return v_r_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getDoubleIdx(lean_object* v_word_603_, lean_object* v_patternIdx_604_, lean_object* v_wordIdx_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_606_ = lean_string_length(v_word_603_);
v___x_607_ = lean_nat_mul(v_patternIdx_604_, v___x_606_);
v___x_608_ = lean_unsigned_to_nat(2u);
v___x_609_ = lean_nat_mul(v___x_607_, v___x_608_);
lean_dec(v___x_607_);
v___x_610_ = lean_nat_mul(v_wordIdx_605_, v___x_608_);
v___x_611_ = lean_nat_add(v___x_609_, v___x_610_);
lean_dec(v___x_610_);
lean_dec(v___x_609_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getDoubleIdx___boxed(lean_object* v_word_612_, lean_object* v_patternIdx_613_, lean_object* v_wordIdx_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getDoubleIdx(v_word_612_, v_patternIdx_613_, v_wordIdx_614_);
lean_dec(v_wordIdx_614_);
lean_dec(v_patternIdx_613_);
lean_dec_ref(v_word_612_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getIdx(lean_object* v_word_616_, lean_object* v_patternIdx_617_, lean_object* v_wordIdx_618_){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_619_ = lean_string_length(v_word_616_);
v___x_620_ = lean_nat_mul(v_patternIdx_617_, v___x_619_);
v___x_621_ = lean_nat_add(v___x_620_, v_wordIdx_618_);
lean_dec(v___x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getIdx___boxed(lean_object* v_word_622_, lean_object* v_patternIdx_623_, lean_object* v_wordIdx_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getIdx(v_word_622_, v_patternIdx_623_, v_wordIdx_624_);
lean_dec(v_wordIdx_624_);
lean_dec(v_patternIdx_623_);
lean_dec_ref(v_word_622_);
return v_res_625_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMiss(lean_object* v_word_626_, lean_object* v_result_627_, lean_object* v_patternIdx_628_, lean_object* v_wordIdx_629_){
_start:
{
uint16_t v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint16_t v___x_639_; 
v___x_630_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_631_ = lean_string_length(v_word_626_);
v___x_632_ = lean_nat_mul(v_patternIdx_628_, v___x_631_);
v___x_633_ = lean_unsigned_to_nat(2u);
v___x_634_ = lean_nat_mul(v___x_632_, v___x_633_);
lean_dec(v___x_632_);
v___x_635_ = lean_nat_mul(v_wordIdx_629_, v___x_633_);
v___x_636_ = lean_nat_add(v___x_634_, v___x_635_);
lean_dec(v___x_635_);
lean_dec(v___x_634_);
v___x_637_ = lean_box(v___x_630_);
v___x_638_ = lean_array_get(v___x_637_, v_result_627_, v___x_636_);
lean_dec(v___x_636_);
lean_dec(v___x_637_);
v___x_639_ = lean_unbox(v___x_638_);
lean_dec(v___x_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMiss___boxed(lean_object* v_word_640_, lean_object* v_result_641_, lean_object* v_patternIdx_642_, lean_object* v_wordIdx_643_){
_start:
{
uint16_t v_res_644_; lean_object* v_r_645_; 
v_res_644_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMiss(v_word_640_, v_result_641_, v_patternIdx_642_, v_wordIdx_643_);
lean_dec(v_wordIdx_643_);
lean_dec(v_patternIdx_642_);
lean_dec_ref(v_result_641_);
lean_dec_ref(v_word_640_);
v_r_645_ = lean_box(v_res_644_);
return v_r_645_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMatch(lean_object* v_word_646_, lean_object* v_result_647_, lean_object* v_patternIdx_648_, lean_object* v_wordIdx_649_){
_start:
{
uint16_t v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint16_t v___x_661_; 
v___x_650_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_651_ = lean_string_length(v_word_646_);
v___x_652_ = lean_nat_mul(v_patternIdx_648_, v___x_651_);
v___x_653_ = lean_unsigned_to_nat(2u);
v___x_654_ = lean_nat_mul(v___x_652_, v___x_653_);
lean_dec(v___x_652_);
v___x_655_ = lean_nat_mul(v_wordIdx_649_, v___x_653_);
v___x_656_ = lean_nat_add(v___x_654_, v___x_655_);
lean_dec(v___x_655_);
lean_dec(v___x_654_);
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_nat_add(v___x_656_, v___x_657_);
lean_dec(v___x_656_);
v___x_659_ = lean_box(v___x_650_);
v___x_660_ = lean_array_get(v___x_659_, v_result_647_, v___x_658_);
lean_dec(v___x_658_);
lean_dec(v___x_659_);
v___x_661_ = lean_unbox(v___x_660_);
lean_dec(v___x_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMatch___boxed(lean_object* v_word_662_, lean_object* v_result_663_, lean_object* v_patternIdx_664_, lean_object* v_wordIdx_665_){
_start:
{
uint16_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_getMatch(v_word_662_, v_result_663_, v_patternIdx_664_, v_wordIdx_665_);
lean_dec(v_wordIdx_665_);
lean_dec(v_patternIdx_664_);
lean_dec_ref(v_result_663_);
lean_dec_ref(v_word_662_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_set(lean_object* v_word_668_, lean_object* v_result_669_, lean_object* v_patternIdx_670_, lean_object* v_wordIdx_671_, uint16_t v_missValue_672_, uint16_t v_matchValue_673_){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v_idx_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_674_ = lean_string_length(v_word_668_);
v___x_675_ = lean_nat_mul(v_patternIdx_670_, v___x_674_);
v___x_676_ = lean_unsigned_to_nat(2u);
v___x_677_ = lean_nat_mul(v___x_675_, v___x_676_);
lean_dec(v___x_675_);
v___x_678_ = lean_nat_mul(v_wordIdx_671_, v___x_676_);
v_idx_679_ = lean_nat_add(v___x_677_, v___x_678_);
lean_dec(v___x_678_);
lean_dec(v___x_677_);
v___x_680_ = lean_box(v_missValue_672_);
v___x_681_ = lean_array_set(v_result_669_, v_idx_679_, v___x_680_);
v___x_682_ = lean_unsigned_to_nat(1u);
v___x_683_ = lean_nat_add(v_idx_679_, v___x_682_);
lean_dec(v_idx_679_);
v___x_684_ = lean_box(v_matchValue_673_);
v___x_685_ = lean_array_set(v___x_681_, v___x_683_, v___x_684_);
lean_dec(v___x_683_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_set___boxed(lean_object* v_word_686_, lean_object* v_result_687_, lean_object* v_patternIdx_688_, lean_object* v_wordIdx_689_, lean_object* v_missValue_690_, lean_object* v_matchValue_691_){
_start:
{
uint16_t v_missValue_boxed_692_; uint16_t v_matchValue_boxed_693_; lean_object* v_res_694_; 
v_missValue_boxed_692_ = lean_unbox(v_missValue_690_);
v_matchValue_boxed_693_ = lean_unbox(v_matchValue_691_);
v_res_694_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_set(v_word_686_, v_result_687_, v_patternIdx_688_, v_wordIdx_689_, v_missValue_boxed_692_, v_matchValue_boxed_693_);
lean_dec(v_wordIdx_689_);
lean_dec(v_patternIdx_688_);
lean_dec_ref(v_word_686_);
return v_res_694_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0(void){
_start:
{
lean_object* v___x_695_; uint16_t v___x_696_; 
v___x_695_ = lean_unsigned_to_nat(1u);
v___x_696_ = lean_int16_of_nat(v___x_695_);
return v___x_696_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1(void){
_start:
{
lean_object* v___x_697_; uint16_t v___x_698_; 
v___x_697_ = lean_unsigned_to_nat(3u);
v___x_698_ = lean_int16_of_nat(v___x_697_);
return v___x_698_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty(uint8_t v_wordRole_699_, uint8_t v_wordStart_700_){
_start:
{
if (v_wordStart_700_ == 0)
{
if (v_wordRole_699_ == 0)
{
uint16_t v___x_703_; 
v___x_703_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
return v___x_703_;
}
else
{
goto v___jp_701_;
}
}
else
{
uint16_t v___x_704_; 
v___x_704_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1);
return v___x_704_;
}
v___jp_701_:
{
uint16_t v___x_702_; 
v___x_702_ = lean_uint16_once(&l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0, &l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once, _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0);
return v___x_702_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___boxed(lean_object* v_wordRole_705_, lean_object* v_wordStart_706_){
_start:
{
uint8_t v_wordRole_boxed_707_; uint8_t v_wordStart_boxed_708_; uint16_t v_res_709_; lean_object* v_r_710_; 
v_wordRole_boxed_707_ = lean_unbox(v_wordRole_705_);
v_wordStart_boxed_708_ = lean_unbox(v_wordStart_706_);
v_res_709_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty(v_wordRole_boxed_707_, v_wordStart_boxed_708_);
v_r_710_ = lean_box(v_res_709_);
return v_r_710_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch(uint32_t v_patternChar_711_, uint32_t v_wordChar_712_, uint8_t v_patternRole_713_, uint8_t v_wordRole_714_){
_start:
{
uint32_t v___y_716_; uint32_t v___y_717_; uint32_t v___y_721_; uint32_t v___x_728_; uint8_t v___x_729_; 
v___x_728_ = 65;
v___x_729_ = lean_uint32_dec_le(v___x_728_, v_patternChar_711_);
if (v___x_729_ == 0)
{
v___y_721_ = v_patternChar_711_;
goto v___jp_720_;
}
else
{
uint32_t v___x_730_; uint8_t v___x_731_; 
v___x_730_ = 90;
v___x_731_ = lean_uint32_dec_le(v_patternChar_711_, v___x_730_);
if (v___x_731_ == 0)
{
v___y_721_ = v_patternChar_711_;
goto v___jp_720_;
}
else
{
uint32_t v___x_732_; uint32_t v___x_733_; 
v___x_732_ = 32;
v___x_733_ = lean_uint32_add(v_patternChar_711_, v___x_732_);
v___y_721_ = v___x_733_;
goto v___jp_720_;
}
}
v___jp_715_:
{
uint8_t v___x_718_; 
v___x_718_ = lean_uint32_dec_eq(v___y_716_, v___y_717_);
if (v___x_718_ == 0)
{
return v___x_718_;
}
else
{
if (v_patternRole_713_ == 0)
{
uint8_t v___x_719_; 
v___x_719_ = 0;
if (v_wordRole_714_ == 0)
{
return v___x_718_;
}
else
{
return v___x_719_;
}
}
else
{
return v___x_718_;
}
}
}
v___jp_720_:
{
uint32_t v___x_722_; uint8_t v___x_723_; 
v___x_722_ = 65;
v___x_723_ = lean_uint32_dec_le(v___x_722_, v_wordChar_712_);
if (v___x_723_ == 0)
{
v___y_716_ = v___y_721_;
v___y_717_ = v_wordChar_712_;
goto v___jp_715_;
}
else
{
uint32_t v___x_724_; uint8_t v___x_725_; 
v___x_724_ = 90;
v___x_725_ = lean_uint32_dec_le(v_wordChar_712_, v___x_724_);
if (v___x_725_ == 0)
{
v___y_716_ = v___y_721_;
v___y_717_ = v_wordChar_712_;
goto v___jp_715_;
}
else
{
uint32_t v___x_726_; uint32_t v___x_727_; 
v___x_726_ = 32;
v___x_727_ = lean_uint32_add(v_wordChar_712_, v___x_726_);
v___y_716_ = v___y_721_;
v___y_717_ = v___x_727_;
goto v___jp_715_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch___boxed(lean_object* v_patternChar_734_, lean_object* v_wordChar_735_, lean_object* v_patternRole_736_, lean_object* v_wordRole_737_){
_start:
{
uint32_t v_patternChar_boxed_738_; uint32_t v_wordChar_boxed_739_; uint8_t v_patternRole_boxed_740_; uint8_t v_wordRole_boxed_741_; uint8_t v_res_742_; lean_object* v_r_743_; 
v_patternChar_boxed_738_ = lean_unbox_uint32(v_patternChar_734_);
lean_dec(v_patternChar_734_);
v_wordChar_boxed_739_ = lean_unbox_uint32(v_wordChar_735_);
lean_dec(v_wordChar_735_);
v_patternRole_boxed_740_ = lean_unbox(v_patternRole_736_);
v_wordRole_boxed_741_ = lean_unbox(v_wordRole_737_);
v_res_742_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch(v_patternChar_boxed_738_, v_wordChar_boxed_739_, v_patternRole_boxed_740_, v_wordRole_boxed_741_);
v_r_743_ = lean_box(v_res_742_);
return v_r_743_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0(void){
_start:
{
lean_object* v___x_744_; uint16_t v___x_745_; 
v___x_744_ = lean_unsigned_to_nat(2u);
v___x_745_ = lean_int16_of_nat(v___x_744_);
return v___x_745_;
}
}
static uint16_t _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1(void){
_start:
{
uint16_t v_score_746_; uint16_t v_score_747_; 
v_score_746_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v_score_747_ = lean_int16_add(v_score_746_, v_score_746_);
return v_score_747_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(lean_object* v_pattern_748_, lean_object* v_word_749_, lean_object* v_patternIdx_750_, lean_object* v_wordIdx_751_, uint8_t v_patternRole_752_, uint8_t v_wordRole_753_, uint16_t v_consecutive_754_){
_start:
{
uint16_t v_score_756_; uint16_t v_score_761_; lean_object* v___x_766_; uint16_t v_score_768_; uint16_t v_score_777_; uint32_t v___x_780_; uint32_t v___x_781_; uint8_t v___x_782_; 
v___x_766_ = lean_unsigned_to_nat(1u);
v_score_777_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v___x_780_ = lean_string_utf8_get(v_pattern_748_, v_patternIdx_750_);
v___x_781_ = lean_string_utf8_get(v_word_749_, v_wordIdx_751_);
v___x_782_ = lean_uint32_dec_eq(v___x_780_, v___x_781_);
if (v___x_782_ == 0)
{
if (v_patternRole_752_ == 0)
{
if (v_wordRole_753_ == 0)
{
goto v___jp_778_;
}
else
{
v_score_768_ = v_score_777_;
goto v___jp_767_;
}
}
else
{
v_score_768_ = v_score_777_;
goto v___jp_767_;
}
}
else
{
goto v___jp_778_;
}
v___jp_755_:
{
uint16_t v___x_757_; uint8_t v___x_758_; 
v___x_757_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_758_ = lean_int16_dec_le(v_consecutive_754_, v___x_757_);
if (v___x_758_ == 0)
{
uint16_t v_score_759_; 
v_score_759_ = lean_int16_add(v_score_756_, v_consecutive_754_);
return v_score_759_;
}
else
{
return v_score_756_;
}
}
v___jp_760_:
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = lean_nat_dec_eq(v_wordIdx_751_, v___x_762_);
if (v___x_763_ == 0)
{
v_score_756_ = v_score_761_;
goto v___jp_755_;
}
else
{
uint16_t v___x_764_; uint16_t v_score_765_; 
v___x_764_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__1);
v_score_765_ = lean_int16_add(v_score_761_, v___x_764_);
v_score_756_ = v_score_765_;
goto v___jp_755_;
}
}
v___jp_767_:
{
lean_object* v___x_769_; lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_769_ = lean_string_length(v_word_749_);
v___x_770_ = lean_nat_sub(v___x_769_, v___x_766_);
v___x_771_ = lean_nat_dec_eq(v_wordIdx_751_, v___x_770_);
lean_dec(v___x_770_);
if (v___x_771_ == 0)
{
v_score_761_ = v_score_768_;
goto v___jp_760_;
}
else
{
lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_772_ = lean_string_length(v_pattern_748_);
v___x_773_ = lean_nat_sub(v___x_772_, v___x_766_);
v___x_774_ = lean_nat_dec_eq(v_patternIdx_750_, v___x_773_);
lean_dec(v___x_773_);
if (v___x_774_ == 0)
{
v_score_761_ = v_score_768_;
goto v___jp_760_;
}
else
{
uint16_t v___x_775_; uint16_t v_score_776_; 
v___x_775_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__0);
v_score_776_ = lean_int16_add(v_score_768_, v___x_775_);
v_score_761_ = v_score_776_;
goto v___jp_760_;
}
}
}
v___jp_778_:
{
uint16_t v_score_779_; 
v_score_779_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___closed__1);
v_score_768_ = v_score_779_;
goto v___jp_767_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult___boxed(lean_object* v_pattern_783_, lean_object* v_word_784_, lean_object* v_patternIdx_785_, lean_object* v_wordIdx_786_, lean_object* v_patternRole_787_, lean_object* v_wordRole_788_, lean_object* v_consecutive_789_){
_start:
{
uint8_t v_patternRole_boxed_790_; uint8_t v_wordRole_boxed_791_; uint16_t v_consecutive_boxed_792_; uint16_t v_res_793_; lean_object* v_r_794_; 
v_patternRole_boxed_790_ = lean_unbox(v_patternRole_787_);
v_wordRole_boxed_791_ = lean_unbox(v_wordRole_788_);
v_consecutive_boxed_792_ = lean_unbox(v_consecutive_789_);
v_res_793_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(v_pattern_783_, v_word_784_, v_patternIdx_785_, v_wordIdx_786_, v_patternRole_boxed_790_, v_wordRole_boxed_791_, v_consecutive_boxed_792_);
lean_dec(v_wordIdx_786_);
lean_dec(v_patternIdx_785_);
lean_dec_ref(v_word_784_);
lean_dec_ref(v_pattern_783_);
v_r_794_ = lean_box(v_res_793_);
return v_r_794_;
}
}
LEAN_EXPORT uint16_t l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1(lean_object* v_msg_795_){
_start:
{
uint16_t v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint16_t v___x_799_; 
v___x_796_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_797_ = lean_box(v___x_796_);
v___x_798_ = lean_panic_fn_borrowed(v___x_797_, v_msg_795_);
lean_dec(v___x_797_);
v___x_799_ = lean_unbox(v___x_798_);
lean_dec(v___x_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1___boxed(lean_object* v_msg_800_){
_start:
{
uint16_t v_res_801_; lean_object* v_r_802_; 
v_res_801_ = l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1(v_msg_800_);
v_r_802_ = lean_box(v_res_801_);
return v_r_802_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2(lean_object* v___x_803_, lean_object* v_a_804_, uint16_t v_x_805_){
_start:
{
uint16_t v___x_806_; uint8_t v___x_807_; 
v___x_806_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_807_ = lean_int16_dec_le(v_x_805_, v___x_806_);
if (v___x_807_ == 0)
{
uint8_t v___x_808_; 
v___x_808_ = lean_nat_dec_le(v___x_803_, v_a_804_);
if (v___x_808_ == 0)
{
return v_x_805_;
}
else
{
uint16_t v___x_809_; uint16_t v___x_810_; 
v___x_809_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v___x_810_ = lean_int16_add(v_x_805_, v___x_809_);
return v___x_810_;
}
}
else
{
return v_x_805_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2___boxed(lean_object* v___x_811_, lean_object* v_a_812_, lean_object* v_x_813_){
_start:
{
uint16_t v_x_boxed_814_; uint16_t v_res_815_; lean_object* v_r_816_; 
v_x_boxed_814_ = lean_unbox(v_x_813_);
v_res_815_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2(v___x_811_, v_a_812_, v_x_boxed_814_);
lean_dec(v_a_812_);
lean_dec(v___x_811_);
v_r_816_ = lean_box(v_res_815_);
return v_r_816_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3(lean_object* v_pattern_817_, lean_object* v_word_818_, lean_object* v_a_819_, lean_object* v_a_820_, uint8_t v___x_821_, uint8_t v___x_822_, lean_object* v___x_823_, uint16_t v_x_824_){
_start:
{
uint16_t v_matchScore_825_; uint8_t v___x_826_; 
v_matchScore_825_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_826_ = lean_int16_dec_le(v_x_824_, v_matchScore_825_);
if (v___x_826_ == 0)
{
uint16_t v___x_827_; uint16_t v___x_828_; uint16_t v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; uint16_t v___x_832_; uint16_t v___x_833_; 
v___x_827_ = l_instInhabitedInt16;
v___x_828_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(v_pattern_817_, v_word_818_, v_a_819_, v_a_820_, v___x_821_, v___x_822_, v_matchScore_825_);
v___x_829_ = lean_int16_add(v_x_824_, v___x_828_);
v___x_830_ = lean_box(v___x_827_);
v___x_831_ = lean_array_get(v___x_830_, v___x_823_, v_a_820_);
lean_dec(v___x_830_);
v___x_832_ = lean_unbox(v___x_831_);
lean_dec(v___x_831_);
v___x_833_ = lean_int16_sub(v___x_829_, v___x_832_);
return v___x_833_;
}
else
{
return v_x_824_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3___boxed(lean_object* v_pattern_834_, lean_object* v_word_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v___x_838_, lean_object* v___x_839_, lean_object* v___x_840_, lean_object* v_x_841_){
_start:
{
uint8_t v___x_3026__boxed_842_; uint8_t v___x_3027__boxed_843_; uint16_t v_x_boxed_844_; uint16_t v_res_845_; lean_object* v_r_846_; 
v___x_3026__boxed_842_ = lean_unbox(v___x_838_);
v___x_3027__boxed_843_ = lean_unbox(v___x_839_);
v_x_boxed_844_ = lean_unbox(v_x_841_);
v_res_845_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3(v_pattern_834_, v_word_835_, v_a_836_, v_a_837_, v___x_3026__boxed_842_, v___x_3027__boxed_843_, v___x_840_, v_x_boxed_844_);
lean_dec_ref(v___x_840_);
lean_dec(v_a_837_);
lean_dec(v_a_836_);
lean_dec_ref(v_word_835_);
lean_dec_ref(v_pattern_834_);
v_r_846_ = lean_box(v_res_845_);
return v_r_846_;
}
}
LEAN_EXPORT uint16_t l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4(lean_object* v_pattern_847_, lean_object* v_word_848_, lean_object* v_a_849_, lean_object* v_a_850_, uint8_t v___x_851_, uint8_t v___x_852_, uint16_t v___x_853_, uint16_t v_x_854_){
_start:
{
uint16_t v___y_856_; uint16_t v___x_859_; uint8_t v___x_860_; 
v___x_859_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_860_ = lean_int16_dec_le(v_x_854_, v___x_859_);
if (v___x_860_ == 0)
{
uint8_t v___x_861_; 
v___x_861_ = lean_int16_dec_eq(v___x_853_, v___x_859_);
if (v___x_861_ == 0)
{
v___y_856_ = v___x_853_;
goto v___jp_855_;
}
else
{
lean_object* v___x_862_; uint16_t v___x_863_; 
v___x_862_ = lean_obj_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3);
v___x_863_ = l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1(v___x_862_);
v___y_856_ = v___x_863_;
goto v___jp_855_;
}
}
else
{
return v_x_854_;
}
v___jp_855_:
{
uint16_t v___x_857_; uint16_t v___x_858_; 
v___x_857_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(v_pattern_847_, v_word_848_, v_a_849_, v_a_850_, v___x_851_, v___x_852_, v___y_856_);
v___x_858_ = lean_int16_add(v_x_854_, v___x_857_);
return v___x_858_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4___boxed(lean_object* v_pattern_864_, lean_object* v_word_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v___x_868_, lean_object* v___x_869_, lean_object* v___x_870_, lean_object* v_x_871_){
_start:
{
uint8_t v___x_3066__boxed_872_; uint8_t v___x_3067__boxed_873_; uint16_t v___x_3068__boxed_874_; uint16_t v_x_boxed_875_; uint16_t v_res_876_; lean_object* v_r_877_; 
v___x_3066__boxed_872_ = lean_unbox(v___x_868_);
v___x_3067__boxed_873_ = lean_unbox(v___x_869_);
v___x_3068__boxed_874_ = lean_unbox(v___x_870_);
v_x_boxed_875_ = lean_unbox(v_x_871_);
v_res_876_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4(v_pattern_864_, v_word_865_, v_a_866_, v_a_867_, v___x_3066__boxed_872_, v___x_3067__boxed_873_, v___x_3068__boxed_874_, v_x_boxed_875_);
lean_dec(v_a_867_);
lean_dec(v_a_866_);
lean_dec_ref(v_word_865_);
lean_dec_ref(v_pattern_864_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(lean_object* v_word_878_, lean_object* v_a_879_, lean_object* v_pattern_880_, lean_object* v_patternRoles_881_, lean_object* v_wordRoles_882_, lean_object* v___x_883_, lean_object* v___x_884_, lean_object* v_range_885_, lean_object* v_b_886_, lean_object* v_i_887_){
_start:
{
lean_object* v_stop_888_; lean_object* v_step_889_; uint8_t v___x_890_; 
v_stop_888_ = lean_ctor_get(v_range_885_, 1);
v_step_889_ = lean_ctor_get(v_range_885_, 2);
v___x_890_ = lean_nat_dec_lt(v_i_887_, v_stop_888_);
if (v___x_890_ == 0)
{
lean_dec(v_i_887_);
return v_b_886_;
}
else
{
lean_object* v_fst_891_; lean_object* v_snd_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_1005_; 
v_fst_891_ = lean_ctor_get(v_b_886_, 0);
v_snd_892_ = lean_ctor_get(v_b_886_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_b_886_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_894_ = v_b_886_;
v_isShared_895_ = v_isSharedCheck_1005_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_snd_892_);
lean_inc(v_fst_891_);
lean_dec(v_b_886_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_1005_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
uint8_t v___x_896_; uint16_t v_matchScore_897_; uint16_t v___x_898_; lean_object* v___x_899_; uint16_t v___y_901_; lean_object* v_runLengths_902_; uint16_t v_matchScore_903_; uint16_t v___y_921_; lean_object* v___y_922_; uint16_t v___y_923_; uint16_t v___y_926_; uint8_t v___x_986_; 
v___x_896_ = 0;
v_matchScore_897_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_898_ = l_instInhabitedInt16;
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_986_ = lean_nat_dec_le(v___x_899_, v_i_887_);
if (v___x_986_ == 0)
{
v___y_926_ = v_matchScore_897_;
goto v___jp_925_;
}
else
{
lean_object* v___x_987_; uint16_t v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; uint16_t v___x_1000_; uint16_t v___x_1001_; uint8_t v___x_1002_; 
v___x_987_ = lean_nat_sub(v_i_887_, v___x_899_);
v___x_988_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_989_ = lean_string_length(v_word_878_);
v___x_990_ = lean_nat_mul(v_a_879_, v___x_989_);
v___x_991_ = lean_unsigned_to_nat(2u);
v___x_992_ = lean_nat_mul(v___x_990_, v___x_991_);
lean_dec(v___x_990_);
v___x_993_ = lean_nat_mul(v___x_987_, v___x_991_);
lean_dec(v___x_987_);
v___x_994_ = lean_nat_add(v___x_992_, v___x_993_);
lean_dec(v___x_993_);
lean_dec(v___x_992_);
v___x_995_ = lean_box(v___x_988_);
v___x_996_ = lean_array_get(v___x_995_, v_fst_891_, v___x_994_);
lean_dec(v___x_995_);
v___x_997_ = lean_nat_add(v___x_994_, v___x_899_);
lean_dec(v___x_994_);
v___x_998_ = lean_box(v___x_988_);
v___x_999_ = lean_array_get(v___x_998_, v_fst_891_, v___x_997_);
lean_dec(v___x_997_);
lean_dec(v___x_998_);
v___x_1000_ = lean_unbox(v___x_996_);
v___x_1001_ = lean_unbox(v___x_999_);
v___x_1002_ = lean_int16_dec_le(v___x_1000_, v___x_1001_);
if (v___x_1002_ == 0)
{
uint16_t v___x_1003_; 
lean_dec(v___x_999_);
v___x_1003_ = lean_unbox(v___x_996_);
lean_dec(v___x_996_);
v___y_926_ = v___x_1003_;
goto v___jp_925_;
}
else
{
uint16_t v___x_1004_; 
lean_dec(v___x_996_);
v___x_1004_ = lean_unbox(v___x_999_);
lean_dec(v___x_999_);
v___y_926_ = v___x_1004_;
goto v___jp_925_;
}
}
v___jp_900_:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v_idx_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
v___x_904_ = lean_string_length(v_word_878_);
v___x_905_ = lean_nat_mul(v_a_879_, v___x_904_);
v___x_906_ = lean_unsigned_to_nat(2u);
v___x_907_ = lean_nat_mul(v___x_905_, v___x_906_);
lean_dec(v___x_905_);
v___x_908_ = lean_nat_mul(v_i_887_, v___x_906_);
v_idx_909_ = lean_nat_add(v___x_907_, v___x_908_);
lean_dec(v___x_908_);
lean_dec(v___x_907_);
v___x_910_ = lean_box(v___y_901_);
v___x_911_ = lean_array_set(v_fst_891_, v_idx_909_, v___x_910_);
v___x_912_ = lean_nat_add(v_idx_909_, v___x_899_);
lean_dec(v_idx_909_);
v___x_913_ = lean_box(v_matchScore_903_);
v___x_914_ = lean_array_set(v___x_911_, v___x_912_, v___x_913_);
lean_dec(v___x_912_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v_runLengths_902_);
lean_ctor_set(v___x_894_, 0, v___x_914_);
v___x_916_ = v___x_894_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_runLengths_902_);
v___x_916_ = v_reuseFailAlloc_919_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_917_; 
v___x_917_ = lean_nat_add(v_i_887_, v_step_889_);
lean_dec(v_i_887_);
v_b_886_ = v___x_916_;
v_i_887_ = v___x_917_;
goto _start;
}
}
v___jp_920_:
{
uint16_t v___x_924_; 
v___x_924_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__2(v___x_884_, v_i_887_, v___y_923_);
v___y_901_ = v___y_921_;
v_runLengths_902_ = v___y_922_;
v_matchScore_903_ = v___x_924_;
goto v___jp_900_;
}
v___jp_925_:
{
uint32_t v___x_927_; uint32_t v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v___x_933_; uint8_t v___x_934_; uint8_t v___x_935_; 
v___x_927_ = lean_string_utf8_get(v_pattern_880_, v_a_879_);
v___x_928_ = lean_string_utf8_get(v_word_878_, v_i_887_);
v___x_929_ = lean_box(v___x_896_);
v___x_930_ = lean_array_get(v___x_929_, v_patternRoles_881_, v_a_879_);
lean_dec(v___x_929_);
v___x_931_ = lean_box(v___x_896_);
v___x_932_ = lean_array_get(v___x_931_, v_wordRoles_882_, v_i_887_);
lean_dec(v___x_931_);
v___x_933_ = lean_unbox(v___x_930_);
v___x_934_ = lean_unbox(v___x_932_);
v___x_935_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_allowMatch(v___x_927_, v___x_928_, v___x_933_, v___x_934_);
if (v___x_935_ == 0)
{
lean_dec(v___x_932_);
lean_dec(v___x_930_);
v___y_901_ = v___y_926_;
v_runLengths_902_ = v_snd_892_;
v_matchScore_903_ = v_matchScore_897_;
goto v___jp_900_;
}
else
{
uint8_t v___x_936_; 
v___x_936_ = lean_nat_dec_le(v___x_899_, v_a_879_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint16_t v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; uint8_t v___x_944_; uint16_t v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; uint16_t v___x_948_; uint16_t v___x_949_; uint8_t v___x_950_; 
v___x_937_ = lean_string_length(v_word_878_);
v___x_938_ = lean_nat_mul(v_a_879_, v___x_937_);
v___x_939_ = lean_nat_add(v___x_938_, v_i_887_);
lean_dec(v___x_938_);
v___x_940_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v___x_941_ = lean_box(v___x_940_);
v___x_942_ = lean_array_set(v_snd_892_, v___x_939_, v___x_941_);
lean_dec(v___x_939_);
v___x_943_ = lean_unbox(v___x_930_);
lean_dec(v___x_930_);
v___x_944_ = lean_unbox(v___x_932_);
lean_dec(v___x_932_);
v___x_945_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_matchResult(v_pattern_880_, v_word_878_, v_a_879_, v_i_887_, v___x_943_, v___x_944_, v_matchScore_897_);
v___x_946_ = lean_box(v___x_898_);
v___x_947_ = lean_array_get(v___x_946_, v___x_883_, v_i_887_);
lean_dec(v___x_946_);
v___x_948_ = lean_unbox(v___x_947_);
lean_dec(v___x_947_);
v___x_949_ = lean_int16_sub(v___x_945_, v___x_948_);
v___x_950_ = lean_int16_dec_eq(v___x_949_, v_matchScore_897_);
if (v___x_950_ == 0)
{
v___y_901_ = v___y_926_;
v_runLengths_902_ = v___x_942_;
v_matchScore_903_ = v___x_949_;
goto v___jp_900_;
}
else
{
lean_object* v___x_951_; uint16_t v___x_952_; 
v___x_951_ = lean_obj_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_ofInt16_x21___closed__3);
v___x_952_ = l_panic___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__1(v___x_951_);
v___y_901_ = v___y_926_;
v_runLengths_902_ = v___x_942_;
v_matchScore_903_ = v___x_952_;
goto v___jp_900_;
}
}
else
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint16_t v___x_960_; uint16_t v___x_961_; uint16_t v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; uint16_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; uint8_t v___x_975_; uint16_t v___x_976_; uint16_t v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; uint8_t v___x_981_; uint8_t v___x_982_; uint16_t v___x_983_; uint16_t v___x_984_; uint8_t v___x_985_; 
v___x_953_ = lean_nat_sub(v_a_879_, v___x_899_);
v___x_954_ = lean_nat_sub(v_i_887_, v___x_899_);
v___x_955_ = lean_string_length(v_word_878_);
v___x_956_ = lean_nat_mul(v___x_953_, v___x_955_);
lean_dec(v___x_953_);
v___x_957_ = lean_nat_add(v___x_956_, v___x_954_);
v___x_958_ = lean_box(v___x_898_);
v___x_959_ = lean_array_get(v___x_958_, v_snd_892_, v___x_957_);
lean_dec(v___x_957_);
lean_dec(v___x_958_);
v___x_960_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v___x_961_ = lean_unbox(v___x_959_);
lean_dec(v___x_959_);
v___x_962_ = lean_int16_add(v___x_961_, v___x_960_);
v___x_963_ = lean_nat_mul(v_a_879_, v___x_955_);
v___x_964_ = lean_nat_add(v___x_963_, v_i_887_);
lean_dec(v___x_963_);
v___x_965_ = lean_box(v___x_962_);
v___x_966_ = lean_array_set(v_snd_892_, v___x_964_, v___x_965_);
lean_dec(v___x_964_);
v___x_967_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_968_ = lean_unsigned_to_nat(2u);
v___x_969_ = lean_nat_mul(v___x_956_, v___x_968_);
lean_dec(v___x_956_);
v___x_970_ = lean_nat_mul(v___x_954_, v___x_968_);
lean_dec(v___x_954_);
v___x_971_ = lean_nat_add(v___x_969_, v___x_970_);
lean_dec(v___x_970_);
lean_dec(v___x_969_);
v___x_972_ = lean_box(v___x_967_);
v___x_973_ = lean_array_get(v___x_972_, v_fst_891_, v___x_971_);
lean_dec(v___x_972_);
v___x_974_ = lean_unbox(v___x_930_);
v___x_975_ = lean_unbox(v___x_932_);
v___x_976_ = lean_unbox(v___x_973_);
lean_dec(v___x_973_);
v___x_977_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__3(v_pattern_880_, v_word_878_, v_a_879_, v_i_887_, v___x_974_, v___x_975_, v___x_883_, v___x_976_);
v___x_978_ = lean_nat_add(v___x_971_, v___x_899_);
lean_dec(v___x_971_);
v___x_979_ = lean_box(v___x_967_);
v___x_980_ = lean_array_get(v___x_979_, v_fst_891_, v___x_978_);
lean_dec(v___x_978_);
lean_dec(v___x_979_);
v___x_981_ = lean_unbox(v___x_930_);
lean_dec(v___x_930_);
v___x_982_ = lean_unbox(v___x_932_);
lean_dec(v___x_932_);
v___x_983_ = lean_unbox(v___x_980_);
lean_dec(v___x_980_);
v___x_984_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_map___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__4(v_pattern_880_, v_word_878_, v_a_879_, v_i_887_, v___x_981_, v___x_982_, v___x_962_, v___x_983_);
v___x_985_ = lean_int16_dec_le(v___x_977_, v___x_984_);
if (v___x_985_ == 0)
{
v___y_921_ = v___y_926_;
v___y_922_ = v___x_966_;
v___y_923_ = v___x_977_;
goto v___jp_920_;
}
else
{
v___y_921_ = v___y_926_;
v___y_922_ = v___x_966_;
v___y_923_ = v___x_984_;
goto v___jp_920_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg___boxed(lean_object* v_word_1006_, lean_object* v_a_1007_, lean_object* v_pattern_1008_, lean_object* v_patternRoles_1009_, lean_object* v_wordRoles_1010_, lean_object* v___x_1011_, lean_object* v___x_1012_, lean_object* v_range_1013_, lean_object* v_b_1014_, lean_object* v_i_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(v_word_1006_, v_a_1007_, v_pattern_1008_, v_patternRoles_1009_, v_wordRoles_1010_, v___x_1011_, v___x_1012_, v_range_1013_, v_b_1014_, v_i_1015_);
lean_dec_ref(v_range_1013_);
lean_dec(v___x_1012_);
lean_dec_ref(v___x_1011_);
lean_dec_ref(v_wordRoles_1010_);
lean_dec_ref(v_patternRoles_1009_);
lean_dec_ref(v_pattern_1008_);
lean_dec(v_a_1007_);
lean_dec_ref(v_word_1006_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg(lean_object* v___x_1017_, lean_object* v___x_1018_, lean_object* v_word_1019_, lean_object* v_pattern_1020_, lean_object* v_patternRoles_1021_, lean_object* v_wordRoles_1022_, lean_object* v___x_1023_, lean_object* v___x_1024_, lean_object* v_range_1025_, lean_object* v_b_1026_, lean_object* v_i_1027_){
_start:
{
lean_object* v_stop_1028_; lean_object* v_step_1029_; uint8_t v___x_1030_; 
v_stop_1028_ = lean_ctor_get(v_range_1025_, 1);
v_step_1029_ = lean_ctor_get(v_range_1025_, 2);
v___x_1030_ = lean_nat_dec_lt(v_i_1027_, v_stop_1028_);
if (v___x_1030_ == 0)
{
lean_dec(v_i_1027_);
return v_b_1026_;
}
else
{
lean_object* v_fst_1031_; lean_object* v_snd_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1056_; 
v_fst_1031_ = lean_ctor_get(v_b_1026_, 0);
v_snd_1032_ = lean_ctor_get(v_b_1026_, 1);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_b_1026_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1034_ = v_b_1026_;
v_isShared_1035_ = v_isSharedCheck_1056_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_snd_1032_);
lean_inc(v_fst_1031_);
lean_dec(v_b_1026_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1056_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1042_; 
v___x_1036_ = lean_unsigned_to_nat(1u);
v___x_1037_ = lean_nat_sub(v___x_1017_, v_i_1027_);
v___x_1038_ = lean_nat_sub(v___x_1037_, v___x_1036_);
lean_dec(v___x_1037_);
v___x_1039_ = lean_nat_sub(v___x_1018_, v___x_1038_);
lean_dec(v___x_1038_);
lean_inc(v_i_1027_);
v___x_1040_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1040_, 0, v_i_1027_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
lean_ctor_set(v___x_1040_, 2, v___x_1036_);
if (v_isShared_1035_ == 0)
{
v___x_1042_ = v___x_1034_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_fst_1031_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_snd_1032_);
v___x_1042_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
lean_object* v___x_1043_; lean_object* v_fst_1044_; lean_object* v_snd_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1054_; 
lean_inc(v_i_1027_);
v___x_1043_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(v_word_1019_, v_i_1027_, v_pattern_1020_, v_patternRoles_1021_, v_wordRoles_1022_, v___x_1023_, v___x_1024_, v___x_1040_, v___x_1042_, v_i_1027_);
lean_dec_ref_known(v___x_1040_, 3);
v_fst_1044_ = lean_ctor_get(v___x_1043_, 0);
v_snd_1045_ = lean_ctor_get(v___x_1043_, 1);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1047_ = v___x_1043_;
v_isShared_1048_ = v_isSharedCheck_1054_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_snd_1045_);
lean_inc(v_fst_1044_);
lean_dec(v___x_1043_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1054_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1050_; 
if (v_isShared_1048_ == 0)
{
v___x_1050_ = v___x_1047_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_fst_1044_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_snd_1045_);
v___x_1050_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1051_; 
v___x_1051_ = lean_nat_add(v_i_1027_, v_step_1029_);
lean_dec(v_i_1027_);
v_b_1026_ = v___x_1050_;
v_i_1027_ = v___x_1051_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg___boxed(lean_object* v___x_1057_, lean_object* v___x_1058_, lean_object* v_word_1059_, lean_object* v_pattern_1060_, lean_object* v_patternRoles_1061_, lean_object* v_wordRoles_1062_, lean_object* v___x_1063_, lean_object* v___x_1064_, lean_object* v_range_1065_, lean_object* v_b_1066_, lean_object* v_i_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg(v___x_1057_, v___x_1058_, v_word_1059_, v_pattern_1060_, v_patternRoles_1061_, v_wordRoles_1062_, v___x_1063_, v___x_1064_, v_range_1065_, v_b_1066_, v_i_1067_);
lean_dec_ref(v_range_1065_);
lean_dec(v___x_1064_);
lean_dec_ref(v___x_1063_);
lean_dec_ref(v_wordRoles_1062_);
lean_dec_ref(v_patternRoles_1061_);
lean_dec_ref(v_pattern_1060_);
lean_dec_ref(v_word_1059_);
lean_dec(v___x_1058_);
lean_dec(v___x_1057_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg(lean_object* v_word_1069_, lean_object* v_pattern_1070_, lean_object* v_patternRoles_1071_, lean_object* v_wordRoles_1072_, lean_object* v___x_1073_, lean_object* v___x_1074_, lean_object* v___x_1075_, lean_object* v___x_1076_, lean_object* v_range_1077_, lean_object* v_b_1078_, lean_object* v_i_1079_){
_start:
{
lean_object* v_stop_1080_; lean_object* v_step_1081_; uint8_t v___x_1082_; 
v_stop_1080_ = lean_ctor_get(v_range_1077_, 1);
v_step_1081_ = lean_ctor_get(v_range_1077_, 2);
v___x_1082_ = lean_nat_dec_lt(v_i_1079_, v_stop_1080_);
if (v___x_1082_ == 0)
{
lean_dec(v_i_1079_);
return v_b_1078_;
}
else
{
lean_object* v_fst_1083_; lean_object* v_snd_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1108_; 
v_fst_1083_ = lean_ctor_get(v_b_1078_, 0);
v_snd_1084_ = lean_ctor_get(v_b_1078_, 1);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_b_1078_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1086_ = v_b_1078_;
v_isShared_1087_ = v_isSharedCheck_1108_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_snd_1084_);
lean_inc(v_fst_1083_);
lean_dec(v_b_1078_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1108_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1088_ = lean_unsigned_to_nat(1u);
v___x_1089_ = lean_nat_sub(v___x_1075_, v_i_1079_);
v___x_1090_ = lean_nat_sub(v___x_1089_, v___x_1088_);
lean_dec(v___x_1089_);
v___x_1091_ = lean_nat_sub(v___x_1076_, v___x_1090_);
lean_dec(v___x_1090_);
lean_inc(v_i_1079_);
v___x_1092_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1092_, 0, v_i_1079_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
lean_ctor_set(v___x_1092_, 2, v___x_1088_);
if (v_isShared_1087_ == 0)
{
v___x_1094_ = v___x_1086_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_fst_1083_);
lean_ctor_set(v_reuseFailAlloc_1107_, 1, v_snd_1084_);
v___x_1094_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
lean_object* v___x_1095_; lean_object* v_fst_1096_; lean_object* v_snd_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1106_; 
lean_inc(v_i_1079_);
v___x_1095_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(v_word_1069_, v_i_1079_, v_pattern_1070_, v_patternRoles_1071_, v_wordRoles_1072_, v___x_1073_, v___x_1074_, v___x_1092_, v___x_1094_, v_i_1079_);
lean_dec_ref_known(v___x_1092_, 3);
v_fst_1096_ = lean_ctor_get(v___x_1095_, 0);
v_snd_1097_ = lean_ctor_get(v___x_1095_, 1);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1095_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1099_ = v___x_1095_;
v_isShared_1100_ = v_isSharedCheck_1106_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_snd_1097_);
lean_inc(v_fst_1096_);
lean_dec(v___x_1095_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1106_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_fst_1096_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_snd_1097_);
v___x_1102_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1103_ = lean_nat_add(v_i_1079_, v_step_1081_);
lean_dec(v_i_1079_);
v___x_1104_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg(v___x_1075_, v___x_1076_, v_word_1069_, v_pattern_1070_, v_patternRoles_1071_, v_wordRoles_1072_, v___x_1073_, v___x_1074_, v_range_1077_, v___x_1102_, v___x_1103_);
return v___x_1104_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg___boxed(lean_object* v_word_1109_, lean_object* v_pattern_1110_, lean_object* v_patternRoles_1111_, lean_object* v_wordRoles_1112_, lean_object* v___x_1113_, lean_object* v___x_1114_, lean_object* v___x_1115_, lean_object* v___x_1116_, lean_object* v_range_1117_, lean_object* v_b_1118_, lean_object* v_i_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg(v_word_1109_, v_pattern_1110_, v_patternRoles_1111_, v_wordRoles_1112_, v___x_1113_, v___x_1114_, v___x_1115_, v___x_1116_, v_range_1117_, v_b_1118_, v_i_1119_);
lean_dec_ref(v_range_1117_);
lean_dec(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v___x_1114_);
lean_dec_ref(v___x_1113_);
lean_dec_ref(v_wordRoles_1112_);
lean_dec_ref(v_patternRoles_1111_);
lean_dec_ref(v_pattern_1110_);
lean_dec_ref(v_word_1109_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg(lean_object* v_wordRoles_1121_, lean_object* v_range_1122_, lean_object* v_b_1123_, lean_object* v_i_1124_){
_start:
{
lean_object* v_stop_1125_; lean_object* v_step_1126_; uint8_t v___x_1127_; 
v_stop_1125_ = lean_ctor_get(v_range_1122_, 1);
v_step_1126_ = lean_ctor_get(v_range_1122_, 2);
v___x_1127_ = lean_nat_dec_lt(v_i_1124_, v_stop_1125_);
if (v___x_1127_ == 0)
{
lean_dec(v_i_1124_);
return v_b_1123_;
}
else
{
lean_object* v_snd_1128_; lean_object* v_snd_1129_; lean_object* v_fst_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1186_; 
v_snd_1128_ = lean_ctor_get(v_b_1123_, 1);
lean_inc(v_snd_1128_);
v_snd_1129_ = lean_ctor_get(v_snd_1128_, 1);
lean_inc(v_snd_1129_);
v_fst_1130_ = lean_ctor_get(v_b_1123_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_b_1123_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; 
v_unused_1187_ = lean_ctor_get(v_b_1123_, 1);
lean_dec(v_unused_1187_);
v___x_1132_ = v_b_1123_;
v_isShared_1133_ = v_isSharedCheck_1186_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_fst_1130_);
lean_dec(v_b_1123_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1186_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_fst_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1184_; 
v_fst_1134_ = lean_ctor_get(v_snd_1128_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_snd_1128_);
if (v_isSharedCheck_1184_ == 0)
{
lean_object* v_unused_1185_; 
v_unused_1185_ = lean_ctor_get(v_snd_1128_, 1);
lean_dec(v_unused_1185_);
v___x_1136_ = v_snd_1128_;
v_isShared_1137_ = v_isSharedCheck_1184_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_fst_1134_);
lean_dec(v_snd_1128_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1184_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v_fst_1138_; lean_object* v_snd_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1183_; 
v_fst_1138_ = lean_ctor_get(v_snd_1129_, 0);
v_snd_1139_ = lean_ctor_get(v_snd_1129_, 1);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_snd_1129_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1141_ = v_snd_1129_;
v_isShared_1142_ = v_isSharedCheck_1183_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_snd_1139_);
lean_inc(v_fst_1138_);
lean_dec(v_snd_1129_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1183_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
uint8_t v___x_1143_; lean_object* v_lastSepIdx_1144_; lean_object* v_lastSepIdx_1146_; uint16_t v_penaltyNs_1147_; uint16_t v_penaltySkip_1148_; uint8_t v___x_1171_; 
v___x_1143_ = 0;
v_lastSepIdx_1144_ = lean_unsigned_to_nat(0u);
v___x_1171_ = lean_nat_dec_eq(v_i_1124_, v_lastSepIdx_1144_);
if (v___x_1171_ == 0)
{
lean_object* v___x_1172_; lean_object* v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = lean_box(v___x_1143_);
v___x_1173_ = lean_array_get(v___x_1172_, v_wordRoles_1121_, v_i_1124_);
lean_dec(v___x_1172_);
v___x_1174_ = lean_unbox(v___x_1173_);
lean_dec(v___x_1173_);
if (v___x_1174_ == 2)
{
uint16_t v_penaltyNs_1175_; uint16_t v___x_1176_; uint16_t v___x_1177_; uint16_t v___x_1178_; 
lean_dec(v_snd_1139_);
lean_dec(v_fst_1134_);
v_penaltyNs_1175_ = lean_uint16_once(&l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0, &l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once, _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0);
v___x_1176_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty___closed__0);
v___x_1177_ = lean_unbox(v_fst_1138_);
lean_dec(v_fst_1138_);
v___x_1178_ = lean_int16_add(v___x_1177_, v___x_1176_);
lean_inc(v_i_1124_);
v_lastSepIdx_1146_ = v_i_1124_;
v_penaltyNs_1147_ = v___x_1178_;
v_penaltySkip_1148_ = v_penaltyNs_1175_;
goto v___jp_1145_;
}
else
{
uint16_t v___x_1179_; uint16_t v___x_1180_; 
v___x_1179_ = lean_unbox(v_fst_1138_);
lean_dec(v_fst_1138_);
v___x_1180_ = lean_unbox(v_snd_1139_);
lean_dec(v_snd_1139_);
v_lastSepIdx_1146_ = v_fst_1134_;
v_penaltyNs_1147_ = v___x_1179_;
v_penaltySkip_1148_ = v___x_1180_;
goto v___jp_1145_;
}
}
else
{
uint16_t v___x_1181_; uint16_t v___x_1182_; 
v___x_1181_ = lean_unbox(v_fst_1138_);
lean_dec(v_fst_1138_);
v___x_1182_ = lean_unbox(v_snd_1139_);
lean_dec(v_snd_1139_);
v_lastSepIdx_1146_ = v_fst_1134_;
v_penaltyNs_1147_ = v___x_1181_;
v_penaltySkip_1148_ = v___x_1182_;
goto v___jp_1145_;
}
v___jp_1145_:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; uint8_t v___x_1152_; uint16_t v___x_1153_; uint16_t v___x_1154_; uint16_t v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1149_ = lean_box(v___x_1143_);
v___x_1150_ = lean_array_get(v___x_1149_, v_wordRoles_1121_, v_i_1124_);
lean_dec(v___x_1149_);
v___x_1151_ = lean_nat_dec_eq(v_i_1124_, v_lastSepIdx_1144_);
v___x_1152_ = lean_unbox(v___x_1150_);
lean_dec(v___x_1150_);
v___x_1153_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_skipPenalty(v___x_1152_, v___x_1151_);
v___x_1154_ = lean_int16_add(v_penaltySkip_1148_, v___x_1153_);
v___x_1155_ = lean_int16_add(v___x_1154_, v_penaltyNs_1147_);
v___x_1156_ = lean_box(v___x_1155_);
v___x_1157_ = lean_array_set(v_fst_1130_, v_i_1124_, v___x_1156_);
v___x_1158_ = lean_box(v_penaltyNs_1147_);
v___x_1159_ = lean_box(v___x_1154_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v___x_1159_);
lean_ctor_set(v___x_1141_, 0, v___x_1158_);
v___x_1161_ = v___x_1141_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v___x_1159_);
v___x_1161_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1163_; 
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 1, v___x_1161_);
lean_ctor_set(v___x_1136_, 0, v_lastSepIdx_1146_);
v___x_1163_ = v___x_1136_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_lastSepIdx_1146_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v___x_1161_);
v___x_1163_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 1, v___x_1163_);
lean_ctor_set(v___x_1132_, 0, v___x_1157_);
v___x_1165_ = v___x_1132_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1157_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v___x_1163_);
v___x_1165_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
lean_object* v___x_1166_; 
v___x_1166_ = lean_nat_add(v_i_1124_, v_step_1126_);
lean_dec(v_i_1124_);
v_b_1123_ = v___x_1165_;
v_i_1124_ = v___x_1166_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg___boxed(lean_object* v_wordRoles_1188_, lean_object* v_range_1189_, lean_object* v_b_1190_, lean_object* v_i_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg(v_wordRoles_1188_, v_range_1189_, v_b_1190_, v_i_1191_);
lean_dec_ref(v_range_1189_);
lean_dec_ref(v_wordRoles_1188_);
return v_res_1192_;
}
}
static lean_object* _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0(void){
_start:
{
uint16_t v_penaltyNs_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v_penaltyNs_1193_ = lean_uint16_once(&l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0, &l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once, _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0);
v___x_1194_ = lean_box(v_penaltyNs_1193_);
v___x_1195_ = lean_box(v_penaltyNs_1193_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1194_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
return v___x_1196_;
}
}
static lean_object* _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1(void){
_start:
{
lean_object* v___x_1197_; lean_object* v_lastSepIdx_1198_; lean_object* v___x_1199_; 
v___x_1197_ = lean_obj_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__0);
v_lastSepIdx_1198_ = lean_unsigned_to_nat(0u);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v_lastSepIdx_1198_);
lean_ctor_set(v___x_1199_, 1, v___x_1197_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore(lean_object* v_pattern_1200_, lean_object* v_word_1201_, lean_object* v_patternRoles_1202_, lean_object* v_wordRoles_1203_){
_start:
{
uint16_t v___y_1205_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v_lastSepIdx_1216_; uint16_t v_penaltyNs_1217_; lean_object* v___x_1218_; lean_object* v_runLengths_1219_; lean_object* v___x_1220_; lean_object* v_startPenalties_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v_snd_1227_; lean_object* v_fst_1228_; lean_object* v_fst_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1259_; 
v___x_1211_ = lean_string_length(v_pattern_1200_);
v___x_1212_ = lean_string_length(v_word_1201_);
v___x_1213_ = lean_nat_mul(v___x_1211_, v___x_1212_);
v___x_1214_ = lean_unsigned_to_nat(2u);
v___x_1215_ = lean_nat_mul(v___x_1213_, v___x_1214_);
v_lastSepIdx_1216_ = lean_unsigned_to_nat(0u);
v_penaltyNs_1217_ = lean_uint16_once(&l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0, &l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0_once, _init_l_Lean_FuzzyMatching_instInhabitedScore_default___closed__0);
v___x_1218_ = lean_box(v_penaltyNs_1217_);
v_runLengths_1219_ = lean_mk_array(v___x_1213_, v___x_1218_);
v___x_1220_ = lean_box(v_penaltyNs_1217_);
v_startPenalties_1221_ = lean_mk_array(v___x_1212_, v___x_1220_);
v___x_1222_ = lean_unsigned_to_nat(1u);
v___x_1223_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1223_, 0, v_lastSepIdx_1216_);
lean_ctor_set(v___x_1223_, 1, v___x_1212_);
lean_ctor_set(v___x_1223_, 2, v___x_1222_);
v___x_1224_ = lean_obj_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___closed__1);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v_startPenalties_1221_);
lean_ctor_set(v___x_1225_, 1, v___x_1224_);
v___x_1226_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg(v_wordRoles_1203_, v___x_1223_, v___x_1225_, v_lastSepIdx_1216_);
lean_dec_ref_known(v___x_1223_, 3);
v_snd_1227_ = lean_ctor_get(v___x_1226_, 1);
lean_inc(v_snd_1227_);
v_fst_1228_ = lean_ctor_get(v___x_1226_, 0);
lean_inc(v_fst_1228_);
lean_dec_ref(v___x_1226_);
v_fst_1229_ = lean_ctor_get(v_snd_1227_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_snd_1227_);
if (v_isSharedCheck_1259_ == 0)
{
lean_object* v_unused_1260_; 
v_unused_1260_ = lean_ctor_get(v_snd_1227_, 1);
lean_dec(v_unused_1260_);
v___x_1231_ = v_snd_1227_;
v_isShared_1232_ = v_isSharedCheck_1259_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_fst_1229_);
lean_dec(v_snd_1227_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1259_;
goto v_resetjp_1230_;
}
v___jp_1204_:
{
uint16_t v___x_1206_; uint8_t v___x_1207_; 
v___x_1206_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_1207_ = lean_int16_dec_le(v___y_1205_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_int16_to_int(v___y_1205_);
v___x_1209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1208_);
return v___x_1209_;
}
else
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_box(0);
return v___x_1210_;
}
}
v_resetjp_1230_:
{
uint16_t v_matchScore_1233_; lean_object* v___x_1234_; lean_object* v_result_1235_; lean_object* v___x_1236_; lean_object* v___x_1238_; 
v_matchScore_1233_ = lean_uint16_once(&l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1, &l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1_once, _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful___closed__1);
v___x_1234_ = lean_box(v_matchScore_1233_);
v_result_1235_ = lean_mk_array(v___x_1215_, v___x_1234_);
v___x_1236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1236_, 0, v_lastSepIdx_1216_);
lean_ctor_set(v___x_1236_, 1, v___x_1211_);
lean_ctor_set(v___x_1236_, 2, v___x_1222_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 1, v_runLengths_1219_);
lean_ctor_set(v___x_1231_, 0, v_result_1235_);
v___x_1238_ = v___x_1231_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v_result_1235_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_runLengths_1219_);
v___x_1238_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1239_; lean_object* v_fst_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; uint16_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; uint16_t v___x_1253_; uint16_t v___x_1254_; uint8_t v___x_1255_; 
v___x_1239_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg(v_word_1201_, v_pattern_1200_, v_patternRoles_1202_, v_wordRoles_1203_, v_fst_1228_, v_fst_1229_, v___x_1211_, v___x_1212_, v___x_1236_, v___x_1238_, v_lastSepIdx_1216_);
lean_dec_ref_known(v___x_1236_, 3);
lean_dec(v_fst_1229_);
lean_dec(v_fst_1228_);
v_fst_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_fst_1240_);
lean_dec_ref(v___x_1239_);
v___x_1241_ = lean_nat_sub(v___x_1211_, v___x_1222_);
v___x_1242_ = lean_nat_sub(v___x_1212_, v___x_1222_);
v___x_1243_ = l_Lean_FuzzyMatching_instInhabitedScore_default;
v___x_1244_ = lean_nat_mul(v___x_1241_, v___x_1212_);
lean_dec(v___x_1241_);
v___x_1245_ = lean_nat_mul(v___x_1244_, v___x_1214_);
lean_dec(v___x_1244_);
v___x_1246_ = lean_nat_mul(v___x_1242_, v___x_1214_);
lean_dec(v___x_1242_);
v___x_1247_ = lean_nat_add(v___x_1245_, v___x_1246_);
lean_dec(v___x_1246_);
lean_dec(v___x_1245_);
v___x_1248_ = lean_box(v___x_1243_);
v___x_1249_ = lean_array_get(v___x_1248_, v_fst_1240_, v___x_1247_);
lean_dec(v___x_1248_);
v___x_1250_ = lean_nat_add(v___x_1247_, v___x_1222_);
lean_dec(v___x_1247_);
v___x_1251_ = lean_box(v___x_1243_);
v___x_1252_ = lean_array_get(v___x_1251_, v_fst_1240_, v___x_1250_);
lean_dec(v___x_1250_);
lean_dec(v_fst_1240_);
lean_dec(v___x_1251_);
v___x_1253_ = lean_unbox(v___x_1249_);
v___x_1254_ = lean_unbox(v___x_1252_);
v___x_1255_ = lean_int16_dec_le(v___x_1253_, v___x_1254_);
if (v___x_1255_ == 0)
{
uint16_t v___x_1256_; 
lean_dec(v___x_1252_);
v___x_1256_ = lean_unbox(v___x_1249_);
lean_dec(v___x_1249_);
v___y_1205_ = v___x_1256_;
goto v___jp_1204_;
}
else
{
uint16_t v___x_1257_; 
lean_dec(v___x_1249_);
v___x_1257_ = lean_unbox(v___x_1252_);
lean_dec(v___x_1252_);
v___y_1205_ = v___x_1257_;
goto v___jp_1204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore___boxed(lean_object* v_pattern_1261_, lean_object* v_word_1262_, lean_object* v_patternRoles_1263_, lean_object* v_wordRoles_1264_){
_start:
{
lean_object* v_res_1265_; 
v_res_1265_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore(v_pattern_1261_, v_word_1262_, v_patternRoles_1263_, v_wordRoles_1264_);
lean_dec_ref(v_wordRoles_1264_);
lean_dec_ref(v_patternRoles_1263_);
lean_dec_ref(v_word_1262_);
lean_dec_ref(v_pattern_1261_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0(lean_object* v_wordRoles_1266_, lean_object* v_range_1267_, lean_object* v_b_1268_, lean_object* v_i_1269_, lean_object* v_hs_1270_, lean_object* v_hl_1271_){
_start:
{
lean_object* v___x_1272_; 
v___x_1272_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___redArg(v_wordRoles_1266_, v_range_1267_, v_b_1268_, v_i_1269_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0___boxed(lean_object* v_wordRoles_1273_, lean_object* v_range_1274_, lean_object* v_b_1275_, lean_object* v_i_1276_, lean_object* v_hs_1277_, lean_object* v_hl_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__0(v_wordRoles_1273_, v_range_1274_, v_b_1275_, v_i_1276_, v_hs_1277_, v_hl_1278_);
lean_dec_ref(v_range_1274_);
lean_dec_ref(v_wordRoles_1273_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5(lean_object* v_word_1280_, lean_object* v_a_1281_, lean_object* v_pattern_1282_, lean_object* v_patternRoles_1283_, lean_object* v_wordRoles_1284_, lean_object* v___x_1285_, lean_object* v___x_1286_, lean_object* v_range_1287_, lean_object* v_b_1288_, lean_object* v_i_1289_, lean_object* v_hs_1290_, lean_object* v_hl_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___redArg(v_word_1280_, v_a_1281_, v_pattern_1282_, v_patternRoles_1283_, v_wordRoles_1284_, v___x_1285_, v___x_1286_, v_range_1287_, v_b_1288_, v_i_1289_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5___boxed(lean_object* v_word_1293_, lean_object* v_a_1294_, lean_object* v_pattern_1295_, lean_object* v_patternRoles_1296_, lean_object* v_wordRoles_1297_, lean_object* v___x_1298_, lean_object* v___x_1299_, lean_object* v_range_1300_, lean_object* v_b_1301_, lean_object* v_i_1302_, lean_object* v_hs_1303_, lean_object* v_hl_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__5(v_word_1293_, v_a_1294_, v_pattern_1295_, v_patternRoles_1296_, v_wordRoles_1297_, v___x_1298_, v___x_1299_, v_range_1300_, v_b_1301_, v_i_1302_, v_hs_1303_, v_hl_1304_);
lean_dec_ref(v_range_1300_);
lean_dec(v___x_1299_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v_wordRoles_1297_);
lean_dec_ref(v_patternRoles_1296_);
lean_dec_ref(v_pattern_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_word_1293_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6(lean_object* v_word_1306_, lean_object* v_pattern_1307_, lean_object* v_patternRoles_1308_, lean_object* v_wordRoles_1309_, lean_object* v___x_1310_, lean_object* v___x_1311_, lean_object* v___x_1312_, lean_object* v___x_1313_, lean_object* v_range_1314_, lean_object* v_b_1315_, lean_object* v_i_1316_, lean_object* v_hs_1317_, lean_object* v_hl_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___redArg(v_word_1306_, v_pattern_1307_, v_patternRoles_1308_, v_wordRoles_1309_, v___x_1310_, v___x_1311_, v___x_1312_, v___x_1313_, v_range_1314_, v_b_1315_, v_i_1316_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6___boxed(lean_object* v_word_1320_, lean_object* v_pattern_1321_, lean_object* v_patternRoles_1322_, lean_object* v_wordRoles_1323_, lean_object* v___x_1324_, lean_object* v___x_1325_, lean_object* v___x_1326_, lean_object* v___x_1327_, lean_object* v_range_1328_, lean_object* v_b_1329_, lean_object* v_i_1330_, lean_object* v_hs_1331_, lean_object* v_hl_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6(v_word_1320_, v_pattern_1321_, v_patternRoles_1322_, v_wordRoles_1323_, v___x_1324_, v___x_1325_, v___x_1326_, v___x_1327_, v_range_1328_, v_b_1329_, v_i_1330_, v_hs_1331_, v_hl_1332_);
lean_dec_ref(v_range_1328_);
lean_dec(v___x_1327_);
lean_dec(v___x_1326_);
lean_dec(v___x_1325_);
lean_dec_ref(v___x_1324_);
lean_dec_ref(v_wordRoles_1323_);
lean_dec_ref(v_patternRoles_1322_);
lean_dec_ref(v_pattern_1321_);
lean_dec_ref(v_word_1320_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6(lean_object* v___x_1334_, lean_object* v___x_1335_, lean_object* v_word_1336_, lean_object* v_pattern_1337_, lean_object* v_patternRoles_1338_, lean_object* v_wordRoles_1339_, lean_object* v___x_1340_, lean_object* v___x_1341_, lean_object* v_range_1342_, lean_object* v_b_1343_, lean_object* v_i_1344_, lean_object* v_hs_1345_, lean_object* v_hl_1346_){
_start:
{
lean_object* v___x_1347_; 
v___x_1347_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___redArg(v___x_1334_, v___x_1335_, v_word_1336_, v_pattern_1337_, v_patternRoles_1338_, v_wordRoles_1339_, v___x_1340_, v___x_1341_, v_range_1342_, v_b_1343_, v_i_1344_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6___boxed(lean_object* v___x_1348_, lean_object* v___x_1349_, lean_object* v_word_1350_, lean_object* v_pattern_1351_, lean_object* v_patternRoles_1352_, lean_object* v_wordRoles_1353_, lean_object* v___x_1354_, lean_object* v___x_1355_, lean_object* v_range_1356_, lean_object* v_b_1357_, lean_object* v_i_1358_, lean_object* v_hs_1359_, lean_object* v_hl_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore_spec__6_spec__6(v___x_1348_, v___x_1349_, v_word_1350_, v_pattern_1351_, v_patternRoles_1352_, v_wordRoles_1353_, v___x_1354_, v___x_1355_, v_range_1356_, v_b_1357_, v_i_1358_, v_hs_1359_, v_hl_1360_);
lean_dec_ref(v_range_1356_);
lean_dec(v___x_1355_);
lean_dec_ref(v___x_1354_);
lean_dec_ref(v_wordRoles_1353_);
lean_dec_ref(v_patternRoles_1352_);
lean_dec_ref(v_pattern_1351_);
lean_dec_ref(v_word_1350_);
lean_dec(v___x_1349_);
lean_dec(v___x_1348_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_FuzzyMatching_fuzzyMatchScore_x3f_spec__0(lean_object* v_a_1362_){
_start:
{
lean_object* v___x_1363_; 
v___x_1363_ = lean_nat_to_int(v_a_1362_);
return v___x_1363_;
}
}
static double _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0(void){
_start:
{
lean_object* v___x_1364_; double v___x_1365_; 
v___x_1364_ = lean_unsigned_to_nat(1u);
v___x_1365_ = lean_float_of_nat(v___x_1364_);
return v___x_1365_;
}
}
static double _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1(void){
_start:
{
lean_object* v___x_1366_; double v___x_1367_; 
v___x_1366_ = lean_unsigned_to_nat(0u);
v___x_1367_ = lean_float_of_nat(v___x_1366_);
return v___x_1367_;
}
}
static lean_object* _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = lean_unsigned_to_nat(2u);
v___x_1369_ = lean_nat_to_int(v___x_1368_);
return v___x_1369_;
}
}
static lean_object* _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1(void){
_start:
{
double v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = lean_float_once(&l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0, &l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0_once, _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0);
v___x_1371_ = lean_box_float(v___x_1370_);
return v___x_1371_;
}
}
static lean_object* _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1;
v___x_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f(lean_object* v_pattern_1374_, lean_object* v_word_1375_){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; 
v___x_1376_ = lean_string_utf8_byte_size(v_pattern_1374_);
v___x_1377_ = lean_unsigned_to_nat(0u);
v___x_1378_ = lean_nat_dec_eq(v___x_1376_, v___x_1377_);
if (v___x_1378_ == 0)
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v_score_1382_; uint8_t v___x_1401_; 
v___x_1379_ = lean_string_length(v_word_1375_);
v___x_1380_ = lean_string_length(v_pattern_1374_);
v___x_1401_ = lean_nat_dec_lt(v___x_1379_, v___x_1380_);
if (v___x_1401_ == 0)
{
uint8_t v___x_1402_; 
v___x_1402_ = l_Lean_String_charactersIn(v_pattern_1374_, v_word_1375_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; 
v___x_1403_ = lean_box(0);
return v___x_1403_;
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(v_pattern_1374_);
v___x_1405_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_iterateLookaround___at___00__private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_stringInfo_spec__0(v_word_1375_);
v___x_1406_ = l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_fuzzyMatchCore(v_pattern_1374_, v_word_1375_, v___x_1404_, v___x_1405_);
lean_dec_ref(v___x_1405_);
lean_dec_ref(v___x_1404_);
if (lean_obj_tag(v___x_1406_) == 0)
{
lean_object* v___x_1407_; 
v___x_1407_ = lean_box(0);
return v___x_1407_;
}
else
{
lean_object* v_val_1408_; uint8_t v___x_1409_; 
v_val_1408_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_val_1408_);
lean_dec_ref_known(v___x_1406_, 1);
v___x_1409_ = lean_nat_dec_eq(v___x_1380_, v___x_1379_);
if (v___x_1409_ == 0)
{
v_score_1382_ = v_val_1408_;
goto v___jp_1381_;
}
else
{
lean_object* v___x_1410_; lean_object* v_score_1411_; 
v___x_1410_ = lean_obj_once(&l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2, &l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2_once, _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__2);
v_score_1411_ = lean_int_mul(v_val_1408_, v___x_1410_);
lean_dec(v_val_1408_);
v_score_1382_ = v_score_1411_;
goto v___jp_1381_;
}
}
}
}
else
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_box(0);
return v___x_1412_;
}
v___jp_1381_:
{
lean_object* v_perfect_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_perfectMatch_1390_; double v___x_1391_; lean_object* v___x_1392_; double v___x_1393_; double v_normScore_1394_; double v___x_1395_; double v___x_1396_; double v___x_1397_; double v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v_perfect_1383_ = lean_unsigned_to_nat(4u);
v___x_1384_ = lean_nat_mul(v_perfect_1383_, v___x_1380_);
v___x_1385_ = lean_unsigned_to_nat(1u);
v___x_1386_ = lean_nat_add(v___x_1380_, v___x_1385_);
v___x_1387_ = lean_nat_mul(v___x_1380_, v___x_1386_);
lean_dec(v___x_1386_);
v___x_1388_ = lean_nat_shiftr(v___x_1387_, v___x_1385_);
lean_dec(v___x_1387_);
v___x_1389_ = lean_nat_sub(v___x_1388_, v___x_1385_);
lean_dec(v___x_1388_);
v_perfectMatch_1390_ = lean_nat_add(v___x_1384_, v___x_1389_);
lean_dec(v___x_1389_);
lean_dec(v___x_1384_);
v___x_1391_ = l_Float_ofInt(v_score_1382_);
lean_dec(v_score_1382_);
v___x_1392_ = lean_nat_to_int(v_perfectMatch_1390_);
v___x_1393_ = l_Float_ofInt(v___x_1392_);
lean_dec(v___x_1392_);
v_normScore_1394_ = lean_float_div(v___x_1391_, v___x_1393_);
v___x_1395_ = lean_float_once(&l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0, &l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0_once, _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__0);
v___x_1396_ = lean_float_once(&l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1, &l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1_once, _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__1);
v___x_1397_ = lean_float_maximum(v___x_1396_, v_normScore_1394_);
v___x_1398_ = lean_float_minimum(v___x_1395_, v___x_1397_);
v___x_1399_ = lean_box_float(v___x_1398_);
v___x_1400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
return v___x_1400_;
}
}
else
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_obj_once(&l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3, &l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3_once, _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3);
return v___x_1413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___boxed(lean_object* v_pattern_1414_, lean_object* v_word_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_Lean_FuzzyMatching_fuzzyMatchScore_x3f(v_pattern_1414_, v_word_1415_);
lean_dec_ref(v_word_1415_);
lean_dec_ref(v_pattern_1414_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f(lean_object* v_pattern_1417_, lean_object* v_word_1418_, double v_threshold_1419_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_FuzzyMatching_fuzzyMatchScore_x3f(v_pattern_1417_, v_word_1418_);
if (lean_obj_tag(v___x_1420_) == 0)
{
return v___x_1420_;
}
else
{
lean_object* v_val_1421_; double v___x_1422_; uint8_t v___x_1423_; 
v_val_1421_ = lean_ctor_get(v___x_1420_, 0);
v___x_1422_ = lean_unbox_float(v_val_1421_);
v___x_1423_ = lean_float_decLt(v_threshold_1419_, v___x_1422_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; 
lean_dec_ref_known(v___x_1420_, 1);
v___x_1424_ = lean_box(0);
return v___x_1424_;
}
else
{
return v___x_1420_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f___boxed(lean_object* v_pattern_1425_, lean_object* v_word_1426_, lean_object* v_threshold_1427_){
_start:
{
double v_threshold_boxed_1428_; lean_object* v_res_1429_; 
v_threshold_boxed_1428_ = lean_unbox_float(v_threshold_1427_);
lean_dec_ref(v_threshold_1427_);
v_res_1429_ = l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f(v_pattern_1425_, v_word_1426_, v_threshold_boxed_1428_);
lean_dec_ref(v_word_1426_);
lean_dec_ref(v_pattern_1425_);
return v_res_1429_;
}
}
LEAN_EXPORT uint8_t l_Lean_FuzzyMatching_fuzzyMatch(lean_object* v_pattern_1430_, lean_object* v_word_1431_, double v_threshold_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_FuzzyMatching_fuzzyMatchScoreWithThreshold_x3f(v_pattern_1430_, v_word_1431_, v_threshold_1432_);
if (lean_obj_tag(v___x_1433_) == 0)
{
uint8_t v___x_1434_; 
v___x_1434_ = 0;
return v___x_1434_;
}
else
{
uint8_t v___x_1435_; 
lean_dec_ref_known(v___x_1433_, 1);
v___x_1435_ = 1;
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FuzzyMatching_fuzzyMatch___boxed(lean_object* v_pattern_1436_, lean_object* v_word_1437_, lean_object* v_threshold_1438_){
_start:
{
double v_threshold_boxed_1439_; uint8_t v_res_1440_; lean_object* v_r_1441_; 
v_threshold_boxed_1439_ = lean_unbox_float(v_threshold_1438_);
lean_dec_ref(v_threshold_1438_);
v_res_1440_ = l_Lean_FuzzyMatching_fuzzyMatch(v_pattern_1436_, v_word_1437_, v_threshold_boxed_1439_);
lean_dec_ref(v_word_1437_);
lean_dec_ref(v_pattern_1436_);
v_r_1441_ = lean_box(v_res_1440_);
return v_r_1441_;
}
}
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_OfScientific(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Completion_CompletionUtils(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_FuzzyMatching(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_FuzzyMatching_instInhabitedCharRole_default = _init_l_Lean_FuzzyMatching_instInhabitedCharRole_default();
l_Lean_FuzzyMatching_instInhabitedCharRole = _init_l_Lean_FuzzyMatching_instInhabitedCharRole();
l_Lean_FuzzyMatching_instInhabitedScore_default = _init_l_Lean_FuzzyMatching_instInhabitedScore_default();
l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_instInhabitedScore = _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_instInhabitedScore();
l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful = _init_l___private_Lean_Data_FuzzyMatching_0__Lean_FuzzyMatching_Score_awful();
l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1 = _init_l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1();
lean_mark_persistent(l_Lean_FuzzyMatching_fuzzyMatchScore_x3f___closed__3___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_FuzzyMatching(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* initialize_Init_Data_OfScientific(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* initialize_Init_Data_Range(uint8_t builtin);
lean_object* initialize_Lean_Server_Completion_CompletionUtils(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_FuzzyMatching(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Completion_CompletionUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_FuzzyMatching(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_FuzzyMatching(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_FuzzyMatching(builtin);
}
#ifdef __cplusplus
}
#endif
