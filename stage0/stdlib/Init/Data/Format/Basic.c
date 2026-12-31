// Lean compiler output
// Module: Init.Data.Format.Basic
// Imports: public import Init.Data.Int.Basic public import Init.Data.String.Bootstrap import Init.Control.State import Init.Data.Nat.Bitwise.Basic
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
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_posof(lean_object*, uint32_t);
lean_object* lean_string_offsetofpos(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_get(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_string_pushn(lean_object*, uint32_t, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Format_instInhabitedFlattenBehavior_default;
LEAN_EXPORT uint8_t l_Std_Format_instInhabitedFlattenBehavior;
LEAN_EXPORT uint8_t l_Std_Format_instBEqFlattenBehavior_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Format_instBEqFlattenBehavior_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Format_instBEqFlattenBehavior___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Format_instBEqFlattenBehavior_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Format_instBEqFlattenBehavior___closed__0 = (const lean_object*)&l_Std_Format_instBEqFlattenBehavior___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Format_instBEqFlattenBehavior = (const lean_object*)&l_Std_Format_instBEqFlattenBehavior___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Format_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_nil_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_nil_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_line_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_line_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_align_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_align_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_text_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_nest_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_nest_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_append_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_append_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_group_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_group_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_tag_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_tag_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instInhabitedFormat_default;
LEAN_EXPORT lean_object* l_Std_instInhabitedFormat;
static const lean_string_object l_Std_Format_isEmpty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Format_isEmpty___closed__0 = (const lean_object*)&l_Std_Format_isEmpty___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Format_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_fill(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_instAppend___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Format_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Format_instAppend___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Format_instAppend___closed__0 = (const lean_object*)&l_Std_Format_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Format_instAppend = (const lean_object*)&l_Std_Format_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Format_instCoeString___lam__0(lean_object*);
static const lean_closure_object l_Std_Format_instCoeString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Format_instCoeString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Format_instCoeString___closed__0 = (const lean_object*)&l_Std_Format_instCoeString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Format_instCoeString = (const lean_object*)&l_Std_Format_instCoeString___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_join_spec__0(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Format_join___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_isEmpty___closed__0_value)}};
static const lean_object* l_Std_Format_join___closed__0 = (const lean_object*)&l_Std_Format_join___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Format_join(lean_object*);
LEAN_EXPORT uint8_t l_Std_Format_isNil(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_isNil___boxed(lean_object*);
static const lean_ctor_object l_Std_Format_instInhabitedSpaceResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Format_instInhabitedSpaceResult_default___closed__0 = (const lean_object*)&l_Std_Format_instInhabitedSpaceResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Format_instInhabitedSpaceResult_default = (const lean_object*)&l_Std_Format_instInhabitedSpaceResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instInhabitedSpaceResult = (const lean_object*)&l_Std_Format_instInhabitedSpaceResult_default___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_merge(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_merge___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_spec__0(lean_object*);
static const lean_ctor_object l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Format_instBEqFlattenAllowability_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_instBEqFlattenAllowability_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Format_instBEqFlattenAllowability___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Format_instBEqFlattenAllowability_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Format_instBEqFlattenAllowability___closed__0 = (const lean_object*)&l_Std_Format_instBEqFlattenAllowability___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Format_instBEqFlattenAllowability = (const lean_object*)&l_Std_Format_instBEqFlattenAllowability___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Format_FlattenAllowability_shouldFlatten(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_shouldFlatten___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unreachable"};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_bracket(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Format_paren___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Std_Format_paren___closed__0 = (const lean_object*)&l_Std_Format_paren___closed__0_value;
static const lean_string_object l_Std_Format_paren___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Std_Format_paren___closed__1 = (const lean_object*)&l_Std_Format_paren___closed__1_value;
static lean_once_cell_t l_Std_Format_paren___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Format_paren___closed__2;
static lean_once_cell_t l_Std_Format_paren___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Format_paren___closed__3;
static const lean_ctor_object l_Std_Format_paren___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_paren___closed__0_value)}};
static const lean_object* l_Std_Format_paren___closed__4 = (const lean_object*)&l_Std_Format_paren___closed__4_value;
static const lean_ctor_object l_Std_Format_paren___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_paren___closed__1_value)}};
static const lean_object* l_Std_Format_paren___closed__5 = (const lean_object*)&l_Std_Format_paren___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Format_paren(lean_object*);
static const lean_string_object l_Std_Format_sbracket___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Format_sbracket___closed__0 = (const lean_object*)&l_Std_Format_sbracket___closed__0_value;
static const lean_string_object l_Std_Format_sbracket___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Format_sbracket___closed__1 = (const lean_object*)&l_Std_Format_sbracket___closed__1_value;
static lean_once_cell_t l_Std_Format_sbracket___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Format_sbracket___closed__2;
static lean_once_cell_t l_Std_Format_sbracket___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Format_sbracket___closed__3;
static const lean_ctor_object l_Std_Format_sbracket___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_sbracket___closed__0_value)}};
static const lean_object* l_Std_Format_sbracket___closed__4 = (const lean_object*)&l_Std_Format_sbracket___closed__4_value;
static const lean_ctor_object l_Std_Format_sbracket___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_sbracket___closed__1_value)}};
static const lean_object* l_Std_Format_sbracket___closed__5 = (const lean_object*)&l_Std_Format_sbracket___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Format_sbracket(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_bracketFill(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_defIndent;
LEAN_EXPORT uint8_t l_Std_Format_defUnicode;
LEAN_EXPORT lean_object* l_Std_Format_defWidth;
static lean_once_cell_t l_Std_Format_nestD___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Format_nestD___closed__0;
LEAN_EXPORT lean_object* l_Std_Format_nestD(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_indentD(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__0 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__0_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__1 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__1_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__2, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__2 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__2_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__3 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__3_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__4 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__4_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__5 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__5_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__6 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__6_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__7 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__7_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__8 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__8_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__9 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__9_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__10 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__10_value;
static const lean_ctor_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__4_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__5_value)}};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__11 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__11_value;
static const lean_ctor_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__11_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__6_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__7_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__8_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__9_value)}};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__12 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__12_value;
static const lean_ctor_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__12_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__10_value)}};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_get, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__14 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__14_value;
static const lean_closure_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*7, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 7, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__14_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__2_value)} };
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__15 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__15_value;
static const lean_ctor_object l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__0_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__1_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__15_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__3_value),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__3_value)}};
static const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__16 = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__16_value;
LEAN_EXPORT const lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState = (const lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__16_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__4, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__9, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__3 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_map, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__4 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_pure, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__5 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___closed__13_value)} };
static const lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__6 = (const lean_object*)&l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_pretty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instToFormatFormat___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_instToFormatFormat___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_instToFormatFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instToFormatFormat___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_instToFormatFormat___closed__0 = (const lean_object*)&l_Std_instToFormatFormat___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_instToFormatFormat = (const lean_object*)&l_Std_instToFormatFormat___closed__0_value;
LEAN_EXPORT lean_object* l_Std_instToFormatString___lam__0(lean_object*);
static const lean_closure_object l_Std_instToFormatString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instToFormatString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_instToFormatString___closed__0 = (const lean_object*)&l_Std_instToFormatString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_instToFormatString = (const lean_object*)&l_Std_instToFormatString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Format_joinSep___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Format_FlattenBehavior_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_Format_FlattenBehavior_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_Format_FlattenBehavior_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___redArg(lean_object* v_allOrNone_22_){
_start:
{
lean_inc(v_allOrNone_22_);
return v_allOrNone_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___redArg___boxed(lean_object* v_allOrNone_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Format_FlattenBehavior_allOrNone_elim___redArg(v_allOrNone_23_);
lean_dec(v_allOrNone_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_allOrNone_28_){
_start:
{
lean_inc(v_allOrNone_28_);
return v_allOrNone_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_allOrNone_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_allOrNone_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_Format_FlattenBehavior_allOrNone_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_allOrNone_32_);
lean_dec(v_allOrNone_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___redArg(lean_object* v_fill_35_){
_start:
{
lean_inc(v_fill_35_);
return v_fill_35_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___redArg___boxed(lean_object* v_fill_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Format_FlattenBehavior_fill_elim___redArg(v_fill_36_);
lean_dec(v_fill_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_fill_41_){
_start:
{
lean_inc(v_fill_41_);
return v_fill_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenBehavior_fill_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_fill_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_Format_FlattenBehavior_fill_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_fill_45_);
lean_dec(v_fill_45_);
return v_res_47_;
}
}
static uint8_t _init_l_Std_Format_instInhabitedFlattenBehavior_default(void){
_start:
{
uint8_t v___x_48_; 
v___x_48_ = 0;
return v___x_48_;
}
}
static uint8_t _init_l_Std_Format_instInhabitedFlattenBehavior(void){
_start:
{
uint8_t v___x_49_; 
v___x_49_ = 0;
return v___x_49_;
}
}
LEAN_EXPORT uint8_t l_Std_Format_instBEqFlattenBehavior_beq(uint8_t v_x_50_, uint8_t v_y_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_52_ = lean_box(v_x_50_);
v___x_53_ = lean_obj_tag_nat(v___x_52_);
lean_dec(v___x_52_);
v___x_54_ = lean_box(v_y_51_);
v___x_55_ = lean_obj_tag_nat(v___x_54_);
lean_dec(v___x_54_);
v___x_56_ = lean_nat_dec_eq(v___x_53_, v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_instBEqFlattenBehavior_beq___boxed(lean_object* v_x_57_, lean_object* v_y_58_){
_start:
{
uint8_t v_x_24__boxed_59_; uint8_t v_y_25__boxed_60_; uint8_t v_res_61_; lean_object* v_r_62_; 
v_x_24__boxed_59_ = lean_unbox(v_x_57_);
v_y_25__boxed_60_ = lean_unbox(v_y_58_);
v_res_61_ = l_Std_Format_instBEqFlattenBehavior_beq(v_x_24__boxed_59_, v_y_25__boxed_60_);
v_r_62_ = lean_box(v_res_61_);
return v_r_62_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_ctorIdx___impl(lean_object* v_x_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = lean_obj_tag_nat(v_x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_ctorIdx___impl___boxed(lean_object* v_x_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Std_Format_ctorIdx___impl(v_x_67_);
lean_dec(v_x_67_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_ctorElim___redArg(lean_object* v_t_69_, lean_object* v_k_70_){
_start:
{
switch(lean_obj_tag(v_t_69_))
{
case 2:
{
uint8_t v_force_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v_force_71_ = lean_ctor_get_uint8(v_t_69_, 0);
lean_dec_ref_known(v_t_69_, 0);
v___x_72_ = lean_box(v_force_71_);
v___x_73_ = lean_apply_1(v_k_70_, v___x_72_);
return v___x_73_;
}
case 3:
{
lean_object* v_a_74_; lean_object* v___x_75_; 
v_a_74_ = lean_ctor_get(v_t_69_, 0);
lean_inc_ref(v_a_74_);
lean_dec_ref_known(v_t_69_, 1);
v___x_75_ = lean_apply_1(v_k_70_, v_a_74_);
return v___x_75_;
}
case 4:
{
lean_object* v_indent_76_; lean_object* v_f_77_; lean_object* v___x_78_; 
v_indent_76_ = lean_ctor_get(v_t_69_, 0);
lean_inc(v_indent_76_);
v_f_77_ = lean_ctor_get(v_t_69_, 1);
lean_inc(v_f_77_);
lean_dec_ref_known(v_t_69_, 2);
v___x_78_ = lean_apply_2(v_k_70_, v_indent_76_, v_f_77_);
return v___x_78_;
}
case 5:
{
lean_object* v_a_79_; lean_object* v_a_80_; lean_object* v___x_81_; 
v_a_79_ = lean_ctor_get(v_t_69_, 0);
lean_inc(v_a_79_);
v_a_80_ = lean_ctor_get(v_t_69_, 1);
lean_inc(v_a_80_);
lean_dec_ref_known(v_t_69_, 2);
v___x_81_ = lean_apply_2(v_k_70_, v_a_79_, v_a_80_);
return v___x_81_;
}
case 6:
{
lean_object* v_a_82_; uint8_t v_behavior_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v_a_82_ = lean_ctor_get(v_t_69_, 0);
lean_inc(v_a_82_);
v_behavior_83_ = lean_ctor_get_uint8(v_t_69_, sizeof(void*)*1);
lean_dec_ref_known(v_t_69_, 1);
v___x_84_ = lean_box(v_behavior_83_);
v___x_85_ = lean_apply_2(v_k_70_, v_a_82_, v___x_84_);
return v___x_85_;
}
case 7:
{
lean_object* v_a_86_; lean_object* v_a_87_; lean_object* v___x_88_; 
v_a_86_ = lean_ctor_get(v_t_69_, 0);
lean_inc(v_a_86_);
v_a_87_ = lean_ctor_get(v_t_69_, 1);
lean_inc(v_a_87_);
lean_dec_ref_known(v_t_69_, 2);
v___x_88_ = lean_apply_2(v_k_70_, v_a_86_, v_a_87_);
return v___x_88_;
}
default: 
{
lean_dec(v_t_69_);
return v_k_70_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_ctorElim(lean_object* v_motive_89_, lean_object* v_ctorIdx_90_, lean_object* v_t_91_, lean_object* v_h_92_, lean_object* v_k_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Std_Format_ctorElim___redArg(v_t_91_, v_k_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_ctorElim___boxed(lean_object* v_motive_95_, lean_object* v_ctorIdx_96_, lean_object* v_t_97_, lean_object* v_h_98_, lean_object* v_k_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Std_Format_ctorElim(v_motive_95_, v_ctorIdx_96_, v_t_97_, v_h_98_, v_k_99_);
lean_dec(v_ctorIdx_96_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_nil_elim___redArg(lean_object* v_t_101_, lean_object* v_nil_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = l_Std_Format_ctorElim___redArg(v_t_101_, v_nil_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_nil_elim(lean_object* v_motive_104_, lean_object* v_t_105_, lean_object* v_h_106_, lean_object* v_nil_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Std_Format_ctorElim___redArg(v_t_105_, v_nil_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_line_elim___redArg(lean_object* v_t_109_, lean_object* v_line_110_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_Std_Format_ctorElim___redArg(v_t_109_, v_line_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_line_elim(lean_object* v_motive_112_, lean_object* v_t_113_, lean_object* v_h_114_, lean_object* v_line_115_){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = l_Std_Format_ctorElim___redArg(v_t_113_, v_line_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_align_elim___redArg(lean_object* v_t_117_, lean_object* v_align_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l_Std_Format_ctorElim___redArg(v_t_117_, v_align_118_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_align_elim(lean_object* v_motive_120_, lean_object* v_t_121_, lean_object* v_h_122_, lean_object* v_align_123_){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = l_Std_Format_ctorElim___redArg(v_t_121_, v_align_123_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_text_elim___redArg(lean_object* v_t_125_, lean_object* v_text_126_){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = l_Std_Format_ctorElim___redArg(v_t_125_, v_text_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_text_elim(lean_object* v_motive_128_, lean_object* v_t_129_, lean_object* v_h_130_, lean_object* v_text_131_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = l_Std_Format_ctorElim___redArg(v_t_129_, v_text_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_nest_elim___redArg(lean_object* v_t_133_, lean_object* v_nest_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Std_Format_ctorElim___redArg(v_t_133_, v_nest_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_nest_elim(lean_object* v_motive_136_, lean_object* v_t_137_, lean_object* v_h_138_, lean_object* v_nest_139_){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = l_Std_Format_ctorElim___redArg(v_t_137_, v_nest_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_append_elim___redArg(lean_object* v_t_141_, lean_object* v_append_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Std_Format_ctorElim___redArg(v_t_141_, v_append_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_append_elim(lean_object* v_motive_144_, lean_object* v_t_145_, lean_object* v_h_146_, lean_object* v_append_147_){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Std_Format_ctorElim___redArg(v_t_145_, v_append_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_group_elim___redArg(lean_object* v_t_149_, lean_object* v_group_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Std_Format_ctorElim___redArg(v_t_149_, v_group_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_group_elim(lean_object* v_motive_152_, lean_object* v_t_153_, lean_object* v_h_154_, lean_object* v_group_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Std_Format_ctorElim___redArg(v_t_153_, v_group_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_tag_elim___redArg(lean_object* v_t_157_, lean_object* v_tag_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Std_Format_ctorElim___redArg(v_t_157_, v_tag_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_tag_elim(lean_object* v_motive_160_, lean_object* v_t_161_, lean_object* v_h_162_, lean_object* v_tag_163_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = l_Std_Format_ctorElim___redArg(v_t_161_, v_tag_163_);
return v___x_164_;
}
}
static lean_object* _init_l_Std_instInhabitedFormat_default(void){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = lean_box(0);
return v___x_165_;
}
}
static lean_object* _init_l_Std_instInhabitedFormat(void){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_box(0);
return v___x_166_;
}
}
LEAN_EXPORT uint8_t l_Std_Format_isEmpty(lean_object* v_x_168_){
_start:
{
switch(lean_obj_tag(v_x_168_))
{
case 1:
{
uint8_t v___x_169_; 
v___x_169_ = 0;
return v___x_169_;
}
case 3:
{
lean_object* v_a_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v_a_170_ = lean_ctor_get(v_x_168_, 0);
v___x_171_ = ((lean_object*)(l_Std_Format_isEmpty___closed__0));
v___x_172_ = lean_string_dec_eq(v_a_170_, v___x_171_);
return v___x_172_;
}
case 4:
{
lean_object* v_f_173_; 
v_f_173_ = lean_ctor_get(v_x_168_, 1);
v_x_168_ = v_f_173_;
goto _start;
}
case 5:
{
lean_object* v_a_175_; lean_object* v_a_176_; uint8_t v___x_177_; 
v_a_175_ = lean_ctor_get(v_x_168_, 0);
v_a_176_ = lean_ctor_get(v_x_168_, 1);
v___x_177_ = l_Std_Format_isEmpty(v_a_175_);
if (v___x_177_ == 0)
{
return v___x_177_;
}
else
{
v_x_168_ = v_a_176_;
goto _start;
}
}
case 6:
{
lean_object* v_a_179_; 
v_a_179_ = lean_ctor_get(v_x_168_, 0);
v_x_168_ = v_a_179_;
goto _start;
}
case 7:
{
lean_object* v_a_181_; 
v_a_181_ = lean_ctor_get(v_x_168_, 1);
v_x_168_ = v_a_181_;
goto _start;
}
default: 
{
uint8_t v___x_183_; 
v___x_183_ = 1;
return v___x_183_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_isEmpty___boxed(lean_object* v_x_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Std_Format_isEmpty(v_x_184_);
lean_dec(v_x_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_fill(lean_object* v_f_187_){
_start:
{
uint8_t v___x_188_; lean_object* v___x_189_; 
v___x_188_ = 1;
v___x_189_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_189_, 0, v_f_187_);
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*1, v___x_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_instAppend___lam__0(lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_192_, 0, v_a_190_);
lean_ctor_set(v___x_192_, 1, v_a_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_instCoeString___lam__0(lean_object* v_a_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_196_, 0, v_a_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_join_spec__0(lean_object* v_x_199_, lean_object* v_x_200_){
_start:
{
if (!lean_is_scalar(v_x_200_))
{
lean_object* v_head_201_; lean_object* v_tail_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_210_; 
v_head_201_ = lean_ctor_get(v_x_200_, 0);
v_tail_202_ = lean_ctor_get(v_x_200_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v_x_200_);
if (v_isSharedCheck_210_ == 0)
{
v___x_204_ = v_x_200_;
v_isShared_205_ = v_isSharedCheck_210_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_tail_202_);
lean_inc(v_head_201_);
lean_dec(v_x_200_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_210_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_207_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set_tag(v___x_204_, 5);
lean_ctor_set(v___x_204_, 1, v_head_201_);
lean_ctor_set(v___x_204_, 0, v_x_199_);
v___x_207_ = v___x_204_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_x_199_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_head_201_);
v___x_207_ = v_reuseFailAlloc_209_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
v_x_199_ = v___x_207_;
v_x_200_ = v_tail_202_;
goto _start;
}
}
}
else
{
return v_x_199_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_join(lean_object* v_xs_213_){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = ((lean_object*)(l_Std_Format_join___closed__0));
v___x_215_ = l_List_foldl___at___00Std_Format_join_spec__0(v___x_214_, v_xs_213_);
return v___x_215_;
}
}
LEAN_EXPORT uint8_t l_Std_Format_isNil(lean_object* v_x_216_){
_start:
{
if (lean_obj_tag(v_x_216_) == 0)
{
uint8_t v___x_217_; 
v___x_217_ = 1;
return v___x_217_;
}
else
{
uint8_t v___x_218_; 
v___x_218_ = 0;
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_isNil___boxed(lean_object* v_x_219_){
_start:
{
uint8_t v_res_220_; lean_object* v_r_221_; 
v_res_220_ = l_Std_Format_isNil(v_x_219_);
lean_dec(v_x_219_);
v_r_221_ = lean_box(v_res_220_);
return v_r_221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_merge(lean_object* v_w_227_, lean_object* v_r_u2081_228_, lean_object* v_r_u2082_229_){
_start:
{
uint8_t v_foundLine_230_; lean_object* v_space_231_; uint8_t v___x_232_; 
v_foundLine_230_ = lean_ctor_get_uint8(v_r_u2081_228_, sizeof(void*)*1);
v_space_231_ = lean_ctor_get(v_r_u2081_228_, 0);
v___x_232_ = lean_nat_dec_lt(v_w_227_, v_space_231_);
if (v___x_232_ == 0)
{
if (v_foundLine_230_ == 0)
{
lean_object* v___x_233_; lean_object* v_r_u2082_234_; uint8_t v_foundLine_235_; uint8_t v_foundFlattenedHardLine_236_; lean_object* v_space_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_245_; 
v___x_233_ = lean_nat_sub(v_w_227_, v_space_231_);
v_r_u2082_234_ = lean_apply_1(v_r_u2082_229_, v___x_233_);
v_foundLine_235_ = lean_ctor_get_uint8(v_r_u2082_234_, sizeof(void*)*1);
v_foundFlattenedHardLine_236_ = lean_ctor_get_uint8(v_r_u2082_234_, sizeof(void*)*1 + 1);
v_space_237_ = lean_ctor_get(v_r_u2082_234_, 0);
v_isSharedCheck_245_ = !lean_is_exclusive(v_r_u2082_234_);
if (v_isSharedCheck_245_ == 0)
{
v___x_239_ = v_r_u2082_234_;
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_space_237_);
lean_dec(v_r_u2082_234_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_241_; lean_object* v___x_243_; 
v___x_241_ = lean_nat_add(v_space_231_, v_space_237_);
lean_dec(v_space_237_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___x_241_);
v___x_243_ = v___x_239_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_241_);
lean_ctor_set_uint8(v_reuseFailAlloc_244_, sizeof(void*)*1, v_foundLine_235_);
lean_ctor_set_uint8(v_reuseFailAlloc_244_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_236_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
else
{
lean_dec_ref(v_r_u2082_229_);
lean_inc_ref(v_r_u2081_228_);
return v_r_u2081_228_;
}
}
else
{
lean_dec_ref(v_r_u2082_229_);
lean_inc_ref(v_r_u2081_228_);
return v_r_u2081_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_merge___boxed(lean_object* v_w_246_, lean_object* v_r_u2081_247_, lean_object* v_r_u2082_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l___private_Init_Data_Format_Basic_0__Std_Format_merge(v_w_246_, v_r_u2081_247_, v_r_u2082_248_);
lean_dec_ref(v_r_u2081_247_);
lean_dec(v_w_246_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_spec__0(lean_object* v_a_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = lean_nat_to_int(v_a_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(lean_object* v_x_255_, uint8_t v_x_256_, lean_object* v_x_257_, lean_object* v_x_258_){
_start:
{
uint8_t v___y_260_; 
switch(lean_obj_tag(v_x_255_))
{
case 0:
{
lean_object* v___x_269_; 
lean_dec(v_x_258_);
lean_dec(v_x_257_);
v___x_269_ = ((lean_object*)(l_Std_Format_instInhabitedSpaceResult_default___closed__0));
return v___x_269_;
}
case 1:
{
lean_dec(v_x_258_);
lean_dec(v_x_257_);
if (v_x_256_ == 0)
{
uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_270_ = 1;
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_272_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_272_, 0, v___x_271_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*1, v___x_270_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*1 + 1, v_x_256_);
return v___x_272_;
}
else
{
lean_object* v___x_273_; 
v___x_273_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___closed__0));
return v___x_273_;
}
}
case 2:
{
if (v_x_256_ == 0)
{
lean_dec_ref_known(v_x_255_, 0);
v___y_260_ = v_x_256_;
goto v___jp_259_;
}
else
{
uint8_t v_force_274_; 
v_force_274_ = lean_ctor_get_uint8(v_x_255_, 0);
lean_dec_ref_known(v_x_255_, 0);
if (v_force_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; 
lean_dec(v_x_258_);
lean_dec(v_x_257_);
v___x_275_ = lean_unsigned_to_nat(0u);
v___x_276_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_276_, 0, v___x_275_);
lean_ctor_set_uint8(v___x_276_, sizeof(void*)*1, v_force_274_);
lean_ctor_set_uint8(v___x_276_, sizeof(void*)*1 + 1, v_force_274_);
return v___x_276_;
}
else
{
uint8_t v___x_277_; 
v___x_277_ = 0;
v___y_260_ = v___x_277_;
goto v___jp_259_;
}
}
}
case 3:
{
lean_object* v_a_278_; uint32_t v___x_279_; lean_object* v_p_280_; lean_object* v_off_281_; uint8_t v___y_283_; lean_object* v___x_286_; uint8_t v_decide_287_; 
lean_dec(v_x_258_);
lean_dec(v_x_257_);
v_a_278_ = lean_ctor_get(v_x_255_, 0);
lean_inc_ref_n(v_a_278_, 3);
lean_dec_ref_known(v_x_255_, 1);
v___x_279_ = 10;
v_p_280_ = lean_string_posof(v_a_278_, v___x_279_);
lean_inc(v_p_280_);
v_off_281_ = lean_string_offsetofpos(v_a_278_, v_p_280_);
v___x_286_ = lean_string_utf8_byte_size(v_a_278_);
lean_dec_ref(v_a_278_);
v_decide_287_ = lean_nat_dec_eq(v_p_280_, v___x_286_);
lean_dec(v_p_280_);
if (v_decide_287_ == 0)
{
uint8_t v___x_288_; 
v___x_288_ = 1;
v___y_283_ = v___x_288_;
goto v___jp_282_;
}
else
{
uint8_t v___x_289_; 
v___x_289_ = 0;
v___y_283_ = v___x_289_;
goto v___jp_282_;
}
v___jp_282_:
{
if (v_x_256_ == 0)
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_284_, 0, v_off_281_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*1, v___y_283_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*1 + 1, v_x_256_);
return v___x_284_;
}
else
{
lean_object* v___x_285_; 
v___x_285_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_285_, 0, v_off_281_);
lean_ctor_set_uint8(v___x_285_, sizeof(void*)*1, v___y_283_);
lean_ctor_set_uint8(v___x_285_, sizeof(void*)*1 + 1, v___y_283_);
return v___x_285_;
}
}
}
case 4:
{
lean_object* v_indent_290_; lean_object* v_f_291_; lean_object* v___x_292_; 
v_indent_290_ = lean_ctor_get(v_x_255_, 0);
lean_inc(v_indent_290_);
v_f_291_ = lean_ctor_get(v_x_255_, 1);
lean_inc(v_f_291_);
lean_dec_ref_known(v_x_255_, 2);
v___x_292_ = lean_int_sub(v_x_257_, v_indent_290_);
lean_dec(v_indent_290_);
lean_dec(v_x_257_);
v_x_255_ = v_f_291_;
v_x_257_ = v___x_292_;
goto _start;
}
case 5:
{
lean_object* v_a_294_; lean_object* v_a_295_; lean_object* v___x_296_; uint8_t v_foundLine_297_; lean_object* v_space_298_; uint8_t v___x_299_; 
v_a_294_ = lean_ctor_get(v_x_255_, 0);
lean_inc(v_a_294_);
v_a_295_ = lean_ctor_get(v_x_255_, 1);
lean_inc(v_a_295_);
lean_dec_ref_known(v_x_255_, 2);
lean_inc(v_x_258_);
lean_inc(v_x_257_);
v___x_296_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(v_a_294_, v_x_256_, v_x_257_, v_x_258_);
v_foundLine_297_ = lean_ctor_get_uint8(v___x_296_, sizeof(void*)*1);
v_space_298_ = lean_ctor_get(v___x_296_, 0);
v___x_299_ = lean_nat_dec_lt(v_x_258_, v_space_298_);
if (v___x_299_ == 0)
{
if (v_foundLine_297_ == 0)
{
lean_object* v___x_300_; lean_object* v_r_u2082_301_; uint8_t v_foundLine_302_; uint8_t v_foundFlattenedHardLine_303_; lean_object* v_space_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_312_; 
lean_inc(v_space_298_);
lean_dec_ref(v___x_296_);
v___x_300_ = lean_nat_sub(v_x_258_, v_space_298_);
lean_dec(v_x_258_);
v_r_u2082_301_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(v_a_295_, v_x_256_, v_x_257_, v___x_300_);
v_foundLine_302_ = lean_ctor_get_uint8(v_r_u2082_301_, sizeof(void*)*1);
v_foundFlattenedHardLine_303_ = lean_ctor_get_uint8(v_r_u2082_301_, sizeof(void*)*1 + 1);
v_space_304_ = lean_ctor_get(v_r_u2082_301_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v_r_u2082_301_);
if (v_isSharedCheck_312_ == 0)
{
v___x_306_ = v_r_u2082_301_;
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_space_304_);
lean_dec(v_r_u2082_301_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_308_ = lean_nat_add(v_space_298_, v_space_304_);
lean_dec(v_space_304_);
lean_dec(v_space_298_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v___x_308_);
v___x_310_ = v___x_306_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_308_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*1, v_foundLine_302_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_303_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
else
{
lean_dec(v_a_295_);
lean_dec(v_x_258_);
lean_dec(v_x_257_);
return v___x_296_;
}
}
else
{
lean_dec(v_a_295_);
lean_dec(v_x_258_);
lean_dec(v_x_257_);
return v___x_296_;
}
}
case 6:
{
lean_object* v_a_313_; uint8_t v___x_314_; 
v_a_313_ = lean_ctor_get(v_x_255_, 0);
lean_inc(v_a_313_);
lean_dec_ref_known(v_x_255_, 1);
v___x_314_ = 1;
v_x_255_ = v_a_313_;
v_x_256_ = v___x_314_;
goto _start;
}
case 7:
{
lean_object* v_a_316_; 
v_a_316_ = lean_ctor_get(v_x_255_, 1);
lean_inc(v_a_316_);
lean_dec_ref_known(v_x_255_, 2);
v_x_255_ = v_a_316_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
v___jp_259_:
{
lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_261_ = lean_nat_to_int(v_x_258_);
v___x_262_ = lean_int_dec_lt(v___x_261_, v_x_257_);
if (v___x_262_ == 0)
{
uint8_t v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec(v___x_261_);
lean_dec(v_x_257_);
v___x_263_ = 1;
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set_uint8(v___x_265_, sizeof(void*)*1, v___x_263_);
lean_ctor_set_uint8(v___x_265_, sizeof(void*)*1 + 1, v___x_262_);
return v___x_265_;
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_int_sub(v_x_257_, v___x_261_);
lean_dec(v___x_261_);
lean_dec(v_x_257_);
v___x_267_ = l_Int_toNat(v___x_266_);
lean_dec(v___x_266_);
v___x_268_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_268_, 0, v___x_267_);
lean_ctor_set_uint8(v___x_268_, sizeof(void*)*1, v___y_260_);
lean_ctor_set_uint8(v___x_268_, sizeof(void*)*1 + 1, v___y_260_);
return v___x_268_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine___boxed(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_x_320_, lean_object* v_x_321_){
_start:
{
uint8_t v_x_399__boxed_322_; lean_object* v_res_323_; 
v_x_399__boxed_322_ = lean_unbox(v_x_319_);
v_res_323_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(v_x_318_, v_x_399__boxed_322_, v_x_320_, v_x_321_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorIdx___impl(lean_object* v_x_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = lean_obj_tag_nat(v_x_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorIdx___impl___boxed(lean_object* v_x_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Std_Format_FlattenAllowability_ctorIdx___impl(v_x_326_);
lean_dec(v_x_326_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___redArg(lean_object* v_t_328_, lean_object* v_k_329_){
_start:
{
if (!lean_is_scalar(v_t_328_))
{
uint8_t v_fits_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_fits_330_ = lean_ctor_get_uint8(v_t_328_, 0);
v___x_331_ = lean_box(v_fits_330_);
v___x_332_ = lean_apply_1(v_k_329_, v___x_331_);
return v___x_332_;
}
else
{
return v_k_329_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___redArg___boxed(lean_object* v_t_333_, lean_object* v_k_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_333_, v_k_334_);
lean_dec(v_t_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim(lean_object* v_motive_336_, lean_object* v_ctorIdx_337_, lean_object* v_t_338_, lean_object* v_h_339_, lean_object* v_k_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_338_, v_k_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_ctorElim___boxed(lean_object* v_motive_342_, lean_object* v_ctorIdx_343_, lean_object* v_t_344_, lean_object* v_h_345_, lean_object* v_k_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Std_Format_FlattenAllowability_ctorElim(v_motive_342_, v_ctorIdx_343_, v_t_344_, v_h_345_, v_k_346_);
lean_dec(v_t_344_);
lean_dec(v_ctorIdx_343_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___redArg(lean_object* v_t_348_, lean_object* v_allow_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_348_, v_allow_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___redArg___boxed(lean_object* v_t_351_, lean_object* v_allow_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Std_Format_FlattenAllowability_allow_elim___redArg(v_t_351_, v_allow_352_);
lean_dec(v_t_351_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim(lean_object* v_motive_354_, lean_object* v_t_355_, lean_object* v_h_356_, lean_object* v_allow_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_355_, v_allow_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_allow_elim___boxed(lean_object* v_motive_359_, lean_object* v_t_360_, lean_object* v_h_361_, lean_object* v_allow_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Std_Format_FlattenAllowability_allow_elim(v_motive_359_, v_t_360_, v_h_361_, v_allow_362_);
lean_dec(v_t_360_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___redArg(lean_object* v_t_364_, lean_object* v_disallow_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_364_, v_disallow_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___redArg___boxed(lean_object* v_t_367_, lean_object* v_disallow_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Std_Format_FlattenAllowability_disallow_elim___redArg(v_t_367_, v_disallow_368_);
lean_dec(v_t_367_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim(lean_object* v_motive_370_, lean_object* v_t_371_, lean_object* v_h_372_, lean_object* v_disallow_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Std_Format_FlattenAllowability_ctorElim___redArg(v_t_371_, v_disallow_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_disallow_elim___boxed(lean_object* v_motive_375_, lean_object* v_t_376_, lean_object* v_h_377_, lean_object* v_disallow_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_Std_Format_FlattenAllowability_disallow_elim(v_motive_375_, v_t_376_, v_h_377_, v_disallow_378_);
lean_dec(v_t_376_);
return v_res_379_;
}
}
LEAN_EXPORT uint8_t l_Std_Format_instBEqFlattenAllowability_beq(lean_object* v_x_380_, lean_object* v_x_381_){
_start:
{
if (!lean_is_scalar(v_x_380_))
{
if (!lean_is_scalar(v_x_381_))
{
uint8_t v_fits_382_; 
v_fits_382_ = lean_ctor_get_uint8(v_x_381_, 0);
if (v_fits_382_ == 0)
{
uint8_t v_fits_383_; 
v_fits_383_ = lean_ctor_get_uint8(v_x_380_, 0);
if (v_fits_383_ == 0)
{
uint8_t v___x_384_; 
v___x_384_ = 1;
return v___x_384_;
}
else
{
return v_fits_382_;
}
}
else
{
uint8_t v_fits_385_; 
v_fits_385_ = lean_ctor_get_uint8(v_x_380_, 0);
return v_fits_385_;
}
}
else
{
uint8_t v___x_386_; 
v___x_386_ = 0;
return v___x_386_;
}
}
else
{
if (!lean_is_scalar(v_x_381_))
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
else
{
uint8_t v___x_388_; 
v___x_388_ = 1;
return v___x_388_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_instBEqFlattenAllowability_beq___boxed(lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
uint8_t v_res_391_; lean_object* v_r_392_; 
v_res_391_ = l_Std_Format_instBEqFlattenAllowability_beq(v_x_389_, v_x_390_);
lean_dec(v_x_390_);
lean_dec(v_x_389_);
v_r_392_ = lean_box(v_res_391_);
return v_r_392_;
}
}
LEAN_EXPORT uint8_t l_Std_Format_FlattenAllowability_shouldFlatten(lean_object* v_x_395_){
_start:
{
if (!lean_is_scalar(v_x_395_))
{
uint8_t v_fits_396_; 
v_fits_396_ = lean_ctor_get_uint8(v_x_395_, 0);
return v_fits_396_;
}
else
{
uint8_t v___x_397_; 
v___x_397_ = 0;
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_FlattenAllowability_shouldFlatten___boxed(lean_object* v_x_398_){
_start:
{
uint8_t v_res_399_; lean_object* v_r_400_; 
v_res_399_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_x_398_);
lean_dec(v_x_398_);
v_r_400_ = lean_box(v_res_399_);
return v_r_400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(lean_object* v_x_401_, lean_object* v_x_402_, lean_object* v_x_403_){
_start:
{
if (!lean_is_scalar(v_x_401_))
{
lean_object* v_head_405_; lean_object* v_items_406_; 
v_head_405_ = lean_ctor_get(v_x_401_, 0);
lean_inc(v_head_405_);
v_items_406_ = lean_ctor_get(v_head_405_, 1);
lean_inc(v_items_406_);
if (!lean_is_scalar(v_items_406_))
{
lean_object* v_head_409_; lean_object* v_tail_410_; lean_object* v_fla_411_; uint8_t v_flb_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_452_; 
v_head_409_ = lean_ctor_get(v_items_406_, 0);
lean_inc(v_head_409_);
v_tail_410_ = lean_ctor_get(v_x_401_, 1);
lean_inc(v_tail_410_);
lean_dec_ref_known(v_x_401_, 2);
v_fla_411_ = lean_ctor_get(v_head_405_, 0);
v_flb_412_ = lean_ctor_get_uint8(v_head_405_, sizeof(void*)*2);
v_isSharedCheck_452_ = !lean_is_exclusive(v_head_405_);
if (v_isSharedCheck_452_ == 0)
{
lean_object* v_unused_453_; 
v_unused_453_ = lean_ctor_get(v_head_405_, 1);
lean_dec(v_unused_453_);
v___x_414_ = v_head_405_;
v_isShared_415_ = v_isSharedCheck_452_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_fla_411_);
lean_dec(v_head_405_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_452_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v_tail_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_450_; 
v_tail_416_ = lean_ctor_get(v_items_406_, 1);
v_isSharedCheck_450_ = !lean_is_exclusive(v_items_406_);
if (v_isSharedCheck_450_ == 0)
{
lean_object* v_unused_451_; 
v_unused_451_ = lean_ctor_get(v_items_406_, 0);
lean_dec(v_unused_451_);
v___x_418_ = v_items_406_;
v_isShared_419_ = v_isSharedCheck_450_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_tail_416_);
lean_dec(v_items_406_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_450_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v_f_420_; lean_object* v_indent_421_; uint8_t v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v_foundLine_428_; lean_object* v_space_429_; uint8_t v___x_430_; 
v_f_420_ = lean_ctor_get(v_head_409_, 0);
lean_inc(v_f_420_);
v_indent_421_ = lean_ctor_get(v_head_409_, 1);
lean_inc(v_indent_421_);
lean_dec(v_head_409_);
v___x_422_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_411_);
lean_inc_n(v_x_403_, 2);
v___x_423_ = lean_nat_to_int(v_x_403_);
lean_inc(v_x_402_);
v___x_424_ = lean_nat_to_int(v_x_402_);
v___x_425_ = lean_int_add(v___x_423_, v___x_424_);
lean_dec(v___x_424_);
lean_dec(v___x_423_);
v___x_426_ = lean_int_sub(v___x_425_, v_indent_421_);
lean_dec(v_indent_421_);
lean_dec(v___x_425_);
v___x_427_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine(v_f_420_, v___x_422_, v___x_426_, v_x_403_);
v_foundLine_428_ = lean_ctor_get_uint8(v___x_427_, sizeof(void*)*1);
v_space_429_ = lean_ctor_get(v___x_427_, 0);
v___x_430_ = lean_nat_dec_lt(v_x_403_, v_space_429_);
if (v___x_430_ == 0)
{
if (v_foundLine_428_ == 0)
{
lean_object* v___x_432_; 
lean_inc(v_space_429_);
lean_dec_ref(v___x_427_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v_tail_416_);
v___x_432_ = v___x_414_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_fla_411_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_tail_416_);
lean_ctor_set_uint8(v_reuseFailAlloc_449_, sizeof(void*)*2, v_flb_412_);
v___x_432_ = v_reuseFailAlloc_449_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
lean_object* v___x_434_; 
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 1, v_tail_410_);
lean_ctor_set(v___x_418_, 0, v___x_432_);
v___x_434_ = v___x_418_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_432_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_tail_410_);
v___x_434_ = v_reuseFailAlloc_448_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
lean_object* v___x_435_; lean_object* v_r_u2082_436_; uint8_t v_foundLine_437_; uint8_t v_foundFlattenedHardLine_438_; lean_object* v_space_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_447_; 
v___x_435_ = lean_nat_sub(v_x_403_, v_space_429_);
lean_dec(v_x_403_);
v_r_u2082_436_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v___x_434_, v_x_402_, v___x_435_);
v_foundLine_437_ = lean_ctor_get_uint8(v_r_u2082_436_, sizeof(void*)*1);
v_foundFlattenedHardLine_438_ = lean_ctor_get_uint8(v_r_u2082_436_, sizeof(void*)*1 + 1);
v_space_439_ = lean_ctor_get(v_r_u2082_436_, 0);
v_isSharedCheck_447_ = !lean_is_exclusive(v_r_u2082_436_);
if (v_isSharedCheck_447_ == 0)
{
v___x_441_ = v_r_u2082_436_;
v_isShared_442_ = v_isSharedCheck_447_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_space_439_);
lean_dec(v_r_u2082_436_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_447_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_443_ = lean_nat_add(v_space_429_, v_space_439_);
lean_dec(v_space_439_);
lean_dec(v_space_429_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 0, v___x_443_);
v___x_445_ = v___x_441_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_443_);
lean_ctor_set_uint8(v_reuseFailAlloc_446_, sizeof(void*)*1, v_foundLine_437_);
lean_ctor_set_uint8(v_reuseFailAlloc_446_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_438_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
}
else
{
lean_del_object(v___x_418_);
lean_dec(v_tail_416_);
lean_del_object(v___x_414_);
lean_dec(v_fla_411_);
lean_dec(v_tail_410_);
lean_dec(v_x_403_);
lean_dec(v_x_402_);
return v___x_427_;
}
}
else
{
lean_del_object(v___x_418_);
lean_dec(v_tail_416_);
lean_del_object(v___x_414_);
lean_dec(v_fla_411_);
lean_dec(v_tail_410_);
lean_dec(v_x_403_);
lean_dec(v_x_402_);
return v___x_427_;
}
}
}
}
else
{
lean_object* v_tail_407_; 
lean_dec(v_head_405_);
v_tail_407_ = lean_ctor_get(v_x_401_, 1);
lean_inc(v_tail_407_);
lean_dec_ref_known(v_x_401_, 2);
v_x_401_ = v_tail_407_;
goto _start;
}
}
else
{
lean_object* v___x_404_; 
lean_dec(v_x_403_);
lean_dec(v_x_402_);
v___x_404_ = ((lean_object*)(l_Std_Format_instInhabitedSpaceResult_default___closed__0));
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0(uint8_t v_flb_454_, lean_object* v_items_455_, lean_object* v_w_456_, lean_object* v_gs_457_, lean_object* v_toPure_458_, lean_object* v_k_459_){
_start:
{
uint8_t v___y_461_; uint8_t v___x_466_; uint8_t v___x_467_; lean_object* v___x_468_; lean_object* v_g_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v_r_473_; uint8_t v_foundLine_474_; uint8_t v_foundFlattenedHardLine_475_; lean_object* v_space_476_; lean_object* v___y_478_; uint8_t v___x_482_; 
v___x_466_ = 0;
v___x_467_ = l_Std_Format_instBEqFlattenBehavior_beq(v_flb_454_, v___x_466_);
v___x_468_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_468_, 0, v___x_467_);
lean_inc(v_items_455_);
v_g_469_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_g_469_, 0, v___x_468_);
lean_ctor_set(v_g_469_, 1, v_items_455_);
lean_ctor_set_uint8(v_g_469_, sizeof(void*)*2, v_flb_454_);
v___x_470_ = lean_box(0);
v___x_471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_471_, 0, v_g_469_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
v___x_472_ = lean_nat_sub(v_w_456_, v_k_459_);
lean_inc(v___x_472_);
lean_inc(v_k_459_);
v_r_473_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v___x_471_, v_k_459_, v___x_472_);
v_foundLine_474_ = lean_ctor_get_uint8(v_r_473_, sizeof(void*)*1);
v_foundFlattenedHardLine_475_ = lean_ctor_get_uint8(v_r_473_, sizeof(void*)*1 + 1);
v_space_476_ = lean_ctor_get(v_r_473_, 0);
v___x_482_ = lean_nat_dec_lt(v___x_472_, v_space_476_);
if (v___x_482_ == 0)
{
if (v_foundLine_474_ == 0)
{
lean_object* v___x_483_; lean_object* v_r_u2082_484_; uint8_t v_foundLine_485_; uint8_t v_foundFlattenedHardLine_486_; lean_object* v_space_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_495_; 
lean_inc(v_space_476_);
lean_dec_ref(v_r_473_);
v___x_483_ = lean_nat_sub(v___x_472_, v_space_476_);
lean_inc(v_gs_457_);
v_r_u2082_484_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v_gs_457_, v_k_459_, v___x_483_);
v_foundLine_485_ = lean_ctor_get_uint8(v_r_u2082_484_, sizeof(void*)*1);
v_foundFlattenedHardLine_486_ = lean_ctor_get_uint8(v_r_u2082_484_, sizeof(void*)*1 + 1);
v_space_487_ = lean_ctor_get(v_r_u2082_484_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v_r_u2082_484_);
if (v_isSharedCheck_495_ == 0)
{
v___x_489_ = v_r_u2082_484_;
v_isShared_490_ = v_isSharedCheck_495_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_space_487_);
lean_dec(v_r_u2082_484_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_495_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___x_491_; lean_object* v___x_493_; 
v___x_491_ = lean_nat_add(v_space_476_, v_space_487_);
lean_dec(v_space_487_);
lean_dec(v_space_476_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v___x_491_);
v___x_493_ = v___x_489_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_494_, sizeof(void*)*1, v_foundLine_485_);
lean_ctor_set_uint8(v_reuseFailAlloc_494_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_486_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
v___y_478_ = v___x_493_;
goto v___jp_477_;
}
}
}
else
{
lean_dec(v_k_459_);
v___y_478_ = v_r_473_;
goto v___jp_477_;
}
}
else
{
lean_dec(v_k_459_);
v___y_478_ = v_r_473_;
goto v___jp_477_;
}
v___jp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_462_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_462_, 0, v___y_461_);
v___x_463_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v_items_455_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*2, v_flb_454_);
v___x_464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
lean_ctor_set(v___x_464_, 1, v_gs_457_);
v___x_465_ = lean_apply_2(v_toPure_458_, lean_box(0), v___x_464_);
return v___x_465_;
}
v___jp_477_:
{
if (v_foundFlattenedHardLine_475_ == 0)
{
lean_object* v_space_479_; uint8_t v___x_480_; 
v_space_479_ = lean_ctor_get(v___y_478_, 0);
lean_inc(v_space_479_);
lean_dec_ref(v___y_478_);
v___x_480_ = lean_nat_dec_le(v_space_479_, v___x_472_);
lean_dec(v___x_472_);
lean_dec(v_space_479_);
v___y_461_ = v___x_480_;
goto v___jp_460_;
}
else
{
uint8_t v___x_481_; 
lean_dec_ref(v___y_478_);
lean_dec(v___x_472_);
v___x_481_ = 0;
v___y_461_ = v___x_481_;
goto v___jp_460_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0___boxed(lean_object* v_flb_496_, lean_object* v_items_497_, lean_object* v_w_498_, lean_object* v_gs_499_, lean_object* v_toPure_500_, lean_object* v_k_501_){
_start:
{
uint8_t v_flb_boxed_502_; lean_object* v_res_503_; 
v_flb_boxed_502_ = lean_unbox(v_flb_496_);
v_res_503_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0(v_flb_boxed_502_, v_items_497_, v_w_498_, v_gs_499_, v_toPure_500_, v_k_501_);
lean_dec(v_w_498_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(uint8_t v_flb_504_, lean_object* v_items_505_, lean_object* v_gs_506_, lean_object* v_w_507_, lean_object* v_inst_508_, lean_object* v_inst_509_){
_start:
{
lean_object* v_toApplicative_510_; lean_object* v_toBind_511_; lean_object* v_currColumn_512_; lean_object* v_toPure_513_; lean_object* v___x_514_; lean_object* v___f_515_; lean_object* v___x_516_; 
v_toApplicative_510_ = lean_ctor_get(v_inst_508_, 0);
lean_inc_ref(v_toApplicative_510_);
v_toBind_511_ = lean_ctor_get(v_inst_508_, 1);
lean_inc(v_toBind_511_);
lean_dec_ref(v_inst_508_);
v_currColumn_512_ = lean_ctor_get(v_inst_509_, 2);
lean_inc(v_currColumn_512_);
lean_dec_ref(v_inst_509_);
v_toPure_513_ = lean_ctor_get(v_toApplicative_510_, 1);
lean_inc(v_toPure_513_);
lean_dec_ref(v_toApplicative_510_);
v___x_514_ = lean_box(v_flb_504_);
v___f_515_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_515_, 0, v___x_514_);
lean_closure_set(v___f_515_, 1, v_items_505_);
lean_closure_set(v___f_515_, 2, v_w_507_);
lean_closure_set(v___f_515_, 3, v_gs_506_);
lean_closure_set(v___f_515_, 4, v_toPure_513_);
v___x_516_ = lean_apply_4(v_toBind_511_, lean_box(0), lean_box(0), v_currColumn_512_, v___f_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___boxed(lean_object* v_flb_517_, lean_object* v_items_518_, lean_object* v_gs_519_, lean_object* v_w_520_, lean_object* v_inst_521_, lean_object* v_inst_522_){
_start:
{
uint8_t v_flb_boxed_523_; lean_object* v_res_524_; 
v_flb_boxed_523_ = lean_unbox(v_flb_517_);
v_res_524_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_flb_boxed_523_, v_items_518_, v_gs_519_, v_w_520_, v_inst_521_, v_inst_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup(lean_object* v_m_525_, uint8_t v_flb_526_, lean_object* v_items_527_, lean_object* v_gs_528_, lean_object* v_w_529_, lean_object* v_inst_530_, lean_object* v_inst_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_flb_526_, v_items_527_, v_gs_528_, v_w_529_, v_inst_530_, v_inst_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___boxed(lean_object* v_m_533_, lean_object* v_flb_534_, lean_object* v_items_535_, lean_object* v_gs_536_, lean_object* v_w_537_, lean_object* v_inst_538_, lean_object* v_inst_539_){
_start:
{
uint8_t v_flb_boxed_540_; lean_object* v_res_541_; 
v_flb_boxed_540_ = lean_unbox(v_flb_534_);
v_res_541_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup(v_m_533_, v_flb_boxed_540_, v_items_535_, v_gs_536_, v_w_537_, v_inst_538_, v_inst_539_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(lean_object* v_fla_542_, uint8_t v_flb_543_, lean_object* v_tail_544_, lean_object* v_is_x27_545_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_546_, 0, v_fla_542_);
lean_ctor_set(v___x_546_, 1, v_is_x27_545_);
lean_ctor_set_uint8(v___x_546_, sizeof(void*)*2, v_flb_543_);
v___x_547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
lean_ctor_set(v___x_547_, 1, v_tail_544_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0___boxed(lean_object* v_fla_548_, lean_object* v_flb_549_, lean_object* v_tail_550_, lean_object* v_is_x27_551_){
_start:
{
uint8_t v_flb_1480__boxed_552_; lean_object* v_res_553_; 
v_flb_1480__boxed_552_ = lean_unbox(v_flb_549_);
v_res_553_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_548_, v_flb_1480__boxed_552_, v_tail_550_, v_is_x27_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3(lean_object* v_endTags_554_, lean_object* v_activeTags_555_, lean_object* v_toBind_556_, lean_object* v___f_557_, lean_object* v_____r_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_apply_1(v_endTags_554_, v_activeTags_555_);
v___x_560_ = lean_apply_4(v_toBind_556_, lean_box(0), lean_box(0), v___x_559_, v___f_557_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2(lean_object* v_indent_561_, lean_object* v_pushNewline_562_, lean_object* v_toBind_563_, lean_object* v___f_564_, lean_object* v_____r_565_){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_566_ = l_Int_toNat(v_indent_561_);
v___x_567_ = lean_apply_1(v_pushNewline_562_, v___x_566_);
v___x_568_ = lean_apply_4(v_toBind_563_, lean_box(0), lean_box(0), v___x_567_, v___f_564_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2___boxed(lean_object* v_indent_569_, lean_object* v_pushNewline_570_, lean_object* v_toBind_571_, lean_object* v___f_572_, lean_object* v_____r_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2(v_indent_569_, v_pushNewline_570_, v_toBind_571_, v___f_572_, v_____r_573_);
lean_dec(v_indent_569_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__8(lean_object* v_inst_575_, lean_object* v_activeTags_576_, lean_object* v_toBind_577_, lean_object* v___f_578_, lean_object* v_____r_579_){
_start:
{
lean_object* v_endTags_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v_endTags_580_ = lean_ctor_get(v_inst_575_, 4);
lean_inc(v_endTags_580_);
lean_dec_ref(v_inst_575_);
v___x_581_ = lean_apply_1(v_endTags_580_, v_activeTags_576_);
v___x_582_ = lean_apply_4(v_toBind_577_, lean_box(0), lean_box(0), v___x_581_, v___f_578_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7(lean_object* v_indent_583_, lean_object* v_inst_584_, lean_object* v_toBind_585_, lean_object* v___f_586_, lean_object* v___f_587_, lean_object* v_k_588_){
_start:
{
lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_589_ = lean_nat_to_int(v_k_588_);
v___x_590_ = lean_int_dec_lt(v___x_589_, v_indent_583_);
if (v___x_590_ == 0)
{
lean_object* v_pushNewline_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
lean_dec(v___x_589_);
lean_dec(v___f_587_);
v_pushNewline_591_ = lean_ctor_get(v_inst_584_, 1);
lean_inc(v_pushNewline_591_);
lean_dec_ref(v_inst_584_);
v___x_592_ = l_Int_toNat(v_indent_583_);
v___x_593_ = lean_apply_1(v_pushNewline_591_, v___x_592_);
v___x_594_ = lean_apply_4(v_toBind_585_, lean_box(0), lean_box(0), v___x_593_, v___f_586_);
return v___x_594_;
}
else
{
lean_object* v_pushOutput_595_; lean_object* v___x_596_; uint32_t v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
lean_dec(v___f_586_);
v_pushOutput_595_ = lean_ctor_get(v_inst_584_, 0);
lean_inc(v_pushOutput_595_);
lean_dec_ref(v_inst_584_);
v___x_596_ = ((lean_object*)(l_Std_Format_isEmpty___closed__0));
v___x_597_ = 32;
v___x_598_ = lean_int_sub(v_indent_583_, v___x_589_);
lean_dec(v___x_589_);
v___x_599_ = l_Int_toNat(v___x_598_);
lean_dec(v___x_598_);
v___x_600_ = lean_string_pushn(v___x_596_, v___x_597_, v___x_599_);
v___x_601_ = lean_apply_1(v_pushOutput_595_, v___x_600_);
v___x_602_ = lean_apply_4(v_toBind_585_, lean_box(0), lean_box(0), v___x_601_, v___f_587_);
return v___x_602_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7___boxed(lean_object* v_indent_603_, lean_object* v_inst_604_, lean_object* v_toBind_605_, lean_object* v___f_606_, lean_object* v___f_607_, lean_object* v_k_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7(v_indent_603_, v_inst_604_, v_toBind_605_, v___f_606_, v___f_607_, v_k_608_);
lean_dec(v_indent_603_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1(lean_object* v_gs_x27_610_, lean_object* v_tail_611_, lean_object* v_w_612_, lean_object* v_inst_613_, lean_object* v_inst_614_, lean_object* v_____r_615_){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = lean_apply_1(v_gs_x27_610_, v_tail_611_);
v___x_617_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_612_, v_inst_613_, v_inst_614_, v___x_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5(uint8_t v_flb_619_, lean_object* v_tail_620_, lean_object* v_tail_621_, lean_object* v_w_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_toBind_625_, lean_object* v_____r_626_){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
lean_inc_ref(v_inst_624_);
lean_inc_ref(v_inst_623_);
lean_inc(v_w_622_);
v___x_627_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_flb_619_, v_tail_620_, v_tail_621_, v_w_622_, v_inst_623_, v_inst_624_);
v___x_628_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg), 4, 3);
lean_closure_set(v___x_628_, 0, v_w_622_);
lean_closure_set(v___x_628_, 1, v_inst_623_);
lean_closure_set(v___x_628_, 2, v_inst_624_);
v___x_629_ = lean_apply_4(v_toBind_625_, lean_box(0), lean_box(0), v___x_627_, v___x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5___boxed(lean_object* v_flb_630_, lean_object* v_tail_631_, lean_object* v_tail_632_, lean_object* v_w_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_toBind_636_, lean_object* v_____r_637_){
_start:
{
uint8_t v_flb_1572__boxed_638_; lean_object* v_res_639_; 
v_flb_1572__boxed_638_ = lean_unbox(v_flb_630_);
v_res_639_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5(v_flb_1572__boxed_638_, v_tail_631_, v_tail_632_, v_w_633_, v_inst_634_, v_inst_635_, v_toBind_636_, v_____r_637_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6(lean_object* v___x_641_, lean_object* v_breakHere_642_, lean_object* v_w_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_endTags_646_, lean_object* v_activeTags_647_, lean_object* v_toBind_648_, lean_object* v_pushOutput_649_, lean_object* v___x_650_, lean_object* v_____x_651_){
_start:
{
if (!lean_is_scalar(v_____x_651_))
{
lean_object* v_head_654_; lean_object* v_fla_655_; uint8_t v___x_656_; 
v_head_654_ = lean_ctor_get(v_____x_651_, 0);
v_fla_655_ = lean_ctor_get(v_head_654_, 0);
v___x_656_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_655_);
if (v___x_656_ == 0)
{
lean_dec_ref_known(v_____x_651_, 2);
lean_dec_ref(v___x_650_);
lean_dec(v_pushOutput_649_);
lean_dec(v_toBind_648_);
lean_dec(v_activeTags_647_);
lean_dec(v_endTags_646_);
lean_dec_ref(v_inst_645_);
lean_dec_ref(v_inst_644_);
lean_dec(v_w_643_);
lean_inc(v_breakHere_642_);
return v_breakHere_642_;
}
else
{
lean_object* v___f_657_; lean_object* v___f_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___f_657_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__4), 5, 4);
lean_closure_set(v___f_657_, 0, v_w_643_);
lean_closure_set(v___f_657_, 1, v_inst_644_);
lean_closure_set(v___f_657_, 2, v_inst_645_);
lean_closure_set(v___f_657_, 3, v_____x_651_);
lean_inc(v_toBind_648_);
v___f_658_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3), 5, 4);
lean_closure_set(v___f_658_, 0, v_endTags_646_);
lean_closure_set(v___f_658_, 1, v_activeTags_647_);
lean_closure_set(v___f_658_, 2, v_toBind_648_);
lean_closure_set(v___f_658_, 3, v___f_657_);
v___x_659_ = lean_apply_1(v_pushOutput_649_, v___x_650_);
v___x_660_ = lean_apply_4(v_toBind_648_, lean_box(0), lean_box(0), v___x_659_, v___f_658_);
return v___x_660_;
}
}
else
{
lean_object* v___x_652_; lean_object* v___x_653_; 
lean_dec_ref(v___x_650_);
lean_dec(v_pushOutput_649_);
lean_dec(v_toBind_648_);
lean_dec(v_activeTags_647_);
lean_dec(v_endTags_646_);
lean_dec_ref(v_inst_645_);
lean_dec_ref(v_inst_644_);
lean_dec(v_w_643_);
v___x_652_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___closed__0));
v___x_653_ = l_panic___redArg(v___x_641_, v___x_652_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___boxed(lean_object* v___x_661_, lean_object* v_breakHere_662_, lean_object* v_w_663_, lean_object* v_inst_664_, lean_object* v_inst_665_, lean_object* v_endTags_666_, lean_object* v_activeTags_667_, lean_object* v_toBind_668_, lean_object* v_pushOutput_669_, lean_object* v___x_670_, lean_object* v_____x_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6(v___x_661_, v_breakHere_662_, v_w_663_, v_inst_664_, v_inst_665_, v_endTags_666_, v_activeTags_667_, v_toBind_668_, v_pushOutput_669_, v___x_670_, v_____x_671_);
lean_dec(v_breakHere_662_);
lean_dec(v___x_661_);
return v_res_672_;
}
}
static lean_object* _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0));
v___x_674_ = lean_string_length(v___x_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9(lean_object* v_a_675_, lean_object* v_p_676_, lean_object* v___x_677_, lean_object* v_indent_678_, lean_object* v_activeTags_679_, lean_object* v_tail_680_, lean_object* v_fla_681_, uint8_t v_flb_682_, lean_object* v_tail_683_, lean_object* v_w_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_toBind_687_, lean_object* v_gs_x27_688_, lean_object* v_____r_689_){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_is_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v___x_690_ = lean_string_utf8_next(v_a_675_, v_p_676_);
v___x_691_ = lean_string_utf8_extract(v_a_675_, v___x_690_, v___x_677_);
lean_dec(v___x_690_);
v___x_692_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
v___x_693_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_indent_678_);
lean_ctor_set(v___x_693_, 2, v_activeTags_679_);
v_is_694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_is_694_, 0, v___x_693_);
lean_ctor_set(v_is_694_, 1, v_tail_680_);
v___x_695_ = lean_box(1);
v___x_696_ = l_Std_Format_instBEqFlattenAllowability_beq(v_fla_681_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
lean_dec_ref(v_gs_x27_688_);
lean_inc_ref(v_inst_686_);
lean_inc_ref(v_inst_685_);
lean_inc(v_w_684_);
v___x_697_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_flb_682_, v_is_694_, v_tail_683_, v_w_684_, v_inst_685_, v_inst_686_);
v___x_698_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg), 4, 3);
lean_closure_set(v___x_698_, 0, v_w_684_);
lean_closure_set(v___x_698_, 1, v_inst_685_);
lean_closure_set(v___x_698_, 2, v_inst_686_);
v___x_699_ = lean_apply_4(v_toBind_687_, lean_box(0), lean_box(0), v___x_697_, v___x_698_);
return v___x_699_;
}
else
{
lean_object* v___x_700_; lean_object* v___x_701_; 
lean_dec(v_toBind_687_);
lean_dec(v_tail_683_);
v___x_700_ = lean_apply_1(v_gs_x27_688_, v_is_694_);
v___x_701_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_684_, v_inst_685_, v_inst_686_, v___x_700_);
return v___x_701_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9___boxed(lean_object* v_a_702_, lean_object* v_p_703_, lean_object* v___x_704_, lean_object* v_indent_705_, lean_object* v_activeTags_706_, lean_object* v_tail_707_, lean_object* v_fla_708_, lean_object* v_flb_709_, lean_object* v_tail_710_, lean_object* v_w_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_toBind_714_, lean_object* v_gs_x27_715_, lean_object* v_____r_716_){
_start:
{
uint8_t v_flb_1610__boxed_717_; lean_object* v_res_718_; 
v_flb_1610__boxed_717_ = lean_unbox(v_flb_709_);
v_res_718_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9(v_a_702_, v_p_703_, v___x_704_, v_indent_705_, v_activeTags_706_, v_tail_707_, v_fla_708_, v_flb_1610__boxed_717_, v_tail_710_, v_w_711_, v_inst_712_, v_inst_713_, v_toBind_714_, v_gs_x27_715_, v_____r_716_);
lean_dec(v_fla_708_);
lean_dec(v___x_704_);
lean_dec(v_p_703_);
lean_dec_ref(v_a_702_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12(lean_object* v_activeTags_719_, lean_object* v_a_720_, lean_object* v_indent_721_, lean_object* v_tail_722_, lean_object* v_gs_x27_723_, lean_object* v_w_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_____r_727_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_728_ = lean_unsigned_to_nat(1u);
v___x_729_ = lean_nat_add(v_activeTags_719_, v___x_728_);
v___x_730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_730_, 0, v_a_720_);
lean_ctor_set(v___x_730_, 1, v_indent_721_);
lean_ctor_set(v___x_730_, 2, v___x_729_);
v___x_731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
lean_ctor_set(v___x_731_, 1, v_tail_722_);
v___x_732_ = lean_apply_1(v_gs_x27_723_, v___x_731_);
v___x_733_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_724_, v_inst_725_, v_inst_726_, v___x_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12___boxed(lean_object* v_activeTags_734_, lean_object* v_a_735_, lean_object* v_indent_736_, lean_object* v_tail_737_, lean_object* v_gs_x27_738_, lean_object* v_w_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_____r_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12(v_activeTags_734_, v_a_735_, v_indent_736_, v_tail_737_, v_gs_x27_738_, v_w_739_, v_inst_740_, v_inst_741_, v_____r_742_);
lean_dec(v_activeTags_734_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(lean_object* v_w_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_x_747_){
_start:
{
if (!lean_is_scalar(v_x_747_))
{
lean_object* v_head_752_; lean_object* v_items_753_; 
v_head_752_ = lean_ctor_get(v_x_747_, 0);
v_items_753_ = lean_ctor_get(v_head_752_, 1);
lean_inc(v_items_753_);
if (!lean_is_scalar(v_items_753_))
{
lean_object* v_head_756_; lean_object* v_toBind_757_; lean_object* v_tail_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_901_; 
lean_inc(v_head_752_);
v_head_756_ = lean_ctor_get(v_items_753_, 0);
lean_inc(v_head_756_);
v_toBind_757_ = lean_ctor_get(v_inst_745_, 1);
v_tail_758_ = lean_ctor_get(v_x_747_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_x_747_);
if (v_isSharedCheck_901_ == 0)
{
lean_object* v_unused_902_; 
v_unused_902_ = lean_ctor_get(v_x_747_, 0);
lean_dec(v_unused_902_);
v___x_760_ = v_x_747_;
v_isShared_761_ = v_isSharedCheck_901_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_tail_758_);
lean_dec(v_x_747_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_901_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v_fla_762_; uint8_t v_flb_763_; lean_object* v_tail_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_899_; 
v_fla_762_ = lean_ctor_get(v_head_752_, 0);
lean_inc(v_fla_762_);
v_flb_763_ = lean_ctor_get_uint8(v_head_752_, sizeof(void*)*2);
lean_dec(v_head_752_);
v_tail_764_ = lean_ctor_get(v_items_753_, 1);
v_isSharedCheck_899_ = !lean_is_exclusive(v_items_753_);
if (v_isSharedCheck_899_ == 0)
{
lean_object* v_unused_900_; 
v_unused_900_ = lean_ctor_get(v_items_753_, 0);
lean_dec(v_unused_900_);
v___x_766_ = v_items_753_;
v_isShared_767_ = v_isSharedCheck_899_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_tail_764_);
lean_dec(v_items_753_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_899_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v_f_768_; lean_object* v_indent_769_; lean_object* v_activeTags_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_898_; 
v_f_768_ = lean_ctor_get(v_head_756_, 0);
v_indent_769_ = lean_ctor_get(v_head_756_, 1);
v_activeTags_770_ = lean_ctor_get(v_head_756_, 2);
v_isSharedCheck_898_ = !lean_is_exclusive(v_head_756_);
if (v_isSharedCheck_898_ == 0)
{
v___x_772_ = v_head_756_;
v_isShared_773_ = v_isSharedCheck_898_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_activeTags_770_);
lean_inc(v_indent_769_);
lean_inc(v_f_768_);
lean_dec(v_head_756_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_898_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_774_; lean_object* v_gs_x27_775_; 
v___x_774_ = lean_box(v_flb_763_);
lean_inc(v_tail_758_);
lean_inc(v_fla_762_);
v_gs_x27_775_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v_gs_x27_775_, 0, v_fla_762_);
lean_closure_set(v_gs_x27_775_, 1, v___x_774_);
lean_closure_set(v_gs_x27_775_, 2, v_tail_758_);
switch(lean_obj_tag(v_f_768_))
{
case 0:
{
lean_object* v_endTags_776_; lean_object* v___f_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
lean_inc(v_toBind_757_);
lean_del_object(v___x_772_);
lean_dec(v_indent_769_);
lean_del_object(v___x_766_);
lean_dec(v_fla_762_);
lean_del_object(v___x_760_);
lean_dec(v_tail_758_);
v_endTags_776_ = lean_ctor_get(v_inst_746_, 4);
lean_inc(v_endTags_776_);
v___f_777_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1), 6, 5);
lean_closure_set(v___f_777_, 0, v_gs_x27_775_);
lean_closure_set(v___f_777_, 1, v_tail_764_);
lean_closure_set(v___f_777_, 2, v_w_744_);
lean_closure_set(v___f_777_, 3, v_inst_745_);
lean_closure_set(v___f_777_, 4, v_inst_746_);
v___x_778_ = lean_apply_1(v_endTags_776_, v_activeTags_770_);
v___x_779_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_778_, v___f_777_);
return v___x_779_;
}
case 1:
{
lean_inc(v_toBind_757_);
lean_del_object(v___x_772_);
lean_del_object(v___x_766_);
lean_del_object(v___x_760_);
if (v_flb_763_ == 0)
{
uint8_t v___x_780_; 
lean_dec(v_tail_758_);
v___x_780_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_762_);
lean_dec(v_fla_762_);
if (v___x_780_ == 0)
{
lean_object* v_pushNewline_781_; lean_object* v_endTags_782_; lean_object* v___f_783_; lean_object* v___f_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v_pushNewline_781_ = lean_ctor_get(v_inst_746_, 1);
lean_inc(v_pushNewline_781_);
v_endTags_782_ = lean_ctor_get(v_inst_746_, 4);
lean_inc(v_endTags_782_);
v___f_783_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1), 6, 5);
lean_closure_set(v___f_783_, 0, v_gs_x27_775_);
lean_closure_set(v___f_783_, 1, v_tail_764_);
lean_closure_set(v___f_783_, 2, v_w_744_);
lean_closure_set(v___f_783_, 3, v_inst_745_);
lean_closure_set(v___f_783_, 4, v_inst_746_);
lean_inc(v_toBind_757_);
v___f_784_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3), 5, 4);
lean_closure_set(v___f_784_, 0, v_endTags_782_);
lean_closure_set(v___f_784_, 1, v_activeTags_770_);
lean_closure_set(v___f_784_, 2, v_toBind_757_);
lean_closure_set(v___f_784_, 3, v___f_783_);
v___x_785_ = l_Int_toNat(v_indent_769_);
lean_dec(v_indent_769_);
v___x_786_ = lean_apply_1(v_pushNewline_781_, v___x_785_);
v___x_787_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_786_, v___f_784_);
return v___x_787_;
}
else
{
lean_object* v_pushOutput_788_; lean_object* v_endTags_789_; lean_object* v___f_790_; lean_object* v___f_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
lean_dec(v_indent_769_);
v_pushOutput_788_ = lean_ctor_get(v_inst_746_, 0);
lean_inc(v_pushOutput_788_);
v_endTags_789_ = lean_ctor_get(v_inst_746_, 4);
lean_inc(v_endTags_789_);
v___f_790_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1), 6, 5);
lean_closure_set(v___f_790_, 0, v_gs_x27_775_);
lean_closure_set(v___f_790_, 1, v_tail_764_);
lean_closure_set(v___f_790_, 2, v_w_744_);
lean_closure_set(v___f_790_, 3, v_inst_745_);
lean_closure_set(v___f_790_, 4, v_inst_746_);
lean_inc(v_toBind_757_);
v___f_791_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3), 5, 4);
lean_closure_set(v___f_791_, 0, v_endTags_789_);
lean_closure_set(v___f_791_, 1, v_activeTags_770_);
lean_closure_set(v___f_791_, 2, v_toBind_757_);
lean_closure_set(v___f_791_, 3, v___f_790_);
v___x_792_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0));
v___x_793_ = lean_apply_1(v_pushOutput_788_, v___x_792_);
v___x_794_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_793_, v___f_791_);
return v___x_794_;
}
}
else
{
lean_object* v_pushOutput_795_; lean_object* v_pushNewline_796_; lean_object* v_endTags_797_; lean_object* v___x_798_; lean_object* v___f_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_breakHere_803_; uint8_t v___x_804_; 
lean_dec_ref(v_gs_x27_775_);
v_pushOutput_795_ = lean_ctor_get(v_inst_746_, 0);
v_pushNewline_796_ = lean_ctor_get(v_inst_746_, 1);
v_endTags_797_ = lean_ctor_get(v_inst_746_, 4);
v___x_798_ = lean_box(v_flb_763_);
lean_inc_n(v_toBind_757_, 3);
lean_inc_ref(v_inst_746_);
lean_inc_ref(v_inst_745_);
lean_inc(v_w_744_);
lean_inc(v_tail_758_);
lean_inc(v_tail_764_);
v___f_799_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_799_, 0, v___x_798_);
lean_closure_set(v___f_799_, 1, v_tail_764_);
lean_closure_set(v___f_799_, 2, v_tail_758_);
lean_closure_set(v___f_799_, 3, v_w_744_);
lean_closure_set(v___f_799_, 4, v_inst_745_);
lean_closure_set(v___f_799_, 5, v_inst_746_);
lean_closure_set(v___f_799_, 6, v_toBind_757_);
lean_inc(v_activeTags_770_);
lean_inc(v_endTags_797_);
v___f_800_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3), 5, 4);
lean_closure_set(v___f_800_, 0, v_endTags_797_);
lean_closure_set(v___f_800_, 1, v_activeTags_770_);
lean_closure_set(v___f_800_, 2, v_toBind_757_);
lean_closure_set(v___f_800_, 3, v___f_799_);
v___x_801_ = l_Int_toNat(v_indent_769_);
lean_dec(v_indent_769_);
lean_inc(v_pushNewline_796_);
v___x_802_ = lean_apply_1(v_pushNewline_796_, v___x_801_);
v_breakHere_803_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_802_, v___f_800_);
v___x_804_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_762_);
lean_dec(v_fla_762_);
if (v___x_804_ == 0)
{
lean_dec(v_activeTags_770_);
lean_dec(v_tail_764_);
lean_dec(v_tail_758_);
lean_dec(v_toBind_757_);
lean_dec_ref(v_inst_746_);
lean_dec_ref(v_inst_745_);
lean_dec(v_w_744_);
return v_breakHere_803_;
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___f_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_805_ = lean_box(0);
lean_inc_ref_n(v_inst_745_, 2);
v___x_806_ = l_instInhabitedOfMonad___redArg(v_inst_745_, v___x_805_);
v___x_807_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0));
lean_inc(v_pushOutput_795_);
lean_inc(v_toBind_757_);
lean_inc(v_endTags_797_);
lean_inc_ref(v_inst_746_);
lean_inc(v_w_744_);
v___f_808_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_808_, 0, v___x_806_);
lean_closure_set(v___f_808_, 1, v_breakHere_803_);
lean_closure_set(v___f_808_, 2, v_w_744_);
lean_closure_set(v___f_808_, 3, v_inst_745_);
lean_closure_set(v___f_808_, 4, v_inst_746_);
lean_closure_set(v___f_808_, 5, v_endTags_797_);
lean_closure_set(v___f_808_, 6, v_activeTags_770_);
lean_closure_set(v___f_808_, 7, v_toBind_757_);
lean_closure_set(v___f_808_, 8, v_pushOutput_795_);
lean_closure_set(v___f_808_, 9, v___x_807_);
v___x_809_ = lean_obj_once(&l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1, &l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1_once, _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1);
v___x_810_ = lean_nat_sub(v_w_744_, v___x_809_);
lean_dec(v_w_744_);
v___x_811_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_flb_763_, v_tail_764_, v_tail_758_, v___x_810_, v_inst_745_, v_inst_746_);
v___x_812_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_811_, v___f_808_);
return v___x_812_;
}
}
}
case 2:
{
uint8_t v_force_813_; lean_object* v___f_814_; lean_object* v___f_815_; lean_object* v___f_816_; uint8_t v___x_820_; 
lean_inc_n(v_toBind_757_, 3);
lean_del_object(v___x_772_);
lean_del_object(v___x_766_);
lean_del_object(v___x_760_);
lean_dec(v_tail_758_);
v_force_813_ = lean_ctor_get_uint8(v_f_768_, 0);
lean_dec_ref_known(v_f_768_, 0);
lean_inc_ref_n(v_inst_746_, 3);
v___f_814_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1), 6, 5);
lean_closure_set(v___f_814_, 0, v_gs_x27_775_);
lean_closure_set(v___f_814_, 1, v_tail_764_);
lean_closure_set(v___f_814_, 2, v_w_744_);
lean_closure_set(v___f_814_, 3, v_inst_745_);
lean_closure_set(v___f_814_, 4, v_inst_746_);
lean_inc_ref(v___f_814_);
lean_inc(v_activeTags_770_);
v___f_815_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__8), 5, 4);
lean_closure_set(v___f_815_, 0, v_inst_746_);
lean_closure_set(v___f_815_, 1, v_activeTags_770_);
lean_closure_set(v___f_815_, 2, v_toBind_757_);
lean_closure_set(v___f_815_, 3, v___f_814_);
lean_inc_ref(v___f_815_);
v___f_816_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_816_, 0, v_indent_769_);
lean_closure_set(v___f_816_, 1, v_inst_746_);
lean_closure_set(v___f_816_, 2, v_toBind_757_);
lean_closure_set(v___f_816_, 3, v___f_815_);
lean_closure_set(v___f_816_, 4, v___f_815_);
v___x_820_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_762_);
lean_dec(v_fla_762_);
if (v___x_820_ == 0)
{
lean_dec_ref(v___f_814_);
lean_dec(v_activeTags_770_);
goto v___jp_817_;
}
else
{
if (v_force_813_ == 0)
{
lean_object* v_endTags_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
lean_dec_ref(v___f_816_);
v_endTags_821_ = lean_ctor_get(v_inst_746_, 4);
lean_inc(v_endTags_821_);
lean_dec_ref(v_inst_746_);
v___x_822_ = lean_apply_1(v_endTags_821_, v_activeTags_770_);
v___x_823_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_822_, v___f_814_);
return v___x_823_;
}
else
{
lean_dec_ref(v___f_814_);
lean_dec(v_activeTags_770_);
goto v___jp_817_;
}
}
v___jp_817_:
{
lean_object* v_currColumn_818_; lean_object* v___x_819_; 
v_currColumn_818_ = lean_ctor_get(v_inst_746_, 2);
lean_inc(v_currColumn_818_);
lean_dec_ref(v_inst_746_);
v___x_819_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v_currColumn_818_, v___f_816_);
return v___x_819_;
}
}
case 3:
{
lean_object* v_a_824_; uint32_t v___x_825_; lean_object* v_p_826_; lean_object* v___x_827_; uint8_t v_decide_828_; 
lean_inc(v_toBind_757_);
lean_del_object(v___x_772_);
lean_del_object(v___x_766_);
lean_del_object(v___x_760_);
v_a_824_ = lean_ctor_get(v_f_768_, 0);
lean_inc_ref_n(v_a_824_, 2);
lean_dec_ref_known(v_f_768_, 1);
v___x_825_ = 10;
v_p_826_ = lean_string_posof(v_a_824_, v___x_825_);
v___x_827_ = lean_string_utf8_byte_size(v_a_824_);
v_decide_828_ = lean_nat_dec_eq(v_p_826_, v___x_827_);
if (v_decide_828_ == 0)
{
lean_object* v_pushOutput_829_; lean_object* v_pushNewline_830_; lean_object* v___x_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v_pushOutput_829_ = lean_ctor_get(v_inst_746_, 0);
lean_inc(v_pushOutput_829_);
v_pushNewline_830_ = lean_ctor_get(v_inst_746_, 1);
lean_inc(v_pushNewline_830_);
v___x_831_ = lean_box(v_flb_763_);
lean_inc_n(v_toBind_757_, 2);
lean_inc(v_indent_769_);
lean_inc(v_p_826_);
lean_inc_ref(v_a_824_);
v___f_832_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9___boxed), 15, 14);
lean_closure_set(v___f_832_, 0, v_a_824_);
lean_closure_set(v___f_832_, 1, v_p_826_);
lean_closure_set(v___f_832_, 2, v___x_827_);
lean_closure_set(v___f_832_, 3, v_indent_769_);
lean_closure_set(v___f_832_, 4, v_activeTags_770_);
lean_closure_set(v___f_832_, 5, v_tail_764_);
lean_closure_set(v___f_832_, 6, v_fla_762_);
lean_closure_set(v___f_832_, 7, v___x_831_);
lean_closure_set(v___f_832_, 8, v_tail_758_);
lean_closure_set(v___f_832_, 9, v_w_744_);
lean_closure_set(v___f_832_, 10, v_inst_745_);
lean_closure_set(v___f_832_, 11, v_inst_746_);
lean_closure_set(v___f_832_, 12, v_toBind_757_);
lean_closure_set(v___f_832_, 13, v_gs_x27_775_);
v___f_833_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_833_, 0, v_indent_769_);
lean_closure_set(v___f_833_, 1, v_pushNewline_830_);
lean_closure_set(v___f_833_, 2, v_toBind_757_);
lean_closure_set(v___f_833_, 3, v___f_832_);
v___x_834_ = lean_unsigned_to_nat(0u);
v___x_835_ = lean_string_utf8_extract(v_a_824_, v___x_834_, v_p_826_);
lean_dec(v_p_826_);
lean_dec_ref(v_a_824_);
v___x_836_ = lean_apply_1(v_pushOutput_829_, v___x_835_);
v___x_837_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_836_, v___f_833_);
return v___x_837_;
}
else
{
lean_object* v_pushOutput_838_; lean_object* v_endTags_839_; lean_object* v___f_840_; lean_object* v___f_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
lean_dec(v_p_826_);
lean_dec(v_indent_769_);
lean_dec(v_fla_762_);
lean_dec(v_tail_758_);
v_pushOutput_838_ = lean_ctor_get(v_inst_746_, 0);
lean_inc(v_pushOutput_838_);
v_endTags_839_ = lean_ctor_get(v_inst_746_, 4);
lean_inc(v_endTags_839_);
v___f_840_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1), 6, 5);
lean_closure_set(v___f_840_, 0, v_gs_x27_775_);
lean_closure_set(v___f_840_, 1, v_tail_764_);
lean_closure_set(v___f_840_, 2, v_w_744_);
lean_closure_set(v___f_840_, 3, v_inst_745_);
lean_closure_set(v___f_840_, 4, v_inst_746_);
lean_inc(v_toBind_757_);
v___f_841_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3), 5, 4);
lean_closure_set(v___f_841_, 0, v_endTags_839_);
lean_closure_set(v___f_841_, 1, v_activeTags_770_);
lean_closure_set(v___f_841_, 2, v_toBind_757_);
lean_closure_set(v___f_841_, 3, v___f_840_);
v___x_842_ = lean_apply_1(v_pushOutput_838_, v_a_824_);
v___x_843_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_842_, v___f_841_);
return v___x_843_;
}
}
case 4:
{
lean_object* v_indent_844_; lean_object* v_f_845_; lean_object* v___x_846_; lean_object* v___x_848_; 
lean_dec_ref(v_gs_x27_775_);
lean_del_object(v___x_760_);
v_indent_844_ = lean_ctor_get(v_f_768_, 0);
lean_inc(v_indent_844_);
v_f_845_ = lean_ctor_get(v_f_768_, 1);
lean_inc(v_f_845_);
lean_dec_ref_known(v_f_768_, 2);
v___x_846_ = lean_int_add(v_indent_769_, v_indent_844_);
lean_dec(v_indent_844_);
lean_dec(v_indent_769_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 1, v___x_846_);
lean_ctor_set(v___x_772_, 0, v_f_845_);
v___x_848_ = v___x_772_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_f_845_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_854_, 2, v_activeTags_770_);
v___x_848_ = v_reuseFailAlloc_854_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_848_);
v___x_850_ = v___x_766_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_tail_764_);
v___x_850_ = v_reuseFailAlloc_853_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; 
v___x_851_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_762_, v_flb_763_, v_tail_758_, v___x_850_);
v_x_747_ = v___x_851_;
goto _start;
}
}
}
case 5:
{
lean_object* v_a_855_; lean_object* v_a_856_; lean_object* v___x_857_; lean_object* v___x_859_; 
lean_dec_ref(v_gs_x27_775_);
v_a_855_ = lean_ctor_get(v_f_768_, 0);
lean_inc(v_a_855_);
v_a_856_ = lean_ctor_get(v_f_768_, 1);
lean_inc(v_a_856_);
lean_dec_ref_known(v_f_768_, 2);
v___x_857_ = lean_unsigned_to_nat(0u);
lean_inc(v_indent_769_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 2, v___x_857_);
lean_ctor_set(v___x_772_, 0, v_a_855_);
v___x_859_ = v___x_772_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_855_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_indent_769_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v___x_857_);
v___x_859_ = v_reuseFailAlloc_869_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_860_; lean_object* v___x_862_; 
v___x_860_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_860_, 0, v_a_856_);
lean_ctor_set(v___x_860_, 1, v_indent_769_);
lean_ctor_set(v___x_860_, 2, v_activeTags_770_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_860_);
v___x_862_ = v___x_766_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_860_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v_tail_764_);
v___x_862_ = v_reuseFailAlloc_868_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_864_; 
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v___x_862_);
lean_ctor_set(v___x_760_, 0, v___x_859_);
v___x_864_ = v___x_760_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v___x_862_);
v___x_864_ = v_reuseFailAlloc_867_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; 
v___x_865_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_762_, v_flb_763_, v_tail_758_, v___x_864_);
v_x_747_ = v___x_865_;
goto _start;
}
}
}
}
case 6:
{
lean_object* v_a_870_; uint8_t v_behavior_871_; uint8_t v___x_872_; 
lean_dec_ref(v_gs_x27_775_);
lean_del_object(v___x_760_);
v_a_870_ = lean_ctor_get(v_f_768_, 0);
lean_inc(v_a_870_);
v_behavior_871_ = lean_ctor_get_uint8(v_f_768_, sizeof(void*)*1);
lean_dec_ref_known(v_f_768_, 1);
v___x_872_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_762_);
if (v___x_872_ == 0)
{
lean_object* v___x_874_; 
lean_inc(v_toBind_757_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 0, v_a_870_);
v___x_874_ = v___x_772_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_a_870_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_indent_769_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_activeTags_770_);
v___x_874_ = v_reuseFailAlloc_883_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = lean_box(0);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 1, v___x_875_);
lean_ctor_set(v___x_766_, 0, v___x_874_);
v___x_877_ = v___x_766_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_874_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v___x_875_);
v___x_877_ = v_reuseFailAlloc_882_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_878_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_762_, v_flb_763_, v_tail_758_, v_tail_764_);
lean_inc_ref(v_inst_746_);
lean_inc_ref(v_inst_745_);
lean_inc(v_w_744_);
v___x_879_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg(v_behavior_871_, v___x_877_, v___x_878_, v_w_744_, v_inst_745_, v_inst_746_);
v___x_880_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg), 4, 3);
lean_closure_set(v___x_880_, 0, v_w_744_);
lean_closure_set(v___x_880_, 1, v_inst_745_);
lean_closure_set(v___x_880_, 2, v_inst_746_);
v___x_881_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_879_, v___x_880_);
return v___x_881_;
}
}
}
else
{
lean_object* v___x_885_; 
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 0, v_a_870_);
v___x_885_ = v___x_772_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_a_870_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_indent_769_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v_activeTags_770_);
v___x_885_ = v_reuseFailAlloc_891_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_887_; 
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_885_);
v___x_887_ = v___x_766_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_885_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_tail_764_);
v___x_887_ = v_reuseFailAlloc_890_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
lean_object* v___x_888_; 
v___x_888_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_762_, v_flb_763_, v_tail_758_, v___x_887_);
v_x_747_ = v___x_888_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_a_892_; lean_object* v_a_893_; lean_object* v_startTag_894_; lean_object* v___f_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
lean_inc(v_toBind_757_);
lean_del_object(v___x_772_);
lean_del_object(v___x_766_);
lean_dec(v_fla_762_);
lean_del_object(v___x_760_);
lean_dec(v_tail_758_);
v_a_892_ = lean_ctor_get(v_f_768_, 0);
lean_inc(v_a_892_);
v_a_893_ = lean_ctor_get(v_f_768_, 1);
lean_inc(v_a_893_);
lean_dec_ref_known(v_f_768_, 2);
v_startTag_894_ = lean_ctor_get(v_inst_746_, 3);
lean_inc(v_startTag_894_);
v___f_895_ = lean_alloc_closure((void*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12___boxed), 9, 8);
lean_closure_set(v___f_895_, 0, v_activeTags_770_);
lean_closure_set(v___f_895_, 1, v_a_893_);
lean_closure_set(v___f_895_, 2, v_indent_769_);
lean_closure_set(v___f_895_, 3, v_tail_764_);
lean_closure_set(v___f_895_, 4, v_gs_x27_775_);
lean_closure_set(v___f_895_, 5, v_w_744_);
lean_closure_set(v___f_895_, 6, v_inst_745_);
lean_closure_set(v___f_895_, 7, v_inst_746_);
v___x_896_ = lean_apply_1(v_startTag_894_, v_a_892_);
v___x_897_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_896_, v___f_895_);
return v___x_897_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
else
{
lean_object* v_tail_754_; 
v_tail_754_ = lean_ctor_get(v_x_747_, 1);
lean_inc(v_tail_754_);
lean_dec_ref_known(v_x_747_, 2);
v_x_747_ = v_tail_754_;
goto _start;
}
}
else
{
lean_object* v_toApplicative_748_; lean_object* v_toPure_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_toApplicative_748_ = lean_ctor_get(v_inst_745_, 0);
lean_inc_ref(v_toApplicative_748_);
lean_dec_ref(v_inst_746_);
lean_dec_ref(v_inst_745_);
lean_dec(v_w_744_);
v_toPure_749_ = lean_ctor_get(v_toApplicative_748_, 1);
lean_inc(v_toPure_749_);
lean_dec_ref(v_toApplicative_748_);
v___x_750_ = lean_box(0);
v___x_751_ = lean_apply_2(v_toPure_749_, lean_box(0), v___x_750_);
return v___x_751_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__4(lean_object* v_w_903_, lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_____x_906_, lean_object* v_____r_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_903_, v_inst_904_, v_inst_905_, v_____x_906_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be(lean_object* v_m_909_, lean_object* v_w_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_x_913_){
_start:
{
lean_object* v___x_914_; 
v___x_914_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_910_, v_inst_911_, v_inst_912_, v_x_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM___redArg(lean_object* v_f_915_, lean_object* v_w_916_, lean_object* v_indent_917_, lean_object* v_inst_918_, lean_object* v_inst_919_){
_start:
{
lean_object* v___x_920_; uint8_t v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_920_ = lean_box(1);
v___x_921_ = 0;
v___x_922_ = lean_nat_to_int(v_indent_917_);
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_924_, 0, v_f_915_);
lean_ctor_set(v___x_924_, 1, v___x_922_);
lean_ctor_set(v___x_924_, 2, v___x_923_);
v___x_925_ = lean_box(0);
v___x_926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_924_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_927_, 0, v___x_920_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
lean_ctor_set_uint8(v___x_927_, sizeof(void*)*2, v___x_921_);
v___x_928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v___x_925_);
v___x_929_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg(v_w_916_, v_inst_918_, v_inst_919_, v___x_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM(lean_object* v_m_930_, lean_object* v_f_931_, lean_object* v_w_932_, lean_object* v_indent_933_, lean_object* v_inst_934_, lean_object* v_inst_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = l_Std_Format_prettyM___redArg(v_f_931_, v_w_932_, v_indent_933_, v_inst_934_, v_inst_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_bracket(lean_object* v_l_937_, lean_object* v_f_938_, lean_object* v_r_939_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; lean_object* v___x_948_; 
v___x_940_ = lean_string_length(v_l_937_);
v___x_941_ = lean_nat_to_int(v___x_940_);
v___x_942_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_942_, 0, v_l_937_);
v___x_943_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
lean_ctor_set(v___x_943_, 1, v_f_938_);
v___x_944_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_944_, 0, v_r_939_);
v___x_945_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_943_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_941_);
lean_ctor_set(v___x_946_, 1, v___x_945_);
v___x_947_ = 0;
v___x_948_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_948_, 0, v___x_946_);
lean_ctor_set_uint8(v___x_948_, sizeof(void*)*1, v___x_947_);
return v___x_948_;
}
}
static lean_object* _init_l_Std_Format_paren___closed__2(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = ((lean_object*)(l_Std_Format_paren___closed__0));
v___x_952_ = lean_string_length(v___x_951_);
return v___x_952_;
}
}
static lean_object* _init_l_Std_Format_paren___closed__3(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = lean_obj_once(&l_Std_Format_paren___closed__2, &l_Std_Format_paren___closed__2_once, _init_l_Std_Format_paren___closed__2);
v___x_954_ = lean_nat_to_int(v___x_953_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_paren(lean_object* v_f_959_){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; lean_object* v___x_967_; 
v___x_960_ = lean_obj_once(&l_Std_Format_paren___closed__3, &l_Std_Format_paren___closed__3_once, _init_l_Std_Format_paren___closed__3);
v___x_961_ = ((lean_object*)(l_Std_Format_paren___closed__4));
v___x_962_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_961_);
lean_ctor_set(v___x_962_, 1, v_f_959_);
v___x_963_ = ((lean_object*)(l_Std_Format_paren___closed__5));
v___x_964_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_964_, 0, v___x_962_);
lean_ctor_set(v___x_964_, 1, v___x_963_);
v___x_965_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_960_);
lean_ctor_set(v___x_965_, 1, v___x_964_);
v___x_966_ = 0;
v___x_967_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_967_, 0, v___x_965_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*1, v___x_966_);
return v___x_967_;
}
}
static lean_object* _init_l_Std_Format_sbracket___closed__2(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = ((lean_object*)(l_Std_Format_sbracket___closed__0));
v___x_971_ = lean_string_length(v___x_970_);
return v___x_971_;
}
}
static lean_object* _init_l_Std_Format_sbracket___closed__3(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = lean_obj_once(&l_Std_Format_sbracket___closed__2, &l_Std_Format_sbracket___closed__2_once, _init_l_Std_Format_sbracket___closed__2);
v___x_973_ = lean_nat_to_int(v___x_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_sbracket(lean_object* v_f_978_){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v___x_985_; lean_object* v___x_986_; 
v___x_979_ = lean_obj_once(&l_Std_Format_sbracket___closed__3, &l_Std_Format_sbracket___closed__3_once, _init_l_Std_Format_sbracket___closed__3);
v___x_980_ = ((lean_object*)(l_Std_Format_sbracket___closed__4));
v___x_981_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v_f_978_);
v___x_982_ = ((lean_object*)(l_Std_Format_sbracket___closed__5));
v___x_983_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_981_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
v___x_984_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_979_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v___x_985_ = 0;
v___x_986_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_986_, 0, v___x_984_);
lean_ctor_set_uint8(v___x_986_, sizeof(void*)*1, v___x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_bracketFill(lean_object* v_l_987_, lean_object* v_f_988_, lean_object* v_r_989_){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_990_ = lean_string_length(v_l_987_);
v___x_991_ = lean_nat_to_int(v___x_990_);
v___x_992_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_992_, 0, v_l_987_);
v___x_993_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v_f_988_);
v___x_994_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_994_, 0, v_r_989_);
v___x_995_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_993_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_991_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = l_Std_Format_fill(v___x_996_);
return v___x_997_;
}
}
static lean_object* _init_l_Std_Format_defIndent(void){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = lean_unsigned_to_nat(2u);
return v___x_998_;
}
}
static uint8_t _init_l_Std_Format_defUnicode(void){
_start:
{
uint8_t v___x_999_; 
v___x_999_ = 1;
return v___x_999_;
}
}
static lean_object* _init_l_Std_Format_defWidth(void){
_start:
{
lean_object* v___x_1000_; 
v___x_1000_ = lean_unsigned_to_nat(120u);
return v___x_1000_;
}
}
static lean_object* _init_l_Std_Format_nestD___closed__0(void){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_unsigned_to_nat(2u);
v___x_1002_ = lean_nat_to_int(v___x_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_nestD(lean_object* v_f_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = lean_obj_once(&l_Std_Format_nestD___closed__0, &l_Std_Format_nestD___closed__0_once, _init_l_Std_Format_nestD___closed__0);
v___x_1005_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
lean_ctor_set(v___x_1005_, 1, v_f_1003_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_indentD(lean_object* v_f_1006_){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1007_ = lean_box(1);
v___x_1008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v_f_1006_);
v___x_1009_ = l_Std_Format_nestD(v___x_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0(lean_object* v_s_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v_out_1012_; lean_object* v_column_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1025_; 
v_out_1012_ = lean_ctor_get(v___y_1011_, 0);
v_column_1013_ = lean_ctor_get(v___y_1011_, 1);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___y_1011_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1015_ = v___y_1011_;
v_isShared_1016_ = v_isSharedCheck_1025_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_column_1013_);
lean_inc(v_out_1012_);
lean_dec(v___y_1011_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1025_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1022_; 
v___x_1017_ = lean_box(0);
v___x_1018_ = lean_string_append(v_out_1012_, v_s_1010_);
v___x_1019_ = lean_string_length(v_s_1010_);
v___x_1020_ = lean_nat_add(v_column_1013_, v___x_1019_);
lean_dec(v___x_1019_);
lean_dec(v_column_1013_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 1, v___x_1020_);
lean_ctor_set(v___x_1015_, 0, v___x_1018_);
v___x_1022_ = v___x_1015_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v___x_1020_);
v___x_1022_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1023_; 
v___x_1023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1017_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
return v___x_1023_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0___boxed(lean_object* v_s_1026_, lean_object* v___y_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__0(v_s_1026_, v___y_1027_);
lean_dec_ref(v_s_1026_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1(lean_object* v_indent_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_out_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1045_; 
v_out_1032_ = lean_ctor_get(v___y_1031_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___y_1031_);
if (v_isSharedCheck_1045_ == 0)
{
lean_object* v_unused_1046_; 
v_unused_1046_ = lean_ctor_get(v___y_1031_, 1);
lean_dec(v_unused_1046_);
v___x_1034_ = v___y_1031_;
v_isShared_1035_ = v_isSharedCheck_1045_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_out_1032_);
lean_dec(v___y_1031_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1045_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; uint32_t v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1042_; 
v___x_1036_ = lean_box(0);
v___x_1037_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1038_ = 32;
lean_inc(v_indent_1030_);
v___x_1039_ = lean_string_pushn(v___x_1037_, v___x_1038_, v_indent_1030_);
v___x_1040_ = lean_string_append(v_out_1032_, v___x_1039_);
lean_dec_ref(v___x_1039_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 1, v_indent_1030_);
lean_ctor_set(v___x_1034_, 0, v___x_1040_);
v___x_1042_ = v___x_1034_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_indent_1030_);
v___x_1042_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
lean_object* v___x_1043_; 
v___x_1043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1036_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
return v___x_1043_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__2(lean_object* v_____do__lift_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_column_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1056_; 
v_column_1049_ = lean_ctor_get(v_____do__lift_1047_, 1);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_____do__lift_1047_);
if (v_isSharedCheck_1056_ == 0)
{
lean_object* v_unused_1057_; 
v_unused_1057_ = lean_ctor_get(v_____do__lift_1047_, 0);
lean_dec(v_unused_1057_);
v___x_1051_ = v_____do__lift_1047_;
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_column_1049_);
lean_dec(v_____do__lift_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; 
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 1, v___y_1048_);
lean_ctor_set(v___x_1051_, 0, v_column_1049_);
v___x_1054_ = v___x_1051_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_column_1049_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v___y_1048_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3(lean_object* v_x_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = lean_box(0);
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v___y_1059_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3___boxed(lean_object* v_x_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__3(v_x_1062_, v___y_1063_);
lean_dec(v_x_1062_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(uint8_t v_flb_1100_, lean_object* v_items_1101_, lean_object* v_gs_1102_, lean_object* v_w_1103_, lean_object* v___y_1104_){
_start:
{
uint8_t v___y_1106_; lean_object* v_column_1111_; uint8_t v___x_1112_; uint8_t v___x_1113_; lean_object* v___x_1114_; lean_object* v_g_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v_r_1119_; uint8_t v_foundLine_1120_; uint8_t v_foundFlattenedHardLine_1121_; lean_object* v_space_1122_; lean_object* v___y_1124_; uint8_t v___x_1128_; 
v_column_1111_ = lean_ctor_get(v___y_1104_, 1);
v___x_1112_ = 0;
v___x_1113_ = l_Std_Format_instBEqFlattenBehavior_beq(v_flb_1100_, v___x_1112_);
v___x_1114_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_1114_, 0, v___x_1113_);
lean_inc(v_items_1101_);
v_g_1115_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_g_1115_, 0, v___x_1114_);
lean_ctor_set(v_g_1115_, 1, v_items_1101_);
lean_ctor_set_uint8(v_g_1115_, sizeof(void*)*2, v_flb_1100_);
v___x_1116_ = lean_box(0);
v___x_1117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1117_, 0, v_g_1115_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
v___x_1118_ = lean_nat_sub(v_w_1103_, v_column_1111_);
lean_inc(v___x_1118_);
lean_inc(v_column_1111_);
v_r_1119_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v___x_1117_, v_column_1111_, v___x_1118_);
v_foundLine_1120_ = lean_ctor_get_uint8(v_r_1119_, sizeof(void*)*1);
v_foundFlattenedHardLine_1121_ = lean_ctor_get_uint8(v_r_1119_, sizeof(void*)*1 + 1);
v_space_1122_ = lean_ctor_get(v_r_1119_, 0);
v___x_1128_ = lean_nat_dec_lt(v___x_1118_, v_space_1122_);
if (v___x_1128_ == 0)
{
if (v_foundLine_1120_ == 0)
{
lean_object* v___x_1129_; lean_object* v_r_u2082_1130_; uint8_t v_foundLine_1131_; uint8_t v_foundFlattenedHardLine_1132_; lean_object* v_space_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1141_; 
lean_inc(v_space_1122_);
lean_dec_ref(v_r_1119_);
v___x_1129_ = lean_nat_sub(v___x_1118_, v_space_1122_);
lean_inc(v_column_1111_);
lean_inc(v_gs_1102_);
v_r_u2082_1130_ = l___private_Init_Data_Format_Basic_0__Std_Format_spaceUptoLine_x27(v_gs_1102_, v_column_1111_, v___x_1129_);
v_foundLine_1131_ = lean_ctor_get_uint8(v_r_u2082_1130_, sizeof(void*)*1);
v_foundFlattenedHardLine_1132_ = lean_ctor_get_uint8(v_r_u2082_1130_, sizeof(void*)*1 + 1);
v_space_1133_ = lean_ctor_get(v_r_u2082_1130_, 0);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_r_u2082_1130_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1135_ = v_r_u2082_1130_;
v_isShared_1136_ = v_isSharedCheck_1141_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_space_1133_);
lean_dec(v_r_u2082_1130_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1141_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1137_; lean_object* v___x_1139_; 
v___x_1137_ = lean_nat_add(v_space_1122_, v_space_1133_);
lean_dec(v_space_1133_);
lean_dec(v_space_1122_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 0, v___x_1137_);
v___x_1139_ = v___x_1135_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v___x_1137_);
lean_ctor_set_uint8(v_reuseFailAlloc_1140_, sizeof(void*)*1, v_foundLine_1131_);
lean_ctor_set_uint8(v_reuseFailAlloc_1140_, sizeof(void*)*1 + 1, v_foundFlattenedHardLine_1132_);
v___x_1139_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
v___y_1124_ = v___x_1139_;
goto v___jp_1123_;
}
}
}
else
{
v___y_1124_ = v_r_1119_;
goto v___jp_1123_;
}
}
else
{
v___y_1124_ = v_r_1119_;
goto v___jp_1123_;
}
v___jp_1105_:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1107_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_1107_, 0, v___y_1106_);
v___x_1108_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v_items_1101_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*2, v_flb_1100_);
v___x_1109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v_gs_1102_);
v___x_1110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
lean_ctor_set(v___x_1110_, 1, v___y_1104_);
return v___x_1110_;
}
v___jp_1123_:
{
if (v_foundFlattenedHardLine_1121_ == 0)
{
lean_object* v_space_1125_; uint8_t v___x_1126_; 
v_space_1125_ = lean_ctor_get(v___y_1124_, 0);
lean_inc(v_space_1125_);
lean_dec_ref(v___y_1124_);
v___x_1126_ = lean_nat_dec_le(v_space_1125_, v___x_1118_);
lean_dec(v___x_1118_);
lean_dec(v_space_1125_);
v___y_1106_ = v___x_1126_;
goto v___jp_1105_;
}
else
{
uint8_t v___x_1127_; 
lean_dec_ref(v___y_1124_);
lean_dec(v___x_1118_);
v___x_1127_ = 0;
v___y_1106_ = v___x_1127_;
goto v___jp_1105_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1___boxed(lean_object* v_flb_1142_, lean_object* v_items_1143_, lean_object* v_gs_1144_, lean_object* v_w_1145_, lean_object* v___y_1146_){
_start:
{
uint8_t v_flb_boxed_1147_; lean_object* v_res_1148_; 
v_flb_boxed_1147_ = lean_unbox(v_flb_1142_);
v_res_1148_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_flb_boxed_1147_, v_items_1143_, v_gs_1144_, v_w_1145_, v___y_1146_);
lean_dec(v_w_1145_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2(lean_object* v_msg_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v___f_1165_; lean_object* v___f_1166_; lean_object* v___f_1167_; lean_object* v___f_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_2119__overap_1177_; lean_object* v___x_1178_; 
v___f_1165_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__0));
v___f_1166_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__1));
v___f_1167_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__2));
v___f_1168_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__3));
v___x_1169_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__4));
v___x_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
lean_ctor_set(v___x_1170_, 1, v___f_1165_);
v___x_1171_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__5));
v___x_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
lean_ctor_set(v___x_1172_, 2, v___f_1166_);
lean_ctor_set(v___x_1172_, 3, v___f_1167_);
lean_ctor_set(v___x_1172_, 4, v___f_1168_);
v___x_1173_ = ((lean_object*)(l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2___closed__6));
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1172_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v___x_1175_ = lean_box(0);
v___x_1176_ = l_instInhabitedOfMonad___redArg(v___x_1174_, v___x_1175_);
v___x_2119__overap_1177_ = lean_panic_fn_borrowed(v___x_1176_, v_msg_1163_);
lean_dec(v___x_1176_);
v___x_1178_ = lean_apply_1(v___x_2119__overap_1177_, v___y_1164_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0(lean_object* v_w_1179_, lean_object* v_x_1180_, lean_object* v___y_1181_){
_start:
{
if (!lean_is_scalar(v_x_1180_))
{
lean_object* v_head_1184_; lean_object* v_items_1185_; 
v_head_1184_ = lean_ctor_get(v_x_1180_, 0);
v_items_1185_ = lean_ctor_get(v_head_1184_, 1);
lean_inc(v_items_1185_);
if (!lean_is_scalar(v_items_1185_))
{
lean_object* v_head_1188_; lean_object* v_tail_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1457_; 
lean_inc(v_head_1184_);
v_head_1188_ = lean_ctor_get(v_items_1185_, 0);
lean_inc(v_head_1188_);
v_tail_1189_ = lean_ctor_get(v_x_1180_, 1);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_x_1180_);
if (v_isSharedCheck_1457_ == 0)
{
lean_object* v_unused_1458_; 
v_unused_1458_ = lean_ctor_get(v_x_1180_, 0);
lean_dec(v_unused_1458_);
v___x_1191_ = v_x_1180_;
v_isShared_1192_ = v_isSharedCheck_1457_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_tail_1189_);
lean_dec(v_x_1180_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1457_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v_fla_1193_; uint8_t v_flb_1194_; lean_object* v_tail_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1455_; 
v_fla_1193_ = lean_ctor_get(v_head_1184_, 0);
lean_inc(v_fla_1193_);
v_flb_1194_ = lean_ctor_get_uint8(v_head_1184_, sizeof(void*)*2);
lean_dec(v_head_1184_);
v_tail_1195_ = lean_ctor_get(v_items_1185_, 1);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_items_1185_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; 
v_unused_1456_ = lean_ctor_get(v_items_1185_, 0);
lean_dec(v_unused_1456_);
v___x_1197_ = v_items_1185_;
v_isShared_1198_ = v_isSharedCheck_1455_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_tail_1195_);
lean_dec(v_items_1185_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1455_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v_f_1199_; lean_object* v_indent_1200_; lean_object* v_activeTags_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1454_; 
v_f_1199_ = lean_ctor_get(v_head_1188_, 0);
v_indent_1200_ = lean_ctor_get(v_head_1188_, 1);
v_activeTags_1201_ = lean_ctor_get(v_head_1188_, 2);
v_isSharedCheck_1454_ = !lean_is_exclusive(v_head_1188_);
if (v_isSharedCheck_1454_ == 0)
{
v___x_1203_ = v_head_1188_;
v_isShared_1204_ = v_isSharedCheck_1454_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_activeTags_1201_);
lean_inc(v_indent_1200_);
lean_inc(v_f_1199_);
lean_dec(v_head_1188_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1454_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
switch(lean_obj_tag(v_f_1199_))
{
case 0:
{
lean_object* v___x_1237_; 
lean_del_object(v___x_1203_);
lean_dec(v_activeTags_1201_);
lean_dec(v_indent_1200_);
lean_del_object(v___x_1197_);
lean_del_object(v___x_1191_);
v___x_1237_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1237_;
goto _start;
}
case 1:
{
lean_del_object(v___x_1203_);
lean_dec(v_activeTags_1201_);
lean_del_object(v___x_1197_);
lean_del_object(v___x_1191_);
if (v_flb_1194_ == 0)
{
uint8_t v___x_1239_; 
v___x_1239_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1193_);
if (v___x_1239_ == 0)
{
lean_object* v_out_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1254_; 
v_out_1240_ = lean_ctor_get(v___y_1181_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1254_ == 0)
{
lean_object* v_unused_1255_; 
v_unused_1255_ = lean_ctor_get(v___y_1181_, 1);
lean_dec(v_unused_1255_);
v___x_1242_ = v___y_1181_;
v_isShared_1243_ = v_isSharedCheck_1254_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_out_1240_);
lean_dec(v___y_1181_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1254_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; uint32_t v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1250_; 
v___x_1244_ = l_Int_toNat(v_indent_1200_);
lean_dec(v_indent_1200_);
v___x_1245_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1246_ = 32;
lean_inc(v___x_1244_);
v___x_1247_ = lean_string_pushn(v___x_1245_, v___x_1246_, v___x_1244_);
v___x_1248_ = lean_string_append(v_out_1240_, v___x_1247_);
lean_dec_ref(v___x_1247_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 1, v___x_1244_);
lean_ctor_set(v___x_1242_, 0, v___x_1248_);
v___x_1250_ = v___x_1242_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1248_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v___x_1244_);
v___x_1250_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; 
v___x_1251_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1251_;
v___y_1181_ = v___x_1250_;
goto _start;
}
}
}
else
{
lean_object* v_out_1256_; lean_object* v_column_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1270_; 
lean_dec(v_indent_1200_);
v_out_1256_ = lean_ctor_get(v___y_1181_, 0);
v_column_1257_ = lean_ctor_get(v___y_1181_, 1);
v_isSharedCheck_1270_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1259_ = v___y_1181_;
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_column_1257_);
lean_inc(v_out_1256_);
lean_dec(v___y_1181_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1266_; 
v___x_1261_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0));
v___x_1262_ = lean_string_append(v_out_1256_, v___x_1261_);
v___x_1263_ = lean_obj_once(&l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1, &l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1_once, _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1);
v___x_1264_ = lean_nat_add(v_column_1257_, v___x_1263_);
lean_dec(v_column_1257_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 1, v___x_1264_);
lean_ctor_set(v___x_1259_, 0, v___x_1262_);
v___x_1266_ = v___x_1259_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v___x_1264_);
v___x_1266_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; 
v___x_1267_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1267_;
v___y_1181_ = v___x_1266_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = l_Int_toNat(v_indent_1200_);
lean_dec(v_indent_1200_);
v___x_1272_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1193_);
lean_dec(v_fla_1193_);
if (v___x_1272_ == 0)
{
lean_object* v_out_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1288_; 
v_out_1273_ = lean_ctor_get(v___y_1181_, 0);
v_isSharedCheck_1288_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1288_ == 0)
{
lean_object* v_unused_1289_; 
v_unused_1289_ = lean_ctor_get(v___y_1181_, 1);
lean_dec(v_unused_1289_);
v___x_1275_ = v___y_1181_;
v_isShared_1276_ = v_isSharedCheck_1288_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_out_1273_);
lean_dec(v___y_1181_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1288_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1277_; uint32_t v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1282_; 
v___x_1277_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1278_ = 32;
lean_inc(v___x_1271_);
v___x_1279_ = lean_string_pushn(v___x_1277_, v___x_1278_, v___x_1271_);
v___x_1280_ = lean_string_append(v_out_1273_, v___x_1279_);
lean_dec_ref(v___x_1279_);
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 1, v___x_1271_);
lean_ctor_set(v___x_1275_, 0, v___x_1280_);
v___x_1282_ = v___x_1275_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v___x_1271_);
v___x_1282_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1283_; lean_object* v_fst_1284_; lean_object* v_snd_1285_; 
v___x_1283_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_flb_1194_, v_tail_1195_, v_tail_1189_, v_w_1179_, v___x_1282_);
v_fst_1284_ = lean_ctor_get(v___x_1283_, 0);
lean_inc(v_fst_1284_);
v_snd_1285_ = lean_ctor_get(v___x_1283_, 1);
lean_inc(v_snd_1285_);
lean_dec_ref(v___x_1283_);
v_x_1180_ = v_fst_1284_;
v___y_1181_ = v_snd_1285_;
goto _start;
}
}
}
else
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v_fst_1294_; 
v___x_1290_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__0));
v___x_1291_ = lean_obj_once(&l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1, &l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1_once, _init_l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___closed__1);
v___x_1292_ = lean_nat_sub(v_w_1179_, v___x_1291_);
lean_inc(v_tail_1189_);
lean_inc(v_tail_1195_);
v___x_1293_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_flb_1194_, v_tail_1195_, v_tail_1189_, v___x_1292_, v___y_1181_);
lean_dec(v___x_1292_);
v_fst_1294_ = lean_ctor_get(v___x_1293_, 0);
if (!lean_is_scalar(v_fst_1294_))
{
lean_object* v_head_1298_; lean_object* v_snd_1299_; lean_object* v_fla_1300_; uint8_t v___x_1301_; 
lean_inc_ref(v_fst_1294_);
v_head_1298_ = lean_ctor_get(v_fst_1294_, 0);
v_snd_1299_ = lean_ctor_get(v___x_1293_, 1);
lean_inc(v_snd_1299_);
lean_dec_ref(v___x_1293_);
v_fla_1300_ = lean_ctor_get(v_head_1298_, 0);
v___x_1301_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1300_);
if (v___x_1301_ == 0)
{
lean_object* v_out_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1317_; 
lean_dec_ref_known(v_fst_1294_, 2);
v_out_1302_ = lean_ctor_get(v_snd_1299_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_snd_1299_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; 
v_unused_1318_ = lean_ctor_get(v_snd_1299_, 1);
lean_dec(v_unused_1318_);
v___x_1304_ = v_snd_1299_;
v_isShared_1305_ = v_isSharedCheck_1317_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_out_1302_);
lean_dec(v_snd_1299_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1317_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v___x_1306_; uint32_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1311_; 
v___x_1306_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1307_ = 32;
lean_inc(v___x_1271_);
v___x_1308_ = lean_string_pushn(v___x_1306_, v___x_1307_, v___x_1271_);
v___x_1309_ = lean_string_append(v_out_1302_, v___x_1308_);
lean_dec_ref(v___x_1308_);
if (v_isShared_1305_ == 0)
{
lean_ctor_set(v___x_1304_, 1, v___x_1271_);
lean_ctor_set(v___x_1304_, 0, v___x_1309_);
v___x_1311_ = v___x_1304_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v___x_1309_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v___x_1271_);
v___x_1311_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
lean_object* v___x_1312_; lean_object* v_fst_1313_; lean_object* v_snd_1314_; 
v___x_1312_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_flb_1194_, v_tail_1195_, v_tail_1189_, v_w_1179_, v___x_1311_);
v_fst_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_fst_1313_);
v_snd_1314_ = lean_ctor_get(v___x_1312_, 1);
lean_inc(v_snd_1314_);
lean_dec_ref(v___x_1312_);
v_x_1180_ = v_fst_1313_;
v___y_1181_ = v_snd_1314_;
goto _start;
}
}
}
else
{
lean_object* v_out_1319_; lean_object* v_column_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1330_; 
lean_dec(v___x_1271_);
lean_dec(v_tail_1195_);
lean_dec(v_tail_1189_);
v_out_1319_ = lean_ctor_get(v_snd_1299_, 0);
v_column_1320_ = lean_ctor_get(v_snd_1299_, 1);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_snd_1299_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1322_ = v_snd_1299_;
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_column_1320_);
lean_inc(v_out_1319_);
lean_dec(v_snd_1299_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1324_ = lean_string_append(v_out_1319_, v___x_1290_);
v___x_1325_ = lean_nat_add(v_column_1320_, v___x_1291_);
lean_dec(v_column_1320_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 1, v___x_1325_);
lean_ctor_set(v___x_1322_, 0, v___x_1324_);
v___x_1327_ = v___x_1322_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1324_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
v_x_1180_ = v_fst_1294_;
v___y_1181_ = v___x_1327_;
goto _start;
}
}
}
}
else
{
lean_object* v_snd_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
lean_dec(v___x_1271_);
lean_dec(v_tail_1195_);
lean_dec(v_tail_1189_);
v_snd_1295_ = lean_ctor_get(v___x_1293_, 1);
lean_inc(v_snd_1295_);
lean_dec_ref(v___x_1293_);
v___x_1296_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___closed__0));
v___x_1297_ = l_panic___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__2(v___x_1296_, v_snd_1295_);
return v___x_1297_;
}
}
}
}
case 2:
{
uint8_t v_force_1331_; uint8_t v___x_1332_; 
lean_del_object(v___x_1203_);
lean_dec(v_activeTags_1201_);
lean_del_object(v___x_1197_);
lean_del_object(v___x_1191_);
v_force_1331_ = lean_ctor_get_uint8(v_f_1199_, 0);
lean_dec_ref_known(v_f_1199_, 0);
v___x_1332_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1193_);
if (v___x_1332_ == 0)
{
goto v___jp_1205_;
}
else
{
if (v_force_1331_ == 0)
{
lean_object* v___x_1333_; 
lean_dec(v_indent_1200_);
v___x_1333_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1333_;
goto _start;
}
else
{
goto v___jp_1205_;
}
}
}
case 3:
{
lean_object* v_a_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1393_; 
lean_del_object(v___x_1191_);
v_a_1335_ = lean_ctor_get(v_f_1199_, 0);
v_isSharedCheck_1393_ = !lean_is_exclusive(v_f_1199_);
if (v_isSharedCheck_1393_ == 0)
{
v___x_1337_ = v_f_1199_;
v_isShared_1338_ = v_isSharedCheck_1393_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_a_1335_);
lean_dec(v_f_1199_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1393_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
uint32_t v___x_1339_; lean_object* v_p_1340_; lean_object* v___x_1341_; uint8_t v_decide_1342_; 
v___x_1339_ = 10;
lean_inc_ref(v_a_1335_);
v_p_1340_ = lean_string_posof(v_a_1335_, v___x_1339_);
v___x_1341_ = lean_string_utf8_byte_size(v_a_1335_);
v_decide_1342_ = lean_nat_dec_eq(v_p_1340_, v___x_1341_);
if (v_decide_1342_ == 0)
{
lean_object* v_out_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1377_; 
v_out_1343_ = lean_ctor_get(v___y_1181_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1377_ == 0)
{
lean_object* v_unused_1378_; 
v_unused_1378_ = lean_ctor_get(v___y_1181_, 1);
lean_dec(v_unused_1378_);
v___x_1345_ = v___y_1181_;
v_isShared_1346_ = v_isSharedCheck_1377_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_out_1343_);
lean_dec(v___y_1181_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1377_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint32_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1356_; 
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = lean_string_utf8_extract(v_a_1335_, v___x_1347_, v_p_1340_);
v___x_1349_ = lean_string_append(v_out_1343_, v___x_1348_);
lean_dec_ref(v___x_1348_);
v___x_1350_ = l_Int_toNat(v_indent_1200_);
v___x_1351_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1352_ = 32;
lean_inc(v___x_1350_);
v___x_1353_ = lean_string_pushn(v___x_1351_, v___x_1352_, v___x_1350_);
v___x_1354_ = lean_string_append(v___x_1349_, v___x_1353_);
lean_dec_ref(v___x_1353_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 1, v___x_1350_);
lean_ctor_set(v___x_1345_, 0, v___x_1354_);
v___x_1356_ = v___x_1345_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v___x_1354_);
lean_ctor_set(v_reuseFailAlloc_1376_, 1, v___x_1350_);
v___x_1356_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1360_; 
v___x_1357_ = lean_string_utf8_next(v_a_1335_, v_p_1340_);
lean_dec(v_p_1340_);
v___x_1358_ = lean_string_utf8_extract(v_a_1335_, v___x_1357_, v___x_1341_);
lean_dec(v___x_1357_);
lean_dec_ref(v_a_1335_);
if (v_isShared_1338_ == 0)
{
lean_ctor_set(v___x_1337_, 0, v___x_1358_);
v___x_1360_ = v___x_1337_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v___x_1358_);
v___x_1360_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
lean_object* v___x_1362_; 
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 0, v___x_1360_);
v___x_1362_ = v___x_1203_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1360_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_indent_1200_);
lean_ctor_set(v_reuseFailAlloc_1374_, 2, v_activeTags_1201_);
v___x_1362_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
lean_object* v_is_1364_; 
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1362_);
v_is_1364_ = v___x_1197_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1362_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_tail_1195_);
v_is_1364_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = lean_box(1);
v___x_1366_ = l_Std_Format_instBEqFlattenAllowability_beq(v_fla_1193_, v___x_1365_);
if (v___x_1366_ == 0)
{
lean_object* v___x_1367_; lean_object* v_fst_1368_; lean_object* v_snd_1369_; 
lean_dec(v_fla_1193_);
v___x_1367_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_flb_1194_, v_is_1364_, v_tail_1189_, v_w_1179_, v___x_1356_);
v_fst_1368_ = lean_ctor_get(v___x_1367_, 0);
lean_inc(v_fst_1368_);
v_snd_1369_ = lean_ctor_get(v___x_1367_, 1);
lean_inc(v_snd_1369_);
lean_dec_ref(v___x_1367_);
v_x_1180_ = v_fst_1368_;
v___y_1181_ = v_snd_1369_;
goto _start;
}
else
{
lean_object* v___x_1371_; 
v___x_1371_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_is_1364_);
v_x_1180_ = v___x_1371_;
v___y_1181_ = v___x_1356_;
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
lean_object* v_out_1379_; lean_object* v_column_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1392_; 
lean_dec(v_p_1340_);
lean_del_object(v___x_1337_);
lean_del_object(v___x_1203_);
lean_dec(v_activeTags_1201_);
lean_dec(v_indent_1200_);
lean_del_object(v___x_1197_);
v_out_1379_ = lean_ctor_get(v___y_1181_, 0);
v_column_1380_ = lean_ctor_get(v___y_1181_, 1);
v_isSharedCheck_1392_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1392_ == 0)
{
v___x_1382_ = v___y_1181_;
v_isShared_1383_ = v_isSharedCheck_1392_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_column_1380_);
lean_inc(v_out_1379_);
lean_dec(v___y_1181_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1392_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1388_; 
v___x_1384_ = lean_string_append(v_out_1379_, v_a_1335_);
v___x_1385_ = lean_string_length(v_a_1335_);
lean_dec_ref(v_a_1335_);
v___x_1386_ = lean_nat_add(v_column_1380_, v___x_1385_);
lean_dec(v___x_1385_);
lean_dec(v_column_1380_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set(v___x_1382_, 1, v___x_1386_);
lean_ctor_set(v___x_1382_, 0, v___x_1384_);
v___x_1388_ = v___x_1382_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1384_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v___x_1386_);
v___x_1388_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
lean_object* v___x_1389_; 
v___x_1389_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1389_;
v___y_1181_ = v___x_1388_;
goto _start;
}
}
}
}
}
case 4:
{
lean_object* v_indent_1394_; lean_object* v_f_1395_; lean_object* v___x_1396_; lean_object* v___x_1398_; 
lean_del_object(v___x_1191_);
v_indent_1394_ = lean_ctor_get(v_f_1199_, 0);
lean_inc(v_indent_1394_);
v_f_1395_ = lean_ctor_get(v_f_1199_, 1);
lean_inc(v_f_1395_);
lean_dec_ref_known(v_f_1199_, 2);
v___x_1396_ = lean_int_add(v_indent_1200_, v_indent_1394_);
lean_dec(v_indent_1394_);
lean_dec(v_indent_1200_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 1, v___x_1396_);
lean_ctor_set(v___x_1203_, 0, v_f_1395_);
v___x_1398_ = v___x_1203_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_f_1395_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v___x_1396_);
lean_ctor_set(v_reuseFailAlloc_1404_, 2, v_activeTags_1201_);
v___x_1398_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___x_1400_; 
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1398_);
v___x_1400_ = v___x_1197_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1403_, 1, v_tail_1195_);
v___x_1400_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
lean_object* v___x_1401_; 
v___x_1401_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v___x_1400_);
v_x_1180_ = v___x_1401_;
goto _start;
}
}
}
case 5:
{
lean_object* v_a_1405_; lean_object* v_a_1406_; lean_object* v___x_1407_; lean_object* v___x_1409_; 
v_a_1405_ = lean_ctor_get(v_f_1199_, 0);
lean_inc(v_a_1405_);
v_a_1406_ = lean_ctor_get(v_f_1199_, 1);
lean_inc(v_a_1406_);
lean_dec_ref_known(v_f_1199_, 2);
v___x_1407_ = lean_unsigned_to_nat(0u);
lean_inc(v_indent_1200_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 2, v___x_1407_);
lean_ctor_set(v___x_1203_, 0, v_a_1405_);
v___x_1409_ = v___x_1203_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_a_1405_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_indent_1200_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v___x_1407_);
v___x_1409_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1410_, 0, v_a_1406_);
lean_ctor_set(v___x_1410_, 1, v_indent_1200_);
lean_ctor_set(v___x_1410_, 2, v_activeTags_1201_);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1410_);
v___x_1412_ = v___x_1197_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_tail_1195_);
v___x_1412_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1414_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 1, v___x_1412_);
lean_ctor_set(v___x_1191_, 0, v___x_1409_);
v___x_1414_ = v___x_1191_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1415_; 
v___x_1415_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v___x_1414_);
v_x_1180_ = v___x_1415_;
goto _start;
}
}
}
}
case 6:
{
lean_object* v_a_1420_; uint8_t v_behavior_1421_; uint8_t v___x_1422_; 
lean_del_object(v___x_1191_);
v_a_1420_ = lean_ctor_get(v_f_1199_, 0);
lean_inc(v_a_1420_);
v_behavior_1421_ = lean_ctor_get_uint8(v_f_1199_, sizeof(void*)*1);
lean_dec_ref_known(v_f_1199_, 1);
v___x_1422_ = l_Std_Format_FlattenAllowability_shouldFlatten(v_fla_1193_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1424_; 
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 0, v_a_1420_);
v___x_1424_ = v___x_1203_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_a_1420_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_indent_1200_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_activeTags_1201_);
v___x_1424_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
lean_object* v___x_1425_; lean_object* v___x_1427_; 
v___x_1425_ = lean_box(0);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 1, v___x_1425_);
lean_ctor_set(v___x_1197_, 0, v___x_1424_);
v___x_1427_ = v___x_1197_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v___x_1425_);
v___x_1427_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v_fst_1430_; lean_object* v_snd_1431_; 
v___x_1428_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v___x_1429_ = l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___at___00__private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0_spec__1(v_behavior_1421_, v___x_1427_, v___x_1428_, v_w_1179_, v___y_1181_);
v_fst_1430_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_fst_1430_);
v_snd_1431_ = lean_ctor_get(v___x_1429_, 1);
lean_inc(v_snd_1431_);
lean_dec_ref(v___x_1429_);
v_x_1180_ = v_fst_1430_;
v___y_1181_ = v_snd_1431_;
goto _start;
}
}
}
else
{
lean_object* v___x_1436_; 
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 0, v_a_1420_);
v___x_1436_ = v___x_1203_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_a_1420_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_indent_1200_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_activeTags_1201_);
v___x_1436_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1436_);
v___x_1438_ = v___x_1197_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_tail_1195_);
v___x_1438_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; 
v___x_1439_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v___x_1438_);
v_x_1180_ = v___x_1439_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_a_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1447_; 
lean_del_object(v___x_1191_);
v_a_1443_ = lean_ctor_get(v_f_1199_, 1);
lean_inc(v_a_1443_);
lean_dec_ref_known(v_f_1199_, 2);
v___x_1444_ = lean_unsigned_to_nat(1u);
v___x_1445_ = lean_nat_add(v_activeTags_1201_, v___x_1444_);
lean_dec(v_activeTags_1201_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 2, v___x_1445_);
lean_ctor_set(v___x_1203_, 0, v_a_1443_);
v___x_1447_ = v___x_1203_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v_a_1443_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v_indent_1200_);
lean_ctor_set(v_reuseFailAlloc_1453_, 2, v___x_1445_);
v___x_1447_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1449_; 
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1447_);
v___x_1449_ = v___x_1197_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_tail_1195_);
v___x_1449_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
lean_object* v___x_1450_; 
v___x_1450_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v___x_1449_);
v_x_1180_ = v___x_1450_;
goto _start;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1205_:
{
lean_object* v_out_1206_; lean_object* v_column_1207_; lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1236_; 
v_out_1206_ = lean_ctor_get(v___y_1181_, 0);
v_column_1207_ = lean_ctor_get(v___y_1181_, 1);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1209_ = v___y_1181_;
v_isShared_1210_ = v_isSharedCheck_1236_;
goto v_resetjp_1208_;
}
else
{
lean_inc(v_column_1207_);
lean_inc(v_out_1206_);
lean_dec(v___y_1181_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1236_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
lean_object* v___x_1211_; uint8_t v___x_1212_; 
lean_inc(v_column_1207_);
v___x_1211_ = lean_nat_to_int(v_column_1207_);
v___x_1212_ = lean_int_dec_lt(v___x_1211_, v_indent_1200_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; lean_object* v___x_1214_; uint32_t v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1219_; 
lean_dec(v___x_1211_);
lean_dec(v_column_1207_);
v___x_1213_ = l_Int_toNat(v_indent_1200_);
lean_dec(v_indent_1200_);
v___x_1214_ = ((lean_object*)(l___private_Init_Data_Format_Basic_0__Std_Format_instMonadPrettyFormatStateMState___lam__1___closed__0));
v___x_1215_ = 32;
lean_inc(v___x_1213_);
v___x_1216_ = lean_string_pushn(v___x_1214_, v___x_1215_, v___x_1213_);
v___x_1217_ = lean_string_append(v_out_1206_, v___x_1216_);
lean_dec_ref(v___x_1216_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 1, v___x_1213_);
lean_ctor_set(v___x_1209_, 0, v___x_1217_);
v___x_1219_ = v___x_1209_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1217_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v___x_1213_);
v___x_1219_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
lean_object* v___x_1220_; 
v___x_1220_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1220_;
v___y_1181_ = v___x_1219_;
goto _start;
}
}
else
{
lean_object* v___x_1223_; uint32_t v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1232_; 
v___x_1223_ = ((lean_object*)(l_Std_Format_isEmpty___closed__0));
v___x_1224_ = 32;
v___x_1225_ = lean_int_sub(v_indent_1200_, v___x_1211_);
lean_dec(v___x_1211_);
lean_dec(v_indent_1200_);
v___x_1226_ = l_Int_toNat(v___x_1225_);
lean_dec(v___x_1225_);
v___x_1227_ = lean_string_pushn(v___x_1223_, v___x_1224_, v___x_1226_);
v___x_1228_ = lean_string_append(v_out_1206_, v___x_1227_);
v___x_1229_ = lean_string_length(v___x_1227_);
lean_dec_ref(v___x_1227_);
v___x_1230_ = lean_nat_add(v_column_1207_, v___x_1229_);
lean_dec(v___x_1229_);
lean_dec(v_column_1207_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 1, v___x_1230_);
lean_ctor_set(v___x_1209_, 0, v___x_1228_);
v___x_1232_ = v___x_1209_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v___x_1230_);
v___x_1232_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1233_; 
v___x_1233_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0(v_fla_1193_, v_flb_1194_, v_tail_1189_, v_tail_1195_);
v_x_1180_ = v___x_1233_;
v___y_1181_ = v___x_1232_;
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
lean_object* v_tail_1186_; 
v_tail_1186_ = lean_ctor_get(v_x_1180_, 1);
lean_inc(v_tail_1186_);
lean_dec_ref_known(v_x_1180_, 2);
v_x_1180_ = v_tail_1186_;
goto _start;
}
}
else
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_box(0);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v___y_1181_);
return v___x_1183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0___boxed(lean_object* v_w_1459_, lean_object* v_x_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0(v_w_1459_, v_x_1460_, v___y_1461_);
lean_dec(v_w_1459_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0(lean_object* v_f_1463_, lean_object* v_w_1464_, lean_object* v_indent_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v___x_1467_; uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1467_ = lean_box(1);
v___x_1468_ = 0;
v___x_1469_ = lean_nat_to_int(v_indent_1465_);
v___x_1470_ = lean_unsigned_to_nat(0u);
v___x_1471_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1471_, 0, v_f_1463_);
lean_ctor_set(v___x_1471_, 1, v___x_1469_);
lean_ctor_set(v___x_1471_, 2, v___x_1470_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1471_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1474_, 0, v___x_1467_);
lean_ctor_set(v___x_1474_, 1, v___x_1473_);
lean_ctor_set_uint8(v___x_1474_, sizeof(void*)*2, v___x_1468_);
v___x_1475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1474_);
lean_ctor_set(v___x_1475_, 1, v___x_1472_);
v___x_1476_ = l___private_Init_Data_Format_Basic_0__Std_Format_be___at___00Std_Format_prettyM___at___00Std_Format_pretty_spec__0_spec__0(v_w_1464_, v___x_1475_, v___y_1466_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0___boxed(lean_object* v_f_1477_, lean_object* v_w_1478_, lean_object* v_indent_1479_, lean_object* v___y_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0(v_f_1477_, v_w_1478_, v_indent_1479_, v___y_1480_);
lean_dec(v_w_1478_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_pretty(lean_object* v_f_1482_, lean_object* v_width_1483_, lean_object* v_indent_1484_, lean_object* v_column_1485_){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v_snd_1489_; lean_object* v_out_1490_; 
v___x_1486_ = ((lean_object*)(l_Std_Format_isEmpty___closed__0));
v___x_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1486_);
lean_ctor_set(v___x_1487_, 1, v_column_1485_);
v___x_1488_ = l_Std_Format_prettyM___at___00Std_Format_pretty_spec__0(v_f_1482_, v_width_1483_, v_indent_1484_, v___x_1487_);
v_snd_1489_ = lean_ctor_get(v___x_1488_, 1);
lean_inc(v_snd_1489_);
lean_dec_ref(v___x_1488_);
v_out_1490_ = lean_ctor_get(v_snd_1489_, 0);
lean_inc_ref(v_out_1490_);
lean_dec(v_snd_1489_);
return v_out_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_pretty___boxed(lean_object* v_f_1491_, lean_object* v_width_1492_, lean_object* v_indent_1493_, lean_object* v_column_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Std_Format_pretty(v_f_1491_, v_width_1492_, v_indent_1493_, v_column_1494_);
lean_dec(v_width_1492_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_instToFormatFormat___lam__0(lean_object* v_f_1496_){
_start:
{
lean_inc(v_f_1496_);
return v_f_1496_;
}
}
LEAN_EXPORT lean_object* l_Std_instToFormatFormat___lam__0___boxed(lean_object* v_f_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Std_instToFormatFormat___lam__0(v_f_1497_);
lean_dec(v_f_1497_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Std_instToFormatString___lam__0(lean_object* v_s_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1502_, 0, v_s_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___redArg___lam__0(lean_object* v_x_1505_, lean_object* v_inst_1506_, lean_object* v_x1_1507_, lean_object* v_x2_1508_){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1509_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1509_, 0, v_x1_1507_);
lean_ctor_set(v___x_1509_, 1, v_x_1505_);
v___x_1510_ = lean_apply_1(v_inst_1506_, v_x2_1508_);
v___x_1511_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1509_);
lean_ctor_set(v___x_1511_, 1, v___x_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___redArg(lean_object* v_inst_1512_, lean_object* v_x_1513_, lean_object* v_x_1514_){
_start:
{
if (!lean_is_scalar(v_x_1513_))
{
lean_object* v_tail_1516_; 
v_tail_1516_ = lean_ctor_get(v_x_1513_, 1);
if (!lean_is_scalar(v_tail_1516_))
{
lean_object* v_head_1519_; lean_object* v___f_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_inc_ref(v_tail_1516_);
v_head_1519_ = lean_ctor_get(v_x_1513_, 0);
lean_inc(v_head_1519_);
lean_dec_ref_known(v_x_1513_, 2);
lean_inc_ref(v_inst_1512_);
v___f_1520_ = lean_alloc_closure((void*)(l_Std_Format_joinSep___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1520_, 0, v_x_1514_);
lean_closure_set(v___f_1520_, 1, v_inst_1512_);
v___x_1521_ = lean_apply_1(v_inst_1512_, v_head_1519_);
v___x_1522_ = l_List_foldl___redArg(v___f_1520_, v___x_1521_, v_tail_1516_);
return v___x_1522_;
}
else
{
lean_object* v_head_1517_; lean_object* v___x_1518_; 
lean_dec(v_x_1514_);
v_head_1517_ = lean_ctor_get(v_x_1513_, 0);
lean_inc(v_head_1517_);
lean_dec_ref_known(v_x_1513_, 2);
v___x_1518_ = lean_apply_1(v_inst_1512_, v_head_1517_);
return v___x_1518_;
}
}
else
{
lean_object* v___x_1515_; 
lean_dec(v_x_1514_);
lean_dec_ref(v_inst_1512_);
v___x_1515_ = lean_box(0);
return v___x_1515_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep(lean_object* v_00_u03b1_1523_, lean_object* v_inst_1524_, lean_object* v_x_1525_, lean_object* v_x_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Std_Format_joinSep___redArg(v_inst_1524_, v_x_1525_, v_x_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___redArg___lam__0(lean_object* v_pre_1528_, lean_object* v_inst_1529_, lean_object* v_x1_1530_, lean_object* v_x2_1531_){
_start:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1532_, 0, v_x1_1530_);
lean_ctor_set(v___x_1532_, 1, v_pre_1528_);
v___x_1533_ = lean_apply_1(v_inst_1529_, v_x2_1531_);
v___x_1534_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1532_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___redArg(lean_object* v_inst_1535_, lean_object* v_pre_1536_, lean_object* v_x_1537_){
_start:
{
if (!lean_is_scalar(v_x_1537_))
{
lean_object* v_head_1539_; lean_object* v_tail_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1550_; 
v_head_1539_ = lean_ctor_get(v_x_1537_, 0);
v_tail_1540_ = lean_ctor_get(v_x_1537_, 1);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_x_1537_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1542_ = v_x_1537_;
v_isShared_1543_ = v_isSharedCheck_1550_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_tail_1540_);
lean_inc(v_head_1539_);
lean_dec(v_x_1537_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1550_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___f_1544_; lean_object* v___x_1545_; lean_object* v___x_1547_; 
lean_inc_ref(v_inst_1535_);
lean_inc(v_pre_1536_);
v___f_1544_ = lean_alloc_closure((void*)(l_Std_Format_prefixJoin___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1544_, 0, v_pre_1536_);
lean_closure_set(v___f_1544_, 1, v_inst_1535_);
v___x_1545_ = lean_apply_1(v_inst_1535_, v_head_1539_);
if (v_isShared_1543_ == 0)
{
lean_ctor_set_tag(v___x_1542_, 5);
lean_ctor_set(v___x_1542_, 1, v___x_1545_);
lean_ctor_set(v___x_1542_, 0, v_pre_1536_);
v___x_1547_ = v___x_1542_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_pre_1536_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v___x_1545_);
v___x_1547_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_List_foldl___redArg(v___f_1544_, v___x_1547_, v_tail_1540_);
return v___x_1548_;
}
}
}
else
{
lean_object* v___x_1538_; 
lean_dec(v_pre_1536_);
lean_dec_ref(v_inst_1535_);
v___x_1538_ = lean_box(0);
return v___x_1538_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin(lean_object* v_00_u03b1_1551_, lean_object* v_inst_1552_, lean_object* v_pre_1553_, lean_object* v_x_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Std_Format_prefixJoin___redArg(v_inst_1552_, v_pre_1553_, v_x_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix___redArg___lam__0(lean_object* v_inst_1556_, lean_object* v_x_1557_, lean_object* v_x1_1558_, lean_object* v_x2_1559_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1560_ = lean_apply_1(v_inst_1556_, v_x2_1559_);
v___x_1561_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1561_, 0, v_x1_1558_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
lean_ctor_set(v___x_1562_, 1, v_x_1557_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix___redArg(lean_object* v_inst_1563_, lean_object* v_x_1564_, lean_object* v_x_1565_){
_start:
{
if (!lean_is_scalar(v_x_1564_))
{
lean_object* v_head_1567_; lean_object* v_tail_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1578_; 
v_head_1567_ = lean_ctor_get(v_x_1564_, 0);
v_tail_1568_ = lean_ctor_get(v_x_1564_, 1);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_x_1564_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1570_ = v_x_1564_;
v_isShared_1571_ = v_isSharedCheck_1578_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_tail_1568_);
lean_inc(v_head_1567_);
lean_dec(v_x_1564_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1578_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___f_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
lean_inc(v_x_1565_);
lean_inc_ref(v_inst_1563_);
v___f_1572_ = lean_alloc_closure((void*)(l_Std_Format_joinSuffix___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1572_, 0, v_inst_1563_);
lean_closure_set(v___f_1572_, 1, v_x_1565_);
v___x_1573_ = lean_apply_1(v_inst_1563_, v_head_1567_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set_tag(v___x_1570_, 5);
lean_ctor_set(v___x_1570_, 1, v_x_1565_);
lean_ctor_set(v___x_1570_, 0, v___x_1573_);
v___x_1575_ = v___x_1570_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1573_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_x_1565_);
v___x_1575_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_object* v___x_1576_; 
v___x_1576_ = l_List_foldl___redArg(v___f_1572_, v___x_1575_, v_tail_1568_);
return v___x_1576_;
}
}
}
else
{
lean_object* v___x_1566_; 
lean_dec(v_x_1565_);
lean_dec_ref(v_inst_1563_);
v___x_1566_ = lean_box(0);
return v___x_1566_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSuffix(lean_object* v_00_u03b1_1579_, lean_object* v_inst_1580_, lean_object* v_x_1581_, lean_object* v_x_1582_){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Std_Format_joinSuffix___redArg(v_inst_1580_, v_x_1581_, v_x_1582_);
return v___x_1583_;
}
}
lean_object* runtime_initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_State(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Format_instInhabitedFlattenBehavior_default = _init_l_Std_Format_instInhabitedFlattenBehavior_default();
l_Std_Format_instInhabitedFlattenBehavior = _init_l_Std_Format_instInhabitedFlattenBehavior();
l_Std_instInhabitedFormat_default = _init_l_Std_instInhabitedFormat_default();
lean_mark_persistent(l_Std_instInhabitedFormat_default);
l_Std_instInhabitedFormat = _init_l_Std_instInhabitedFormat();
lean_mark_persistent(l_Std_instInhabitedFormat);
l_Std_Format_defIndent = _init_l_Std_Format_defIndent();
lean_mark_persistent(l_Std_Format_defIndent);
l_Std_Format_defUnicode = _init_l_Std_Format_defUnicode();
l_Std_Format_defWidth = _init_l_Std_Format_defWidth();
lean_mark_persistent(l_Std_Format_defWidth);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Control_State(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Format_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Format_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
